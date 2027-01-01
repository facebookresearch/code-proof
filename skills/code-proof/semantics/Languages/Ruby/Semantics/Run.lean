module

public import Lean

@[expose] public section

namespace Ruby

inductive Value where
  | int (value : Int)
  | bool (value : Bool)
  | nil
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Expr where
  | int (value : Int)
  | bool (value : Bool)
  | nil
  | local (slot : Nat)
  | add (left right : Expr)
  | sub (left right : Expr)
  | lt (left right : Expr)
  | eq (left right : Expr)
  | call (name : String) (args : List Expr)
  deriving Repr, Inhabited

inductive Stmt where
  | skip
  | assign (slot : Nat) (value : Expr)
  | seq (body : List Stmt)
  | ite (condition : Expr) (yes no : Stmt)
  | ret (value : Expr)
  deriving Repr, Inhabited

structure Func where
  name : String
  params : List Nat
  body : Stmt
  deriving Repr, Inhabited

structure Program where
  funcs : List Func
  deriving Repr, Inhabited

inductive Error where
  | typeError (message : String)
  | missingFunction (name : String)
  | arity (name : String)
  | outOfFuel
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Flow where
  | normal (value : Value)
  | returned (value : Value)
  deriving Repr, DecidableEq, Inhabited

abbrev Locals := List (Nat × Value)

def getLocal (locals : Locals) (slot : Nat) : Value :=
  (locals.lookup slot).getD .nil

def setLocal (locals : Locals) (slot : Nat) (value : Value) : Locals :=
  (slot, value) :: locals.filter (fun entry => entry.1 != slot)

def truthy : Value → Bool
  | .bool false | .nil => false
  | _ => true

def expectInt : Value → Except Error Int
  | .int value => .ok value
  | _ => .error (.typeError "整数が必要です")

mutual

  def evalExpr (program : Program) (fuel : Nat) (locals : Locals) (expr : Expr) : Except Error Value :=
    match fuel with
    | 0 => .error .outOfFuel
    | fuel + 1 =>
      match expr with
      | .int value => .ok (.int value)
      | .bool value => .ok (.bool value)
      | .nil => .ok .nil
      | .local slot => .ok (getLocal locals slot)
      | .add left right => do
          let leftValue ← evalExpr program fuel locals left
          let rightValue ← evalExpr program fuel locals right
          return .int ((← expectInt leftValue) + (← expectInt rightValue))
      | .sub left right => do
          let leftValue ← evalExpr program fuel locals left
          let rightValue ← evalExpr program fuel locals right
          return .int ((← expectInt leftValue) - (← expectInt rightValue))
      | .lt left right => do
          let leftValue ← evalExpr program fuel locals left
          let rightValue ← evalExpr program fuel locals right
          return .bool ((← expectInt leftValue) < (← expectInt rightValue))
      | .eq left right => do
          let leftValue ← evalExpr program fuel locals left
          let rightValue ← evalExpr program fuel locals right
          return .bool (leftValue == rightValue)
      | .call name args => do
          let values ← evalArgs program fuel locals args
          runFunction program fuel name values

  def evalArgs (program : Program) (fuel : Nat) (locals : Locals) (args : List Expr) : Except Error (List Value) :=
    match fuel with
    | 0 => match args with
      | [] => .ok []
      | _ => .error .outOfFuel
    | fuel + 1 => match args with
      | [] => .ok []
      | arg :: rest => do
          let value ← evalExpr program fuel locals arg
          let values ← evalArgs program fuel locals rest
          return value :: values

  def execStmt (program : Program) (fuel : Nat) (locals : Locals) (stmt : Stmt) : Except Error (Flow × Locals) :=
    match fuel with
    | 0 => .error .outOfFuel
    | fuel + 1 => match stmt with
      | .skip => .ok (.normal .nil, locals)
      | .assign slot expression => do
          let value ← evalExpr program fuel locals expression
          return (.normal value, setLocal locals slot value)
      | .seq body => execSeq program fuel locals body
      | .ite condition yes no => do
          let value ← evalExpr program fuel locals condition
          execStmt program fuel locals (if truthy value then yes else no)
      | .ret expression => do
          let value ← evalExpr program fuel locals expression
          return (.returned value, locals)

  def execSeq (program : Program) (fuel : Nat) (locals : Locals) (body : List Stmt) : Except Error (Flow × Locals) :=
    match fuel with
    | 0 => match body with
      | [] => .ok (.normal .nil, locals)
      | _ => .error .outOfFuel
    | fuel + 1 => match body with
      | [] => .ok (.normal .nil, locals)
      | stmt :: rest => do
          let (flow, nextLocals) ← execStmt program fuel locals stmt
          match flow with
          | .returned value => .ok (.returned value, nextLocals)
          | .normal value =>
              match rest with
              | [] => .ok (.normal value, nextLocals)
              | _ :: _ => execSeq program fuel nextLocals rest

  def runFunction (program : Program) (fuel : Nat) (name : String) (args : List Value) : Except Error Value :=
    match fuel with
    | 0 => .error .outOfFuel
    | fuel + 1 => do
        let some fn := program.funcs.find? (fun fn => fn.name == name)
          | .error (.missingFunction name)
        if fn.params.length != args.length then .error (.arity name)
        else do
          let locals := fn.params.zip args
          let (flow, _) ← execStmt program fuel locals fn.body
          match flow with
          | .normal value | .returned value => .ok value

end

def run (program : Program) (fuel : Nat) (name : String) (args : List Int) : Except Error Value :=
  runFunction program fuel name (args.map Value.int)

end Ruby
