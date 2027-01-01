module

public import Lean

@[expose] public section

namespace Ruby

inductive Value where
  | int (value : Int)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Expr where
  | int (value : Int)
  | add (left right : Expr)
  | sub (left right : Expr)
  deriving Repr, Inhabited

def evalExpr : Expr → Int
  | .int value => value
  | .add left right => evalExpr left + evalExpr right
  | .sub left right => evalExpr left - evalExpr right

def eval (expr : Expr) : Value := .int (evalExpr expr)

end Ruby
