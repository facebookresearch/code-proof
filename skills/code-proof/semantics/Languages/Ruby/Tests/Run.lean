module

public import Ruby.Semantics.Run
meta import Ruby.Semantics.Run

@[expose] public section

namespace RubyTests
open Ruby

def isIntegerResult (result : Except Error Value) (expected : Int) : Bool :=
  match result with
  | .ok (.int actual) => actual == expected
  | _ => false

def isMissingFunction (result : Except Error Value) (expected : String) : Bool :=
  match result with
  | .error (.missingFunction actual) => actual == expected
  | _ => false

def isArityError (result : Except Error Value) (expected : String) : Bool :=
  match result with
  | .error (.arity actual) => actual == expected
  | _ => false

def sumTo : Func :=
  { name := "sum_to", params := [0], body :=
      .ite (.lt (.local 0) (.int 1))
        (.ret (.int 0))
        (.ret (.add (.local 0) (.call "sum_to" [.sub (.local 0) (.int 1)]))) }

def choose : Func :=
  { name := "choose", params := [0], body := .seq [
      .assign 1 (.add (.local 0) (.int 5)),
      .ite (.lt (.local 0) (.int 0))
        (.ret (.int 0))
        (.ret (.local 1))
    ] }

def program : Program := { funcs := [sumTo, choose] }

#guard isIntegerResult (run program 100 "sum_to" [4]) 10
#guard isIntegerResult (run program 100 "sum_to" [-3]) 0
#guard isIntegerResult (run program 100 "choose" [7]) 12
#guard isIntegerResult (run program 100 "choose" [-7]) 0
#guard isMissingFunction (run program 100 "absent" []) "absent"
#guard isArityError (run program 100 "choose" []) "choose"

-- In these closed examples, the Lean kernel evaluates recursion, local assignment, both branches, and explicit return.
example : isIntegerResult (run program 100 "sum_to" [4]) 10 = true := by decide +kernel
example : isIntegerResult (run program 100 "choose" [7]) 12 = true := by decide +kernel
example : isIntegerResult (run program 100 "choose" [-7]) 0 = true := by decide +kernel

end RubyTests
