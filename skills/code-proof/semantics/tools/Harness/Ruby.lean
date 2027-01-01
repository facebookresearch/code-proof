module

public meta import Ruby.Semantics.Run

/-! Displays Ruby integer and control flow results for testing and is not part of the language semantics. -/

@[expose] public section

namespace Harness.Ruby
open _root_.Ruby

def render : Value → String
  | .int n => toString n
  | .bool true => "true"
  | .bool false => "false"
  | .nil => "nil"

def outcome : Except Error Value → String
  | .ok value => "OK " ++ render value
  | .error (.typeError _) => "EXC TypeError"
  | .error (.missingFunction _) => "EXC NameError"
  | .error (.arity _) => "EXC ArgumentError"
  | .error .outOfFuel => "FUEL"

#guard outcome (.ok (.int (-8))) == "OK -8"
#guard outcome (.ok (.bool true)) == "OK true"
#guard outcome (.ok .nil) == "OK nil"
#guard outcome (.error .outOfFuel) == "FUEL"

end Harness.Ruby
