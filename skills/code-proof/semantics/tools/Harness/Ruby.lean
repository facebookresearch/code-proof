module

public meta import Ruby.Semantics.Run

@[expose] public section

namespace Harness.Ruby
open _root_.Ruby

def render : Value → String
  | .int n => toString n

end Harness.Ruby
