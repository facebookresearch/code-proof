module

public meta import Ruby.Semantics.Run

@[expose] public section

namespace RubyTests
open Ruby

#guard evalExpr (.add (.int 7) (.sub (.int 3) (.int 1))) == 9
#guard eval (.sub (.int 2) (.int 5)) == .int (-3)

example : evalExpr (.add (.int 7) (.sub (.int 3) (.int 1))) = 9 := by decide +kernel
example : eval (.sub (.int 2) (.int 5)) = .int (-3) := by decide +kernel

end RubyTests
