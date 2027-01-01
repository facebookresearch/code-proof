MUTANTS = [
    ("ruby-add-as-sub", "Languages/Ruby/Semantics/Run.lean", 'return .int ((← expectInt leftValue) + (← expectInt rightValue))', 'return .int ((← expectInt leftValue) - (← expectInt rightValue))'),
    ("ruby-call-reverse-args", "Languages/Ruby/Semantics/Run.lean", 'let locals := fn.params.zip args', 'let locals := fn.params.zip args.reverse'),
]
