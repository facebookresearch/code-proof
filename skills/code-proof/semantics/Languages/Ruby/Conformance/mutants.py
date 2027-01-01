MUTANTS = [
    ("ruby-zero-falsy", "Languages/Ruby/Semantics/Run.lean", 'def truthy : Value → Bool\n  | .bool false | .nil => false\n  | _ => true', 'def truthy : Value → Bool\n  | .bool false | .nil | .int 0 => false\n  | _ => true'),
    ("ruby-add-as-sub", "Languages/Ruby/Semantics/Run.lean", 'return .int ((← expectInt leftValue) + (← expectInt rightValue))', 'return .int ((← expectInt leftValue) - (← expectInt rightValue))'),
    ("ruby-lt-as-le", "Languages/Ruby/Semantics/Run.lean", 'return .bool ((← expectInt leftValue) < (← expectInt rightValue))', 'return .bool ((← expectInt leftValue) ≤ (← expectInt rightValue))'),
    ("ruby-call-reverse-args", "Languages/Ruby/Semantics/Run.lean", 'let locals := fn.params.zip args', 'let locals := fn.params.zip args.reverse'),
]
