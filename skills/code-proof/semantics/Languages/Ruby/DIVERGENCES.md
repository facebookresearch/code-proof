# Resolved Divergences in Initial Ruby Support

This document records resolved divergences from initial Ruby support in `code-proof`, organized by cause, resolution and limitations, and testing.

## User-Defined `__send__`, `puts`, and `initialize`

### Cause

When user code defined `__send__`, the previous oracle produced `EXC Object` while Lean produced `OK 42`. When user code defined `puts`, the previous oracle's result output was corrupted. In addition, a case with user-defined `initialize` interfered with `Object.new` in the oracle harness. These issues occurred because the oracle harness called `__send__`, `puts`, and `Object.new` directly, allowing user definitions to shadow or disrupt them.

### Resolution and Limitations

The oracle now invokes target methods with `BasicObject.instance_method(:__send__).bind(Object.allocate).call`, rather than `bind_call` or `Object.new`, and writes its output with `STDOUT.write`. Using `Object.allocate` avoids invoking a user-defined `initialize`, while binding `BasicObject`'s `__send__` and writing through `STDOUT.write` avoids interference from user-defined `__send__` and `puts`. This does not fully isolate the oracle if user code modifies `BasicObject`, `Object`, `STDOUT`, or the methods used in that call path.

### Testing

Retesting user-defined `__send__` and user-defined `puts` confirmed that the oracle and Lean outputs match. Retesting the user-defined `initialize` example produced `OK 42`.

## Lean Reserved Words and Method Named `program`

### Cause

Ruby method names can collide with Lean reserved words or generated Lean definitions. For example, defining a Ruby method named `program` that returns `7` collided with the generated Lean `program` definition.

### Resolution and Limitations

To prevent collisions with Lean reserved words, code generation now uses internal identifiers such as `rubyFunc0` while keeping the original Ruby function names for lookup. The name `program` remains a reserved name rejected with `RB_NAME`, so valid Ruby code defining a method named `program` is still not accepted. Internal naming avoids reserved-word collisions for generated function bindings, though it does not guarantee protection against every possible identifier conflict in generated Lean code.

### Testing

For testing, verify that a method named `program`, such as an example returning `7`, is rejected with `RB_NAME` instead of reaching Lean code generation and colliding with the generated `program` definition. Also verify that methods using Lean reserved words are emitted with internal identifiers while remaining callable through their original Ruby names.

## Empty Methods and Trailing `if` Without `else`

### Cause

In Ruby, an empty method body and the untaken path of a trailing `if` without `else` evaluate to `nil`. Because an integer return value cannot be guaranteed on those paths, Ruby can return `nil` where an integer result is required.

### Resolution and Limitations

Empty methods and trailing `if` expressions without `else` are currently rejected with `RB_RETURN_TYPE`. This avoids `nil` results by restricting the accepted Ruby subset rather than supporting `nil` return values, so valid Ruby methods with these forms are not accepted even if an untaken branch would not execute at runtime.

### Testing

For testing, verify that empty methods and methods ending in an `if` without an `else` branch are rejected with `RB_RETURN_TYPE`.
