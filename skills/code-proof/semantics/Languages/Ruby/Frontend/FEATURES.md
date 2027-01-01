# Frontend Features

This document describes the narrow Ruby subset accepted by the initial frontend implementation and states how Prism syntax nodes are handled.

## Supported Subset

The frontend accepts top-level regular method definitions with required positional parameters only. Methods take integer arguments and return integer values. Method bodies support local variables and the integer operators `+`, `-`, `<`, and `==`. Control flow covers `if`, `elsif`, and `else` branches, early `return`, and implicit return from the trailing expression. Truthiness treats `0` as truthy and treats only `false` and `nil` as falsy. Method calls are limited to non-recursive calls to methods defined in the same program, passing integer arguments only.

A Ruby method named `program` is rejected with `RB_NAME` because it collides with the generated Lean definition name. Any case where an integer return value cannot be guaranteed, such as an empty method or a trailing `if` without an `else` branch, is rejected with `RB_RETURN_TYPE`.

## Validation and Reference

Behavior is validated through differential testing that compares Lean execution results with reference CRuby results. No formal proof of the translator is claimed. Reference checks require an exact match with CRuby 4.0.10 (revision `a704b7cd95a42cc0cf5f307137bf3aac0285b915`) and Prism 1.8.2 on Linux x86_64.

## Prism 1.8.2 Node Classification

The generated table below classifies every node in Prism 1.8.2. Supported nodes also have restricted shapes, and all other nodes and shapes are rejected.

| AST node | Verdict | Scope |
|---|---|---|
| `AliasGlobalVariable` | rejected | Unsupported |
| `AliasMethod` | rejected | Unsupported |
| `AlternationPattern` | rejected | Unsupported |
| `And` | rejected | Unsupported |
| `Arguments` | structural | Positional arguments |
| `Array` | rejected | Unsupported |
| `ArrayPattern` | rejected | Unsupported |
| `Assoc` | rejected | Unsupported |
| `AssocSplat` | rejected | Unsupported |
| `BackReferenceRead` | rejected | Unsupported |
| `Begin` | rejected | Unsupported |
| `Block` | rejected | Unsupported |
| `BlockArgument` | rejected | Unsupported |
| `BlockLocalVariable` | rejected | Unsupported |
| `BlockParameter` | rejected | Unsupported |
| `BlockParameters` | rejected | Unsupported |
| `Break` | rejected | Unsupported |
| `Call` | pattern | Defined non-recursive calls and supported operators |
| `CallAndWrite` | rejected | Unsupported |
| `CallOperatorWrite` | rejected | Unsupported |
| `CallOrWrite` | rejected | Unsupported |
| `CallTarget` | rejected | Unsupported |
| `CapturePattern` | rejected | Unsupported |
| `Case` | rejected | Unsupported |
| `CaseMatch` | rejected | Unsupported |
| `Class` | rejected | Unsupported |
| `ClassVariableAndWrite` | rejected | Unsupported |
| `ClassVariableOperatorWrite` | rejected | Unsupported |
| `ClassVariableOrWrite` | rejected | Unsupported |
| `ClassVariableRead` | rejected | Unsupported |
| `ClassVariableTarget` | rejected | Unsupported |
| `ClassVariableWrite` | rejected | Unsupported |
| `ConstantAndWrite` | rejected | Unsupported |
| `ConstantOperatorWrite` | rejected | Unsupported |
| `ConstantOrWrite` | rejected | Unsupported |
| `ConstantPath` | rejected | Unsupported |
| `ConstantPathAndWrite` | rejected | Unsupported |
| `ConstantPathOperatorWrite` | rejected | Unsupported |
| `ConstantPathOrWrite` | rejected | Unsupported |
| `ConstantPathTarget` | rejected | Unsupported |
| `ConstantPathWrite` | rejected | Unsupported |
| `ConstantRead` | rejected | Unsupported |
| `ConstantTarget` | rejected | Unsupported |
| `ConstantWrite` | rejected | Unsupported |
| `Def` | pattern | Top-level method definition |
| `Defined` | rejected | Unsupported |
| `Else` | structural | Branch boundary |
| `EmbeddedStatements` | rejected | Unsupported |
| `EmbeddedVariable` | rejected | Unsupported |
| `Ensure` | rejected | Unsupported |
| `False` | modelled | Falsy boolean |
| `FindPattern` | rejected | Unsupported |
| `FlipFlop` | rejected | Unsupported |
| `Float` | rejected | Unsupported |
| `For` | rejected | Unsupported |
| `ForwardingArguments` | rejected | Unsupported |
| `ForwardingParameter` | rejected | Unsupported |
| `ForwardingSuper` | rejected | Unsupported |
| `GlobalVariableAndWrite` | rejected | Unsupported |
| `GlobalVariableOperatorWrite` | rejected | Unsupported |
| `GlobalVariableOrWrite` | rejected | Unsupported |
| `GlobalVariableRead` | rejected | Unsupported |
| `GlobalVariableTarget` | rejected | Unsupported |
| `GlobalVariableWrite` | rejected | Unsupported |
| `Hash` | rejected | Unsupported |
| `HashPattern` | rejected | Unsupported |
| `If` | modelled | If, else, and elsif |
| `Imaginary` | rejected | Unsupported |
| `Implicit` | rejected | Unsupported |
| `ImplicitRest` | rejected | Unsupported |
| `In` | rejected | Unsupported |
| `IndexAndWrite` | rejected | Unsupported |
| `IndexOperatorWrite` | rejected | Unsupported |
| `IndexOrWrite` | rejected | Unsupported |
| `IndexTarget` | rejected | Unsupported |
| `InstanceVariableAndWrite` | rejected | Unsupported |
| `InstanceVariableOperatorWrite` | rejected | Unsupported |
| `InstanceVariableOrWrite` | rejected | Unsupported |
| `InstanceVariableRead` | rejected | Unsupported |
| `InstanceVariableTarget` | rejected | Unsupported |
| `InstanceVariableWrite` | rejected | Unsupported |
| `Integer` | modelled | Integer value |
| `InterpolatedMatchLastLine` | rejected | Unsupported |
| `InterpolatedRegularExpression` | rejected | Unsupported |
| `InterpolatedString` | rejected | Unsupported |
| `InterpolatedSymbol` | rejected | Unsupported |
| `InterpolatedXString` | rejected | Unsupported |
| `ItLocalVariableRead` | rejected | Unsupported |
| `ItParameters` | rejected | Unsupported |
| `KeywordHash` | rejected | Unsupported |
| `KeywordRestParameter` | rejected | Unsupported |
| `Lambda` | rejected | Unsupported |
| `LocalVariableAndWrite` | rejected | Unsupported |
| `LocalVariableOperatorWrite` | rejected | Unsupported |
| `LocalVariableOrWrite` | rejected | Unsupported |
| `LocalVariableRead` | modelled | Local slot read |
| `LocalVariableTarget` | rejected | Unsupported |
| `LocalVariableWrite` | modelled | Local slot assignment |
| `MatchLastLine` | rejected | Unsupported |
| `MatchPredicate` | rejected | Unsupported |
| `MatchRequired` | rejected | Unsupported |
| `MatchWrite` | rejected | Unsupported |
| `Missing` | rejected | Unsupported |
| `Module` | rejected | Unsupported |
| `MultiTarget` | rejected | Unsupported |
| `MultiWrite` | rejected | Unsupported |
| `Next` | rejected | Unsupported |
| `Nil` | modelled | Falsy value |
| `NoKeywordsParameter` | rejected | Unsupported |
| `NumberedParameters` | rejected | Unsupported |
| `NumberedReferenceRead` | rejected | Unsupported |
| `OptionalKeywordParameter` | rejected | Unsupported |
| `OptionalParameter` | rejected | Unsupported |
| `Or` | rejected | Unsupported |
| `Parameters` | pattern | Required positional parameters |
| `Parentheses` | structural | Single expression |
| `PinnedExpression` | rejected | Unsupported |
| `PinnedVariable` | rejected | Unsupported |
| `PostExecution` | rejected | Unsupported |
| `PreExecution` | rejected | Unsupported |
| `Program` | structural | Module wrapper |
| `Range` | rejected | Unsupported |
| `Rational` | rejected | Unsupported |
| `Redo` | rejected | Unsupported |
| `RegularExpression` | rejected | Unsupported |
| `RequiredKeywordParameter` | rejected | Unsupported |
| `RequiredParameter` | pattern | Required positional parameter |
| `Rescue` | rejected | Unsupported |
| `RescueModifier` | rejected | Unsupported |
| `RestParameter` | rejected | Unsupported |
| `Retry` | rejected | Unsupported |
| `Return` | modelled | Zero or one return value |
| `Self` | rejected | Unsupported |
| `ShareableConstant` | rejected | Unsupported |
| `SingletonClass` | rejected | Unsupported |
| `SourceEncoding` | rejected | Unsupported |
| `SourceFile` | rejected | Unsupported |
| `SourceLine` | rejected | Unsupported |
| `Splat` | rejected | Unsupported |
| `Statements` | structural | Statement list |
| `String` | rejected | Unsupported |
| `Super` | rejected | Unsupported |
| `Symbol` | rejected | Unsupported |
| `True` | modelled | Truthy boolean |
| `Undef` | rejected | Unsupported |
| `Unless` | rejected | Unsupported |
| `Until` | rejected | Unsupported |
| `When` | rejected | Unsupported |
| `While` | rejected | Unsupported |
| `XString` | rejected | Unsupported |
| `Yield` | rejected | Unsupported |
