# Ruby Support Proposal

This memo proposes adding Ruby support to `facebookresearch/code-proof`.

## Motivation

Verifying small Ruby functions can catch subtle language-specific bugs early. In Ruby, zero is truthy, so `if 0` takes the true branch. Formal verification can make these edge cases explicit and checkable.

## Proposed Scope

An initial frontend would parse Ruby with Prism and integrate integers, local variables, `if`/`else`, `return`, and functions into the Lean architecture. Unsupported syntax would be rejected with an explicit reason. Arrays, strings, exceptions, and recursion would stay out of scope. Correctness of the Ruby-to-Lean translator would remain unproven.

## Proposed Validation

Validation would combine multiple independent checks. Differential testing would compare results against a pinned exact CRuby version. Official `ruby/ruby` tests for that version would be fetched at a pinned revision and never redistributed. Mutation testing would verify that the suite detects broken semantics. Generalized theorems would include explicit preconditions, and counterexamples would provide concrete examples refuting overly strong specifications.

## Upstream Review Decisions

Open decisions include the reference CRuby version, target OS, and CI budget. PR boundaries separating tests and infrastructure from semantics also need agreement.
