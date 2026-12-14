import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Sound
import LHL.Interp.Entry

namespace ImathStock

open LHL LHL.Interp

/-! ## Encoding
Double values are uninterpreted integer tokens. Every floating result or
comparison is HAVOC, per the supplied translation table. No token arithmetic
implements floating arithmetic. The original short circuit and early returns
are retained. The main procedure also observes the documented contract. -/

def lerpfactor : Proc where
  params := ["m", "a", "b"]
  locals := ["d", "n", "abs_d1", "first", "abs_n", "abs_d2", "product", "second", "quotient"]
  body := HAVOC "d" ;; HAVOC "n" ;; HAVOC "abs_d1" ;; HAVOC "first" ;;
    WHEN (V "first" !=? 0)
      (HAVOC "quotient" ;; G "ret_lerpfactor" ::= V "quotient" ;; RET) ;;
    HAVOC "abs_n" ;; HAVOC "abs_d2" ;; HAVOC "product" ;; HAVOC "second" ;;
    WHEN (V "second" !=? 0)
      (HAVOC "quotient" ;; G "ret_lerpfactor" ::= V "quotient" ;; RET) ;;
    G "ret_lerpfactor" ::= 0 ;; RET

def lerp : Proc where
  params := ["la", "lb", "lt"]
  locals := []
  body := HAVOCG "ret_lerp"

def main : Proc where
  params := []
  locals := []
  body := CALL "lerpfactor" [G "in_m", G "in_a", G "in_b"] ;;
    G "r" ::= G "ret_lerpfactor" ;;
    CALL "lerp" [G "in_a", G "in_b", G "r"] ;;
    G "reconstructed" ::= G "ret_lerp" ;;
    HAVOCG "eq_ab" ;; HAVOCG "is_zero" ;; HAVOCG "eq_reconstructed"

def prog : Program where
  ints := ["in_m", "in_a", "in_b", "r", "ret_lerpfactor", "ret_lerp", "reconstructed", "eq_ab", "is_zero", "eq_reconstructed"]
  arrays := []
  procs := [("main", main), ("lerpfactor", lerpfactor), ("lerp", lerp)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification
Read equality in the published contract as the native double comparisons,
observed by the harness. The equal-endpoint clause takes precedence. No
relationship between the HAVOC observations is assumed. -/

def spec : Spec where
  pre := fun σ =>
    0 ≤ σ.gv "in_m" ∧ σ.gv "in_m" < 18446744073709551616 ∧
    0 ≤ σ.gv "in_a" ∧ σ.gv "in_a" < 18446744073709551616 ∧
    0 ≤ σ.gv "in_b" ∧ σ.gv "in_b" < 18446744073709551616
  post := fun _ e =>
    (e.state.gv "eq_ab" ≠ 0 → e.state.gv "is_zero" ≠ 0) ∧
    (e.state.gv "eq_ab" = 0 → e.state.gv "eq_reconstructed" ≠ 0)

/-! ## Checks -/

/-- The entry state with inputs `in_m`, `in_a`, `in_b` (every other global `0`). -/
def input (m a b : Int) : State :=
  mkEntry prog (vals [("in_m", m), ("in_a", a), ("in_b", b)]) (arrs [])

/-- An exit whose state is the all-zero state with the given observations. -/
def output (r eqab zero eqrec : Int) : Exit :=
  .ok (((((input 0 0 0).updGVar "r" r).updGVar "eq_ab" eqab).updGVar "is_zero" zero).updGVar
    "eq_reconstructed" eqrec)

-- Documented 1.5/1/2 -> 0.5 test and a plausible wrong zero/reconstruction.
example : spec.post (input 4609434218613702656 4607182418800017408 4611686018427387904)
    (output 4602678819172646912 0 0 1) := by simp only [spec]; decide
example : ¬ spec.post (input 4609434218613702656 4607182418800017408 4611686018427387904)
    (output 0 0 1 0) := by simp only [spec]; decide
-- Equal endpoints require numerical zero rather than reconstruction.
example : spec.post (input 0 4607182418800017408 4607182418800017408)
    (output 0 1 1 0) := by simp only [spec]; decide
example : ¬ spec.post (input 0 4607182418800017408 4607182418800017408)
    (output 4607182418800017408 1 0 1) := by simp only [spec]; decide

/-- `p` holds of the final state of a run of `main` from `input m a b`, with
    the `HAVOC`s resolved, in execution order, by the oracle list `hs`. -/
def execSat (hs : List Int) (n : Nat) (m a b : Int) (p : State → Bool) : Bool :=
  match runMain prog n (input m a b) hs with
  | .done (.ok e, _) => p e.state
  | _ => false

-- These choices are literal native trace observations for the documented test,
-- not a floating-point evaluator or a table used by prog/spec. One value per
-- executed HAVOC, in execution order.
def testHavocs : List Int :=
  [4607182418800017408,  -- d
   4602678819172646912,  -- n
   4607182418800017408,  -- abs_d1
   0,                    -- first
   4602678819172646912,  -- abs_n
   4607182418800017408,  -- abs_d2
   9218868437227405311,  -- product
   1,                    -- second
   4602678819172646912,  -- quotient
   4609434218613702656,  -- ret_lerp
   0,                    -- eq_ab
   0,                    -- is_zero
   1]                    -- eq_reconstructed

example : execSat testHavocs 1000
    4609434218613702656 4607182418800017408 4611686018427387904
    (fun σ => σ.gv "r" == 4602678819172646912 && σ.gv "eq_reconstructed" == 1) = true := by
  decide

/-! ## Refutation
A finite, interior native boundary input selects the following nondeterministic
trace. These literal choices witness one allowed abstract execution; they do
not compute IEEE arithmetic. The original native replay determines whether
this candidate is real. -/

def witnessHavocs : List Int :=
  [9218868437227405312,  -- d
   9218868437227405311,  -- n
   9218868437227405312,  -- abs_d1
   1,                    -- first
   0,                    -- quotient
   18442240474082181119, -- ret_lerp
   0,                    -- eq_ab
   1,                    -- is_zero
   0]                    -- eq_reconstructed

example : execSat witnessHavocs 1000
    0 18442240474082181119 9218868437227405311
    (fun σ => σ.gv "r" == 0 && σ.gv "reconstructed" == 18442240474082181119 &&
      σ.gv "eq_ab" == 0 && σ.gv "eq_reconstructed" == 0) = true := by decide

theorem lerpfactor_not_ok : ¬ Holds spec prog :=
  not_holds_of_runMain (n := 1000) (hs := witnessHavocs)
    (gv := vals [("in_m", 0), ("in_a", 18442240474082181119), ("in_b", 9218868437227405311)])
    (contents := arrs [])
    (bad := fun e => e.state.gv "eq_ab" == 0 && e.state.gv "eq_reconstructed" == 0)
    rfl (by simp only [spec]; decide)
    (by
      intro e hp hpost
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      exact (hpost.2 hp.1) hp.2)
    (by decide)

end ImathStock
