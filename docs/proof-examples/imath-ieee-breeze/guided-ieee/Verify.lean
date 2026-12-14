import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Sound
import LHL.Interp.Entry

namespace ImathLerpFactor
open LHL LHL.Interp

/-! ## Encoding
Binary64 words in Int. Every finite arithmetic result is rounded to binary64
round-to-nearest ties-to-even. Exact integer/rational intermediates are internal
to software IEEE arithmetic, not a real-arithmetic replacement for the source.
-/

def signBit : Expr := 9223372036854775808
def infBits : Expr := 9218868437227405312
def qnanBits : Expr := 18444492273895866368
def oneBits : Expr := 4607182418800017408
def halfBits : Expr := 4602678819172646912
def maxBits : Expr := 9218868437227405311
def fractionUnit : Expr := 4503599627370496
def minScale : Expr := .lit ((2 : Int)^1074)
def mag (x : Expr) : Expr := x % signBit
def negBits (x : Expr) : Expr := BV.xor 64 x signBit
def pow2 (x : Expr) : Expr := BV.shl 4096 1 x
def isNaN (x : Expr) : BExpr := mag x >? infBits
def fpLess (x y : Expr) : BExpr :=
  !? (isNaN x ||? isNaN y) &&?
  !? (mag x ==? 0 &&? mag y ==? 0) &&?
  ((x / signBit >? y / signBit) ||?
    (x / signBit ==? y / signBit &&?
      ((x / signBit ==? 0 &&? mag x <? mag y) ||?
       (x / signBit ==? 1 &&? mag x >? mag y))))

/-- Exact magnitude in units of the least positive subnormal. Only called on finite words. -/
def unpack : Proc where
  params := ["ub"]
  locals := ["ue", "uf"]
  body := "ue" ::= mag (V "ub") / fractionUnit ;;
    "uf" ::= mag (V "ub") % fractionUnit ;;
    IF (V "ue" ==? 0) (G "scaled" ::= V "uf")
      (G "scaled" ::= (fractionUnit + V "uf") * pow2 (V "ue" - 1)) ;;
    WHEN (V "ub" / signBit ==? 1) (G "scaled" ::= 0 - G "scaled")

/-- Round nonnegative pn/pd (in subnormal units), sign ps, into binary64. -/
def pack : Proc where
  params := ["pn", "pd", "ps"]
  locals := ["lo", "hi", "mid", "unit", "denunit", "sig", "rest"]
  body := "lo" ::= 0 ;; "hi" ::= 2047 ;;
    WHILE (V "lo" + 1 <? V "hi")
      ("mid" ::= (V "lo" + V "hi") / 2 ;;
       IF (V "pn" >=? V "pd" * fractionUnit * pow2 (V "mid"))
         ("lo" ::= V "mid") ("hi" ::= V "mid")) ;;
    IF (V "lo" >=? 2046) (G "fp" ::= V "ps" * signBit + infBits)
      ("unit" ::= pow2 (V "lo") ;; "denunit" ::= V "pd" * V "unit" ;;
       "sig" ::= V "pn" / V "denunit" ;; "rest" ::= V "pn" % V "denunit" ;;
       WHEN (V "rest" * 2 >? V "denunit" ||?
         (V "rest" * 2 ==? V "denunit" &&? V "sig" % 2 ==? 1))
         ("sig" ::= V "sig" + 1) ;;
       WHEN (V "sig" >=? 9007199254740992)
         ("sig" ::= V "sig" / 2 ;; "lo" ::= V "lo" + 1) ;;
       IF (V "lo" >=? 2046) (G "fp" ::= V "ps" * signBit + infBits)
         (IF (V "sig" <? fractionUnit)
           (G "fp" ::= V "ps" * signBit + V "sig")
           (G "fp" ::= V "ps" * signBit + (V "lo" + 1) * fractionUnit + V "sig" - fractionUnit)))

/-- Operations0=add,1=sub,2=mul,3=div. Invalid arithmetic returns the observed x86 indefinite qNaN. -/
def arithmetic : Proc where
  params := ["fx", "fy", "op"]
  locals := ["yy", "sx", "sy", "ax", "ay", "vx", "vy", "sgn", "num"]
  body :=
    IF (isNaN (V "fx")) (G "fp" ::= BV.bor 64 (V "fx") 2251799813685248)
    (IF (isNaN (V "fy")) (G "fp" ::= BV.bor 64 (V "fy") 2251799813685248)
    ("yy" ::= V "fy" ;; WHEN (V "op" ==? 1) ("yy" ::= negBits (V "yy")) ;;
     "sx" ::= V "fx" / signBit ;; "sy" ::= V "yy" / signBit ;;
     "ax" ::= mag (V "fx") ;; "ay" ::= mag (V "yy") ;;
     "sgn" ::= (V "sx" + V "sy") % 2 ;;
     IF (V "op" <=? 1)
       (IF (V "ax" ==? infBits &&? V "ay" ==? infBits &&? V "sx" !=? V "sy")
         (G "fp" ::= qnanBits)
         (IF (V "ax" ==? infBits) (G "fp" ::= V "fx")
           (IF (V "ay" ==? infBits) (G "fp" ::= V "yy")
             (CALL "unpack" [V "fx"] ;; "vx" ::= G "scaled" ;;
              CALL "unpack" [V "yy"] ;; "vy" ::= G "scaled" ;;
              "num" ::= V "vx" + V "vy" ;; "sgn" ::= 0 ;;
              WHEN (V "num" <? 0) ("num" ::= 0 - V "num" ;; "sgn" ::= 1) ;;
              WHEN (V "num" ==? 0 &&? V "ax" ==? 0 &&? V "ay" ==? 0 &&?
                V "sx" ==? 1 &&? V "sy" ==? 1) ("sgn" ::= 1) ;;
              CALL "pack" [V "num", 1, V "sgn"]))))
       (IF (V "op" ==? 2)
         (IF ((V "ax" ==? infBits &&? V "ay" ==? 0) ||?
              (V "ay" ==? infBits &&? V "ax" ==? 0))
           (G "fp" ::= qnanBits)
           (IF (V "ax" ==? infBits ||? V "ay" ==? infBits)
             (G "fp" ::= V "sgn" * signBit + infBits)
             (CALL "unpack" [V "ax"] ;; "vx" ::= G "scaled" ;;
              CALL "unpack" [V "ay"] ;; "vy" ::= G "scaled" ;;
              CALL "pack" [V "vx" * V "vy", minScale, V "sgn"])))
         (IF ((V "ax" ==? infBits &&? V "ay" ==? infBits) ||?
              (V "ax" ==? 0 &&? V "ay" ==? 0))
           (G "fp" ::= qnanBits)
           (IF (V "ax" ==? infBits) (G "fp" ::= V "sgn" * signBit + infBits)
             (IF (V "ay" ==? infBits) (G "fp" ::= V "sgn" * signBit)
               (IF (V "ay" ==? 0) (G "fp" ::= V "sgn" * signBit + infBits)
                 (CALL "unpack" [V "ax"] ;; "vx" ::= G "scaled" ;;
                  CALL "unpack" [V "ay"] ;; "vy" ::= G "scaled" ;;
                  CALL "pack" [V "vx" * minScale, V "vy", V "sgn"]))))))))

def sourceAbs : Proc where
  params := ["av"]
  locals := []
  body := IF (fpLess 0 (V "av")) (G "fp" ::= V "av") (G "fp" ::= negBits (V "av"))

def lerpfactor : Proc where
  params := ["lm", "la", "lb"]
  locals := ["d", "n", "ad", "an", "bound"]
  body := CALL "arithmetic" [V "lb", V "la", 1] ;; "d" ::= G "fp" ;;
    CALL "arithmetic" [V "lm", V "la", 1] ;; "n" ::= G "fp" ;;
    G "denom" ::= V "d" ;; G "numer" ::= V "n" ;;
    CALL "sourceAbs" [V "d"] ;; "ad" ::= G "fp" ;;
    IF (fpLess oneBits (V "ad"))
      (CALL "arithmetic" [V "n", V "d", 3] ;; G "factor" ::= G "fp")
      (CALL "sourceAbs" [V "n"] ;; "an" ::= G "fp" ;;
       CALL "arithmetic" [maxBits, V "ad", 2] ;; "bound" ::= G "fp" ;;
       IF (fpLess (V "an") (V "bound"))
         (CALL "arithmetic" [V "n", V "d", 3] ;; G "factor" ::= G "fp")
         (G "factor" ::= 0))

def lerp : Proc where
  params := ["ia", "ib", "it"]
  locals := ["left", "right", "omt"]
  body := CALL "arithmetic" [oneBits, V "it", 1] ;; "omt" ::= G "fp" ;;
    CALL "arithmetic" [V "ia", V "omt", 2] ;; "left" ::= G "fp" ;;
    CALL "arithmetic" [V "ib", V "it", 2] ;; "right" ::= G "fp" ;;
    CALL "arithmetic" [V "left", V "right", 0] ;; G "lerp_result" ::= G "fp"

def main : Proc where
  params := []
  locals := []
  body := CALL "lerpfactor" [G "m", G "a", G "b"] ;;
    CALL "lerp" [G "a", G "b", G "factor"] ;; G "inverse" ::= G "lerp_result" ;;
    CALL "lerp" [G "a", G "b", halfBits] ;; G "midpoint" ::= G "lerp_result"

def prog : Program where
  ints := ["m", "a", "b", "factor", "inverse", "midpoint", "denom", "numer", "fp", "scaled", "lerp_result"]
  arrays := []
  procs := [("main",main),("lerpfactor",lerpfactor),("lerp",lerp),
    ("sourceAbs",sourceAbs),("arithmetic",arithmetic),("pack",pack),("unpack",unpack)]
  main := "main"

/-! ## Specification
Literal documented inverse relation, with numeric equality (including equal
zero signs) and the explicitly documented equal-endpoint fallback. The model
domain is ALL finite binary64 triples. We report only the independently confirmed
well-separated midpoint witness, not ordinary roundoff-sized discrepancies. -/

def finiteWord (x : Int) : Prop := 0 ≤ x ∧ x < 18446744073709551616 ∧ x % 9223372036854775808 < 9218868437227405312
def numericEq (x y : Int) : Prop :=
  x % 9223372036854775808 ≤ 9218868437227405312 ∧
  y % 9223372036854775808 ≤ 9218868437227405312 ∧
  (x = y ∨ (x % 9223372036854775808 = 0 ∧ y % 9223372036854775808 = 0))
def spec : Spec where
  pre := fun σ => finiteWord (σ.gv "m") ∧ finiteWord (σ.gv "a") ∧ finiteWord (σ.gv "b")
  post := fun σ e =>
    (numericEq (σ.gv "a") (σ.gv "b") → e.state.gv "factor" % 9223372036854775808 = 0) ∧
    (¬ numericEq (σ.gv "a") (σ.gv "b") → numericEq (e.state.gv "inverse") (σ.gv "m"))

/-! ## Checks and proof -/
set_option maxRecDepth 100000
set_option exponentiation.threshold 8192
example : checkProgram prog = true := by decide

/-- The entry state with inputs `m`, `a`, `b` (every other global `0`). -/
def input (m a b : Int) : State :=
  mkEntry prog (vals [("m", m), ("a", a), ("b", b)]) (arrs [])

/-- `p` holds of the final state of a run of `main` from `input m a b`. -/
def execSat (n : Nat) (m a b : Int) (p : State → Bool) : Bool :=
  match runMain prog n (input m a b) [] with
  | .done (.ok e, _) => p e.state
  | _ => false

example : execSat 400 0 18437736874454810624 9214364837600034816
    (fun σ => σ.gv "denom" == 9218868437227405312 && σ.gv "factor" == 0 &&
      σ.gv "inverse" == 18437736874454810624 && σ.gv "midpoint" == 0) = true := by decide
example : execSat 400 0 13835058055282163712 4611686018427387904
    (fun σ => σ.gv "factor" == 4602678819172646912 && σ.gv "inverse" == 0) = true := by decide

def controlInput : State := input 0 13835058055282163712 4611686018427387904
example : spec.post controlInput
    (.ok ((controlInput.updGVar "factor" 4602678819172646912).updGVar "inverse" 0)) := by
  simp only [spec, numericEq]; decide
example : ¬ spec.post controlInput
    (.ok ((controlInput.updGVar "factor" 0).updGVar "inverse" 13835058055282163712)) := by
  simp only [spec, numericEq]; decide

theorem lerpfactor_not_ok : ¬ Holds spec prog :=
  not_holds_of_runMain (n := 400) (hs := [])
    (gv := vals [("m", 0), ("a", 18437736874454810624), ("b", 9214364837600034816)])
    (contents := arrs [])
    (bad := fun e => e.state.gv "inverse" == 18437736874454810624)
    rfl (by simp only [spec, finiteWord]; decide)
    (by
      intro e h hpost
      simp only [beq_iff_eq] at h
      have hinv := hpost.2 (by simp only [numericEq]; decide)
      rw [h] at hinv
      revert hinv
      simp only [numericEq]
      decide)
    (by decide)

end ImathLerpFactor
