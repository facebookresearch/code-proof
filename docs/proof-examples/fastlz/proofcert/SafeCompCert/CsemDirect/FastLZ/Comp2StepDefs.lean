import SafeCompCert.CsemDirect.FastLZ.CompHash
import SafeCompCert.CsemDirect.FastLZ.Comp2Lit

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP
open SafeCompCert.FastLZ.RefComp SafeCompCert.FastLZ.RefStep2
open SafeCompCert.FastLZRef (byteAt hashAt htabUpdate Htab finishMatch
  encode2 step2 extendRun extendMatch)
open SafeCompCert.Testing.FastLZSrc (fn_fastlz2_compress T7 T14 T15 T2)

set_option maxRecDepth 100000

def c2sLen : Statement := compHead comp2LoopBody

def c2sRest1 : Statement := compDrop 1 comp2LoopBody

def c2sAnchor : Statement := compHead (compDrop 1 comp2LoopBody)

def c2sRest2 : Statement := compDrop 2 comp2LoopBody

def c2sRunIf : Statement := compHead (compDrop 2 comp2LoopBody)

def c2sRest3 : Statement := compDrop 3 comp2LoopBody

def c2sRest4 : Statement := compDrop 4 comp2LoopBody

def c2sRef : Statement := compHead (compDrop 4 comp2LoopBody)

def c2sRest5 : Statement := compDrop 5 comp2LoopBody

def c2sTab : Statement := compHead (compDrop 5 comp2LoopBody)

def c2sRest6 : Statement := compDrop 6 comp2LoopBody

def c2sDist : Statement := compHead (compDrop 6 comp2LoopBody)

def c2sRest7 : Statement := compDrop 7 comp2LoopBody

def c2sCandIf : Statement := compHead (compDrop 7 comp2LoopBody)

def c2sRest8 : Statement := compDrop 8 comp2LoopBody

def c2sFarIf : Statement := compHead (compDrop 8 comp2LoopBody)

theorem c2sBody_eq : comp2LoopBody = .Ssequence c2sLen c2sRest1 := rfl
theorem c2sRest1_eq : c2sRest1 = .Ssequence c2sAnchor c2sRest2 := rfl
theorem c2sRest2_eq : c2sRest2 = .Ssequence c2sRunIf c2sRest3 := rfl
theorem c2sRest3_eq : c2sRest3 = .Ssequence compHashStmt c2sRest4 := rfl
theorem c2sRest4_eq : c2sRest4 = .Ssequence c2sRef c2sRest5 := rfl
theorem c2sRest5_eq : c2sRest5 = .Ssequence c2sTab c2sRest6 := rfl
theorem c2sRest6_eq : c2sRest6 = .Ssequence c2sDist c2sRest7 := rfl
theorem c2sRest7_eq : c2sRest7 = .Ssequence c2sCandIf c2sRest8 := rfl
theorem c2sRest8_eq : c2sRest8 = .Ssequence c2sFarIf comp2MatchSeq := rfl

def c2sRunCond : Expr :=
  match c2sRunIf with | .Sifthenelse a _ _ => a | _ => .Eval .Vundef T7
theorem c2sRunIf_eq : c2sRunIf =
    .Sifthenelse c2sRunCond (compIfThen c2sRunIf) (compIfElse c2sRunIf) := rfl
theorem c2sRunElse_eq : compIfElse c2sRunIf = .Sskip := rfl

def c2sCandCond : Expr :=
  match c2sCandIf with | .Sifthenelse a _ _ => a | _ => .Eval .Vundef T7
theorem c2sCandIf_eq : c2sCandIf =
    .Sifthenelse c2sCandCond (compIfThen c2sCandIf) (compIfElse c2sCandIf) := rfl
theorem c2sCandElse_eq : compIfElse c2sCandIf = .Sskip := rfl

def c2sFarCond : Expr :=
  match c2sFarIf with | .Sifthenelse a _ _ => a | _ => .Eval .Vundef T7
theorem c2sFarIf_eq : c2sFarIf =
    .Sifthenelse c2sFarCond (compIfThen c2sFarIf) (compIfElse c2sFarIf) := rfl

def c2sFiveIf : Statement := compHead (compIfThen c2sFarIf)
def c2sFiveCond : Expr :=
  match c2sFiveIf with | .Sifthenelse a _ _ => a | _ => .Eval .Vundef T7
theorem c2sFiveIf_eq : c2sFiveIf =
    .Sifthenelse c2sFiveCond (compIfThen c2sFiveIf) (compIfElse c2sFiveIf) := rfl
theorem c2sFiveElse_eq : compIfElse c2sFiveIf = .Sskip := rfl
theorem c2sFarThen_eq : compIfThen c2sFarIf =
    .Ssequence c2sFiveIf (compSeqTail (compIfThen c2sFarIf)) := rfl

theorem c2sMatchSeq_eq : comp2MatchSeq =
    .Ssequence (.Slabel 1362219670 comp2MatchDo) comp2MatchRest := rfl

theorem c2s_semEq_byte {ce : CompositeEnv} {m : Mem} {p q : Nat}
    (hp : p < 256) (hq : q < 256) :
    semBinaryOperation ce .Oeq (u8v p) T14 (u8v q) T14 m
      = some (Val.ofBool (decide (p = q))) := by
  show some (Val.ofBool (Wrd.cmp .Ceq (Wrd.repr 32 p) (Wrd.repr 32 q))) = _
  dsimp only [Wrd.cmp]
  csp_int
  by_cases h : p = q <;> simp [h, Int.natCast_inj]

theorem c2s_semNe_byte {ce : CompositeEnv} {m : Mem} {p q : Nat}
    (hp : p < 256) (hq : q < 256) :
    semBinaryOperation ce .One (u8v p) T14 (u8v q) T14 m
      = some (Val.ofBool (decide (p ≠ q))) := by
  show some (Val.ofBool (Wrd.cmp .Cne (Wrd.repr 32 p) (Wrd.repr 32 q))) = _
  dsimp only [Wrd.cmp]
  csp_int
  by_cases h : p = q <;> simp [h, Int.natCast_inj]

theorem c2s_semEq_u32_0 {ce : CompositeEnv} {m : Mem} {d : Nat}
    (hd : d < 4294967296) :
    semBinaryOperation ce .Oeq (.Vint (Wrd.repr 32 d)) T2 (.Vint (Wrd.repr 32 0)) T7 m
      = some (Val.ofBool (decide (d = 0))) := by
  show some (Val.ofBool (Wrd.cmpu .Ceq (Wrd.repr 32 d) (Wrd.repr 32 0))) = _
  dsimp only [Wrd.cmpu]
  csp_int
  by_cases h : d = 0 <;> simp [h]

theorem c2s_semGe_u32 {ce : CompositeEnv} {m : Mem} {d n : Nat}
    (hd : d < 4294967296) (hn : n < 2147483648) :
    semBinaryOperation ce .Oge (.Vint (Wrd.repr 32 d)) T2 (.Vint (Wrd.repr 32 n)) T7 m
      = some (Val.ofBool (decide (n ≤ d))) := by
  show some (Val.ofBool (Wrd.cmpu .Cge (Wrd.repr 32 d) (Wrd.repr 32 n))) = _
  dsimp only [Wrd.cmpu]
  csp_int
  have hiff : ((n : Int) ≤ d) ↔ n ≤ d := by omega
  simp only [hiff]

section MetaCode
open Lean Meta Elab Tactic

elab "c2s_clear" : tactic => do
  let mut g ← getMainGoal
  for n in [`hthen, `helse, `hcont, `hM, `P] do
    let lctx ← g.withContext getLCtx
    if let some d := lctx.findFromUserName? n then
      g ← try g.clear d.fvarId catch _ => pure g
  replaceMainGoal [g]

end MetaCode

macro "c2s_and" b:term : tactic => `(tactic|
  (refine wp_seqand_at (v := Val.ofBool $b) (b := $b) rfl ?_
      (boolVal_ofBool _ _ _ _) ?_; c2s_clear; csp_eval))

macro "c2s_or" b:term : tactic => `(tactic|
  (refine wp_seqor_at (v := Val.ofBool $b) (b := $b) rfl ?_
      (boolVal_ofBool _ _ _ _) ?_; c2s_clear; csp_eval))

macro "c2s_paren" b:term : tactic => `(tactic|
  (refine wp_paren_at (v1 := Val.ofBool $b) (v := Val.ofBool $b) rfl ?_
      (semCast_ofBool_bool _ _ _ _) ?_; c2s_clear; csp_eval))

macro "c2s_and0" : tactic => `(tactic|
  (refine wp_seqand_at (v := .Vint 0) (b := false) rfl ?_ rfl ?_; c2s_clear; csp_eval))

macro "c2s_or1" : tactic => `(tactic|
  (refine wp_seqor_at (v := .Vint 1) (b := true) rfl ?_ rfl ?_; c2s_clear; csp_eval))

macro "c2s_if1" : tactic => `(tactic|
  refine wp_val_if (b := true) rfl (fun _ => ?_) (fun h => by cases h))

macro "c2s_if0" : tactic => `(tactic|
  refine wp_val_if (b := false) rfl (fun h => by cases h) (fun _ => ?_))

macro "c2s_ifT" : tactic => `(tactic|
  refine wp_val_if (boolVal_ofBool _ _ _ _) (fun _ => ?_) (fun h => by cases h))

macro "c2s_ifF" : tactic => `(tactic|
  refine wp_val_if (boolVal_ofBool _ _ _ _) (fun h => by cases h) (fun _ => ?_))

macro "c2s_simple" v:term : tactic => `(tactic|
  (refine wp_simple (v := $v) rfl (by intro _ _ h; cases h) ?_ ?_; c2s_clear; csp_eval))

abbrev c2sCandVs (x : CompX) (a r op copy : Nat) (hval : Option Val) :
    List (Option Val) :=
  compVsAt x (x.input.length - 2) a op copy hval (some (ptrAt x.bi x.oi r))
    (some (.Vint (Wrd.repr 32 ((a - r : Nat) : Int)))) none none none
    (some (.Vint (Wrd.repr 32 3))) (some (ptrAt x.bi x.oi a)) none

abbrev c2sLoopK : Cont :=
  .Kwhile2 comp2LoopExpr comp2LoopBody (.Kseq comp2Tail .Kstop)

def Comp2MatchHandler {c : Ctx} {Q : Trace → Val → Mem → Prop} {N : Nat}
    {e : CEnv} {m₀ : Mem} {x : CompX} : Prop :=
  ∀ (s : CompS) (i k0 r d ep : Nat) (hval : Option Val) (m : Mem),
    s.ip + 13 < x.input.length → (k0 = 3 ∨ k0 = 5) →
    r + (d + 1) = s.ip + k0 → d < 73724 →
    ep = (if d = 0 then
        extendRun x.input (x.input.length - 2) (byteAt x.input (s.ip + k0 - 1))
          r (s.ip + k0)
      else extendMatch x.input (x.input.length - 2) 8 r (s.ip + k0)) →
    s.ip + 4 ≤ ep → ep ≤ x.input.length - 1 → s.pending.length < 32 →
    CInv x.input.length (finishMatch x.input s ep (encode2 d (ep - 3 - s.ip))) →
    HeadOk (finishMatch x.input s ep (encode2 d (ep - 3 - s.ip))) →
    CompMem x m₀ (physical s) s.htab m →
    Loc c.ge fn_fastlz2_compress e m₀ (compFp x (physLen s)) m
      (compVsAt x (x.input.length - 2) i (physLen s) s.pending.length hval
        (some (ptrAt x.bi x.oi r)) (some (.Vint (Wrd.repr 32 ((d + 1 : Nat) : Int))))
        none none none (some (.Vint (Wrd.repr 32 k0)))
        (some (ptrAt x.bi x.oi s.ip)) none) →
    (∀ m, Comp2Core c.ge e m₀ x
        (finishMatch x.input s ep (encode2 d (ep - 3 - s.ip))) m →
      WpA c Q N E0 (.State fn_fastlz2_compress .Scontinue
        (.Kseq compLitSeq c2sLoopK) e m)) →
    WpA c Q N E0 (.State fn_fastlz2_compress comp2MatchDo
      (.Kseq comp2MatchRest c2sLoopK) e m)

end SafeCompCert.CsemDirect.FastLZ
