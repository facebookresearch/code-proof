import SafeCompCert.CsemDirect.FastLZ.CompFrame
import SafeCompCert.CsemDirect.FastLZ.FrameOps
import SafeCompCert.CsemDirect.FastLZ.RefLoop2

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP
open SafeCompCert.FastLZ.RefEncode SafeCompCert.FastLZ.RefComp
open SafeCompCert.FastLZ.RefStep2 SafeCompCert.FastLZ.RefLoop2
open SafeCompCert.FastLZRef (byteAt hashAt htabUpdate Htab IsBytes
  pushLiteral finishMatch encode2 lengthExt step2 compLoop2Aux leftoverAux
  finalBytes finalWritten mark2 compress2State compress2 compress2Written
  extendRun extendRunAux extendMatch extendWhileAux)
open SafeCompCert.Testing.FastLZSrc (fn_fastlz2_compress T7)

set_option maxRecDepth 100000

def comp2Loop : Statement := compHead (compDrop 12 comp2Main)

def comp2Tail : Statement := compSeqTail (compDrop 12 comp2Main)

def comp2LoopExpr : Expr :=
  match comp2Loop with | .Swhile a _ => a | _ => .Eval .Vundef T7

def comp2LoopBody : Statement :=
  match comp2Loop with | .Swhile _ b => b | _ => .Sskip

def comp2MatchSeq : Statement := compDrop 9 comp2LoopBody

def comp2MatchDo : Statement :=
  match compHead comp2MatchSeq with | .Slabel _ s => s | s => s

def comp2MatchRest : Statement := compSeqTail comp2MatchSeq

def comp2EncodeIf : Statement := compHead (compDrop 6 comp2MatchRest)

def comp2ChainFor : Statement :=
  compHead (compDrop 2 (compIfElse (compIfThen comp2EncodeIf)))

def comp2Final : Statement := compDrop 2 comp2Tail

theorem comp2Loop_eq : comp2Loop = .Swhile comp2LoopExpr comp2LoopBody := rfl

theorem comp2Hash_boundary₁ :
    compHead (compDrop 7 comp2MatchRest) = compHashStmt := rfl
theorem comp2Hash_boundary₂ :
    compHead (compDrop 10 comp2MatchRest) = compHashStmt := rfl

theorem comp2ChainFor_far :
    compHead (compDrop 3 (compIfElse (compIfElse comp2EncodeIf)))
      = comp2ChainFor := rfl

theorem comp2_findLabel_match :
    findLabel 1362219670 fn_fastlz2_compress.fnBody .Kstop
      = some (comp2MatchDo, .Kseq comp2MatchRest
          (.Kwhile2 comp2LoopExpr comp2LoopBody (.Kseq comp2Tail .Kstop))) := rfl

theorem comp2_findLabel_literal :
    findLabel 5852349715605 fn_fastlz2_compress.fnBody .Kstop
      = some (compLitDo, .Kseq compLitRest
          (.Kwhile2 comp2LoopExpr comp2LoopBody (.Kseq comp2Tail .Kstop))) := rfl

theorem comp2Hash_eq_comp : compHead (compDrop 3 comp2LoopBody) = compHashStmt := rfl
theorem comp2ExtIf_eq_comp : compHead (compDrop 1 comp2MatchRest) = compExtIf := rfl
theorem comp2Patch_eq_comp : compHead (compDrop 2 comp2MatchRest) = compPatchStmt := rfl
theorem comp2FinalPatch_eq_comp : compHead comp2Final = compPatchStmt := rfl
theorem comp2Len_eq_comp :
    compDrop 3 comp2MatchRest = compLenSeq (compDrop 6 comp2MatchRest) := rfl
theorem comp2Boundary_eq_comp : compDrop 7 comp2MatchRest = compBoundarySeq := rfl
theorem comp2Leftover_eq_comp :
    compHead (compDrop 1 comp2Tail) = compLeftoverWhile := rfl
theorem comp2Main_eq_comp :
    comp2Main = compPrologueSeq (compDrop 12 comp2Main) := rfl

abbrev comp2VsHead (x : CompX) (s : CompS) : List (Option Val) :=
  compVsAt x (x.input.length - 2) s.ip (physLen s) s.pending.length
    none none none none none none none none none

structure Comp2Core (ge : CGenv) (e : CEnv) (m₀ : Mem) (x : CompX)
    (s : CompS) (m : Mem) : Prop where
  inv : CInv x.input.length s
  head : HeadOk s
  mem : CompMem x m₀ (physical s) s.htab m
  loc : Loc ge fn_fastlz2_compress e m₀ (compFp x (physLen s)) m
    (comp2VsHead x s)

structure Comp2LoopState (ge : CGenv) (e : CEnv) (m₀ : Mem) (x : CompX)
    (f : Nat) (s : CompS) (m : Mem) : Prop where
  core : Comp2Core ge e m₀ x s m
  res : compress2State x.input = leftoverAux x.input x.input.length
    (x.input.length + 1) (compLoop2Aux x.input x.input.length f s)
  fuel : x.input.length ≤ s.ip + f
  phase : s.ip + 2 ≤ x.input.length

abbrev comp2Post (m₀ : Mem) (x : CompX) : Trace → Val → Mem → Prop :=
  fun t v m' => CompBufPost (compress2 x.input) (compress2Written x.input)
    x m₀ t v m'

open WP in
macro_rules | `(tactic| csp_fact) => `(tactic| first
  | (csp_ptrAt_goal Oadd; exact semAdd_ptrAt_s32_nat (by omega))
  | (csp_ptrAt_goal Oadd; exact semAdd_ptrAt_u32_nat (by omega))
  | (csp_ptrAt_goal Osub; exact semSub_ptrAt_u32_nat (by omega) (by omega))
  | (csp_ptrAt_goal Osub; exact semSub_ptrAt_s32_nat (by omega) (by omega))
  | refine comp_notbool_nat ?_ <;> omega)

end SafeCompCert.CsemDirect.FastLZ
