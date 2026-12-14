import SafeCompCert.CsemDirect.FastLZ.CompFrame
import SafeCompCert.CsemDirect.FastLZ.FrameOps
import SafeCompCert.CsemDirect.FastLZ.RefLoop1

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP
open SafeCompCert.FastLZRef SafeCompCert.FastLZ.RefEncode
open SafeCompCert.FastLZ.RefComp SafeCompCert.FastLZ.RefStep1
open SafeCompCert.FastLZ.RefLoop1
open SafeCompCert.Testing.FastLZSrc (fn_fastlz1_compress)

set_option maxRecDepth 100000

def c1M (i : Nat) : Statement := compDrop i comp1Main

def c1WhileStmt : Statement := compHead (c1M 12)

def c1TailStmt : Statement := c1M 13

def c1LoopBody : Statement :=
  match c1WhileStmt with | .Swhile _ b => b | _ => .Sskip

def c1WhileTest : Expr :=
  match c1WhileStmt with
  | .Swhile a _ => a
  | _ => .Eval (.Vint 0) SafeCompCert.Testing.FastLZSrc.T7

def c1B (i : Nat) : Statement := compDrop i c1LoopBody

def c1WhileCont : Cont := .Kwhile2 c1WhileTest c1LoopBody (.Kseq c1TailStmt .Kstop)

theorem c1M12_eq : c1M 12 = .Ssequence c1WhileStmt c1TailStmt := rfl
theorem c1While_eq : c1WhileStmt = .Swhile c1WhileTest c1LoopBody := rfl
theorem c1B6_eq : ∃ a, compHead (c1B 6) =
    .Sifthenelse a (.Sgoto 5852349715605) .Sskip := ⟨_, rfl⟩
theorem c1B25_eq : compHead (c1B 25) = .Scontinue := rfl
theorem c1Hash17 : compHead (c1B 17) = compHashStmt := rfl
theorem c1Hash20 : compHead (c1B 20) = compHashStmt := rfl
theorem c1Tail_while : ∃ a b, compHead (compSeqTail c1TailStmt) = .Swhile a b :=
  ⟨_, _, rfl⟩

theorem c1_findLabel_literal :
    findLabel 5852349715605 fn_fastlz1_compress.fnBody .Kstop
      = some (compLitDo, .Kseq compLitRest c1WhileCont) := rfl

macro "c1_expose" : tactic => `(tactic|
  ((conv => arg 5; arg 2; unfold fn_fastlz1_compress; dsimp only)
   dsimp only [compDrop, compSeqTail, compHead]))

theorem c1Hash_eq_comp : compHead (c1B 2) = compHashStmt := rfl
theorem c1ExtIf_eq_comp : compHead (c1B 10) = compExtIf := rfl
theorem c1Patch_eq_comp : compHead (c1B 11) = compPatchStmt := rfl
theorem c1FinalPatch_eq_comp : compHead (compDrop 2 c1TailStmt) = compPatchStmt := rfl
theorem c1Len_eq_comp : c1B 12 = compLenSeq (c1B 15) := rfl
theorem c1Boundary_eq_comp : c1B 17 = compBoundarySeq := rfl
theorem c1Leftover_eq_comp :
    compHead (compDrop 1 c1TailStmt) = compLeftoverWhile := rfl
theorem c1Main_eq_comp : comp1Main = compPrologueSeq (c1M 12) := rfl

abbrev c1Vs (x : CompX) (ip bound op : Nat)
    (hval copy ref distance steps refByte ipByte len anchor xv : Option Val) :
    List (Option Val) :=
  compVs (some (ptrAt x.bi x.oi 0)) (compU x.input.length)
    (some (ptrAt x.bo x.oo 0)) (some (ptrAt x.bi x.oi ip))
    (some (ptrAt x.bi x.oi bound)) (some (ptrAt x.bi x.oi (x.input.length - 13)))
    (some (ptrAt x.bo x.oo op)) hval copy ref distance steps refByte ipByte
    len anchor xv

abbrev c1HeadVs (x : CompX) (bound : Nat) (s : CompS) : List (Option Val) :=
  c1Vs x s.ip bound (physLen s) none (compU s.pending.length)
    none none none none none none none none

structure C1State (ge : CGenv) (e : CEnv) (m₀ : Mem) (x : CompX) (bound : Nat)
    (s : CompS) (m : Mem) : Prop where
  inv : CInv x.input.length s
  bufs : CompMem x m₀ (physical s) s.htab m
  loc : Loc ge fn_fastlz1_compress e m₀ (compFp x (physLen s)) m (c1HeadVs x bound s)

structure C1Head (ge : CGenv) (e : CEnv) (m₀ : Mem) (x : CompX) (f : Nat)
    (s : CompS) (m : Mem) : Prop where
  res : compress1State x.input = leftoverAux x.input x.input.length
    (x.input.length + 1) (compLoop1Aux x.input x.input.length f s)
  fuel : x.input.length - s.ip < f
  state : C1State ge e m₀ x (x.input.length - 2) s m

abbrev c1Tab (x : CompX) (s : CompS) : Htab :=
  htabUpdate s.htab (hashAt x.input s.ip) s.ip

structure C1ExtendPre (ge : CGenv) (e : CEnv) (m₀ : Mem) (x : CompX)
    (s : CompS) (r : Nat) (m : Mem) : Prop where
  inv : CInv x.input.length s
  guard : s.ip + 13 < x.input.length
  hr : r = s.htab (hashAt x.input s.ip)
  hlt : r < s.ip
  hd : s.ip - r < 8192
  h0 : byteAt x.input r = byteAt x.input s.ip
  h1 : byteAt x.input (r + 1) = byteAt x.input (s.ip + 1)
  h2 : byteAt x.input (r + 2) = byteAt x.input (s.ip + 2)
  bufs : CompMem x m₀ (physical s) (c1Tab x s) m
  loc : Loc ge fn_fastlz1_compress e m₀ (compFp x (physLen s)) m
    (c1Vs x (s.ip + 3) (x.input.length - 2) (physLen s) none
      (compU s.pending.length) (some (ptrAt x.bi x.oi (r + 3)))
      (compU (s.ip - r - 1)) none none none none (some (ptrAt x.bi x.oi s.ip)) none)

structure C1MatchPre (ge : CGenv) (e : CEnv) (m₀ : Mem) (x : CompX)
    (s : CompS) (r en : Nat) (m : Mem) : Prop where
  inv : CInv x.input.length s
  guard : s.ip + 13 < x.input.length
  hlt : r < s.ip
  hd : s.ip - r < 8192
  he_lo : s.ip + 4 ≤ en
  he_hi : en ≤ x.input.length - 2
  hstep : step1 x.input x.input.length s
    = finishMatch x.input { s with htab := c1Tab x s } en
        (encode1 (s.ip - r - 1) (en - 3 - s.ip))
  bufs : CompMem x m₀ (physical s) (c1Tab x s) m
  loc : Loc ge fn_fastlz1_compress e m₀ (compFp x (physLen s)) m
    (c1Vs x en (x.input.length - 2) (physLen s) none
      (compU s.pending.length) none (compU (s.ip - r - 1)) none none none none
      (some (ptrAt x.bi x.oi s.ip)) none)

end SafeCompCert.CsemDirect.FastLZ
