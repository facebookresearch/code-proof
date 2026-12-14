import SafeCompCert.CsemDirect.FastLZ.Prog
import SafeCompCert.CsemDirect.FastLZ.SpecComp
import SafeCompCert.CsemDirect.FastLZ.PtrOps2
import SafeCompCert.CsemDirect.WP.MemCell

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP SafeCompCert.Testing.FastLZSrc

set_option maxRecDepth 100000

def compCastIpStmt : Statement :=
  .Sdo (.Eassign (.Evar 5714 T15) (.Ecast (.Evalof (.Evar 1568249298 T1) T1) T15) T15)

def compCastOpStmt : Statement :=
  .Sdo (.Eassign (.Evar 5720 T15) (.Ecast (.Evalof (.Evar 100367980440 T1) T1) T15) T15)

def compNonPosStmt : Statement :=
  .Sifthenelse (.Ebinop .Ole (.Evalof (.Evar 87463916437 T7) T7)
      (.Eval (.Vint (Wrd.repr 32 0)) T7) T7)
    (.Ssequence
      (.Sifthenelse (.Evalof (.Evar 87463916437 T7) T7)
        (.Ssequence
          (.Sdo (.Eassign (.Ederef (.Evalof (.Evar 5720 T15) T15) T14)
            (.Ecast (.Ebinop .Osub
              (.Ecast (.Evalof (.Evar 87463916437 T7) T7) T2)
              (.Eval (.Vint (Wrd.repr 32 1)) T7) T2) T14) T14))
          (.Sreturn (some (.Ebinop .Oadd (.Evalof (.Evar 87463916437 T7) T7)
            (.Eval (.Vint (Wrd.repr 32 1)) T7) T7))))
        .Sskip)
      (.Sreturn (some (.Eval (.Vint (Wrd.repr 32 0)) T7))))
    .Sskip

def compSmallLoop : Statement :=
  .Swhile (.Ebinop .Ole (.Evalof (.Evar 5714 T15) T15)
      (.Evalof (.Evar 340262747366994 T15) T15) T7)
    (.Ssequence
      (.Sdo (.Eassign (.Ederef (.Evalof (.Evar 5720 T15) T15) T14)
        (.Evalof (.Ederef (.Evalof (.Evar 5714 T15) T15) T14) T14) T14))
      (.Ssequence (.Sdo (.Epostincr .Incr (.Evar 5720 T15) T15))
        (.Sdo (.Epostincr .Incr (.Evar 5714 T15) T15))))

def compSmallStmt (tail : Statement) : Statement :=
  .Sifthenelse (.Ebinop .Olt (.Evalof (.Evar 87463916437 T7) T7)
      (.Eval (.Vint (Wrd.repr 32 13)) T7) T7)
    (.Ssequence
      (.Sdo (.Eassign (.Ederef (.Evalof (.Evar 5720 T15) T15) T14)
        (.Ebinop .Osub (.Evalof (.Evar 87463916437 T7) T7)
          (.Eval (.Vint (Wrd.repr 32 1)) T7) T7) T14))
      (.Ssequence (.Sdo (.Epostincr .Incr (.Evar 5720 T15) T15))
        (.Ssequence
          (.Sdo (.Eassign (.Evar 340262747366994 T15)
            (.Ebinop .Osub
              (.Ebinop .Oadd (.Evalof (.Evar 5714 T15) T15)
                (.Evalof (.Evar 87463916437 T7) T7) T15)
              (.Eval (.Vint (Wrd.repr 32 1)) T7) T15) T15))
          (.Ssequence compSmallLoop tail))))
    .Sskip

def compSmallReturn : Statement :=
  .Sreturn (some (.Ebinop .Oadd (.Evalof (.Evar 87463916437 T7) T7)
    (.Eval (.Vint (Wrd.repr 32 1)) T7) T7))

def comp2SmallTail : Statement :=
  .Ssequence
    (.Sifthenelse (.Ebinop .Oge (.Evalof (.Evar 87463916437 T7) T7)
        (.Eval (.Vint (Wrd.repr 32 4)) T7) T7)
      (.Sdo (.Eassignop .Oor
        (.Ederef (.Ecast (.Evalof (.Evar 100367980440 T1) T1) T15) T14)
        (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T7)
          (.Eval (.Vint (Wrd.repr 32 5)) T7) T7) T7 T14))
      .Sskip)
    compSmallReturn

def compSeqTail : Statement → Statement
  | .Ssequence _ s => s
  | s => s

def comp1Rest : Statement :=
  compSeqTail (compSeqTail (compSeqTail fn_fastlz1_compress.fnBody))

def comp2Rest : Statement :=
  compSeqTail (compSeqTail (compSeqTail fn_fastlz2_compress.fnBody))

def comp1Main : Statement := compSeqTail comp1Rest

def comp2Main : Statement := compSeqTail comp2Rest

theorem comp1Rest_eq :
    comp1Rest = .Ssequence (compSmallStmt compSmallReturn) comp1Main := rfl
theorem comp2Rest_eq :
    comp2Rest = .Ssequence (compSmallStmt comp2SmallTail) comp2Main := rfl

def compFn (rest : Statement) : Function :=
  { fnReturn := T7
    fnCallconv := ccDefault
    fnParams := [(1568249298, T1), (87463916437, T7), (100367980440, T1)]
    fnVars := [(5714, T15), (340262747366994, T15), (410279206184530, T15), (5720, T15),
      (19703633, T16), (22325201, T2), (25794060, T2), (324507, T15),
      (343897133139085, T2), (1550116700, T2), (345077200778139, T14),
      (5391831262802, T14), (357269, T2), (98117666250, T15), (97, T14)]
    fnBody := .Ssequence compCastIpStmt
      (.Ssequence compCastOpStmt (.Ssequence compNonPosStmt rest)) }

theorem fn_fastlz1_compress_eq : fn_fastlz1_compress = compFn comp1Rest := rfl
theorem fn_fastlz2_compress_eq : fn_fastlz2_compress = compFn comp2Rest := rfl

abbrev compVs (input length output ip ipBound ipLimit op hval copy ref distance steps
    refByte ipByte len anchor x : Option Val) : List (Option Val) :=
  [input, length, output, ip, ipBound, ipLimit, op, none, hval, copy, ref, distance, steps,
   refByte, ipByte, len, anchor, x]

abbrev compCastVs (a : Val) (z : Int) (b : Val) : List (Option Val) :=
  compVs (some a) (some (.Vint (Wrd.repr 32 z))) (some b) (some a) none none (some b)
    none none none none none none none none none none

theorem compFn_decls_length (rest : Statement) : (WP.decls (compFn rest)).length = 18 := rfl

theorem compFn_htab (rest : Statement) :
    WP.idx (compFn rest) 19703633 = 7 ∧ (WP.decls (compFn rest))[7]? = some (19703633, T16) :=
  ⟨rfl, rfl⟩
theorem compFn_htab_sizeof (ce : CompositeEnv) : sizeof ce T16 = 65536 := rfl

macro "comp_idx_facts" rest:term : tactic => `(tactic| (
  have h0 : WP.idx (compFn $rest) 1568249298 < (WP.decls (compFn $rest)).length := by
    show 0 < 18; omega
  have h1 : WP.idx (compFn $rest) 87463916437 < (WP.decls (compFn $rest)).length := by
    show 1 < 18; omega
  have h2 : WP.idx (compFn $rest) 100367980440 < (WP.decls (compFn $rest)).length := by
    show 2 < 18; omega
  have h3 : WP.idx (compFn $rest) 5714 < (WP.decls (compFn $rest)).length := by
    show 3 < 18; omega
  have h4 : WP.idx (compFn $rest) 340262747366994 < (WP.decls (compFn $rest)).length := by
    show 4 < 18; omega
  have h6 : WP.idx (compFn $rest) 5720 < (WP.decls (compFn $rest)).length := by
    show 6 < 18; omega))

theorem pointerArg_loadResult {v : Val} (h : Testing.FastLZSpec.PointerArg v) :
    Val.loadResult .Mptr v = v := by rcases h with ⟨b, o, rfl⟩ | rfl <;> rfl

theorem pointerArg_semCast {v : Val} (h : Testing.FastLZSpec.PointerArg v)
    {t1 t2 : CType} {a1 a2 : Attr} {m : Mem} :
    semCast v (.Tpointer t1 a1) (.Tpointer t2 a2) m = some v := by
  rcases h with ⟨b, o, rfl⟩ | rfl <;> rfl

theorem byteVal_zeroExt {z : Int} (h0 : 0 ≤ z) (h : z < 256) :
    Val.Vint (Wrd.zeroExt 8 (Wrd.repr 32 z)) = u8v z.toNat := by
  rw [WP.zeroExt_repr (by decide) (by decide)]
  simp only [show (2 : Int) ^ (8 : Int).toNat = 256 from rfl, Int.emod_eq_of_lt h0 h, u8v,
    Int.toNat_of_nonneg h0]

theorem byteVal_or32 {a : Nat} (ha : a < 32) :
    Val.Vint (Wrd.zeroExt 8 (Wrd.or (Wrd.repr 32 a) (Wrd.repr 32 32))) = u8v (a + 32) := by
  rw [show (32 : Int) = 1 * 32 by omega,
    WP.or_repr_mul (by decide) ⟨by omega, by omega⟩ (by omega) (by simp; omega),
    byteVal_zeroExt (by omega) (by omega)]
  congr 1
  omega

theorem byteVal_negativeHeader {z : Int} :
    Val.Vint (Wrd.zeroExt 8 (Wrd.zeroExt 8 (Wrd.repr 32 (z - 1)))) =
      u8v (Testing.FastLZSpec.negativeHeader z) := by
  have hnonneg : 0 ≤ (z - 1) % 256 := Int.emod_nonneg _ (by omega)
  rw [WP.zeroExt_repr (by decide) (by decide),
    WP.zeroExt_repr (by decide) (by decide)]
  simp only [show (2 : Int) ^ (8 : Int).toNat = 256 from rfl, Int.emod_emod,
    Testing.FastLZSpec.negativeHeader, u8v, Int.toNat_of_nonneg hnonneg]

theorem comp_boolVal_intC {z : Int} (h : Testing.FastLZSpec.IsIntC z)
    {sg : Signedness} {a : Attr} {m : Mem} :
    boolVal (.Vint (Wrd.repr 32 z)) (.Tint .I32 sg a) m =
      some (decide (z ≠ 0)) := by
  obtain ⟨h1, h2⟩ := h
  have e := WP.eq_repr_s (w := 32) (by decide) (x := z) (y := 0)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  simp only [Wrd.eq] at e
  show (some (!(Wrd.repr 32 z == 0)) : Option Bool) = _
  rw [show (Wrd.repr 32 z == 0) = (Wrd.repr 32 z == Wrd.repr 32 0) from rfl, e]
  by_cases hz : z = 0 <;> simp [hz]

theorem nBytesIn_store_local {m m' : Mem} {b nb : Block} {o : Int} {bs : List Nat}
    {chunk : MemoryChunk} {j : Nat} {o' : Int} {v : Val} (h : NBytesIn m b o bs)
    (hb : b < nb) (hs : Mem.store chunk m (nb + j) o' v = some m') : NBytesIn m' b o bs :=
  h.store_other hs (by bomega)

theorem nBytesIn_unchanged_lt {m m' : Mem} {b nb : Block} {o : Int} {bs : List Nat}
    (h : NBytesIn m b o bs) (hu : Mem.UnchangedOn (fun b _ => b < nb) m m')
    (hb : b < nb) (hv : Mem.validBlock m b = true) : NBytesIn m' b o bs :=
  ⟨h.bytes, bytesIn_unchanged h.wp hu hv fun _ _ _ => hb⟩

theorem loc_store_byte_snoc {ge : CGenv} {f : Function} {e : CEnv} {m₀ m m' : Mem}
    {b : Block} {o : Int} {k : Nat} {vs : List (Option Val)} {v : Val}
    (hL : Loc ge f e m₀ (locRange b o (o + k)) m vs)
    (hs : Mem.store .Mint8unsigned m b (o + k) v = some m') (hpos : 1 ≤ b)
    (hb : b < m₀.nextblock) :
    Loc ge f e m₀ (locRange b o (o + ((k + 1 : Nat) : Int))) m' vs := by
  refine (loc_store_caller hL hs hpos hb).mono fun b' o' h => ?_
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · exact ⟨rfl, h1, by omega⟩
  · exact ⟨rfl, by omega, by simp only [MemoryChunk.size] at h2; omega⟩

theorem compFn_casts {c : WP.Ctx} {Q : Trace → Val → Mem → Prop} {n : Nat}
    {rest : Statement} {m₀ : Mem} {a b : Val} {z : Int}
    (hwf : Mem.Wf m₀) (ha : Testing.FastLZSpec.PointerArg a)
    (hb : Testing.FastLZSpec.PointerArg b)
    (hw : ∀ e m, Loc c.ge (compFn rest) e m₀ (fun _ _ => False) m (compCastVs a z b) →
      Wp c Q n E0 (.State (compFn rest) (.Ssequence compNonPosStmt rest) .Kstop e m)) :
    Wp c Q n E0 (.Callstate (.Internal (compFn rest))
      [a, .Vint (Wrd.repr 32 z), b] .Kstop m₀) := by
  refine AnyClient.wp_entry_locA_client (f := compFn rest) (ce₀ := PTree.empty)
    rfl (ceAgree_of_declTags_nil rfl) rfl hwf fun e m₂ hL _ => ?_
  have hL₂ : Loc c.ge (compFn rest) e m₀ (fun _ _ => False) m₂
      (compVs (some a) (some (.Vint (Wrd.repr 32 z))) (some b) none none none none
        none none none none none none none none none none) := by
    rw [show WP.entryVals (compFn rest) [a, .Vint (Wrd.repr 32 z), b] =
        [some (Val.loadResult .Mptr a), some (.Vint (Wrd.repr 32 z)),
         some (Val.loadResult .Mptr b), none, none, none, none, none, none, none,
         none, none, none, none, none, none, none, none] from rfl,
      pointerArg_loadResult ha, pointerArg_loadResult hb] at hL
    exact hL
  clear hL
  comp_idx_facts rest
  csp_steps
  have hc1 : semCast a T1 T15 m₂ = some a := pointerArg_semCast ha
  have hc2 : semCast a T15 T15 m₂ = some a := pointerArg_semCast ha
  csp_set
  intro m₃ hL₃
  rw [pointerArg_loadResult ha] at hL₃
  have hL₃' : Loc c.ge (compFn rest) e m₀ (fun _ _ => False) m₃
      (compVs (some a) (some (.Vint (Wrd.repr 32 z))) (some b) (some a) none none none
        none none none none none none none none none none) := hL₃
  clear hL₂ hL₃ hc1 hc2
  csp_steps
  have hc1 : semCast b T1 T15 m₃ = some b := pointerArg_semCast hb
  have hc2 : semCast b T15 T15 m₃ = some b := pointerArg_semCast hb
  csp_set
  intro m₄ hL₄
  rw [pointerArg_loadResult hb] at hL₄
  exact wp_det det_val_do (wp_det det_skip_seq (hw e m₄ hL₄))

theorem compFn_entry_buf {c : WP.Ctx} {Q : Trace → Val → Mem → Prop} {n : Nat}
    {rest : Statement} {m₀ : Mem} {args : List Val}
    {x : Testing.FastLZSpec.CompressVarsC}
    (hwf : Mem.Wf m₀) (h : CompBufPre m₀ args x)
    (hw : ∀ e m, Loc c.ge (compFn rest) e m₀ (fun _ _ => False) m
        (compCastVs (ptrAt x.bi x.oi 0) x.input.length (ptrAt x.bo x.oo 0)) →
      NBytesIn m x.bi (Ptrofs.unsigned x.oi) x.input →
      WP.WritableBytes m x.bo (Ptrofs.unsigned x.oo) x.cap →
      Wp c Q n E0 (.State (compFn rest) rest .Kstop e m)) :
    Wp c Q n E0 (.Callstate (.Internal (compFn rest)) args .Kstop m₀) := by
  have hlen := h.len_le_int
  have hpos := h.len_pos
  rw [h.args_eq]
  refine compFn_casts hwf (.inl ⟨x.bi, x.oi, rfl⟩) (.inl ⟨x.bo, x.oo, rfl⟩) fun e m hL => ?_
  comp_idx_facts rest
  csp_steps
  csp_simple
  csp_int
  apply wp_val_if (boolVal_ofBool _ _ _ _)
  · intro hbad
    simp only [decide_eq_true_eq] at hbad
    omega
  · intro _
    have hIn := h.input_in.loc hL (h.input_in.lt_next hwf (by omega)) (fun _ _ _ hF => hF)
    have hWr := writable_loc h.output_wr hL
      (writable_lt_next h.output_wr hwf (by have := h.cap_ge; omega)) (fun _ _ _ hF => hF)
    rw [← ptrAt_zero x.bi x.oi, ← ptrAt_zero x.bo x.oo] at hL
    exact wp_det det_skip_seq (hw e m hL hIn hWr)

theorem compress1_entry_buf (S : ExtSpec) (hS : LocalStore.ExtHides S) {q : CsyntaxProgram}
    (hq : LocalStore.checkProgram q = true) {m₀ : Mem} {args : List Val}
    {x : Testing.FastLZSpec.CompressVarsC} {Q : Trace → Val → Mem → Prop} {n : Nat}
    (h : CompBufPre m₀ args x) (hflat : Flat (globalenvC q) fdC_fastlz1_compress m₀ args)
    (hw : ∀ e m, Loc (globalenvC q) fn_fastlz1_compress e m₀ (fun _ _ => False) m
        (compCastVs (ptrAt x.bi x.oi 0) x.input.length (ptrAt x.bo x.oo 0)) →
      NBytesIn m x.bi (Ptrofs.unsigned x.oi) x.input →
      WP.WritableBytes m x.bo (Ptrofs.unsigned x.oo) x.cap →
      Wp (AnyClient.Ctx.ofClient S hS q hq) Q n E0
        (.State fn_fastlz1_compress comp1Rest .Kstop e m)) :
    Wp (AnyClient.Ctx.ofClient S hS q hq) Q n E0
      (.Callstate fdC_fastlz1_compress args .Kstop m₀) :=
  compFn_entry_buf hflat.1 h hw

theorem compress2_entry_buf (S : ExtSpec) (hS : LocalStore.ExtHides S) {q : CsyntaxProgram}
    (hq : LocalStore.checkProgram q = true) {m₀ : Mem} {args : List Val}
    {x : Testing.FastLZSpec.CompressVarsC} {Q : Trace → Val → Mem → Prop} {n : Nat}
    (h : CompBufPre m₀ args x) (hflat : Flat (globalenvC q) fdC_fastlz2_compress m₀ args)
    (hw : ∀ e m, Loc (globalenvC q) fn_fastlz2_compress e m₀ (fun _ _ => False) m
        (compCastVs (ptrAt x.bi x.oi 0) x.input.length (ptrAt x.bo x.oo 0)) →
      NBytesIn m x.bi (Ptrofs.unsigned x.oi) x.input →
      WP.WritableBytes m x.bo (Ptrofs.unsigned x.oo) x.cap →
      Wp (AnyClient.Ctx.ofClient S hS q hq) Q n E0
        (.State fn_fastlz2_compress comp2Rest .Kstop e m)) :
    Wp (AnyClient.Ctx.ofClient S hS q hq) Q n E0
      (.Callstate fdC_fastlz2_compress args .Kstop m₀) :=
  compFn_entry_buf hflat.1 h hw

end SafeCompCert.CsemDirect.FastLZ
