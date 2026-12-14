import SafeCompCert.CsemDirect.FastLZ.Comp2StepDefs

namespace SafeCompCert.CsemDirect.FastLZ
open CompCert WP
open SafeCompCert.FastLZ.RefComp SafeCompCert.FastLZ.RefStep2
open SafeCompCert.FastLZRef (byteAt hashAt htabUpdate Htab)
open SafeCompCert.Testing.FastLZSrc (fn_fastlz2_compress T7 T14 T15 T2)
set_option maxRecDepth 100000

variable {c : Ctx} {Q : Trace → Val → Mem → Prop} {m₀ : Mem} {args : List Val}
  {x : CompX} {e : CEnv} {k : Cont} {bs : List Nat} {t : Htab} {L op copy N : Nat}

theorem c2s_len (P : CompFixed m₀ args x) {m : Mem} {a : Nat}
    (hM : CompMem x m₀ bs t m)
    (hL : Loc c.ge fn_fastlz2_compress e m₀ (compFp x L) m
      (compVsAt x (x.input.length - 2) a op copy none none none none none none none none none))
    (hcont : ∀ m, CompMem x m₀ bs t m →
      Loc c.ge fn_fastlz2_compress e m₀ (compFp x L) m
        (compVsAt x (x.input.length - 2) a op copy none none none none none none
          (some (.Vint (Wrd.repr 32 3))) none none) →
      WpA c Q N E0 (.State fn_fastlz2_compress .Sskip k e m)) :
    WpA c Q N E0 (.State fn_fastlz2_compress c2sLen k e m) := by
  intro j hj
  conv => arg 5; arg 2; whnf
  csp_steps
  csp_set'
  intro m hL hs
  have hM := hM.store_local P (by decide) hs
  comp2_vs at hL
  csp_steps
  exact hcont m hM hL j hj

theorem c2s_anchor (P : CompFixed m₀ args x) {m : Mem} {a : Nat}
    (hM : CompMem x m₀ bs t m)
    (hL : Loc c.ge fn_fastlz2_compress e m₀ (compFp x L) m
      (compVsAt x (x.input.length - 2) a op copy none none none none none none
        (some (.Vint (Wrd.repr 32 3))) none none))
    (hcont : ∀ m, CompMem x m₀ bs t m →
      Loc c.ge fn_fastlz2_compress e m₀ (compFp x L) m
        (compVsAt x (x.input.length - 2) a op copy none none none none none none
          (some (.Vint (Wrd.repr 32 3))) (some (ptrAt x.bi x.oi a)) none) →
      WpA c Q N E0 (.State fn_fastlz2_compress .Sskip k e m)) :
    WpA c Q N E0 (.State fn_fastlz2_compress c2sAnchor k e m) := by
  intro j hj
  conv => arg 5; arg 2; whnf
  csp_steps
  csp_set'
  intro m hL hs
  have hM := hM.store_local P (by decide) hs
  comp2_vs at hL
  csp_steps
  exact hcont m hM hL j hj

theorem c2s_runIf (P : CompFixed m₀ args x) {m : Mem} {a : Nat}
    (ha : 2 ≤ a) (hg : a + 13 < x.input.length) (hM : CompMem x m₀ bs t m)
    (hL : Loc c.ge fn_fastlz2_compress e m₀ (compFp x L) m
      (compVsAt x (x.input.length - 2) a op copy none none none none none none
        (some (.Vint (Wrd.repr 32 3))) (some (ptrAt x.bi x.oi a)) none))
    (hthen : RunCond2 x.input a →
      WpA c Q N E0 (.State fn_fastlz2_compress (compIfThen c2sRunIf) k e m))
    (helse : ¬ RunCond2 x.input a →
      WpA c Q N E0 (.State fn_fastlz2_compress .Sskip k e m)) :
    WpA c Q N E0 (.State fn_fastlz2_compress c2sRunIf k e m) := by
  intro j hj
  have hnw := P.hp.nowrap_in
  have hlen := P.hp.len_le_int

  have hl0 := hM.load_input P (i := a) (by omega)
  have hlm := hM.load_input P (i := a - 1) (by omega)
  have hb0 := hM.input_in.byteAt_lt a
  have hbm := hM.input_in.byteAt_lt (a - 1)
  have hp0 : semBinaryOperation c.ge.genvCenv .Oadd (ptrAt x.bi x.oi a) T15
      (.Vint (Wrd.repr 32 0)) T7 m = some (ptrAt x.bi x.oi a) :=
    semAdd_ptrAt_s32 (by constructor <;> omega) (by omega)
  have hpm : semBinaryOperation c.ge.genvCenv .Oadd (ptrAt x.bi x.oi a) T15
      (.Vint (Wrd.repr 32 (-1))) T7 m = some (ptrAt x.bi x.oi (a - 1)) :=
    semAdd_ptrAt_s32 (by constructor <;> omega) (by omega)
  rw [c2sRunIf_eq]
  csp_steps
  conv => arg 5; arg 2; whnf
  by_cases hA : byteAt x.input a = byteAt x.input (a - 1)
  · have hsA : semBinaryOperation c.ge.genvCenv .Oeq (u8v (byteAt x.input a)) T14
        (u8v (byteAt x.input (a - 1))) T14 m = some (Val.ofBool true) := by
      rw [c2s_semEq_byte hb0 hbm]; simp [hA]
    c2s_and true
    clear hlm hsA hpm
    have hl1 := hM.load_input P (i := a + 1) (by omega)
    have hb1 := hM.input_in.byteAt_lt (a + 1)
    have hp1 : semBinaryOperation c.ge.genvCenv .Oadd (ptrAt x.bi x.oi a) T15
        (.Vint (Wrd.repr 32 1)) T7 m = some (ptrAt x.bi x.oi (a + 1)) :=
      semAdd_ptrAt_s32 (by constructor <;> omega) (by omega)
    by_cases hB : byteAt x.input a = byteAt x.input (a + 1)
    · have hsB : semBinaryOperation c.ge.genvCenv .Oeq (u8v (byteAt x.input a)) T14
          (u8v (byteAt x.input (a + 1))) T14 m = some (Val.ofBool true) := by
        rw [c2s_semEq_byte hb0 hb1]; simp [hB]
      c2s_paren true
      c2s_and true
      clear hl0 hsB hp0
      have hl2 := hM.load_input P (i := a + 2) (by omega)
      have hb2 := hM.input_in.byteAt_lt (a + 2)
      have hp2 : semBinaryOperation c.ge.genvCenv .Oadd (ptrAt x.bi x.oi a) T15
          (.Vint (Wrd.repr 32 2)) T7 m = some (ptrAt x.bi x.oi (a + 2)) :=
        semAdd_ptrAt_s32 (by constructor <;> omega) (by omega)
      by_cases hC : byteAt x.input (a + 1) = byteAt x.input (a + 2)
      · have hsC : semBinaryOperation c.ge.genvCenv .Oeq
            (u8v (byteAt x.input (a + 1))) T14 (u8v (byteAt x.input (a + 2))) T14 m
            = some (Val.ofBool true) := by
          rw [c2s_semEq_byte hb1 hb2]; simp [hC]
        c2s_paren true
        apply wp_val_if (boolVal_ofBool _ _ _ _)
        · intro _; exact hthen ⟨hA, hB, hC⟩ j hj
        · intro h; cases h
      · have hsC : semBinaryOperation c.ge.genvCenv .Oeq
            (u8v (byteAt x.input (a + 1))) T14 (u8v (byteAt x.input (a + 2))) T14 m
            = some (Val.ofBool false) := by
          rw [c2s_semEq_byte hb1 hb2]; simp [hC]
        c2s_paren false
        apply wp_val_if (boolVal_ofBool _ _ _ _)
        · intro h; cases h
        · intro _; rw [c2sRunElse_eq]; exact helse (fun h => hC h.2.2) j hj
    · have hsB : semBinaryOperation c.ge.genvCenv .Oeq (u8v (byteAt x.input a)) T14
          (u8v (byteAt x.input (a + 1))) T14 m = some (Val.ofBool false) := by
        rw [c2s_semEq_byte hb0 hb1]; simp [hB]
      c2s_paren false
      c2s_and false
      apply wp_val_if (b := false) rfl
      · intro h; cases h
      · intro _; rw [c2sRunElse_eq]; exact helse (fun h => hB h.2.1) j hj
  · have hsA : semBinaryOperation c.ge.genvCenv .Oeq (u8v (byteAt x.input a)) T14
        (u8v (byteAt x.input (a - 1))) T14 m = some (Val.ofBool false) := by
      rw [c2s_semEq_byte hb0 hbm]; simp [hA]
    c2s_and false
    c2s_and0
    apply wp_val_if (b := false) rfl
    · intro h; cases h
    · intro _; rw [c2sRunElse_eq]; exact helse (fun h => hA h.1) j hj

theorem c2s_runThen (P : CompFixed m₀ args x) {m : Mem} {a : Nat}
    (ha : 2 ≤ a) (hk : callCont k = .Kstop) (hM : CompMem x m₀ bs t m)
    (hL : Loc c.ge fn_fastlz2_compress e m₀ (compFp x L) m
      (compVsAt x (x.input.length - 2) a op copy none none none none none none
        (some (.Vint (Wrd.repr 32 3))) (some (ptrAt x.bi x.oi a)) none))
    (hcont : ∀ m, CompMem x m₀ bs t m →
      Loc c.ge fn_fastlz2_compress e m₀ (compFp x L) m
        (compVsAt x (x.input.length - 2) (a + 3) op copy none
          (some (ptrAt x.bi x.oi (a + 2))) (some (.Vint (Wrd.repr 32 1)))
          none none none (some (.Vint (Wrd.repr 32 3)))
          (some (ptrAt x.bi x.oi a)) none) →
      WpA c Q N E0 (.State fn_fastlz2_compress comp2MatchDo
        (.Kseq comp2MatchRest c2sLoopK) e m)) :
    WpA c Q N E0 (.State fn_fastlz2_compress (compIfThen c2sRunIf) k e m) := by
  intro j hj
  have hnw := P.hp.nowrap_in
  have hlen := P.hp.len_le_int
  conv => arg 5; arg 2; whnf
  csp_steps
  csp_set'
  intro m hL hs
  have hM := hM.store_local P (by decide) hs
  comp2_vs at hL
  csp_steps
  have hp3 : semBinaryOperation c.ge.genvCenv .Oadd (ptrAt x.bi x.oi a) T15
      (.Vint (Wrd.repr 32 3)) T7 m = some (ptrAt x.bi x.oi (a + 3)) :=
    semAdd_ptrAt_s32 (by constructor <;> omega) (by omega)
  csp_assignop'
  intro m hL hs
  have hM := hM.store_local P (by decide) hs
  comp2_vs at hL
  csp_steps
  have hps : semBinaryOperation c.ge.genvCenv .Osub (ptrAt x.bi x.oi a) T15
      (.Vint (Wrd.repr 32 1)) T7 m = some (ptrAt x.bi x.oi (a - 1)) :=
    semSub_ptrAt_s32 (by constructor <;> omega) (by omega)
  have hpa : semBinaryOperation c.ge.genvCenv .Oadd (ptrAt x.bi x.oi (a - 1)) T15
      (.Vint (Wrd.repr 32 3)) T7 m = some (ptrAt x.bi x.oi (a + 2)) :=
    semAdd_ptrAt_s32 (by constructor <;> omega) (by omega)
  csp_set'
  intro m hL hs
  have hM := hM.store_local P (by decide) hs
  comp2_vs at hL
  csp_steps
  refine wp_det (det_goto (s' := comp2MatchDo) (k' := .Kseq comp2MatchRest c2sLoopK) ?_) ?_
  · rw [hk]; exact comp2_findLabel_match
  · exact hcont m hM hL j hj

end SafeCompCert.CsemDirect.FastLZ
