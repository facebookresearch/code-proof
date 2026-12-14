import SafeCompCert.CsemDirect.FastLZ.Comp2StepCand

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP
open SafeCompCert.FastLZ.RefComp SafeCompCert.FastLZ.RefStep2
open SafeCompCert.FastLZRef (byteAt Htab)
open SafeCompCert.Testing.FastLZSrc (fn_fastlz2_compress T7 T14 T15 T2)

set_option maxRecDepth 100000

variable {c : Ctx} {Q : Trace → Val → Mem → Prop} {m₀ : Mem} {args : List Val}
  {x : CompX} {e : CEnv} {k : Cont} {bs : List Nat} {t : Htab} {L op copy N : Nat}

theorem c2s_farIf (P : CompFixed m₀ args x) {m : Mem} {a r : Nat}
    (hg : a + 13 < x.input.length) {hval : Option Val}
    (hL : Loc c.ge fn_fastlz2_compress e m₀ (compFp x L) m (c2sCandVs x a r op copy hval))
    (hthen : 8191 ≤ a - r →
      WpA c Q N E0 (.State fn_fastlz2_compress (compIfThen c2sFarIf) k e m))
    (helse : ¬ 8191 ≤ a - r →
      WpA c Q N E0 (.State fn_fastlz2_compress (compIfElse c2sFarIf) k e m)) :
    WpA c Q N E0 (.State fn_fastlz2_compress c2sFarIf k e m) := by
  intro j hj
  have hlen := P.hp.len_le_int
  have hs := c2s_semGe_u32 (ce := c.ge.genvCenv) (m := m) (d := a - r) (n := 8191)
    (by omega) (by omega)
  rw [c2sFarIf_eq]
  csp_steps
  conv => arg 5; arg 2; whnf
  c2s_simple (Val.ofBool (decide (8191 ≤ a - r)))
  by_cases h : 8191 ≤ a - r
  · rw [decide_eq_true h]; c2s_ifT; exact hthen h j hj
  · rw [decide_eq_false h]; c2s_ifF; exact helse h j hj

abbrev c2sFiveBad (input : List Nat) (a r : Nat) : Prop :=
  byteAt input (a + 3) ≠ byteAt input (r + 3)
    ∨ byteAt input (a + 4) ≠ byteAt input (r + 4)

theorem c2s_fiveIf (P : CompFixed m₀ args x) {m : Mem} {a r : Nat}
    (hr : r ≤ a) (hg : a + 13 < x.input.length) (hM : CompMem x m₀ bs t m)
    {hval : Option Val}
    (hL : Loc c.ge fn_fastlz2_compress e m₀ (compFp x L) m (c2sCandVs x a r op copy hval))
    (hthen : c2sFiveBad x.input a r →
      WpA c Q N E0 (.State fn_fastlz2_compress (compIfThen c2sFiveIf) k e m))
    (helse : ¬ c2sFiveBad x.input a r →
      WpA c Q N E0 (.State fn_fastlz2_compress .Sskip k e m)) :
    WpA c Q N E0 (.State fn_fastlz2_compress c2sFiveIf k e m) := by
  intro j hj
  have hla := hM.load_input P (i := a + 3) (by omega)
  have hlr := hM.load_input P (i := r + 3) (by omega)
  have hpa : semBinaryOperation c.ge.genvCenv .Oadd (ptrAt x.bi x.oi a) T15
      (.Vint (Wrd.repr 32 3)) T7 m = some (ptrAt x.bi x.oi (a + 3)) :=
    semAdd_ptrAt_s32 (by constructor <;> omega) (by omega)
  have hpr : semBinaryOperation c.ge.genvCenv .Oadd (ptrAt x.bi x.oi r) T15
      (.Vint (Wrd.repr 32 3)) T7 m = some (ptrAt x.bi x.oi (r + 3)) :=
    semAdd_ptrAt_s32 (by constructor <;> omega) (by omega)
  have hsC := c2s_semNe_byte (ce := c.ge.genvCenv) (m := m)
    (hM.input_in.byteAt_lt (a + 3)) (hM.input_in.byteAt_lt (r + 3))
  rw [c2sFiveIf_eq]
  csp_steps
  conv => arg 5; arg 2; whnf
  c2s_or (decide (byteAt x.input (a + 3) ≠ byteAt x.input (r + 3)))
  clear hla hlr hpa hpr hsC
  by_cases hC : byteAt x.input (a + 3) ≠ byteAt x.input (r + 3)
  · rw [ite_eq_left (by simp [hC])]
    c2s_if1
    exact hthen (.inl hC) j hj
  · rw [ite_eq_right (by simp [hC])]
    have hla := hM.load_input P (i := a + 4) (by omega)
    have hlr := hM.load_input P (i := r + 4) (by omega)
    have hpa : semBinaryOperation c.ge.genvCenv .Oadd (ptrAt x.bi x.oi a) T15
        (.Vint (Wrd.repr 32 4)) T7 m = some (ptrAt x.bi x.oi (a + 4)) :=
      semAdd_ptrAt_s32 (by constructor <;> omega) (by omega)
    have hpr : semBinaryOperation c.ge.genvCenv .Oadd (ptrAt x.bi x.oi r) T15
        (.Vint (Wrd.repr 32 4)) T7 m = some (ptrAt x.bi x.oi (r + 4)) :=
      semAdd_ptrAt_s32 (by constructor <;> omega) (by omega)
    have hsD := c2s_semNe_byte (ce := c.ge.genvCenv) (m := m)
      (hM.input_in.byteAt_lt (a + 4)) (hM.input_in.byteAt_lt (r + 4))
    c2s_paren (decide (byteAt x.input (a + 4) ≠ byteAt x.input (r + 4)))
    by_cases hD : byteAt x.input (a + 4) ≠ byteAt x.input (r + 4)
    · rw [decide_eq_true hD]; c2s_ifT; exact hthen (.inr hD) j hj
    · rw [decide_eq_false hD]; c2s_ifF
      rw [c2sFiveElse_eq]
      exact helse (fun h => h.elim hC hD) j hj

theorem c2s_gotoLiteralFive {m : Mem} (hk : callCont k = .Kstop)
    (hcont : WpA c Q N E0 (.State fn_fastlz2_compress compLitDo
      (.Kseq compLitRest c2sLoopK) e m)) :
    WpA c Q N E0 (.State fn_fastlz2_compress (compIfThen c2sFiveIf) k e m) := by
  intro j hj
  conv => arg 5; arg 2; whnf
  refine wp_det (det_goto (s' := compLitDo)
    (k' := .Kseq compLitRest c2sLoopK) ?_) ?_
  · rw [hk]; exact comp2_findLabel_literal
  · exact hcont j hj

theorem c2s_fiveRest (P : CompFixed m₀ args x) {m : Mem} {a r : Nat}
    (hM : CompMem x m₀ bs t m) {hval : Option Val}
    (hL : Loc c.ge fn_fastlz2_compress e m₀ (compFp x L) m (c2sCandVs x a r op copy hval))
    (hcont : ∀ m, CompMem x m₀ bs t m →
      Loc c.ge fn_fastlz2_compress e m₀ (compFp x L) m
        (compVsAt x (x.input.length - 2) a op copy hval (some (ptrAt x.bi x.oi (r + 5)))
          (some (.Vint (Wrd.repr 32 ((a - r : Nat) : Int)))) none none none
          (some (.Vint (Wrd.repr 32 5))) (some (ptrAt x.bi x.oi a)) none) →
      WpA c Q N E0 (.State fn_fastlz2_compress .Sskip k e m)) :
    WpA c Q N E0 (.State fn_fastlz2_compress
      (compSeqTail (compIfThen c2sFarIf)) k e m) := by
  intro j hj
  have hs : semBinaryOperation c.ge.genvCenv .Oadd (.Vint (Wrd.repr 32 3)) T2
      (.Vint (Wrd.repr 32 2)) T7 m = some (.Vint (Wrd.repr 32 5)) := rfl
  conv => arg 5; arg 2; whnf
  csp_steps
  csp_assignop'
  intro m hL hst
  have hM := hM.store_local P (by decide) hst
  comp2_vs at hL
  csp_steps
  have hp : semBinaryOperation c.ge.genvCenv .Oadd (ptrAt x.bi x.oi r) T15
      (.Vint (Wrd.repr 32 5)) T7 m = some (ptrAt x.bi x.oi (r + 5)) :=
    semAdd_ptrAt_s32 (by constructor <;> omega) (by omega)
  csp_assignop'
  intro m hL hst
  have hM := hM.store_local P (by decide) hst
  comp2_vs at hL
  csp_steps
  exact hcont m hM hL j hj

theorem c2s_nearRef (P : CompFixed m₀ args x) {m : Mem} {a r : Nat}
    (hM : CompMem x m₀ bs t m) {hval : Option Val}
    (hL : Loc c.ge fn_fastlz2_compress e m₀ (compFp x L) m (c2sCandVs x a r op copy hval))
    (hcont : ∀ m, CompMem x m₀ bs t m →
      Loc c.ge fn_fastlz2_compress e m₀ (compFp x L) m
        (compVsAt x (x.input.length - 2) a op copy hval (some (ptrAt x.bi x.oi (r + 3)))
          (some (.Vint (Wrd.repr 32 ((a - r : Nat) : Int)))) none none none
          (some (.Vint (Wrd.repr 32 3))) (some (ptrAt x.bi x.oi a)) none) →
      WpA c Q N E0 (.State fn_fastlz2_compress .Sskip k e m)) :
    WpA c Q N E0 (.State fn_fastlz2_compress (compIfElse c2sFarIf) k e m) := by
  intro j hj
  have hp : semBinaryOperation c.ge.genvCenv .Oadd (ptrAt x.bi x.oi r) T15
      (.Vint (Wrd.repr 32 3)) T7 m = some (ptrAt x.bi x.oi (r + 3)) :=
    semAdd_ptrAt_s32 (by constructor <;> omega) (by omega)
  conv => arg 5; arg 2; whnf
  csp_steps
  csp_assignop'
  intro m hL hst
  have hM := hM.store_local P (by decide) hst
  comp2_vs at hL
  csp_steps
  exact hcont m hM hL j hj

end SafeCompCert.CsemDirect.FastLZ
