import SafeCompCert.CsemDirect.FastLZ.Comp2StepRun

namespace SafeCompCert.CsemDirect.FastLZ
open CompCert WP
open SafeCompCert.FastLZ.RefComp SafeCompCert.FastLZ.RefStep2
open SafeCompCert.FastLZRef (byteAt hashAt htabUpdate Htab)
open SafeCompCert.Testing.FastLZSrc (fn_fastlz2_compress T7 T14 T15 T2)
set_option maxRecDepth 200000

variable {c : Ctx} {Q : Trace → Val → Mem → Prop} {m₀ : Mem} {args : List Val}
  {x : CompX} {e : CEnv} {k : Cont} {bs : List Nat} {t : Htab} {L op copy N : Nat}

theorem c2s_ref (P : CompFixed m₀ args x) {m : Mem} {a hh : Nat} (hh8 : hh < 8192)
    (hM : CompMem x m₀ bs t m)
    (hL : Loc c.ge fn_fastlz2_compress e m₀ (compFp x L) m
      (compVsAt x (x.input.length - 2) a op copy (some (.Vint (Wrd.repr 32 hh)))
        none none none none none (some (.Vint (Wrd.repr 32 3)))
        (some (ptrAt x.bi x.oi a)) none))
    (hcont : ∀ m, CompMem x m₀ bs t m →
      Loc c.ge fn_fastlz2_compress e m₀ (compFp x L) m
        (compVsAt x (x.input.length - 2) a op copy (some (.Vint (Wrd.repr 32 hh)))
          (some (ptrAt x.bi x.oi (t hh))) none none none none
          (some (.Vint (Wrd.repr 32 3))) (some (ptrAt x.bi x.oi a)) none) →
      WpA c Q N E0 (.State fn_fastlz2_compress .Sskip k e m)) :
    WpA c Q N E0 (.State fn_fastlz2_compress c2sRef k e m) := by
  intro j hj
  have hl := hM.tab.loadv hh8
  conv => arg 5; arg 2; whnf
  csp_steps
  csp_set'
  intro m hL hs
  have hM := hM.store_local P (by decide) hs
  comp2_vs at hL
  csp_steps
  exact hcont m hM hL j hj

theorem c2s_tab (P : CompFixed m₀ args x) {m : Mem} {a hh r : Nat} (hh8 : hh < 8192)
    (hM : CompMem x m₀ bs t m)
    (hL : Loc c.ge fn_fastlz2_compress e m₀ (compFp x L) m
      (compVsAt x (x.input.length - 2) a op copy (some (.Vint (Wrd.repr 32 hh)))
        (some (ptrAt x.bi x.oi r)) none none none none
        (some (.Vint (Wrd.repr 32 3))) (some (ptrAt x.bi x.oi a)) none))
    (hcont : ∀ m, CompMem x m₀ bs (htabUpdate t hh a) m →
      Loc c.ge fn_fastlz2_compress e m₀ (compFp x L) m
        (compVsAt x (x.input.length - 2) a op copy (some (.Vint (Wrd.repr 32 hh)))
          (some (ptrAt x.bi x.oi r)) none none none none
          (some (.Vint (Wrd.repr 32 3))) (some (ptrAt x.bi x.oi a)) none) →
      WpA c Q N E0 (.State fn_fastlz2_compress .Sskip k e m)) :
    WpA c Q N E0 (.State fn_fastlz2_compress c2sTab k e m) := by
  intro j hj
  conv => arg 5; arg 2; whnf
  csp_steps
  csp_store
  · exact hM.tab.writable_at hh8
  intro m' hs
  have hL := hL.store_mem' hs rfl
  have hM := hM.store_table P hs (hM.tab.store hh8 (hL.local_pos 7) hs)
  csp_steps
  exact hcont m' hM hL j hj

theorem c2s_dist (P : CompFixed m₀ args x) {m : Mem} {a r : Nat} (hr : r ≤ a)
    {hval : Option Val} (hM : CompMem x m₀ bs t m)
    (hL : Loc c.ge fn_fastlz2_compress e m₀ (compFp x L) m
      (compVsAt x (x.input.length - 2) a op copy hval
        (some (ptrAt x.bi x.oi r)) none none none none
        (some (.Vint (Wrd.repr 32 3))) (some (ptrAt x.bi x.oi a)) none))
    (hcont : ∀ m, CompMem x m₀ bs t m →
      Loc c.ge fn_fastlz2_compress e m₀ (compFp x L) m
        (compVsAt x (x.input.length - 2) a op copy hval
          (some (ptrAt x.bi x.oi r)) (some (.Vint (Wrd.repr 32 ((a - r : Nat) : Int))))
          none none none (some (.Vint (Wrd.repr 32 3)))
          (some (ptrAt x.bi x.oi a)) none) →
      WpA c Q N E0 (.State fn_fastlz2_compress .Sskip k e m)) :
    WpA c Q N E0 (.State fn_fastlz2_compress c2sDist k e m) := by
  intro j hj
  have hsub : semBinaryOperation c.ge.genvCenv .Osub (ptrAt x.bi x.oi a) T15
      (ptrAt x.bi x.oi r) T15 m = some (.Vlong (Wrd.repr 64 ((a - r : Nat) : Int))) := by
    have h := semSub_ptrAt_of_le (ce := c.ge.genvCenv) (m := m) (b := x.bi) (o := x.oi)
      (i := r) (j := a) (a := noattr) (a' := noattr) (a2 := noattr) (t := T14) hr
    rw [show (a : Int) - r = ((a - r : Nat) : Int) by omega] at h
    exact h
  conv => arg 5; arg 2; whnf
  csp_steps
  csp_set'
  intro m hL hs
  have hM := hM.store_local P (by decide) hs
  comp2_vs at hL
  csp_steps
  exact hcont m hM hL j hj

abbrev c2sCandBad (input : List Nat) (a r : Nat) : Prop :=
  a - r = 0 ∨ 73725 ≤ a - r ∨ byteAt input r ≠ byteAt input a
    ∨ byteAt input (r + 1) ≠ byteAt input (a + 1)
    ∨ byteAt input (r + 2) ≠ byteAt input (a + 2)

set_option csp.assumption.maxHeartbeats 1000 in

theorem c2s_candIf (P : CompFixed m₀ args x) {m : Mem} {a r : Nat}
    (hr : r ≤ a) (hg : a + 13 < x.input.length) (hM : CompMem x m₀ bs t m)
    {hval : Option Val}
    (hL : Loc c.ge fn_fastlz2_compress e m₀ (compFp x L) m
      (compVsAt x (x.input.length - 2) a op copy hval
        (some (ptrAt x.bi x.oi r)) (some (.Vint (Wrd.repr 32 ((a - r : Nat) : Int))))
        none none none (some (.Vint (Wrd.repr 32 3)))
        (some (ptrAt x.bi x.oi a)) none))
    (hthen : c2sCandBad x.input a r →
      WpA c Q N E0 (.State fn_fastlz2_compress (compIfThen c2sCandIf) k e m))
    (helse : ¬ c2sCandBad x.input a r →
      WpA c Q N E0 (.State fn_fastlz2_compress .Sskip k e m)) :
    WpA c Q N E0 (.State fn_fastlz2_compress c2sCandIf k e m) := by
  intro j hj
  have hlen := P.hp.len_le_int
  have hs0 := c2s_semEq_u32_0 (ce := c.ge.genvCenv) (m := m) (d := a - r) (by omega)
  rw [c2sCandIf_eq]
  csp_steps
  conv => arg 5; arg 2; whnf
  c2s_or (decide (a - r = 0))
  clear hs0
  by_cases h0 : a - r = 0
  · rw [ite_eq_left (by simp [h0])]
    c2s_or1; c2s_or1; c2s_or1; c2s_if1
    exact hthen (.inl h0) j hj
  · rw [ite_eq_right (by simp [h0])]
    have hmax1 : semBinaryOperation c.ge.genvCenv .Oadd (.Vint (Wrd.repr 32 65535)) T7
        (.Vint (Wrd.repr 32 8191)) T7 m = some (.Vint (Wrd.repr 32 73726)) := rfl
    have hmax2 : semBinaryOperation c.ge.genvCenv .Osub (.Vint (Wrd.repr 32 73726)) T7
        (.Vint (Wrd.repr 32 1)) T7 m = some (.Vint (Wrd.repr 32 73725)) := rfl
    have hsB := c2s_semGe_u32 (ce := c.ge.genvCenv) (m := m) (d := a - r) (n := 73725)
      (by omega) (by omega)
    c2s_paren (decide (73725 ≤ a - r))
    clear hmax1 hmax2 hsB
    c2s_or (decide (73725 ≤ a - r))
    by_cases hB : 73725 ≤ a - r
    · rw [ite_eq_left (by simp [hB])]
      c2s_or1; c2s_or1; c2s_if1
      exact hthen (.inr (.inl hB)) j hj
    · rw [ite_eq_right (by simp [hB])]
      have hlr := hM.load_input P (i := r) (by omega)
      have hla := hM.load_input P (i := a) (by omega)
      have hpr : semBinaryOperation c.ge.genvCenv .Oadd (ptrAt x.bi x.oi r) T15
          (.Vint (Wrd.repr 32 0)) T7 m = some (ptrAt x.bi x.oi r) :=
        semAdd_ptrAt_s32 (by constructor <;> omega) (by omega)
      have hpa : semBinaryOperation c.ge.genvCenv .Oadd (ptrAt x.bi x.oi a) T15
          (.Vint (Wrd.repr 32 0)) T7 m = some (ptrAt x.bi x.oi a) :=
        semAdd_ptrAt_s32 (by constructor <;> omega) (by omega)
      have hsC := c2s_semNe_byte (ce := c.ge.genvCenv) (m := m)
        (hM.input_in.byteAt_lt r) (hM.input_in.byteAt_lt a)
      c2s_paren (decide (byteAt x.input r ≠ byteAt x.input a))
      clear hlr hla hpr hpa hsC
      c2s_or (decide (byteAt x.input r ≠ byteAt x.input a))
      by_cases hC : byteAt x.input r ≠ byteAt x.input a
      · rw [ite_eq_left (by simp [hC])]
        c2s_or1; c2s_if1
        exact hthen (.inr (.inr (.inl hC))) j hj
      · rw [ite_eq_right (by simp [hC])]
        have hlr := hM.load_input P (i := r + 1) (by omega)
        have hla := hM.load_input P (i := a + 1) (by omega)
        have hpr : semBinaryOperation c.ge.genvCenv .Oadd (ptrAt x.bi x.oi r) T15
            (.Vint (Wrd.repr 32 1)) T7 m = some (ptrAt x.bi x.oi (r + 1)) :=
          semAdd_ptrAt_s32 (by constructor <;> omega) (by omega)
        have hpa : semBinaryOperation c.ge.genvCenv .Oadd (ptrAt x.bi x.oi a) T15
            (.Vint (Wrd.repr 32 1)) T7 m = some (ptrAt x.bi x.oi (a + 1)) :=
          semAdd_ptrAt_s32 (by constructor <;> omega) (by omega)
        have hsD := c2s_semNe_byte (ce := c.ge.genvCenv) (m := m)
          (hM.input_in.byteAt_lt (r + 1)) (hM.input_in.byteAt_lt (a + 1))
        c2s_paren (decide (byteAt x.input (r + 1) ≠ byteAt x.input (a + 1)))
        clear hlr hla hpr hpa hsD
        c2s_or (decide (byteAt x.input (r + 1) ≠ byteAt x.input (a + 1)))
        by_cases hD : byteAt x.input (r + 1) ≠ byteAt x.input (a + 1)
        · rw [ite_eq_left (by simp [hD])]
          c2s_if1
          exact hthen (.inr (.inr (.inr (.inl hD)))) j hj
        · rw [ite_eq_right (by simp [hD])]
          have hlr := hM.load_input P (i := r + 2) (by omega)
          have hla := hM.load_input P (i := a + 2) (by omega)
          have hpr : semBinaryOperation c.ge.genvCenv .Oadd (ptrAt x.bi x.oi r) T15
              (.Vint (Wrd.repr 32 2)) T7 m = some (ptrAt x.bi x.oi (r + 2)) :=
            semAdd_ptrAt_s32 (by constructor <;> omega) (by omega)
          have hpa : semBinaryOperation c.ge.genvCenv .Oadd (ptrAt x.bi x.oi a) T15
              (.Vint (Wrd.repr 32 2)) T7 m = some (ptrAt x.bi x.oi (a + 2)) :=
            semAdd_ptrAt_s32 (by constructor <;> omega) (by omega)
          have hsE := c2s_semNe_byte (ce := c.ge.genvCenv) (m := m)
            (hM.input_in.byteAt_lt (r + 2)) (hM.input_in.byteAt_lt (a + 2))
          c2s_paren (decide (byteAt x.input (r + 2) ≠ byteAt x.input (a + 2)))
          clear hlr hla hpr hpa hsE
          by_cases hE : byteAt x.input (r + 2) ≠ byteAt x.input (a + 2)
          · rw [decide_eq_true hE]
            c2s_ifT
            exact hthen (.inr (.inr (.inr (.inr hE)))) j hj
          · rw [decide_eq_false hE]
            c2s_ifF
            rw [c2sCandElse_eq]
            exact helse (by
              rintro (h | h | h | h | h)
              · exact h0 h
              · exact hB h
              · exact hC h
              · exact hD h
              · exact hE h) j hj

theorem c2s_gotoLiteral {m : Mem} (hk : callCont k = .Kstop)
    (hcont : WpA c Q N E0 (.State fn_fastlz2_compress compLitDo
      (.Kseq compLitRest c2sLoopK) e m)) :
    WpA c Q N E0 (.State fn_fastlz2_compress (compIfThen c2sCandIf) k e m) := by
  intro j hj
  conv => arg 5; arg 2; whnf
  refine wp_det (det_goto (s' := compLitDo)
    (k' := .Kseq compLitRest c2sLoopK) ?_) ?_
  · rw [hk]; exact comp2_findLabel_literal
  · exact hcont j hj

end SafeCompCert.CsemDirect.FastLZ
