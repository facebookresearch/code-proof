import SafeCompCert.CsemDirect.FastLZ.Comp1Lit
import SafeCompCert.CsemDirect.FastLZ.CompHash
namespace SafeCompCert.CsemDirect.FastLZ
open CompCert WP
open SafeCompCert.FastLZRef SafeCompCert.FastLZ.RefEncode
open SafeCompCert.FastLZ.RefComp SafeCompCert.FastLZ.RefStep1
open SafeCompCert.FastLZ.RefLoop1
open SafeCompCert.Testing.FastLZSrc (fn_fastlz1_compress)
set_option maxRecDepth 100000

macro "c1_skip_or" : tactic => `(tactic|
  (csp_seqor
   simp only [show (!Wrd.repr 32 1 == 0) = true from rfl,
     show (!(1 : Wrd 32) == 0) = true from rfl, ↓reduceIte]))
theorem c1_dispatch {c : Ctx} {Q : Trace → Val → Mem → Prop} {N : Nat} {e : CEnv}
    {m₀ : Mem} {args : List Val} {x : CompX} (P : CompFixed m₀ args x)
    {s : CompS} {m : Mem}
    (hP : C1State c.ge e m₀ x (x.input.length - 2) s m)
    (hguard : s.ip + 13 < x.input.length)
    (hlit : ∀ m, C1State c.ge e m₀ x (x.input.length - 2)
        (step1 x.input x.input.length s) m →
      WpA c Q N E0 (.State fn_fastlz1_compress .Sskip c1WhileCont e m))
    (hext : ∀ (m : Mem) (r : Nat), C1ExtendPre c.ge e m₀ x s r m →
      WpA c Q N E0 (.State fn_fastlz1_compress (c1B 10) c1WhileCont e m)) :
    WpA c Q N E0 (.State fn_fastlz1_compress c1LoopBody c1WhileCont e m) := by
  have hbi := P.bi_lt; have hbo := P.bo_lt; have hbopos := P.bo_pos
  obtain ⟨hinv, hB, hL⟩ := hP
  have hlen := P.hp.len_le_int
  have hipn := hinv.ip_le
  intro j hj
  unfold c1LoopBody c1WhileStmt c1M comp1Main comp1Rest
  c1_expose
  csp_steps
  csp_set'
  csp_int
  intro m hL hs
  have hB := hB.store_local P (by decide) hs
  csp_steps
  csp_set'
  intro m hL hs
  have hB := hB.store_local P (by decide) hs
  c1_vs at hL
  apply wp_det det_val_do
  apply wp_det det_skip_seq
  change Wp c Q j E0 (.State fn_fastlz1_compress (c1B 2) c1WhileCont e m)
  show Wp c Q j E0 (.State fn_fastlz1_compress (.Ssequence compHashStmt (c1B 3))
    c1WhileCont e m)
  apply wp_det det_seq
  refine comp_hash (Or.inl rfl) P (by omega) hB hL (fun m hB hL => ?_) j hj
  intro j hj
  csp_steps
  have hk := hashAt_lt_8192 x.input s.ip
  have hl := hB.tab.loadv hk
  have hrlt : s.htab (hashAt x.input s.ip) < s.ip := hinv.htab_lt _
  csp_set'
  intro m hL hs
  have hB := hB.store_local P (by decide) hs
  csp_steps
  csp_store
  · exact hB.tab.writable_at hk
  · intro m hs
    have hL := hL.store_mem' hs rfl
    have hB := hB.store_tab P hk (hL.local_pos 7) hs
    csp_steps
    csp_set'
    csp_int
    intro m hL hs
    have hB := hB.store_local P (by decide) hs
    c1_vs at hL
    rw [show ((s.ip : Int) - (s.htab (hashAt x.input s.ip) : Int))
        = ((s.ip - s.htab (hashAt x.input s.ip) : Nat) : Int) by omega] at hL
    have hnw := P.hp.nowrap_in

    csp_steps
    csp_seqor
    csp_int
    rw [ite_eq_right (by simp only [decide_eq_true_eq]; omega)]
    csp_paren
    csp_int
    have hgoto : (¬ (s.htab (hashAt x.input s.ip) < s.ip
          ∧ s.ip - s.htab (hashAt x.input s.ip) < 8192
          ∧ byteAt x.input (s.htab (hashAt x.input s.ip)) = byteAt x.input s.ip
          ∧ byteAt x.input (s.htab (hashAt x.input s.ip) + 1) = byteAt x.input (s.ip + 1)
          ∧ byteAt x.input (s.htab (hashAt x.input s.ip) + 2)
            = byteAt x.input (s.ip + 2))) →
        Wp c Q j E0 (.State fn_fastlz1_compress (.Sgoto 5852349715605)
          (.Kseq (c1B 7) c1WhileCont) e m) := by
      intro hcond
      apply wp_det (det_goto c1_findLabel_literal)
      have hL := (((hL.forget 8).forget 10).forget 11).forget 15
      c1_vs at hL
      exact c1_literal P hinv hguard (step1_literal rfl hcond) hB hL hlit j hj
    by_cases hd1 : 8192 ≤ s.ip - s.htab (hashAt x.input s.ip)
    · csp_seqor
      csp_int
      rw [ite_eq_left (by simp only [decide_eq_true_eq]; omega)]
      c1_skip_or
      c1_skip_or
      csp_steps
      change Wp c Q j E0 (.State fn_fastlz1_compress (.Sgoto 5852349715605)
        (.Kseq (c1B 7) c1WhileCont) e m)
      exact hgoto (fun h => by have := h.2.1; omega)
    · csp_seqor
      csp_int
      rw [ite_eq_right (by simp only [decide_eq_true_eq]; omega)]
      have l1 := hB.load_input P (i := s.htab (hashAt x.input s.ip)) (by omega)
      have l4 := hB.load_input P (i := s.ip) (by omega)
      have b1 := hB.input_in.byteAt_lt (s.htab (hashAt x.input s.ip))
      have b4 := hB.input_in.byteAt_lt s.ip
      csp_paren
      csp_int
      clear l1 l4 b1 b4
      by_cases hb0 : byteAt x.input (s.htab (hashAt x.input s.ip)) = byteAt x.input s.ip
      · csp_seqor
        csp_int
        rw [ite_eq_right (by simp only [decide_eq_true_eq]; omega)]
        have l2 := hB.load_input P (i := s.htab (hashAt x.input s.ip) + 1) (by omega)
        have l5 := hB.load_input P (i := s.ip + 1) (by omega)
        have b2 := hB.input_in.byteAt_lt (s.htab (hashAt x.input s.ip) + 1)
        have b5 := hB.input_in.byteAt_lt (s.ip + 1)
        csp_paren
        csp_int
        clear l2 l5 b2 b5
        by_cases hb1 : byteAt x.input (s.htab (hashAt x.input s.ip) + 1) = byteAt x.input (s.ip + 1)
        · csp_seqor
          csp_int
          rw [ite_eq_right (by simp only [decide_eq_true_eq]; omega)]
          have l3 := hB.load_input P (i := s.htab (hashAt x.input s.ip) + 2) (by omega)
          have l6 := hB.load_input P (i := s.ip + 2) (by omega)
          have b3 := hB.input_in.byteAt_lt (s.htab (hashAt x.input s.ip) + 2)
          have b6 := hB.input_in.byteAt_lt (s.ip + 2)
          csp_paren
          csp_int
          clear l3 l6 b3 b6
          by_cases hb2 : byteAt x.input (s.htab (hashAt x.input s.ip) + 2) = byteAt x.input (s.ip + 2)
          · csp_steps
            · intro h; simp only [decide_eq_true_eq] at h; omega
            · intro _
              csp_steps
              csp_assignop'
              intro m hL hs
              have hB := hB.store_local P (by decide) hs
              csp_steps
              csp_set'
              intro m hL hs
              have hB := hB.store_local P (by decide) hs
              csp_steps
              csp_incr'
              csp_int
              intro m hL hs
              have hB := hB.store_local P (by decide) hs
              have hL := (hL.forget 8).forget 15
              c1_vs at hL
              rw [show ((s.ip - s.htab (hashAt x.input s.ip) : Nat) : Int) - 1
                  = ((s.ip - s.htab (hashAt x.input s.ip) - 1 : Nat) : Int) by omega] at hL
              apply wp_det det_val_do
              apply wp_det det_skip_seq
              change Wp c Q j E0 (.State fn_fastlz1_compress (c1B 10) c1WhileCont e m)
              exact hext m _ ⟨hinv, hguard, rfl, hrlt, by omega, hb0, hb1, hb2, hB, hL⟩ j hj
          · csp_steps
            · intro _
              change Wp c Q j E0 (.State fn_fastlz1_compress (.Sgoto 5852349715605)
                (.Kseq (c1B 7) c1WhileCont) e m)
              exact hgoto (fun h => hb2 h.2.2.2.2)
            · intro h; simp only [decide_eq_false_iff_not] at h; omega
        · csp_seqor
          csp_int
          rw [ite_eq_left (by simp only [decide_eq_true_eq]; omega)]
          csp_steps
          change Wp c Q j E0 (.State fn_fastlz1_compress (.Sgoto 5852349715605)
            (.Kseq (c1B 7) c1WhileCont) e m)
          exact hgoto (fun h => hb1 h.2.2.2.1)
      · csp_seqor
        csp_int
        rw [ite_eq_left (by simp only [decide_eq_true_eq]; omega)]
        c1_skip_or
        csp_steps
        change Wp c Q j E0 (.State fn_fastlz1_compress (.Sgoto 5852349715605)
          (.Kseq (c1B 7) c1WhileCont) e m)
        exact hgoto (fun h => hb0 h.2.2.1)
end SafeCompCert.CsemDirect.FastLZ
