import SafeCompCert.CsemDirect.FastLZ.Comp1Step
import SafeCompCert.CsemDirect.FastLZ.Comp1Extend
import SafeCompCert.CsemDirect.FastLZ.Comp1Match
import SafeCompCert.CsemDirect.FastLZ.Comp1Encode
namespace SafeCompCert.CsemDirect.FastLZ
open CompCert WP
open SafeCompCert.FastLZRef SafeCompCert.FastLZ.RefEncode
open SafeCompCert.FastLZ.RefComp SafeCompCert.FastLZ.RefStep1
open SafeCompCert.FastLZ.RefLoop1
open SafeCompCert.Testing.FastLZSrc (fn_fastlz1_compress)
set_option maxRecDepth 100000

theorem c1_loop {c : Ctx} {Q : Trace → Val → Mem → Prop} {N : Nat} {e : CEnv}
    {m₀ : Mem} {args : List Val} {x : CompX} (P : CompFixed m₀ args x)
    {f : Nat} {s : CompS} {m : Mem}
    (hP : C1Head c.ge e m₀ x f s m)
    (hexit : ∀ (m : Mem) (s : CompS),
      compress1State x.input = leftoverAux x.input x.input.length
          (x.input.length + 1) s →
      C1State c.ge e m₀ x (x.input.length - 2) s m →
      WpA c Q N E0 (.State fn_fastlz1_compress c1TailStmt .Kstop e m)) :
    WpA c Q N E0 (.State fn_fastlz1_compress c1WhileStmt (.Kseq c1TailStmt .Kstop) e m) := by
  refine wpA_loop (Inv := fun t mi => t = E0 ∧ ∃ f s, C1Head c.ge e m₀ x f s mi)
    (mkS := fun mi => .State fn_fastlz1_compress c1WhileStmt (.Kseq c1TailStmt .Kstop) e mi)
    ?_ E0 m ⟨rfl, f, s, hP⟩
  rintro n hn ih t m ⟨rfl, f, s, hres, hfuel, hP⟩
  obtain ⟨hinv, hB, hL⟩ := hP
  have hnw := P.hp.nowrap_in
  have hipn := hinv.ip_le
  have hpos := P.hp.len_pos

  have hnext : ∀ m, C1State c.ge e m₀ x (x.input.length - 2)
        (step1 x.input x.input.length s) m →
      s.ip + 13 < x.input.length →
      WpA c Q n E0 (.State fn_fastlz1_compress c1WhileStmt
        (.Kseq c1TailStmt .Kstop) e m) := by
    intro m hP' hguard
    have hstep := cInv_step1 hinv P.hp.input_in.bytes hguard
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    refine ih E0 m ⟨rfl, f', step1 x.input x.input.length s, ?_, by omega, hP'⟩
    rw [hres, compLoop1Aux_succ]
    simp only [hguard, ↓reduceIte]
  apply wpA_det_later (s' := .ExprState fn_fastlz1_compress c1WhileTest
    (.Kwhile1 c1WhileTest c1LoopBody (.Kseq c1TailStmt .Kstop)) e m) (by
      rw [c1While_eq]; exact det_while)
  intro j hj
  have hw1 := hB.input_in.weakValid (i := s.ip) (by omega) (by omega)
  have hw2 := hB.input_in.weakValid (i := x.input.length - 13) (by omega) (by omega)
  csp_simple
  csp_int
  csp_steps
  · intro hlt
    simp only [decide_eq_true_eq] at hlt
    have hguard : s.ip + 13 < x.input.length := by omega
    change Wp c Q j E0 (.State fn_fastlz1_compress c1LoopBody c1WhileCont e m)
    refine c1_dispatch (N := n) P ⟨hinv, hB, hL⟩ hguard (fun m hP' j hj => ?_)
      (fun m r hP => ?_) j hj
    · csp_steps
      exact hnext m hP' hguard j hj
    · refine c1_extend P hP (fun m en hM => ?_)
      refine c1_match_head P hM (fun m w F hE => ?_)
      have hstepInv := (cInv_step1 hinv P.hp.input_in.bytes hguard).1
      have hcap : w.length + (encode1 (s.ip - r - 1) (en - 3 - s.ip)).length ≤ x.cap := by
        have h1 := comp_physLen_le_cap P hstepInv
        have h2 := hE.fin.len
        simp [List.length_append] at h2; omega
      refine c1_encode P (by have := hM.hd; have := hM.hlt; omega)
        (by have := hM.he_lo; omega) (by have := hM.he_hi; omega) hE.hF hcap
        hE.bufs hE.loc (fun m hB hL => ?_)
      refine c1_match_finish P hM.he_lo hM.he_hi hstepInv hE.fin.phys
        hE.fin.len hE.fin.tab hE.fin.ip hE.fin.pend hB hL (fun m hP' j hj => ?_)
      csp_steps
      change Wp c Q j E0 (.State fn_fastlz1_compress c1WhileStmt
        (.Kseq c1TailStmt .Kstop) e m)
      exact hnext m hP' hguard j hj
  · intro hge
    simp only [decide_eq_false_iff_not] at hge
    apply wp_det det_skip_seq
    refine hexit m s ?_ ⟨hinv, hB, hL⟩ j (by have := hn; omega)
    rw [hres, compLoop1Aux_of_not_guard]
    omega
end SafeCompCert.CsemDirect.FastLZ
