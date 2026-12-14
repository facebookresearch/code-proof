import SafeCompCert.CsemDirect.FastLZ.Comp2Step
import SafeCompCert.CsemDirect.FastLZ.Comp2Match
import SafeCompCert.CsemDirect.FastLZ.Comp2Final
import SafeCompCert.CsemDirect.FastLZ.Comp2LoopTest

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP
open SafeCompCert.FastLZ.RefComp SafeCompCert.FastLZ.RefStep2
open SafeCompCert.FastLZ.RefLoop2
open SafeCompCert.FastLZRef (step2 compLoop2Aux leftoverAux compress2State)
open SafeCompCert.Testing.FastLZSrc (fn_fastlz2_compress)

set_option maxRecDepth 100000

theorem comp2_match_handler {c : WP.Ctx} {Q : Trace → Val → Mem → Prop}
    {N : Nat} {e : CEnv} {m₀ : Mem} {args : List Val} {x : CompX}
    (P : CompFixed m₀ args x) :
    Comp2MatchHandler (c := c) (Q := Q) (N := N) (e := e) (m₀ := m₀) (x := x) := by
  intro s i k0 r d ep hval m hg hk0 hdist hd hep hlo hhi hpend hinv hhead hM hL hcont
  rw [show ((d + 1 : Nat) : Int) = (d : Int) + 1 by omega] at hL
  exact comp2_match P hg hk0 hdist hd hep hlo hhi hpend hinv hhead hM hL hcont

theorem comp2_loop {c : WP.Ctx} {N : Nat} {e : CEnv} {m₀ m : Mem}
    {args : List Val} {x : CompX} (P : CompFixed m₀ args x)
    {f : Nat} {s : CompS} (hS : Comp2LoopState c.ge e m₀ x f s m) :
    WpA c (comp2Post m₀ x) N E0
      (.State fn_fastlz2_compress comp2Loop (.Kseq comp2Tail .Kstop) e m) := by
  refine wpA_loop
    (mkS := fun m => .State fn_fastlz2_compress comp2Loop (.Kseq comp2Tail .Kstop) e m)
    (Inv := fun t m => t = E0 ∧ ∃ f s, Comp2LoopState c.ge e m₀ x f s m)
    ?_ E0 m ⟨rfl, f, s, hS⟩
  rintro n hn ih t m ⟨rfl, f, s, hS⟩
  obtain ⟨hcore, hres, hfuel, hphase⟩ := hS
  rw [comp2Loop_eq]
  refine wpA_det_later det_while ?_
  intro j hj
  refine wp_simple rfl (by intro _ _ h; cases h)
    (comp2_loop_test P hcore.inv.ip_le hcore.mem hcore.loc) ?_
  refine wp_val_while (boolVal_ofBool _ _ _ _) ?_ ?_
  · intro hg
    simp only [decide_eq_true_eq] at hg
    have h13 := P.len13
    have hg : s.ip + 13 < x.input.length := by omega
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    rw [compLoop2Aux_guard hg] at hres
    have hstep := cInv_step2 hcore.inv hcore.mem.input_in.bytes hg
    refine comp2_step P (comp2_match_handler P) hcore hg ?_ j hj
    intro m hcore'
    exact ih E0 m ⟨rfl, f, _, hcore', hres, by
      have := hstep.2.1; omega, hstep.2.2.1⟩
  intro hg
  simp only [decide_eq_false_iff_not] at hg
  have h13 := P.len13
  have hg : ¬ s.ip + 13 < x.input.length := by omega
  rw [compLoop2Aux_of_not_guard f hg] at hres
  refine wp_det det_skip_seq ?_
  exact comp2_tail P hcore hres j (by omega)

end SafeCompCert.CsemDirect.FastLZ
