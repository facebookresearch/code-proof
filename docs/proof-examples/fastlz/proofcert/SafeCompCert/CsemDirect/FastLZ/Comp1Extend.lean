import SafeCompCert.CsemDirect.FastLZ.Comp1Inv
import SafeCompCert.CsemDirect.FastLZ.CompExt
namespace SafeCompCert.CsemDirect.FastLZ
open CompCert WP
open SafeCompCert.FastLZRef SafeCompCert.FastLZ.RefEncode
open SafeCompCert.FastLZ.RefComp SafeCompCert.FastLZ.RefStep1
open SafeCompCert.FastLZ.RefLoop1
open SafeCompCert.Testing.FastLZSrc (fn_fastlz1_compress)
set_option maxRecDepth 100000

theorem c1_extend {c : Ctx} {Q : Trace → Val → Mem → Prop} {N : Nat} {e : CEnv} {m₀ : Mem}
    {args : List Val} {x : CompX} (P : CompFixed m₀ args x)
    {s : CompS} {r : Nat} {m : Mem} {k : Cont}
    (hP : C1ExtendPre c.ge e m₀ x s r m)
    (hexit : ∀ m en, C1MatchPre c.ge e m₀ x s r en m →
      WpA c Q N E0 (.State fn_fastlz1_compress (c1B 11) k e m)) :
    WpA c Q N E0 (.State fn_fastlz1_compress (c1B 10) k e m) := by
  obtain ⟨hinv, hguard, hr, hlt, hd, h0, h1, h2, hB, hL⟩ := hP
  show WpA c Q N E0 (.State fn_fastlz1_compress
    (.Ssequence compExtIf (c1B 11)) k e m)
  refine wpA_det det_seq ?_
  refine comp_extIf (Or.inl rfl) P hB hL (Or.inl rfl) hguard (by omega)
    (by omega) rfl fun m hB hL => ?_
  refine wpA_det det_skip_seq ?_
  by_cases hd0 : s.ip - r - 1 = 0
  · rw [ite_eq_left hd0] at hL
    have hrun : s.ip - r = 1 := by omega
    have hbounds := extendRun1_bounds (input := x.input) (n := x.input.length)
      (a := s.ip) (r := r) hguard hrun
    have hstep := step1_match_run (n := x.input.length) hr hlt hd h0 h1 h2 hrun
    exact hexit m _ ⟨hinv, hguard, hlt, hd, hbounds.1, hbounds.2, hstep, hB, hL⟩
  · rw [ite_eq_right hd0] at hL
    have hnon : s.ip - r ≠ 1 := by omega
    have hbounds := extendMatch1_bounds (input := x.input) (n := x.input.length)
      (a := s.ip) (r := r) hguard
    have hstep := step1_match_nonrun (n := x.input.length) hr hlt hd h0 h1 h2 hnon
    exact hexit m _ ⟨hinv, hguard, hlt, hd, hbounds.1, hbounds.2, hstep, hB, hL⟩
end SafeCompCert.CsemDirect.FastLZ
