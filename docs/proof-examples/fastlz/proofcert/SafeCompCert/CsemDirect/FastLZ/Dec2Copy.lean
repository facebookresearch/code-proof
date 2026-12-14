import SafeCompCert.CsemDirect.FastLZ.Dec2Inv

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP
open SafeCompCert.FastLZRef SafeCompCert.FastLZDec
open SafeCompCert.Testing.FastLZSrc (fn_fastlz2_decompress)

set_option maxRecDepth 100000

theorem dec2_copy (S : ExtSpec) (hS : LocalStore.ExtHides S) {q : CsyntaxProgram}
    (hq : LocalStore.checkProgram q = true)
    (h_mv : AnyClient.LibCallee q "fastlz_memmove" fdC_fastlz_memmove)
    (hok_mv : Transport.SpecOK S q fdC_fastlz_memmove
      (memmoveSpec.full (globalenvC q) fdC_fastlz_memmove))
    {e : CEnv} {m₀ : Mem} {args : List Val} {x : DecX} (hp : DecPre m₀ args x)
    (hbi : x.bi < m₀.nextblock) (hbo : x.bo < m₀.nextblock)
    {f ctrl W ip2 dist : Nat} {s : DState} {m : Mem} {k : Cont} {n : Nat}
    (hk : callCont k = .Kstop)
    (hP : Dec2CopyPre (AnyClient.Ctx.ofClient S hS q hq).ge e m₀ x f ctrl W ip2
      dist s m)
    (hnormal : ∀ (m : Mem) (s' : DState),
      Dec2Done (AnyClient.Ctx.ofClient S hS q hq).ge e m₀ x f ctrl s s' m →
      Wp (AnyClient.Ctx.ofClient S hS q hq)
        (fun t v m' => DecPost (decompress2 x.input x.maxout) x m₀ t v m') n E0
        (.State fn_fastlz2_decompress .Sskip k e m)) :
    Wp (AnyClient.Ctx.ofClient S hS q hq)
      (fun t v m' => DecPost (decompress2 x.input x.maxout) x m₀ t v m') n E0
      (.State fn_fastlz2_decompress dec2Copy k e m) := by
  obtain ⟨b_mv, hsym_mv, hptr_mv⟩ := h_mv
  rw [name_fastlz_memmove] at hsym_mv
  have hfun_mv := AnyClient.findFunct_of_ptr hptr_mv
  obtain ⟨hres, hfuel, hW, hout, hdist1, hdist2, htok, hB, hL⟩ := hP
  have hlen := hp.len_ge
  have hlenI := hp.len_int
  have hmaxI := hp.maxout_int
  have hnwO := hp.nowrap_out
  unfold dec2Copy dec2LoopBody
  conv => arg 5; arg 2; unfold fn_fastlz2_decompress; dsimp only
  csp_steps

  csp_simple
  csp_int
  csp_steps
  · dec_bound_fail dec2_post_none hbi hbo hB hL hres
      (by rw [htok, decodedMatch_eq_none]; omega)
  intro hfit
  simp at hfit
  csp_steps

  csp_simple
  csp_int
  csp_steps
  · dec_bound_fail dec2_post_none hbi hbo hB hL hres
      (by rw [htok, decodedMatch_eq_none]; omega)
  intro hdist
  simp at hdist
  csp_steps
  csp_set'
  dec_store m hL hB hbi hbo
  csp_steps
  csp_call hok_mv
  refine ⟨⟨x.bo, x.oo, s.out, s.out.length - dist, W, x.maxout⟩,
    ⟨rfl, hB.out_in, hB.wr, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega, hnwO⟩, ?_⟩
  rintro t₁ v m' hpost -
  obtain ⟨rfl, rfl, hout', hwr', hframe, hpk⟩ := hpost
  dsimp only at hout' hwr' hframe
  have hB := hB.after_copy (validBlock_of_loc hL hbi)
    (disjoint_sub_right hp.disjoint (by omega)) hout' hwr' hframe hpk
  have hL := dec_loc_copy hbo hL hframe
  csp_steps

  have hsem := semAdd_ptrAt_u32_nat
    (ce := (AnyClient.Ctx.ofClient S hS q hq).ge.genvCenv) (m := m')
    (b := x.bo) (o := x.oo) (i := s.out.length) (n := W)
    (a := noattr) (a' := noattr) (ai := noattr) (by omega)
  csp_assignop'
  dec_store m hL hB hbi hbo
  dec2_vs at hL
  rw [← copyMatch_length] at hL
  have hL := (((((hL.forget 9).forget 10).forget 11).forget 12).forget 13).forget 14
  dec2_vs at hL
  csp_steps
  refine hnormal m
    { ip := ip2, out := copyMatch s.out (s.out.length - dist) W }
    ⟨hres, hfuel, ?_, hB, hL⟩
  rw [htok, decodedMatch_eq_some]
  exact ⟨⟨by omega, by omega⟩, rfl⟩

end SafeCompCert.CsemDirect.FastLZ
