import SafeCompCert.CsemDirect.FastLZ.Dec1Inv

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP
open SafeCompCert.FastLZRef SafeCompCert.FastLZDec
open SafeCompCert.Testing.FastLZSrc (fn_fastlz1_decompress)

set_option maxRecDepth 100000

theorem dec1_literal (S : ExtSpec) (hS : LocalStore.ExtHides S) {q : CsyntaxProgram}
    (hq : LocalStore.checkProgram q = true)
    (h_cp : AnyClient.LibCallee q "fastlz_memcpy" fdC_fastlz_memcpy)
    (hok_cp : Transport.SpecOK S q fdC_fastlz_memcpy
      (memcpySpec.full (globalenvC q) fdC_fastlz_memcpy))
    {e : CEnv} {m₀ : Mem} {args : List Val} {x : DecX} (hp : DecPre m₀ args x)
    (hbi : x.bi < m₀.nextblock) (hbo : x.bo < m₀.nextblock)
    {f ctrl : Nat} {s : DState} {m : Mem} {k : Cont} {n : Nat} (hk : callCont k = .Kstop)
    (hP : Dec1State (AnyClient.Ctx.ofClient S hS q hq).ge e m₀ x f ctrl s m)
    (h32 : ctrl < 32)
    (hnormal : ∀ (m : Mem) (s' : DState),
      Dec1Done (AnyClient.Ctx.ofClient S hS q hq).ge e m₀ x f ctrl s s' m →
      Wp (AnyClient.Ctx.ofClient S hS q hq)
        (fun t v m' => DecPost (decompress1 x.input x.maxout) x m₀ t v m') n E0
        (.State fn_fastlz1_decompress .Sskip k e m)) :
    Wp (AnyClient.Ctx.ofClient S hS q hq)
      (fun t v m' => DecPost (decompress1 x.input x.maxout) x m₀ t v m') n E0
      (.State fn_fastlz1_decompress dec1Literal k e m) := by
  obtain ⟨b_cp, hsym_cp, hptr_cp⟩ := h_cp
  rw [name_fastlz_memcpy] at hsym_cp
  have hfun_cp := AnyClient.findFunct_of_ptr hptr_cp
  obtain ⟨hres, hfuel, hctrl, hip, hout, hB, hL⟩ := hP
  have hlen := hp.len_ge
  have hlenI := hp.len_int
  have hmaxI := hp.maxout_int
  have hnwI := hp.nowrap_in
  have hnwO := hp.nowrap_out
  have htok := token1_literal (input := x.input) (n := x.input.length)
    (maxout := x.maxout) (s := s) h32
  unfold dec1Literal dec1LoopBody
  conv => arg 5; arg 2; unfold fn_fastlz1_decompress; dsimp only
  csp_steps
  csp_incr'
  csp_int
  dec_store m hL hB hbi hbo
  dec1_vs at hL
  rw [show ((ctrl : Int) + 1) = ((ctrl + 1 : Nat) : Int) from by omega] at hL
  csp_steps

  csp_simple
  csp_int
  csp_steps
  · dec_bound_fail dec1_post_none hbi hbo hB hL hres
      (by rw [htok, literalToken_eq_none]; omega)
  intro hfitO
  simp at hfitO
  csp_steps

  csp_simple
  csp_int
  csp_steps
  · dec_bound_fail dec1_post_none hbi hbo hB hL hres
      (by rw [htok, literalToken_eq_none]; omega)
  intro hfitI
  simp at hfitI
  csp_steps
  csp_call hok_cp
  refine ⟨⟨x.bi, x.oi, x.bo, x.oo, (x.input.drop s.ip).take (ctrl + 1), s.out,
      s.ip, ctrl + 1, x.maxout⟩,
    ⟨rfl, hB.input_in.slice _ _, slice_length_of_le (by omega), hB.out_in, hB.wr,
      by dsimp only; exact disjoint_sub_right (disjoint_sub_left hp.disjoint (by omega)) (by omega),
      by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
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
    (b := x.bi) (o := x.oi) (i := s.ip) (n := ctrl + 1)
    (a := noattr) (a' := noattr) (ai := noattr) (by omega)
  csp_assignop'
  dec_store m hL hB hbi hbo
  csp_steps
  have hsem := semAdd_ptrAt_u32_nat
    (ce := (AnyClient.Ctx.ofClient S hS q hq).ge.genvCenv) (m := m)
    (b := x.bo) (o := x.oo) (i := s.out.length) (n := ctrl + 1)
    (a := noattr) (a' := noattr) (ai := noattr) (by omega)
  csp_assignop'
  dec_store m hL hB hbi hbo
  dec1_vs at hL
  rw [show s.out.length + (ctrl + 1)
      = (s.out ++ (x.input.drop s.ip).take (ctrl + 1)).length from by
    rw [List.length_append, slice_length_of_le (by omega)]] at hL
  have hL := (((((hL.forget 9).forget 10).forget 11).forget 12).forget 13).forget 14
  dec1_vs at hL
  csp_steps
  refine hnormal m
    { ip := s.ip + (ctrl + 1), out := s.out ++ (x.input.drop s.ip).take (ctrl + 1) }
    ⟨hres, hfuel, ?_, hB, hL⟩
  rw [htok, literalToken_eq_some]
  exact ⟨⟨by omega, by omega⟩, rfl⟩

end SafeCompCert.CsemDirect.FastLZ
