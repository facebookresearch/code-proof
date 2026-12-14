import SafeCompCert.CsemDirect.FastLZ.Dec1Inv

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP
open SafeCompCert.FastLZRef SafeCompCert.FastLZDec
open SafeCompCert.Testing.FastLZSrc (fn_fastlz1_decompress)

set_option maxRecDepth 100000

theorem dec1_match (S : ExtSpec) (hS : LocalStore.ExtHides S) {q : CsyntaxProgram}
    (hq : LocalStore.checkProgram q = true)
    (h_mv : AnyClient.LibCallee q "fastlz_memmove" fdC_fastlz_memmove)
    (hok_mv : Transport.SpecOK S q fdC_fastlz_memmove
      (memmoveSpec.full (globalenvC q) fdC_fastlz_memmove))
    {e : CEnv} {m₀ : Mem} {args : List Val} {x : DecX} (hp : DecPre m₀ args x)
    (hbi : x.bi < m₀.nextblock) (hbo : x.bo < m₀.nextblock)
    {f ctrl L0 ip1 : Nat} {s : DState} {m : Mem} {k : Cont} {n : Nat} (hk : callCont k = .Kstop)
    (hP : Dec1MatchPre (AnyClient.Ctx.ofClient S hS q hq).ge e m₀ x f ctrl L0 ip1 s m)
    (hnormal : ∀ (m : Mem) (s' : DState),
      Dec1Done (AnyClient.Ctx.ofClient S hS q hq).ge e m₀ x f ctrl s s' m →
      Wp (AnyClient.Ctx.ofClient S hS q hq)
        (fun t v m' => DecPost (decompress1 x.input x.maxout) x m₀ t v m') n E0
        (.State fn_fastlz1_decompress .Sskip k e m)) :
    Wp (AnyClient.Ctx.ofClient S hS q hq)
      (fun t v m' => DecPost (decompress1 x.input x.maxout) x m₀ t v m') n E0
      (.State fn_fastlz1_decompress dec1MatchCommon k e m) := by
  obtain ⟨b_mv, hsym_mv, hptr_mv⟩ := h_mv
  rw [name_fastlz_memmove] at hsym_mv
  have hfun_mv := AnyClient.findFunct_of_ptr hptr_mv
  obtain ⟨hres, hfuel, hctrl, hL0, hip1, hout, htok, hB, hL⟩ := hP
  have hlen := hp.len_ge
  have hlenI := hp.len_int
  have hmaxI := hp.maxout_int
  have hnwI := hp.nowrap_in
  have hnwO := hp.nowrap_out
  have hb : byteAt x.input ip1 < 256 := byteAt_lt_256 hp.input_in.bytes _
  unfold dec1MatchCommon dec1LoopBody
  conv => arg 5; arg 2; unfold fn_fastlz1_decompress; dsimp only

  csp_steps
  have hw1 := hB.input_in.weakValid (i := ip1) (by omega) (by omega)
  have hw2 := hB.input_in.weakValid (i := x.input.length) (by omega) (by omega)
  csp_simple
  csp_int
  csp_steps
  · dec_bound_fail dec1_post_none hbi hbo hB hL hres (by rw [htok, ite_eq_right (by omega)])
  intro h
  simp at h
  rw [ite_eq_left h] at htok
  csp_steps
  have hl := hB.load_input hnwI (i := ip1) h
  csp_set'
  csp_int
  dec_store m hL hB hbi hbo
  csp_steps
  csp_incr'
  dec_store m hL hB hbi hbo
  csp_steps
  csp_assignop'
  csp_int
  dec_store m hL hB hbi hbo
  dec1_vs at hL
  csp_steps
  rw [show ((L0 : Int) + 3) = ((L0 + 3 : Nat) : Int) from by omega,
    show ((ctrl : Int) % 32 * 256) = (((ctrl % 32) * 256 : Nat) : Int) from by omega,
    show Val.loadResult MemoryChunk.Mint8unsigned
        (.Vint (Wrd.repr 32 (byteAt x.input ip1)))
      = .Vint (Wrd.repr 32 (byteAt x.input ip1)) from loadResult_u8 hb] at hL

  csp_simple
  csp_int
  csp_steps
  · dec_bound_fail dec1_post_none hbi hbo hB hL hres
      (by rw [htok, decodedMatch_eq_none]; omega)
  intro hfit
  simp at hfit
  csp_steps
  csp_set'
  csp_int
  dec_store m hL hB hbi hbo
  dec1_vs at hL
  rw [show (((ctrl % 32) * 256 + byteAt x.input ip1 : Nat) : Int) + 1
      = (((ctrl % 32) * 256 + 1 + byteAt x.input ip1 : Nat) : Int) from by omega] at hL
  csp_steps

  csp_simple
  csp_int
  csp_steps
  · dec_bound_fail dec1_post_none hbi hbo hB hL hres
      (by rw [htok, decodedMatch_eq_none]; omega)
  intro hdist
  simp at hdist
  csp_steps
  csp_set'
  dec_store m hL hB hbi hbo
  dec1_vs at hL
  csp_steps
  csp_call hok_mv
  refine ⟨⟨x.bo, x.oo, s.out,
      s.out.length - ((ctrl % 32) * 256 + 1 + byteAt x.input ip1), L0 + 3, x.maxout⟩,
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
    (b := x.bo) (o := x.oo) (i := s.out.length) (n := L0 + 3)
    (a := noattr) (a' := noattr) (ai := noattr) (by omega)
  csp_assignop'
  dec_store m hL hB hbi hbo
  dec1_vs at hL
  rw [← copyMatch_length] at hL
  have hL := (((((hL.forget 9).forget 10).forget 11).forget 12).forget 13).forget 14
  dec1_vs at hL
  csp_steps
  refine hnormal m
    { ip := ip1 + 1,
      out := copyMatch s.out (s.out.length - ((ctrl % 32) * 256 + 1 + byteAt x.input ip1))
        (L0 + 3) }
    ⟨hres, hfuel, ?_, hB, hL⟩
  rw [htok, decodedMatch_eq_some]
  exact ⟨⟨by omega, by omega⟩, rfl⟩

end SafeCompCert.CsemDirect.FastLZ
