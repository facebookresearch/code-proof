import SafeCompCert.CsemDirect.FastLZ.Dec1Lit
import SafeCompCert.CsemDirect.FastLZ.Dec1Match
import SafeCompCert.CsemDirect.FastLZ.Dec1Tail

namespace SafeCompCert.CsemDirect.FastLZ
open CompCert WP
open SafeCompCert.FastLZRef SafeCompCert.FastLZDec
open SafeCompCert.Testing.FastLZSrc (fn_fastlz1_decompress)
set_option maxRecDepth 100000

theorem fastlz1_decompress_body (S : ExtSpec) (hS : LocalStore.ExtHides S) {q : CsyntaxProgram}
    (hq : LocalStore.checkProgram q = true)
    (h_mv : AnyClient.LibCallee q "fastlz_memmove" fdC_fastlz_memmove)
    (h_cp : AnyClient.LibCallee q "fastlz_memcpy" fdC_fastlz_memcpy)
    (hok_mv : Transport.SpecOK S q fdC_fastlz_memmove
      (memmoveSpec.full (globalenvC q) fdC_fastlz_memmove))
    (hok_cp : Transport.SpecOK S q fdC_fastlz_memcpy
      (memcpySpec.full (globalenvC q) fdC_fastlz_memcpy)) :
    ∀ m args (x : DecX), DecPre m args x →
      Flat (globalenvC q) fdC_fastlz1_decompress m args → ∀ n,
      Wp (AnyClient.Ctx.ofClient S hS q hq)
        (fun t v m' => DecPost (decompress1 x.input x.maxout) x m t v m') n E0
        (.Callstate fdC_fastlz1_decompress args .Kstop m) := by
  intro m₀ args x hp hflat n
  obtain ⟨hbi, hbo⟩ := decPre_blocks_lt hp hflat
  have hlen := hp.len_ge
  have hlenI := hp.len_int
  have hmaxI := hp.maxout_int
  have hnwI := hp.nowrap_in
  obtain rfl := hp.args_eq
  unfold fdC_fastlz1_decompress
  refine AnyClient.wp_entry_loc_client (f := fn_fastlz1_decompress)
    entry0_fastlz1_decompress frame0_fastlz1_decompress
    (ceAgree_of_declTags_nil declTags_fastlz1_decompress) rfl hflat.1
    fun e m hL => ?_
  have hB : DecBufs x m₀ [] m :=
    ⟨hp.input_in.loc hL hbi (fun _ _ _ h => h), NBytesIn.nil,
     writable_loc hp.output_wr hL hbo (fun _ _ _ h => h), pk_of_loc_false hL⟩
  rw [← ptrAt_zero x.bi x.oi, ← ptrAt_zero x.bo x.oo] at hL
  have hL := hL.mono (W' := decFp x 0) (fun _ _ h => h.elim)
  csp_steps
  csp_set'
  dec_store m hL hB hbi hbo
  csp_steps
  csp_set'
  dec_store m hL hB hbi hbo
  csp_steps
  csp_seqor
  csp_int
  rw [ite_eq_right (by simp only [decide_eq_true_eq]; omega)]
  csp_paren
  csp_int
  csp_steps
  · intro h; simp only [decide_eq_true_eq] at h; omega
  intro _
  csp_steps
  csp_set'
  dec_store m hL hB hbi hbo
  csp_steps
  csp_set'
  dec_store m hL hB hbi hbo
  csp_steps
  csp_set'
  dec_store m hL hB hbi hbo
  csp_steps
  have hl := hB.load_input hnwI (i := 0) (by omega)
  csp_set'
  dec_store m hL hB hbi hbo
  csp_steps
  csp_incr'
  dec_store m hL hB hbi hbo
  csp_steps
  have hb0 : byteAt x.input 0 < 256 := byteAt_lt_256 hp.input_in.bytes 0
  csp_assignop'
  csp_int
  dec_store m hL hB hbi hbo
  csp_steps
  rw [show ((byteAt x.input 0 : Int) % 32)
      = ((byteAt x.input 0 % 32 : Nat) : Int) from by omega] at hL
  dec1_vs at hL
  have hL' : Loc (AnyClient.Ctx.ofClient S hS q hq).ge fn_fastlz1_decompress e m₀
      (decFp x ([] : List Nat).length) m
      (decVs x 1 ([] : List Nat).length (byteAt x.input 0 % 32)) := hL
  refine wp_loop (m₀ := m) (Inv := fun t mi => t = E0 ∧ ∃ f ctrl s,
      Dec1State (AnyClient.Ctx.ofClient S hS q hq).ge e m₀ x f ctrl s mi) ?_
    ⟨rfl, x.input.length, byteAt x.input 0 % 32, { ip := 1, out := [] },
     decompress1_of_ne (by omega), by dsimp only; omega, by omega,
     by dsimp only; omega, by simp, hB, hL'⟩
  rintro n ih t m ⟨rfl, f, ctrl, s, hres, hfuel, hctrl, hip, hout, hB, hL⟩
  apply wp_det_later det_while
  csp_steps
  refine wp_val_while rfl ?_ (fun h => by cases h)
  intro _
  csp_steps
  csp_simple
  csp_int
  csp_steps
  · intro h32
    simp only [decide_eq_true_eq] at h32
    have h32 : 32 ≤ ctrl := by omega
    csp_steps
    csp_set'
    csp_int
    dec_store m hL hB hbi hbo
    csp_steps
    csp_set'
    csp_int
    dec_store m hL hB hbi hbo
    rw [show ((ctrl : Int) / 32 - 1) = ((ctrl / 32 - 1 : Nat) : Int) from by omega,
      show ((ctrl : Int) % 32 * 256) = (((ctrl % 32) * 256 : Nat) : Int) from by omega] at hL
    dec1_vs at hL
    csp_steps
    csp_simple
    csp_int
    csp_steps
    · intro h6
      simp only [decide_eq_true_eq] at h6
      have h6 : ctrl / 32 - 1 = 6 := by omega
      csp_steps
      have hw1 := hB.input_in.weakValid (i := s.ip) (by omega) (by omega)
      have hw2 := hB.input_in.weakValid (i := x.input.length - 2) (by omega) (by omega)
      csp_simple
      csp_int
      csp_steps
      · dec_bound_fail dec1_post_none hbi hbo hB hL hres (token1_long_none h6 (by omega))
      intro h
      simp at h
      csp_steps
      have hb : byteAt x.input s.ip < 256 := byteAt_lt_256 hp.input_in.bytes _
      have hl := hB.load_input hnwI (i := s.ip) (by omega)
      csp_assignop'
      csp_int
      dec_store m hL hB hbi hbo
      csp_steps
      csp_incr'
      dec_store m hL hB hbi hbo
      dec1_vs at hL
      csp_step
      csp_step
      change Wp _ _ _ _ (CState.State _ dec1MatchCommon _ _ _)
      rw [h6] at hL
      refine dec1_match S hS hq h_mv hok_mv hp hbi hbo rfl
        ⟨hres, hfuel, hctrl, by omega, by omega, hout, ?_, hB, hL⟩ ?_
      · rw [token1_long h6 (by omega), ite_eq_left (by omega)]
      dec_finish_tail dec1Tail dec1_tail S hS hq hp hbi hbo ih
    intro h6
    simp at h6
    have h6 : ctrl / 32 - 1 ≠ 6 := by omega
    csp_step
    change Wp _ _ _ _ (CState.State _ dec1MatchCommon _ _ _)
    refine dec1_match S hS hq h_mv hok_mv hp hbi hbo rfl
      ⟨hres, hfuel, hctrl, by omega, hip, hout, ?_, hB, hL⟩ ?_
    · by_cases h : s.ip < x.input.length
      · rw [token1_short h32 h6 h, ite_eq_left h]
      · rw [token1_short_none h32 h6 (by omega), ite_eq_right h]
    dec_finish_tail dec1Tail dec1_tail S hS hq hp hbi hbo ih
  intro h32
  simp at h32
  change Wp _ _ _ _ (CState.State _ dec1Literal _ _ _)
  refine dec1_literal S hS hq h_cp hok_cp hp hbi hbo rfl
    ⟨hres, hfuel, hctrl, hip, hout, hB, hL⟩ (by omega) ?_
  dec_finish_tail dec1Tail dec1_tail S hS hq hp hbi hbo ih

theorem fastlz1_decompress_ok_lib (S : ExtSpec) (hS : LocalStore.ExtHides S)
    {q : CsyntaxProgram} (hq : LocalStore.checkProgram q = true)
    (h_mv : AnyClient.LibCallee q "fastlz_memmove" fdC_fastlz_memmove)
    (h_cp : AnyClient.LibCallee q "fastlz_memcpy" fdC_fastlz_memcpy)
    (hok_mv : Transport.SpecOK S q fdC_fastlz_memmove
      (memmoveSpec.full (globalenvC q) fdC_fastlz_memmove))
    (hok_cp : Transport.SpecOK S q fdC_fastlz_memcpy
      (memcpySpec.full (globalenvC q) fdC_fastlz_memcpy)) :
    Transport.SpecOK S q fdC_fastlz1_decompress
      (decompress1Spec.full (globalenvC q) fdC_fastlz1_decompress) :=
  AnyClient.specOK_client (fun m args x hp hf n =>
    fastlz1_decompress_body S hS hq h_mv h_cp hok_mv hok_cp m args x hp hf n)

end SafeCompCert.CsemDirect.FastLZ
