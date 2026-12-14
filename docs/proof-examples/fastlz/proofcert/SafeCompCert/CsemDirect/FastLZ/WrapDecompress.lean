import SafeCompCert.CsemDirect.FastLZ.WrapSpec

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP
open SafeCompCert.FastLZRef SafeCompCert.FastLZDec
open SafeCompCert.Testing.FastLZSrc (fn_fastlz_decompress)

set_option maxRecDepth 100000

theorem fastlz_decompress_ok_lib (S : ExtSpec) (hS : LocalStore.ExtHides S)
    {q : CsyntaxProgram} (hq : LocalStore.checkProgram q = true)
    (h1 : AnyClient.LibCallee q "fastlz1_decompress" fdC_fastlz1_decompress)
    (h2 : AnyClient.LibCallee q "fastlz2_decompress" fdC_fastlz2_decompress)
    (hok1 : Transport.SpecOK S q fdC_fastlz1_decompress
      (decompress1Spec.full (globalenvC q) fdC_fastlz1_decompress))
    (hok2 : Transport.SpecOK S q fdC_fastlz2_decompress
      (decompress2Spec.full (globalenvC q) fdC_fastlz2_decompress)) :
    Transport.SpecOK S q fdC_fastlz_decompress
      (wrapDecompressSpec.full (globalenvC q) fdC_fastlz_decompress) := by
  refine AnyClient.specOK_client (hS := hS) (hp := hq) ?_
  dsimp only [wrapDecompressSpec]
  obtain ⟨b1, hsym1, hptr1⟩ := h1
  rw [name_fastlz1_decompress] at hsym1
  have hfun1 := AnyClient.findFunct_of_ptr hptr1
  obtain ⟨b2, hsym2, hptr2⟩ := h2
  rw [name_fastlz2_decompress] at hsym2
  have hfun2 := AnyClient.findFunct_of_ptr hptr2
  intro m₀ args x hp hflat n
  have hlen := hp.len_ge
  have hlenI := hp.len_int
  have hmaxI := hp.maxout_int
  have hbi : x.bi < m₀.nextblock :=
    wrap_block_lt (o := x.oi) hflat (by rw [hp.args_eq]; simp)
  have hbo : x.bo < m₀.nextblock :=
    wrap_block_lt (o := x.oo) hflat (by rw [hp.args_eq]; simp)
  obtain rfl := hp.args_eq
  unfold fdC_fastlz_decompress
  refine AnyClient.wp_entry_loc_client (f := fn_fastlz_decompress)
    entry0_fastlz_decompress frame0_fastlz_decompress
    (ceAgree_of_declTags_nil declTags_fastlz_decompress) rfl hflat.1
    fun e m hL => ?_
  have hp0 := decPre_of_trusted hp

  csp_steps
  csp_seqor
  csp_int
  rw [ite_eq_right (by simp only [decide_eq_true_eq]; omega)]
  csp_paren
  csp_int
  csp_steps
  · intro h
    simp only [decide_eq_true_eq] at h
    omega
  intro _
  csp_steps

  have hb : byteAt x.input 0 < 256 := byteAt_lt_256 hp0.input_in.bytes 0
  have hl : Mem.loadv .Mint8unsigned m (.Vptr x.bi x.oi)
      = some (u8v (byteAt x.input 0)) := by
    rw [byteAt_eq_getElem (by omega)]
    exact (hp0.input_in.loc hL hbi (fun _ _ _ h => h)).loadv (by simp) (by omega)
  csp_set'
  csp_int
  intro m hL _
  have hpm := wrap_decPre_entry hp0 hL hbi hbo
  csp_steps
  csp_simple
  csp_int
  csp_steps
  ·
    intro h
    simp at h
    csp_steps
    csp_call hok1
    refine ⟨x, hpm, ?_⟩
    rintro t₁ v m' hpost -
    have hpost : DecPost (decompress1 x.input x.maxout) x m t₁ v m' := hpost
    obtain rfl := hpost.trace
    obtain rfl := hpost.ret
    have hpk0 := pk_of_loc_false hL
    have hL := wrap_loc_range hL hpost.frame hbo
    csp_ret
    intro m'' hu hu'
    exact decompress1Post_trusted (by omega) (by omega)
      (wrap_decPost_return hbi hbo hL hpk0 hpost hu hu')
  intro h1
  simp at h1
  csp_steps
  csp_simple
  csp_int
  csp_steps
  ·
    intro h
    simp at h
    csp_steps
    csp_call hok2
    refine ⟨x, hpm, ?_⟩
    rintro t₁ v m' hpost -
    have hpost : DecPost (decompress2 x.input x.maxout) x m t₁ v m' := hpost
    obtain rfl := hpost.trace
    obtain rfl := hpost.ret
    have hpk0 := pk_of_loc_false hL
    have hL := wrap_loc_range hL hpost.frame hbo
    csp_ret
    intro m'' hu hu'
    exact decompress2Post_trusted (by omega) (by omega)
      (wrap_decPost_return hbi hbo hL hpk0 hpost hu hu')

  intro h2
  simp at h2
  csp_steps
  csp_ret
  intro m' hu hu'
  unfold Testing.FastLZSpec.DecompressPostC
  rw [decompress_unknown (by omega) (by omega) (by omega)]
  exact ⟨rfl, rfl, NBytesIn.nil.bytesAt, by simp, .inl rfl,
    (wrap_nBytesIn_unchanged (hp0.input_in.loc hL hbi (fun _ _ _ h => h)) hbi
      (wrap_validBlock hL hbi) hu').bytesAt,
    modifies_mono ⟨hu⟩ (fun _ _ h => h.elim), old_of_modifies_false ⟨hu⟩,
    writableBytes_iff_spec.1 (writable_unchanged_entry
      (writable_loc hp0.output_wr hL hbo (fun _ _ _ h => h)) hu'
      (wrap_validBlock hL hbo) hbo)⟩

theorem fastlz_decompress_rejected_ok_lib (S : ExtSpec)
    (hS : LocalStore.ExtHides S) {q : CsyntaxProgram}
    (hq : LocalStore.checkProgram q = true) :
    Transport.SpecOK S q fdC_fastlz_decompress
      (wrapDecompressRejectedSpec.full (globalenvC q) fdC_fastlz_decompress) := by
  refine AnyClient.specOK_client (hS := hS) (hp := hq) ?_
  dsimp only [wrapDecompressRejectedSpec]
  intro m₀ args x hp hflat n
  obtain ⟨hlo, hhi⟩ := hp.length_int
  obtain ⟨hmlo, hmhi⟩ := hp.maxout_int
  have hr := hp.rejected
  obtain rfl := hp.args_eq
  unfold fdC_fastlz_decompress
  refine AnyClient.wp_entry_loc_client (f := fn_fastlz_decompress)
    entry0_fastlz_decompress frame0_fastlz_decompress
    (ceAgree_of_declTags_nil declTags_fastlz_decompress) rfl hflat.1
    fun e m hL => ?_
  csp_steps
  csp_seqor
  csp_int
  by_cases h : x.length < 2
  ·
    rw [ite_eq_left (by simp [h])]
    csp_steps
    csp_ret
    intro m' hu _
    exact ⟨rfl, rfl, ⟨hu⟩, old_of_modifies_false ⟨hu⟩⟩
  · rw [ite_eq_right (by simp [h])]
    csp_paren
    csp_int
    csp_steps
    · intro _
      csp_steps
      csp_ret
      intro m' hu _
      exact ⟨rfl, rfl, ⟨hu⟩, old_of_modifies_false ⟨hu⟩⟩
    intro h2
    simp at h2
    rcases hr with hr | hr <;> omega

end SafeCompCert.CsemDirect.FastLZ
