import SafeCompCert.CsemDirect.FastLZ.WrapSpec

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP
open SafeCompCert.FastLZRef SafeCompCert.FastLZ.RefApi
open SafeCompCert.Testing.FastLZSrc (fn_fastlz_compress_level)

set_option maxRecDepth 100000

theorem fastlz_compress_level1_ok_lib (S : ExtSpec) (hS : LocalStore.ExtHides S)
    {q : CsyntaxProgram} (hq : LocalStore.checkProgram q = true)
    (h1 : AnyClient.LibCallee q "fastlz1_compress" fdC_fastlz1_compress)
    (hok1 : Transport.SpecOK S q fdC_fastlz1_compress
      (compress1Spec.full (globalenvC q) fdC_fastlz1_compress)) :
    Transport.SpecOK S q fdC_fastlz_compress_level
      (wrapCompressLevel1Spec.full (globalenvC q) fdC_fastlz_compress_level) := by
  refine AnyClient.specOK_client (hS := hS) (hp := hq) ?_
  dsimp only [wrapCompressLevel1Spec]
  obtain ⟨b1, hsym1, hptr1⟩ := h1
  rw [name_fastlz1_compress] at hsym1
  have hfun1 := AnyClient.findFunct_of_ptr hptr1
  intro m₀ args x hp hflat n
  have hbi : x.bi < m₀.nextblock :=
    wrap_block_lt (o := x.oi) hflat (by rw [hp.args_eq]; simp)
  have hbo : x.bo < m₀.nextblock :=
    wrap_block_lt (o := x.oo) hflat (by rw [hp.args_eq]; simp)
  obtain rfl := hp.args_eq
  unfold fdC_fastlz_compress_level
  refine AnyClient.wp_entry_loc_client (f := fn_fastlz_compress_level)
    entry0_fastlz_compress_level frame0_fastlz_compress_level
    (ceAgree_of_declTags_nil declTags_fastlz_compress_level) rfl hflat.1
    fun e m hL => ?_
  have hpm := wrap_compBufPre_entry (compBufPre_of_level hp) hL hbi hbo
  csp_steps
  csp_simple
  csp_int
  csp_steps
  · intro _
    csp_steps
    csp_call hok1
    refine ⟨.inl x, hpm, ?_⟩
    rintro t₁ v m' hpost -
    have hpost : CompBufPost (compress1 x.input) (compress1Written x.input)
        x m t₁ v m' := hpost
    obtain rfl := hpost.trace
    obtain rfl := hpost.ret
    have hpk0 := pk_of_loc_false hL
    have hL := wrap_loc_range hL hpost.frame hbo
    csp_ret
    intro m'' hu hu'
    exact compress1Post_trusted (compress1Written_eq_or _)
      (compress1Written_length_le_add_two _)
      (wrap_compBufPost_return hbi hbo hL hpk0 hpost hu hu')
  intro h
  simp at h

theorem fastlz_compress_level2_ok_lib (S : ExtSpec) (hS : LocalStore.ExtHides S)
    {q : CsyntaxProgram} (hq : LocalStore.checkProgram q = true)
    (h2 : AnyClient.LibCallee q "fastlz2_compress" fdC_fastlz2_compress)
    (hok2 : Transport.SpecOK S q fdC_fastlz2_compress
      (compress2Spec.full (globalenvC q) fdC_fastlz2_compress)) :
    Transport.SpecOK S q fdC_fastlz_compress_level
      (wrapCompressLevel2Spec.full (globalenvC q) fdC_fastlz_compress_level) := by
  refine AnyClient.specOK_client (hS := hS) (hp := hq) ?_
  dsimp only [wrapCompressLevel2Spec]
  obtain ⟨b2, hsym2, hptr2⟩ := h2
  rw [name_fastlz2_compress] at hsym2
  have hfun2 := AnyClient.findFunct_of_ptr hptr2
  intro m₀ args x hp hflat n
  have hbi : x.bi < m₀.nextblock :=
    wrap_block_lt (o := x.oi) hflat (by rw [hp.args_eq]; simp)
  have hbo : x.bo < m₀.nextblock :=
    wrap_block_lt (o := x.oo) hflat (by rw [hp.args_eq]; simp)
  obtain rfl := hp.args_eq
  unfold fdC_fastlz_compress_level
  refine AnyClient.wp_entry_loc_client (f := fn_fastlz_compress_level)
    entry0_fastlz_compress_level frame0_fastlz_compress_level
    (ceAgree_of_declTags_nil declTags_fastlz_compress_level) rfl hflat.1
    fun e m hL => ?_
  have hpm := wrap_compBufPre_entry (compBufPre_of_level hp) hL hbi hbo
  csp_steps
  csp_simple
  csp_int
  csp_steps
  · intro h
    simp at h
  intro _
  csp_steps
  csp_simple
  csp_int
  csp_steps
  · intro _
    csp_steps
    csp_call hok2
    refine ⟨.inl x, hpm, ?_⟩
    rintro t₁ v m' hpost -
    have hpost : CompBufPost (compress2 x.input) (compress2Written x.input)
        x m t₁ v m' := hpost
    obtain rfl := hpost.trace
    obtain rfl := hpost.ret
    have hpk0 := pk_of_loc_false hL
    have hL := wrap_loc_range hL hpost.frame hbo
    csp_ret
    intro m'' hu hu'
    exact compress2Post_trusted (compress2Written_eq_or _)
      (compress2Written_length_le_add_two _)
      (wrap_compBufPost_return hbi hbo hL hpk0 hpost hu hu')
  intro h
  simp at h

theorem fastlz_compress_level_invalid_ok_lib (S : ExtSpec)
    (hS : LocalStore.ExtHides S) {q : CsyntaxProgram}
    (hq : LocalStore.checkProgram q = true) :
    Transport.SpecOK S q fdC_fastlz_compress_level
      (wrapInvalidLevelSpec.full (globalenvC q) fdC_fastlz_compress_level) := by
  refine AnyClient.specOK_client (hS := hS) (hp := hq) ?_
  dsimp only [wrapInvalidLevelSpec]
  intro m₀ args x hp hflat n
  obtain ⟨hlo, hhi⟩ := hp.level_int
  obtain ⟨h1, h2⟩ := hp.level_invalid
  obtain rfl := hp.args_eq
  unfold fdC_fastlz_compress_level
  refine AnyClient.wp_entry_loc_client (f := fn_fastlz_compress_level)
    entry0_fastlz_compress_level frame0_fastlz_compress_level
    (ceAgree_of_declTags_nil declTags_fastlz_compress_level) rfl hflat.1
    fun e m hL => ?_
  csp_steps
  csp_simple
  csp_int
  csp_steps
  · intro h
    simp at h
    exact absurd h h1
  intro _
  csp_steps
  csp_simple
  csp_int
  csp_steps
  · intro h
    simp at h
    exact absurd h h2
  intro _
  csp_steps
  csp_ret
  intro m' hu _
  exact ⟨rfl, rfl, ⟨hu⟩, old_of_modifies_false ⟨hu⟩⟩

end SafeCompCert.CsemDirect.FastLZ
