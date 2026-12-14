import SafeCompCert.CsemDirect.FastLZ.WrapSpec

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP
open SafeCompCert.FastLZRef SafeCompCert.FastLZ.RefApi
open SafeCompCert.Testing.FastLZSrc (fn_fastlz_compress T1)

set_option maxRecDepth 100000

private theorem wrapCompress_entryVals (a b : Val) (z : Int) :
    entryVals fn_fastlz_compress [a, .Vint (Wrd.repr 32 z), b]
      = [some (Val.loadResult .Mptr a), some (.Vint (Wrd.repr 32 z)),
         some (Val.loadResult .Mptr b)] := rfl

theorem fastlz_compress_ok_lib (S : ExtSpec) (hS : LocalStore.ExtHides S)
    {q : CsyntaxProgram} (hq : LocalStore.checkProgram q = true)
    (h1 : AnyClient.LibCallee q "fastlz1_compress" fdC_fastlz1_compress)
    (h2 : AnyClient.LibCallee q "fastlz2_compress" fdC_fastlz2_compress)
    (hok1 : Transport.SpecOK S q fdC_fastlz1_compress
      (compress1Spec.full (globalenvC q) fdC_fastlz1_compress))
    (hok2 : Transport.SpecOK S q fdC_fastlz2_compress
      (compress2Spec.full (globalenvC q) fdC_fastlz2_compress)) :
    Transport.SpecOK S q fdC_fastlz_compress
      (wrapCompressSpec.full (globalenvC q) fdC_fastlz_compress) := by
  refine AnyClient.specOK_client (hS := hS) (hp := hq) ?_
  dsimp only [wrapCompressSpec]
  obtain ⟨b1, hsym1, hptr1⟩ := h1
  rw [name_fastlz1_compress] at hsym1
  have hfun1 := AnyClient.findFunct_of_ptr hptr1
  obtain ⟨b2, hsym2, hptr2⟩ := h2
  rw [name_fastlz2_compress] at hsym2
  have hfun2 := AnyClient.findFunct_of_ptr hptr2
  intro m₀ args x hp hflat n
  have hlenI := hp.buffers.len_int
  have hbi : x.bi < m₀.nextblock :=
    wrap_block_lt (o := x.oi) hflat (by rw [hp.args_eq]; simp)
  have hbo : x.bo < m₀.nextblock :=
    wrap_block_lt (o := x.oo) hflat (by rw [hp.args_eq]; simp)
  obtain rfl := hp.args_eq
  unfold fdC_fastlz_compress
  refine AnyClient.wp_entry_loc_client (f := fn_fastlz_compress)
    entry0_fastlz_compress frame0_fastlz_compress
    (ceAgree_of_declTags_nil declTags_fastlz_compress) rfl hflat.1
    fun e m hL => ?_
  have hpm := wrap_compBufPre_entry (compBufPre_of_compress hp) hL hbi hbo
  csp_steps
  csp_simple
  csp_int
  csp_steps
  ·
    intro h
    simp only [decide_eq_true_eq] at h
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
    exact compressPost_trusted1 (by omega) (compress1Written_eq_or _)
      (compress1Written_length_le_add_two _)
      (wrap_compBufPost_return hbi hbo hL hpk0 hpost hu hu')

  intro h
  simp at h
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
  exact compressPost_trusted2 (by omega) (compress2Written_eq_or _)
    (compress2Written_length_le_add_two _)
    (wrap_compBufPost_return hbi hbo hL hpk0 hpost hu hu')

theorem fastlz_compress_zero_ok_lib (S : ExtSpec) (hS : LocalStore.ExtHides S)
    {q : CsyntaxProgram} (hq : LocalStore.checkProgram q = true)
    (h1 : AnyClient.LibCallee q "fastlz1_compress" fdC_fastlz1_compress)
    (hok1 : Transport.SpecOK S q fdC_fastlz1_compress
      (compress1Spec.full (globalenvC q) fdC_fastlz1_compress)) :
    Transport.SpecOK S q fdC_fastlz_compress
      (wrapCompressZeroSpec.full (globalenvC q) fdC_fastlz_compress) := by
  refine AnyClient.specOK_client (hS := hS) (hp := hq) ?_
  dsimp only [wrapCompressZeroSpec]
  obtain ⟨b1, hsym1, hptr1⟩ := h1
  rw [name_fastlz1_compress] at hsym1
  have hfun1 := AnyClient.findFunct_of_ptr hptr1
  intro m₀ args x hp hflat n
  obtain ⟨hlo, hhi⟩ := hp.length_int
  have hnp := hp.length_zero
  obtain rfl := hp.args_eq
  unfold fdC_fastlz_compress
  refine AnyClient.wp_entry_loc_client (f := fn_fastlz_compress)
    entry0_fastlz_compress frame0_fastlz_compress
    (ceAgree_of_declTags_nil declTags_fastlz_compress) rfl hflat.1
    fun e m hL => ?_
  rw [wrapCompress_entryVals, wrap_pointerArg_loadResult hp.input_ptr,
    wrap_pointerArg_loadResult hp.output_ptr] at hL
  csp_steps
  csp_simple
  csp_int
  csp_steps
  · intro _
    csp_steps
    have hc1 : semCast x.input T1 T1 m = some x.input :=
      wrap_pointerArg_semCast hp.input_ptr
    have hc2 : semCast x.output T1 T1 m = some x.output :=
      wrap_pointerArg_semCast hp.output_ptr
    csp_call hok1
    refine ⟨.inr (.inl x), wrap_compZeroPre_any (compZeroPre_of_compress hp), ?_⟩
    rintro t₁ v m' hpost -
    have hpost : ZeroPost m t₁ v m' := hpost
    obtain rfl := hpost.trace
    obtain rfl := hpost.ret
    have hL := wrap_loc_zero hL hpost.frame
    csp_ret
    intro m'' hu _
    exact zeroPost_trusted (wrap_zeroPost_return hpost hu)
  intro h
  simp at h
  omega

theorem fastlz_compress_negative_ok_lib (S : ExtSpec) (hS : LocalStore.ExtHides S)
    {q : CsyntaxProgram} (hq : LocalStore.checkProgram q = true)
    (h1 : AnyClient.LibCallee q "fastlz1_compress" fdC_fastlz1_compress)
    (hok1 : Transport.SpecOK S q fdC_fastlz1_compress
      (compress1Spec.full (globalenvC q) fdC_fastlz1_compress)) :
    Transport.SpecOK S q fdC_fastlz_compress
      (wrapCompressNegativeSpec.full (globalenvC q) fdC_fastlz_compress) := by
  refine AnyClient.specOK_client (hS := hS) (hp := hq) ?_
  dsimp only [wrapCompressNegativeSpec]
  obtain ⟨b1, hsym1, hptr1⟩ := h1
  rw [name_fastlz1_compress] at hsym1
  have hfun1 := AnyClient.findFunct_of_ptr hptr1
  intro m₀ args x hp hflat n
  obtain ⟨hlo, hhi⟩ := hp.length_int
  have hnp := hp.length_neg
  have hbo : x.bo < m₀.nextblock :=
    wrap_block_lt (o := x.oo) hflat (by rw [hp.args_eq]; simp)
  obtain rfl := hp.args_eq
  unfold fdC_fastlz_compress
  refine AnyClient.wp_entry_loc_client (f := fn_fastlz_compress)
    entry0_fastlz_compress frame0_fastlz_compress
    (ceAgree_of_declTags_nil declTags_fastlz_compress) rfl hflat.1
    fun e m hL => ?_
  rw [wrapCompress_entryVals, wrap_pointerArg_loadResult hp.input_ptr] at hL
  have hpm := wrap_compNegativePre_entry (compNegativePre_of_compress hp) hL hbo
  csp_steps
  csp_simple
  csp_int
  csp_steps
  · intro _
    csp_steps
    have hc1 : semCast x.input T1 T1 m = some x.input :=
      wrap_pointerArg_semCast hp.input_ptr
    csp_call hok1
    refine ⟨.inr (.inr x), hpm, ?_⟩
    rintro t₁ v m' hpost -
    have hpost : CompNegativePost x m t₁ v m' := hpost
    obtain rfl := hpost.trace
    obtain rfl := hpost.ret
    have hpk0 := pk_of_loc_false hL
    have hL := wrap_loc_range hL hpost.frame hbo
    csp_ret
    intro m'' hu hu'
    exact negativePost_trusted
      (wrap_compNegativePost_return hbo hL hpk0 hpost hu hu')
  intro h
  simp at h
  omega

end SafeCompCert.CsemDirect.FastLZ
