import SafeCompCert.CsemDirect.FastLZ.WrapSpec

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP
open SafeCompCert.Testing.FastLZSrc (fn_fastlz_compress_level T1)

set_option maxRecDepth 100000

private theorem wrapLevel_entryVals (a b : Val) (w z : Int) :
    entryVals fn_fastlz_compress_level
        [.Vint (Wrd.repr 32 w), a, .Vint (Wrd.repr 32 z), b]
      = [some (.Vint (Wrd.repr 32 w)), some (Val.loadResult .Mptr a),
         some (.Vint (Wrd.repr 32 z)), some (Val.loadResult .Mptr b)] := rfl

theorem fastlz_compress_level1_zero_ok_lib (S : ExtSpec)
    (hS : LocalStore.ExtHides S) {q : CsyntaxProgram}
    (hq : LocalStore.checkProgram q = true)
    (h1 : AnyClient.LibCallee q "fastlz1_compress" fdC_fastlz1_compress)
    (hok1 : Transport.SpecOK S q fdC_fastlz1_compress
      (compress1Spec.full (globalenvC q) fdC_fastlz1_compress)) :
    Transport.SpecOK S q fdC_fastlz_compress_level
      (wrapCompressLevel1ZeroSpec.full (globalenvC q)
        fdC_fastlz_compress_level) := by
  refine AnyClient.specOK_client (hS := hS) (hp := hq) ?_
  dsimp only [wrapCompressLevel1ZeroSpec]
  obtain ⟨b1, hsym1, hptr1⟩ := h1
  rw [name_fastlz1_compress] at hsym1
  have hfun1 := AnyClient.findFunct_of_ptr hptr1
  intro m₀ args x hp hflat n
  obtain rfl := hp.args_eq
  unfold fdC_fastlz_compress_level
  refine AnyClient.wp_entry_loc_client (f := fn_fastlz_compress_level)
    entry0_fastlz_compress_level frame0_fastlz_compress_level
    (ceAgree_of_declTags_nil declTags_fastlz_compress_level) rfl hflat.1
    fun e m hL => ?_
  rw [wrapLevel_entryVals, wrap_pointerArg_loadResult hp.input_ptr,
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
    refine ⟨.inr (.inl x), wrap_compZeroPre_any (compZeroPre_of_level hp), ?_⟩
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

theorem fastlz_compress_level2_zero_ok_lib (S : ExtSpec)
    (hS : LocalStore.ExtHides S) {q : CsyntaxProgram}
    (hq : LocalStore.checkProgram q = true)
    (h2 : AnyClient.LibCallee q "fastlz2_compress" fdC_fastlz2_compress)
    (hok2 : Transport.SpecOK S q fdC_fastlz2_compress
      (compress2Spec.full (globalenvC q) fdC_fastlz2_compress)) :
    Transport.SpecOK S q fdC_fastlz_compress_level
      (wrapCompressLevel2ZeroSpec.full (globalenvC q)
        fdC_fastlz_compress_level) := by
  refine AnyClient.specOK_client (hS := hS) (hp := hq) ?_
  dsimp only [wrapCompressLevel2ZeroSpec]
  obtain ⟨b2, hsym2, hptr2⟩ := h2
  rw [name_fastlz2_compress] at hsym2
  have hfun2 := AnyClient.findFunct_of_ptr hptr2
  intro m₀ args x hp hflat n
  obtain rfl := hp.args_eq
  unfold fdC_fastlz_compress_level
  refine AnyClient.wp_entry_loc_client (f := fn_fastlz_compress_level)
    entry0_fastlz_compress_level frame0_fastlz_compress_level
    (ceAgree_of_declTags_nil declTags_fastlz_compress_level) rfl hflat.1
    fun e m hL => ?_
  rw [wrapLevel_entryVals, wrap_pointerArg_loadResult hp.input_ptr,
    wrap_pointerArg_loadResult hp.output_ptr] at hL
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
    have hc1 : semCast x.input T1 T1 m = some x.input :=
      wrap_pointerArg_semCast hp.input_ptr
    have hc2 : semCast x.output T1 T1 m = some x.output :=
      wrap_pointerArg_semCast hp.output_ptr
    csp_call hok2
    refine ⟨.inr (.inl x), wrap_compZeroPre_any (compZeroPre_of_level hp), ?_⟩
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

theorem fastlz_compress_level1_negative_ok_lib (S : ExtSpec)
    (hS : LocalStore.ExtHides S) {q : CsyntaxProgram}
    (hq : LocalStore.checkProgram q = true)
    (h1 : AnyClient.LibCallee q "fastlz1_compress" fdC_fastlz1_compress)
    (hok1 : Transport.SpecOK S q fdC_fastlz1_compress
      (compress1Spec.full (globalenvC q) fdC_fastlz1_compress)) :
    Transport.SpecOK S q fdC_fastlz_compress_level
      (wrapCompressLevel1NegativeSpec.full (globalenvC q)
        fdC_fastlz_compress_level) := by
  refine AnyClient.specOK_client (hS := hS) (hp := hq) ?_
  dsimp only [wrapCompressLevel1NegativeSpec]
  obtain ⟨b1, hsym1, hptr1⟩ := h1
  rw [name_fastlz1_compress] at hsym1
  have hfun1 := AnyClient.findFunct_of_ptr hptr1
  intro m₀ args x hp hflat n
  have hbo : x.bo < m₀.nextblock :=
    wrap_block_lt (o := x.oo) hflat (by rw [hp.args_eq]; simp)
  obtain rfl := hp.args_eq
  unfold fdC_fastlz_compress_level
  refine AnyClient.wp_entry_loc_client (f := fn_fastlz_compress_level)
    entry0_fastlz_compress_level frame0_fastlz_compress_level
    (ceAgree_of_declTags_nil declTags_fastlz_compress_level) rfl hflat.1
    fun e m hL => ?_
  rw [wrapLevel_entryVals, wrap_pointerArg_loadResult hp.input_ptr] at hL
  have hpm := wrap_compNegativePre_entry (compNegativePre_of_level hp) hL hbo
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

theorem fastlz_compress_level2_negative_ok_lib (S : ExtSpec)
    (hS : LocalStore.ExtHides S) {q : CsyntaxProgram}
    (hq : LocalStore.checkProgram q = true)
    (h2 : AnyClient.LibCallee q "fastlz2_compress" fdC_fastlz2_compress)
    (hok2 : Transport.SpecOK S q fdC_fastlz2_compress
      (compress2Spec.full (globalenvC q) fdC_fastlz2_compress)) :
    Transport.SpecOK S q fdC_fastlz_compress_level
      (wrapCompressLevel2NegativeSpec.full (globalenvC q)
        fdC_fastlz_compress_level) := by
  refine AnyClient.specOK_client (hS := hS) (hp := hq) ?_
  dsimp only [wrapCompressLevel2NegativeSpec]
  obtain ⟨b2, hsym2, hptr2⟩ := h2
  rw [name_fastlz2_compress] at hsym2
  have hfun2 := AnyClient.findFunct_of_ptr hptr2
  intro m₀ args x hp hflat n
  have hbo : x.bo < m₀.nextblock :=
    wrap_block_lt (o := x.oo) hflat (by rw [hp.args_eq]; simp)
  obtain rfl := hp.args_eq
  unfold fdC_fastlz_compress_level
  refine AnyClient.wp_entry_loc_client (f := fn_fastlz_compress_level)
    entry0_fastlz_compress_level frame0_fastlz_compress_level
    (ceAgree_of_declTags_nil declTags_fastlz_compress_level) rfl hflat.1
    fun e m hL => ?_
  rw [wrapLevel_entryVals, wrap_pointerArg_loadResult hp.input_ptr] at hL
  have hpm := wrap_compNegativePre_entry (compNegativePre_of_level hp) hL hbo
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
    have hc1 : semCast x.input T1 T1 m = some x.input :=
      wrap_pointerArg_semCast hp.input_ptr
    csp_call hok2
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

end SafeCompCert.CsemDirect.FastLZ
