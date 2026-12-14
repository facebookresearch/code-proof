import SafeCompCert.CsemDirect.FastLZ.InternalWP
import SafeCompCert.CsemDirect.FastLZ.WrapSpec

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP
open SafeCompCert.Testing.FastLZSrc
  (fn_fastlz1_decompress fn_fastlz2_decompress T1 T15)

set_option maxRecDepth 100000

macro "dec_rejected_guard" hS:ident hq:ident fd:ident fn:ident
    entry:ident frame:ident decl:ident : tactic => `(tactic| (
  refine AnyClient.specOK_client (hS := $hS) (hp := $hq) ?_
  dsimp only [internalDecompressRejectedSpec]
  intro m₀ args x hp hflat n
  obtain ⟨hlo, hhi⟩ := hp.length_int
  obtain ⟨hmlo, hmhi⟩ := hp.maxout_int
  have hr := hp.rejected
  rw [hp.args_eq]
  unfold $fd
  refine AnyClient.wp_entry_loc_client (f := $fn) $entry $frame
    (ceAgree_of_declTags_nil $decl) rfl hflat.1 fun e m hL => ?_
  rw [show WP.entryVals $fn
        [x.input, .Vint (Wrd.repr 32 x.length), x.output,
          .Vint (Wrd.repr 32 x.maxout)] =
        [some (Val.loadResult .Mptr x.input),
          some (.Vint (Wrd.repr 32 x.length)),
          some (Val.loadResult .Mptr x.output),
          some (.Vint (Wrd.repr 32 x.maxout)),
          none, none, none, none, none, none, none, none, none, none, none]
        from rfl,
    wrap_pointerArg_loadResult hp.input_ptr,
    wrap_pointerArg_loadResult hp.output_ptr] at hL
  csp_steps
  have hc1 : semCast x.input T1 T15 m = some x.input :=
    wrap_pointerArg_semCast hp.input_ptr
  have hc2 : semCast x.input T15 T15 m = some x.input :=
    wrap_pointerArg_semCast hp.input_ptr
  csp_set
  intro m hL
  rw [wrap_pointerArg_loadResult hp.input_ptr] at hL
  clear hc1 hc2
  csp_steps
  have hc1 : semCast x.output T1 T15 m = some x.output :=
    wrap_pointerArg_semCast hp.output_ptr
  have hc2 : semCast x.output T15 T15 m = some x.output :=
    wrap_pointerArg_semCast hp.output_ptr
  csp_set
  intro m hL
  rw [wrap_pointerArg_loadResult hp.output_ptr] at hL
  clear hc1 hc2
  csp_steps
  csp_seqor
  csp_int
  by_cases h : x.length < 2
  · rw [ite_eq_left (by simp [h])]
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
    rcases hr with hr | hr <;> omega))

theorem fastlz1_decompress_rejected_ok_lib (S : ExtSpec)
    (hS : LocalStore.ExtHides S) {q : CsyntaxProgram}
    (hq : LocalStore.checkProgram q = true) :
    Transport.SpecOK S q fdC_fastlz1_decompress
      (internalDecompressRejectedSpec.full (globalenvC q)
        fdC_fastlz1_decompress) := by
  dec_rejected_guard hS hq fdC_fastlz1_decompress fn_fastlz1_decompress
    entry0_fastlz1_decompress frame0_fastlz1_decompress
    declTags_fastlz1_decompress

theorem fastlz2_decompress_rejected_ok_lib (S : ExtSpec)
    (hS : LocalStore.ExtHides S) {q : CsyntaxProgram}
    (hq : LocalStore.checkProgram q = true) :
    Transport.SpecOK S q fdC_fastlz2_decompress
      (internalDecompressRejectedSpec.full (globalenvC q)
        fdC_fastlz2_decompress) := by
  dec_rejected_guard hS hq fdC_fastlz2_decompress fn_fastlz2_decompress
    entry0_fastlz2_decompress frame0_fastlz2_decompress
    declTags_fastlz2_decompress

end SafeCompCert.CsemDirect.FastLZ
