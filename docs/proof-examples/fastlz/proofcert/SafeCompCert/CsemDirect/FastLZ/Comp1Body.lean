import SafeCompCert.CsemDirect.FastLZ.CompGuard
import SafeCompCert.CsemDirect.FastLZ.CompSmall
import SafeCompCert.CsemDirect.FastLZ.Comp1Start
import SafeCompCert.CsemDirect.FastLZ.Comp1Loop
import SafeCompCert.CsemDirect.FastLZ.Comp1Tail
import SafeCompCert.CsemDirect.WP.SiteOps
namespace SafeCompCert.CsemDirect.FastLZ
open CompCert WP
open SafeCompCert.FastLZRef SafeCompCert.FastLZ.RefEncode
open SafeCompCert.FastLZ.RefComp SafeCompCert.FastLZ.RefStep1
open SafeCompCert.FastLZ.RefLoop1
open SafeCompCert.Testing.FastLZSrc (fn_fastlz1_compress)
set_option maxRecDepth 100000

theorem fastlz1_compress_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    {q : CsyntaxProgram} (hq : LocalStore.checkProgram q = true) :
    ∀ m args (x : CompVars), CompPre m args x →
      Flat (globalenvC q) fdC_fastlz1_compress m args → ∀ n,
      Wp (AnyClient.Ctx.ofClient S hS q hq) (compress1Spec.Post x args m) n E0
        (.Callstate fdC_fastlz1_compress args .Kstop m) := by
  intro m args x hp hflat n
  cases x with
  | inr x =>
    cases x with
    | inl x => exact compress1_zero S hS hq hp hflat n
    | inr x => exact compress1_negative S hS hq hp hflat n
  | inl x =>
    have hp : CompBufPre m args x := hp
    by_cases h13 : x.input.length < 13
    · have hlit : compress1 x.input = (x.input.length - 1) :: x.input
          ∧ compress1Written x.input = (x.input.length - 1) :: x.input := by
        by_cases h4 : x.input.length < 4
        · exact compress1_of_length_lt_four (by have := hp.len_pos; omega) h4
        · exact compress1_literal_4_12 (by omega) (by omega)
      refine wp_post_mono (fun t v m' h => ?_) (compress1_small S hS hq hp hflat h13 n)
      show CompBufPost (compress1 x.input) (compress1Written x.input) x m t v m'
      rw [hlit.1, hlit.2]; exact h
    · have h13 : 13 ≤ x.input.length := by omega
      have P : CompFixed m args x := CompFixed.ofPre hp hflat.1 h13
      refine compress1_entry_main S hS hq hp hflat h13 fun e mi hL _ _ => ?_
      refine (c1_start (Q := fun t v m' => CompBufPost (compress1 x.input)
          (compress1Written x.input) x m t v m') P hL
        (fun mi hP => ?_)).wp
      refine c1_loop P hP (fun mi s hres hP => ?_)
      exact c1_tail P hres hP

theorem fastlz1_compress_ok_lib (S : ExtSpec) (hS : LocalStore.ExtHides S)
    {q : CsyntaxProgram} (hq : LocalStore.checkProgram q = true) :
    Transport.SpecOK S q fdC_fastlz1_compress
      (compress1Spec.full (globalenvC q) fdC_fastlz1_compress) :=
  AnyClient.specOK_client (fun m args x hp hf n =>
    fastlz1_compress_body S hS hq m args x hp hf n)

end SafeCompCert.CsemDirect.FastLZ
