import SafeCompCert.CsemDirect.FastLZ.CompGuard
import SafeCompCert.CsemDirect.FastLZ.CompSmall
import SafeCompCert.CsemDirect.FastLZ.Comp2Loop
import SafeCompCert.CsemDirect.FastLZ.Comp2Prologue

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP
open SafeCompCert.FastLZ.RefLoop2
open SafeCompCert.FastLZRef (compress2 compress2Written)
open SafeCompCert.Testing.FastLZSrc (fn_fastlz2_compress)

set_option maxRecDepth 100000

theorem fastlz2_compress_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    {q : CsyntaxProgram} (hq : LocalStore.checkProgram q = true) :
    ∀ m args x, compress2Spec.Pre m args x →
      Flat (globalenvC q) fdC_fastlz2_compress m args → ∀ n,
      Wp (AnyClient.Ctx.ofClient S hS q hq) (compress2Spec.Post x args m) n E0
        (.Callstate fdC_fastlz2_compress args .Kstop m) := by
  intro m₀ args x hp hflat n
  cases x with
  | inr x =>
    cases x with
    | inl x => exact compress2_zero S hS hq hp hflat n
    | inr x => exact compress2_negative S hS hq hp hflat n
  | inl x =>
    have hpos := hp.len_pos
    by_cases h13 : x.input.length < 13
    · show Wp _ (fun t v m' => CompBufPost (compress2 x.input)
          (compress2Written x.input) x m₀ t v m') n E0 _
      by_cases h4 : 4 ≤ x.input.length
      · rw [compress2_of_le_fifteen h4 (by omega),
          compress2Written_of_le_fifteen h4 (by omega)]
        have := compress2_small S hS hq hp hflat h13 n
        rwa [ite_eq_left h4] at this
      · rw [compress2_of_lt_four hpos (by omega),
          compress2Written_of_lt_four (by omega),
          compress2_of_lt_four hpos (by omega)]
        have := compress2_small S hS hq hp hflat h13 n
        rwa [ite_eq_right h4] at this
    · have h13 : 13 ≤ x.input.length := by omega
      have P : CompFixed m₀ args x := CompFixed.ofPre hp hflat.1 h13
      refine compress2_entry_main S hS hq hp hflat h13 fun e m hL _ _ => ?_
      refine comp2_prologue P hL (fun m hcore => ?_) n (Nat.le_refl n)
      exact comp2_loop P ⟨hcore, rfl, by show x.input.length ≤ 2 + (x.input.length + 1); omega,
        by show 2 + 2 ≤ x.input.length; omega⟩

theorem fastlz2_compress_ok_lib (S : ExtSpec) (hS : LocalStore.ExtHides S)
    {q : CsyntaxProgram} (hq : LocalStore.checkProgram q = true) :
    Transport.SpecOK S q fdC_fastlz2_compress
      (compress2Spec.full (globalenvC q) fdC_fastlz2_compress) :=
  AnyClient.specOK_client (fastlz2_compress_body S hS hq)

end SafeCompCert.CsemDirect.FastLZ
