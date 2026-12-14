import SafeCompCert.CsemDirect.FastLZ.InternalWP
import SafeCompCert.CsemDirect.FastLZ.MainPres
import SafeCompCert.CsemDirect.FastLZ.WrapSpec

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP
open SafeCompCert.Testing.FastLZSrc (fn_main)

set_option maxRecDepth 100000

structure MainCalls (S : ExtSpec) : Prop where

  compressLevel1 : Transport.SpecOK S p fdC_fastlz_compress_level
    (wrapCompressLevel1Spec.full ge fdC_fastlz_compress_level)

  compressLevel2 : Transport.SpecOK S p fdC_fastlz_compress_level
    (wrapCompressLevel2Spec.full ge fdC_fastlz_compress_level)

  compress : Transport.SpecOK S p fdC_fastlz_compress
    (wrapCompressSpec.full ge fdC_fastlz_compress)

  decompress : Transport.SpecOK S p fdC_fastlz_decompress
    (wrapDecompressSpec.full ge fdC_fastlz_decompress)

  invalidLevel : Transport.SpecOK S p fdC_fastlz_compress_level
    (wrapInvalidLevelSpec.full ge fdC_fastlz_compress_level)

  compressLevel1Zero : Transport.SpecOK S p fdC_fastlz_compress_level
    (wrapCompressLevel1ZeroSpec.full ge fdC_fastlz_compress_level)

  compressLevel2Zero : Transport.SpecOK S p fdC_fastlz_compress_level
    (wrapCompressLevel2ZeroSpec.full ge fdC_fastlz_compress_level)

  compressZero : Transport.SpecOK S p fdC_fastlz_compress
    (wrapCompressZeroSpec.full ge fdC_fastlz_compress)

  compressLevel1Negative : Transport.SpecOK S p fdC_fastlz_compress_level
    (wrapCompressLevel1NegativeSpec.full ge fdC_fastlz_compress_level)

  compressLevel2Negative : Transport.SpecOK S p fdC_fastlz_compress_level
    (wrapCompressLevel2NegativeSpec.full ge fdC_fastlz_compress_level)

  compressNegative : Transport.SpecOK S p fdC_fastlz_compress
    (wrapCompressNegativeSpec.full ge fdC_fastlz_compress)

  decompressRejected : Transport.SpecOK S p fdC_fastlz_decompress
    (wrapDecompressRejectedSpec.full ge fdC_fastlz_decompress)

  fastlz1DecompressRejected : Transport.SpecOK S p fdC_fastlz1_decompress
    (internalDecompressRejectedSpec.full ge fdC_fastlz1_decompress)

  fastlz2DecompressRejected : Transport.SpecOK S p fdC_fastlz2_decompress
    (internalDecompressRejectedSpec.full ge fdC_fastlz2_decompress)

def mainSpec : WP.Spec where
  X := MainVars
  Pre := fun m args x => args = [] ∧ MainInit m x
  Post := fun _ _ _ t v _ => t = E0 ∧ ∃ r : I32, v = .Vint r

macro "main_empty_call" hL:ident ok:term ", " pre:term : tactic =>
    `(tactic| (
  csp_steps
  csp_call $ok
  refine ⟨_, $pre, ?_⟩
  rintro t₁ v m' hpost -
  obtain ⟨ht, hv, hm, -⟩ := hpost
  subst ht; subst hv
  have $hL := main_loc_empty $hL hm
  csp_set'
  intro m $hL _))

macro "main_negative_call" hL:ident hlt:ident ok:term ", " pre:term : tactic =>
    `(tactic| (
  csp_steps
  csp_call $ok
  refine ⟨_, $pre, ?_⟩
  rintro t₁ v m' hpost -
  obtain ⟨ht, hv, -, hm, -, -⟩ := hpost
  subst ht; subst hv
  have $hL := main_loc_range $hL $hlt (by dsimp only; decide) hm
  csp_set'
  intro m $hL _))

theorem main_ok (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hw : MainCalls S) :
    Transport.SpecOK S p fdC_main (mainSpec.full ge fdC_main) := by
  refine AnyClient.specOK_client (hS := hS) (hp := check_p) ?_
  intro m₀ args x hp hflat n
  obtain ⟨rfl, hi⟩ := hp
  have hlt : 81 < m₀.nextblock := hflat.2.2.2.2 _ _ symb_main
  unfold fdC_main
  refine wp_entry_loc (f := fn_main) entry_main frame_main rfl hflat.1
    fun e m hL => ?_
  have hL := hL.mono (W' := mainFoot []) (fun _ _ h => h.elim)

  main_empty_call hL hw.invalidLevel, main_invalidPre

  main_empty_call hL hw.compressLevel1Zero, main_levelZeroPre 1

  main_empty_call hL hw.compressLevel2Zero, main_levelZeroPre 2

  main_empty_call hL hw.compressZero, main_compressZeroPre

  main_empty_call hL hw.decompressRejected, main_rejectedPre

  csp_steps
  have hIn := main_input_loc hi.in1_at hL hlt (by decide) (by decide)
  have hWr := main_writable_loc hi.out1_wr hL hlt (by decide) (by decide)
  csp_call hw.compressLevel1
  refine ⟨_, main_compressLevelPre 1 hi.in1_length (by decide) (by decide)
    (by decide) (by decide) (by decide) hIn hWr, ?_⟩
  rintro t₁ v m' hpost -
  obtain ⟨rfl, rfl, -, -, -, -, -, hm, -, -⟩ := hpost
  have hL := main_loc_range hL hlt (by dsimp only; decide) hm
  csp_set'
  intro m hL _

  csp_steps
  have hIn := main_input_loc hi.in2_at hL hlt (by decide) (by decide)
  have hWr := main_writable_loc hi.out2_wr hL hlt (by decide) (by decide)
  csp_call hw.compressLevel2
  refine ⟨_, main_compressLevelPre 2 hi.in2_length (by decide) (by decide)
    (by decide) (by decide) (by decide) hIn hWr, ?_⟩
  rintro t₁ v m' hpost -
  obtain ⟨rfl, rfl, -, -, -, -, -, hm, -, -⟩ := hpost
  have hL := main_loc_range hL hlt (by dsimp only; decide) hm
  csp_set'
  intro m hL _

  csp_steps
  have hIn := main_input_loc hi.in3_at hL hlt (by decide) (by decide)
  have hWr := main_writable_loc hi.out3_wr hL hlt (by decide) (by decide)
  csp_call hw.compress
  refine ⟨_, main_compressPre hi.in3_length (by decide) (by decide)
    (by decide) (by decide) (by decide) hIn hWr, ?_⟩
  rintro t₁ v m' hpost -
  obtain ⟨rfl, rfl, -, -, -, -, -, hm, -, -⟩ := hpost
  have hL := main_loc_range hL hlt (by dsimp only; decide) hm
  csp_set'
  intro m hL _

  main_negative_call hL hlt hw.compressLevel1Negative, main_levelNegativePre 1
    (main_writable_loc hi.neg_out1_wr hL hlt (by decide) (by decide))

  main_negative_call hL hlt hw.compressLevel2Negative, main_levelNegativePre 2
    (main_writable_loc hi.neg_out2_wr hL hlt (by decide) (by decide))

  main_negative_call hL hlt hw.compressNegative, main_compressNegativePre
    (main_writable_loc hi.neg_out3_wr hL hlt (by decide) (by decide))

  main_empty_call hL hw.fastlz1DecompressRejected, main_rejectedPre
  main_empty_call hL hw.fastlz2DecompressRejected, main_rejectedPre

  csp_steps
  have hIn := main_input_loc hi.dec1_at hL hlt (by decide) (by decide)
  have hWr := main_writable_loc hi.dec1_out_wr hL hlt (by decide) (by decide)
  csp_call hw.decompress
  refine ⟨_, main_decompressPre hi.dec1_length (by decide) (by decide)
    (by decide) (by decide) hIn hWr, ?_⟩
  rintro t₁ v m' hpost -
  obtain ⟨rfl, rfl, -, -, -, -, hm, -, -⟩ := hpost
  have hL := main_loc_range hL hlt (by dsimp only; decide) hm
  csp_set'
  intro m hL _

  csp_steps
  have hIn := main_input_loc hi.dec2_at hL hlt (by decide) (by decide)
  have hWr := main_writable_loc hi.dec2_out_wr hL hlt (by decide) (by decide)
  csp_call hw.decompress
  refine ⟨_, main_decompressPre hi.dec2_length (by decide) (by decide)
    (by decide) (by decide) hIn hWr, ?_⟩
  rintro t₁ v m' hpost -
  obtain ⟨rfl, rfl, -, -, -, -, hm, -, -⟩ := hpost
  have hL := main_loc_range hL hlt (by dsimp only; decide) hm
  csp_set'
  intro m hL _

  csp_steps
  apply wp_condition_at rfl
  case hr => csp_eval
  case hb => csp_eval
  csp_norm
  by_cases h : (Wrd.repr 32
        (SafeCompCert.FastLZRef.decompress x.dec2 64).ret).eq
        (Wrd.repr 32 11) = true
  · simp only [h, ite_true]
    csp_paren; csp_ret; intro _ _ _; exact ⟨rfl, _, rfl⟩
  · simp only [h]
    csp_paren; csp_ret; intro _ _ _; exact ⟨rfl, _, rfl⟩

end SafeCompCert.CsemDirect.FastLZ
