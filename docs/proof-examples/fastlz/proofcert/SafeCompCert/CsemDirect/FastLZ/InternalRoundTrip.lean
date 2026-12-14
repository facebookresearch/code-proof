import SafeCompCert.CsemDirect.FastLZ.CorollariesCall
import SafeCompCert.CsemDirect.FastLZ.InternalCompTheorems
import SafeCompCert.CsemDirect.FastLZ.InternalDecTheorems

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert SafeCompCert.CsemTCB SafeCompCert.Testing.FastLZSpec
open SafeCompCert.FastLZRef SafeCompCert.FastLZ.RefApi

theorem decPostOf_roundTrip {input : List Nat} {r : DecodeResult}
    {y : DecompressVarsC} {args : List Val} {m m' : Mem} {t : Trace}
    {v : Val} (hrt : r = ⟨input.length, input⟩)
    (hpost : DecompressPostCOf r y args m t v m') :
    RoundTripPost input y m t v m' := by
  rw [hrt] at hpost
  obtain ⟨h1, h2, h3, -, -, h6, h7, h8, h9⟩ := hpost
  exact ⟨h1, h2, h3, h6, h7, h8, h9⟩

theorem internalRoundTrip_of_specs {q : CsyntaxProgram}
    {fname dname : String} {dec : List Nat → Nat → DecodeResult}
    {out written : CompressVarsC → List Nat}
    (hcomp : CSem_fun_spec_holds LibcSpecMay.libcMay q fname CompressPreC
      (fun x => CompressPostCOf (out x) (written x) x))
    (hdec : CSem_fun_spec_holds LibcSpecMay.libcMay q dname DecompressPreC
      (fun y => DecompressPostCOf (dec y.input y.maxout) y))
    {fdc fdd : CFundefC} (hfc : AnyClient.LibCallee q fname fdc)
    (hfd : AnyClient.LibCallee q dname fdd)
    {x : CompressVarsC} {y : DecompressVarsC}
    (hsize : OutputSize x.input (out x) (written x))
    (hy : y.input = out x)
    (hrt : dec (out x) y.maxout = ⟨x.input.length, x.input⟩)
    {argsC : List Val} {kC : Cont} {mC mC' : Mem} {tC : Trace} {vC : Val}
    (hreachC : ReachableCall q fdc argsC kC mC) (hpreC : CompressPreC mC argsC x)
    (hevalC : CSem_eval_call LibcSpecMay.libcMay q fdc
      argsC mC tC vC mC')
    {argsD : List Val} {kD : Cont} {mD mD' : Mem} {tD : Trace} {vD : Val}
    (hreachD : ReachableCall q fdd argsD kD mD)
    (hpreD : DecompressPreC mD argsD y)
    (hevalD : CSem_eval_call LibcSpecMay.libcMay q fdd
      argsD mD tD vD mD') :
    CompressPostCOf (out x) (written x) x argsC mC tC vC mC' ∧
    OutputSize x.input (out x) (written x) ∧
    RoundTripPost x.input y mD tD vD mD' :=
  ⟨post_of_fun_spec (Post := fun x => CompressPostCOf (out x) (written x) x)
      hcomp hfc hreachC hpreC hevalC, hsize,
    decPostOf_roundTrip (r := dec y.input y.maxout) (by rw [hy]; exact hrt)
      (post_of_fun_spec (Post := fun y => DecompressPostCOf (dec y.input y.maxout) y)
        hdec hfd hreachD hpreD hevalD)⟩

theorem fastlz1_compress_decompress1_any {q : CsyntaxProgram}
    (hacc : CsemTCBAnyWF.SafeCAcceptedWF q)
    (hc : ContainsC q Testing.FastLZAnyClient.FastLZLib)
    {x : CompressVarsC} {y : DecompressVarsC}
    (hy : y.input = compress1 x.input) (hmax : x.input.length ≤ y.maxout)
    {argsC : List Val} {kC : Cont} {mC mC' : Mem} {tC : Trace} {vC : Val}
    (hreachC : ReachableCall q fdC_fastlz1_compress argsC kC mC)
    (hpreC : CompressPreC mC argsC x)
    (hevalC : CSem_eval_call LibcSpecMay.libcMay q fdC_fastlz1_compress
      argsC mC tC vC mC')
    {argsD : List Val} {kD : Cont} {mD mD' : Mem} {tD : Trace} {vD : Val}
    (hreachD : ReachableCall q fdC_fastlz1_decompress argsD kD mD)
    (hpreD : DecompressPreC mD argsD y)
    (hevalD : CSem_eval_call LibcSpecMay.libcMay q fdC_fastlz1_decompress
      argsD mD tD vD mD') :
    Compress1PostC x argsC mC tC vC mC' ∧
    OutputSize x.input (compress1 x.input) (compress1Written x.input) ∧
    RoundTripPost x.input y mD tD vD mD' :=
  internalRoundTrip_of_specs (fastlz1_compress_spec_any q hacc hc)
    (fastlz1_decompress_spec_any q hacc hc) (callee_fastlz1_compress hc)
    (callee_fastlz1_decompress hc)
    (compress1_output_size hpreC.buffers.len_pos) hy
    (decompress1_compress1 hmax) hreachC hpreC hevalC hreachD hpreD hevalD

theorem fastlz2_compress_decompress2_any {q : CsyntaxProgram}
    (hacc : CsemTCBAnyWF.SafeCAcceptedWF q)
    (hc : ContainsC q Testing.FastLZAnyClient.FastLZLib)
    {x : CompressVarsC} {y : DecompressVarsC}
    (hy : y.input = compress2 x.input) (hmax : x.input.length ≤ y.maxout)
    {argsC : List Val} {kC : Cont} {mC mC' : Mem} {tC : Trace} {vC : Val}
    (hreachC : ReachableCall q fdC_fastlz2_compress argsC kC mC)
    (hpreC : CompressPreC mC argsC x)
    (hevalC : CSem_eval_call LibcSpecMay.libcMay q fdC_fastlz2_compress
      argsC mC tC vC mC')
    {argsD : List Val} {kD : Cont} {mD mD' : Mem} {tD : Trace} {vD : Val}
    (hreachD : ReachableCall q fdC_fastlz2_decompress argsD kD mD)
    (hpreD : DecompressPreC mD argsD y)
    (hevalD : CSem_eval_call LibcSpecMay.libcMay q fdC_fastlz2_decompress
      argsD mD tD vD mD') :
    Compress2PostC x argsC mC tC vC mC' ∧
    OutputSize x.input (compress2 x.input) (compress2Written x.input) ∧
    RoundTripPost x.input y mD tD vD mD' :=
  internalRoundTrip_of_specs (fastlz2_compress_spec_any q hacc hc)
    (fastlz2_decompress_spec_any q hacc hc) (callee_fastlz2_compress hc)
    (callee_fastlz2_decompress hc)
    (compress2_output_size hpreC.buffers.len_pos
      (by have h := hpreC.buffers.len_int; omega)) hy
    (decompress2_compress2 hmax (by have h := hpreC.buffers.len_int; omega))
    hreachC hpreC hevalC hreachD hpreD hevalD

end SafeCompCert.CsemDirect.FastLZ
