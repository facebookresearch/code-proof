import SafeCompCert.CsemDirect.FastLZ.CorollariesCall

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert SafeCompCert.CsemTCB SafeCompCert.Testing.FastLZSpec
open SafeCompCert.FastLZRef SafeCompCert.FastLZ.RefApi

private theorem compressCall_of_spec {q : CsyntaxProgram} {fname : String}
    {Pre : Mem → List Val → CompressVarsC → Prop}
    {out written : CompressVarsC → List Nat}
    (hcomp : CSem_fun_spec_holds LibcSpecMay.libcMay q fname Pre
      (fun x => CompressPostCOf (out x) (written x) x))
    {fdc : CFundefC} (hfc : AnyClient.LibCallee q fname fdc)
    {x : CompressVarsC}
    (hsize : OutputSize x.input (out x) (written x))
    {argsC : List Val} {kC : Cont} {mC mC' : Mem} {tC : Trace} {vC : Val}
    (hreachC : ReachableCall q fdc argsC kC mC) (hpreC : Pre mC argsC x)
    (hevalC : CSem_eval_call LibcSpecMay.libcMay q fdc
      argsC mC tC vC mC') :
    CompressPostCOf (out x) (written x) x argsC mC tC vC mC' ∧
    OutputSize x.input (out x) (written x) :=
  ⟨post_of_fun_spec (Post := fun x => CompressPostCOf (out x) (written x) x)
      hcomp hfc hreachC hpreC hevalC, hsize⟩

theorem compressLevel1_call_size_any {q : CsyntaxProgram}
    (hacc : CsemTCBAnyWF.SafeCAcceptedWF q)
    (hc : ContainsC q Testing.FastLZAnyClient.FastLZLib)
    {x : CompressVarsC}
    {argsC : List Val} {kC : Cont} {mC mC' : Mem} {tC : Trace} {vC : Val}
    (hreachC : ReachableCall q fdC_fastlz_compress_level argsC kC mC)
    (hpreC : CompressLevelPreC 1 mC argsC x)
    (hevalC : CSem_eval_call LibcSpecMay.libcMay q fdC_fastlz_compress_level
      argsC mC tC vC mC') :
    Compress1PostC x argsC mC tC vC mC' ∧
    OutputSize x.input (compress1 x.input) (compress1Written x.input) :=
  compressCall_of_spec (compressLevel1_spec_any q hacc hc) (callee_fastlz_compress_level hc)
    (compress1_output_size hpreC.buffers.len_pos) hreachC hpreC hevalC

theorem compressLevel2_call_size_any {q : CsyntaxProgram}
    (hacc : CsemTCBAnyWF.SafeCAcceptedWF q)
    (hc : ContainsC q Testing.FastLZAnyClient.FastLZLib)
    {x : CompressVarsC}
    {argsC : List Val} {kC : Cont} {mC mC' : Mem} {tC : Trace} {vC : Val}
    (hreachC : ReachableCall q fdC_fastlz_compress_level argsC kC mC)
    (hpreC : CompressLevelPreC 2 mC argsC x)
    (hevalC : CSem_eval_call LibcSpecMay.libcMay q fdC_fastlz_compress_level
      argsC mC tC vC mC') :
    Compress2PostC x argsC mC tC vC mC' ∧
    OutputSize x.input (compress2 x.input) (compress2Written x.input) :=
  compressCall_of_spec (compressLevel2_spec_any q hacc hc) (callee_fastlz_compress_level hc)
    (compress2_output_size hpreC.buffers.len_pos
      (by have h := hpreC.buffers.len_int; omega)) hreachC hpreC hevalC

theorem compress_call_size_any {q : CsyntaxProgram}
    (hacc : CsemTCBAnyWF.SafeCAcceptedWF q)
    (hc : ContainsC q Testing.FastLZAnyClient.FastLZLib)
    {x : CompressVarsC}
    {argsC : List Val} {kC : Cont} {mC mC' : Mem} {tC : Trace} {vC : Val}
    (hreachC : ReachableCall q fdC_fastlz_compress argsC kC mC)
    (hpreC : CompressPreC mC argsC x)
    (hevalC : CSem_eval_call LibcSpecMay.libcMay q fdC_fastlz_compress
      argsC mC tC vC mC') :
    CompressPostC x argsC mC tC vC mC' ∧
    OutputSize x.input (compress x.input) (compressWritten x.input) :=
  compressCall_of_spec (compress_spec_any q hacc hc) (callee_fastlz_compress hc)
    (compress_output_size hpreC.buffers.len_pos
      (by have h := hpreC.buffers.len_int; omega)) hreachC hpreC hevalC

theorem compressLevel1_decompressPre_any {q : CsyntaxProgram}
    (hacc : CsemTCBAnyWF.SafeCAcceptedWF q)
    (hc : ContainsC q Testing.FastLZAnyClient.FastLZLib)
    {x : CompressVarsC} {bo : Block} {oo : Ptrofs} {maxout : Nat}
    {argsC : List Val} {kC : Cont} {mC mC' : Mem} {tC : Trace} {vC : Val}
    (hreachC : ReachableCall q fdC_fastlz_compress_level argsC kC mC)
    (hpreC : CompressLevelPreC 1 mC argsC x)
    (hevalC : CSem_eval_call LibcSpecMay.libcMay q fdC_fastlz_compress_level
      argsC mC tC vC mC')
    (hwr : WritableBytes mC' bo (Ptrofs.unsigned oo) maxout)
    (hdisj : DisjointRanges x.bo (Ptrofs.unsigned x.oo)
      (compress1 x.input).length bo (Ptrofs.unsigned oo) maxout)
    (hnowrap : Ptrofs.unsigned oo + maxout ≤ Ptrofs.maxUnsigned)
    (hmaxint : maxout ≤ 2147483647) :
    DecompressPreC mC'
      (decoderArgs x (compress1 x.input) bo oo maxout)
      ⟨x.bo, x.oo, bo, oo, compress1 x.input, maxout⟩ := by
  have h := compressLevel1_call_size_any hacc hc hreachC hpreC hevalC
  exact decompressPre_of_compressPost hpreC.buffers h.1 h.2.1
    hwr hdisj hnowrap hmaxint

theorem compressLevel2_decompressPre_any {q : CsyntaxProgram}
    (hacc : CsemTCBAnyWF.SafeCAcceptedWF q)
    (hc : ContainsC q Testing.FastLZAnyClient.FastLZLib)
    {x : CompressVarsC} {bo : Block} {oo : Ptrofs} {maxout : Nat}
    {argsC : List Val} {kC : Cont} {mC mC' : Mem} {tC : Trace} {vC : Val}
    (hreachC : ReachableCall q fdC_fastlz_compress_level argsC kC mC)
    (hpreC : CompressLevelPreC 2 mC argsC x)
    (hevalC : CSem_eval_call LibcSpecMay.libcMay q fdC_fastlz_compress_level
      argsC mC tC vC mC')
    (hwr : WritableBytes mC' bo (Ptrofs.unsigned oo) maxout)
    (hdisj : DisjointRanges x.bo (Ptrofs.unsigned x.oo)
      (compress2 x.input).length bo (Ptrofs.unsigned oo) maxout)
    (hnowrap : Ptrofs.unsigned oo + maxout ≤ Ptrofs.maxUnsigned)
    (hmaxint : maxout ≤ 2147483647) :
    DecompressPreC mC'
      (decoderArgs x (compress2 x.input) bo oo maxout)
      ⟨x.bo, x.oo, bo, oo, compress2 x.input, maxout⟩ := by
  have h := compressLevel2_call_size_any hacc hc hreachC hpreC hevalC
  exact decompressPre_of_compressPost hpreC.buffers h.1 h.2.1
    hwr hdisj hnowrap hmaxint

theorem compress_decompressPre_any {q : CsyntaxProgram}
    (hacc : CsemTCBAnyWF.SafeCAcceptedWF q)
    (hc : ContainsC q Testing.FastLZAnyClient.FastLZLib)
    {x : CompressVarsC} {bo : Block} {oo : Ptrofs} {maxout : Nat}
    {argsC : List Val} {kC : Cont} {mC mC' : Mem} {tC : Trace} {vC : Val}
    (hreachC : ReachableCall q fdC_fastlz_compress argsC kC mC)
    (hpreC : CompressPreC mC argsC x)
    (hevalC : CSem_eval_call LibcSpecMay.libcMay q fdC_fastlz_compress
      argsC mC tC vC mC')
    (hwr : WritableBytes mC' bo (Ptrofs.unsigned oo) maxout)
    (hdisj : DisjointRanges x.bo (Ptrofs.unsigned x.oo)
      (compress x.input).length bo (Ptrofs.unsigned oo) maxout)
    (hnowrap : Ptrofs.unsigned oo + maxout ≤ Ptrofs.maxUnsigned)
    (hmaxint : maxout ≤ 2147483647) :
    DecompressPreC mC'
      (decoderArgs x (compress x.input) bo oo maxout)
      ⟨x.bo, x.oo, bo, oo, compress x.input, maxout⟩ := by
  have h := compress_call_size_any hacc hc hreachC hpreC hevalC
  exact decompressPre_of_compressPost hpreC.buffers h.1 h.2.1
    hwr hdisj hnowrap hmaxint

end SafeCompCert.CsemDirect.FastLZ
