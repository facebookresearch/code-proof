import SafeCompCert.CsemDirect.FastLZ.CorollariesCall

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert SafeCompCert.CsemTCB SafeCompCert.Testing.FastLZSpec
open SafeCompCert.FastLZRef SafeCompCert.FastLZ.RefApi

private theorem sameMemory_of_specs {q : CsyntaxProgram} {fname : String}
    {Pre : Mem → List Val → CompressVarsC → Prop}
    {out written : CompressVarsC → List Nat}
    (hcomp : CSem_fun_spec_holds LibcSpecMay.libcMay q fname Pre
      (fun x => CompressPostCOf (out x) (written x) x))
    (hdec : CSem_fun_spec_holds LibcSpecMay.libcMay q "fastlz_decompress"
      DecompressPreC DecompressPostC)
    (hdecSafe : CSem_fun_safe LibcSpecMay.libcMay q "fastlz_decompress"
      DecompressPreC)
    {fdc fdd : CFundefC} (hfc : AnyClient.LibCallee q fname fdc)
    (hfd : AnyClient.LibCallee q "fastlz_decompress" fdd)
    {x : CompressVarsC}
    (hsize : OutputSize x.input (out x) (written x))
    {bo : Block} {oo : Ptrofs} {maxout : Nat}
    (hrt : decompress (out x) maxout = ⟨x.input.length, x.input⟩)
    {argsC : List Val} {kC : Cont} {mC mC' : Mem} {tC : Trace} {vC : Val}
    (hreachC : ReachableCall q fdc argsC kC mC) (hpreC : Pre mC argsC x)
    (hbuf : CompressBuffersC mC x)
    (hevalC : CSem_eval_call LibcSpecMay.libcMay q fdc
      argsC mC tC vC mC')
    (hwr : WritableBytes mC' bo (Ptrofs.unsigned oo) maxout)
    (hdisj : DisjointRanges x.bo (Ptrofs.unsigned x.oo) (out x).length
      bo (Ptrofs.unsigned oo) maxout)
    (hnowrap : Ptrofs.unsigned oo + maxout ≤ Ptrofs.maxUnsigned)
    (hmaxint : maxout ≤ 2147483647)
    {kD : Cont} {mD' : Mem} {tD : Trace} {vD : Val}
    (hreachD : ReachableCall q fdd
      (decoderArgs x (out x) bo oo maxout) kD mC')
    (hevalD : CSem_eval_call LibcSpecMay.libcMay q fdd
      (decoderArgs x (out x) bo oo maxout) mC' tD vD mD') :
    DecompressPreC mC'
      (decoderArgs x (out x) bo oo maxout) ⟨x.bo, x.oo, bo, oo, out x, maxout⟩ ∧
    (∀ (t : Trace) (s : CompCert.CState),
      CSem_call_stops LibcSpecMay.libcMay q fdd
        (decoderArgs x (out x) bo oo maxout) kD mC' t s →
      ∃ (v : Val) (m' : Mem), s = .Returnstate v kD m') ∧
    CompressPostCOf (out x) (written x) x argsC mC tC vC mC' ∧
    OutputSize x.input (out x) (written x) ∧
    RoundTripPost x.input ⟨x.bo, x.oo, bo, oo, out x, maxout⟩ mC' tD vD mD' := by
  have hpostC := post_of_fun_spec
    (Post := fun x => CompressPostCOf (out x) (written x) x)
    hcomp hfc hreachC hpreC hevalC
  have hpreD := decompressPre_of_compressPost hbuf hpostC hsize.1
    hwr hdisj hnowrap hmaxint
  exact ⟨hpreD, safe_of_fun_safe hdecSafe hfd hreachD hpreD,
    roundTrip_of_specs (y := ⟨x.bo, x.oo, bo, oo, out x, maxout⟩)
      hcomp hdec hfc hfd hsize rfl hrt
      hreachC hpreC hevalC hreachD hpreD hevalD⟩

theorem compressLevel1_decompress_sameMemory_any {q : CsyntaxProgram}
    (hacc : CsemTCBAnyWF.SafeCAcceptedWF q)
    (hc : ContainsC q Testing.FastLZAnyClient.FastLZLib)
    {x : CompressVarsC} {bo : Block} {oo : Ptrofs} {maxout : Nat}
    (hmax : x.input.length ≤ maxout)
    {argsC : List Val} {kC : Cont} {mC mC' : Mem} {tC : Trace} {vC : Val}
    (hreachC : ReachableCall q fdC_fastlz_compress_level argsC kC mC)
    (hpreC : CompressLevelPreC 1 mC argsC x)
    (hevalC : CSem_eval_call LibcSpecMay.libcMay q fdC_fastlz_compress_level
      argsC mC tC vC mC')
    (hwr : WritableBytes mC' bo (Ptrofs.unsigned oo) maxout)
    (hdisj : DisjointRanges x.bo (Ptrofs.unsigned x.oo)
      (compress1 x.input).length bo (Ptrofs.unsigned oo) maxout)
    (hnowrap : Ptrofs.unsigned oo + maxout ≤ Ptrofs.maxUnsigned)
    (hmaxint : maxout ≤ 2147483647)
    {kD : Cont} {mD' : Mem} {tD : Trace} {vD : Val}
    (hreachD : ReachableCall q fdC_fastlz_decompress
      (decoderArgs x (compress1 x.input) bo oo maxout) kD mC')
    (hevalD : CSem_eval_call LibcSpecMay.libcMay q fdC_fastlz_decompress
      (decoderArgs x (compress1 x.input) bo oo maxout) mC' tD vD mD') :
    DecompressPreC mC'
      (decoderArgs x (compress1 x.input) bo oo maxout)
      ⟨x.bo, x.oo, bo, oo, compress1 x.input, maxout⟩ ∧
    (∀ (t : Trace) (s : CompCert.CState),
      CSem_call_stops LibcSpecMay.libcMay q fdC_fastlz_decompress
        (decoderArgs x (compress1 x.input) bo oo maxout) kD mC' t s →
      ∃ (v : Val) (m' : Mem), s = .Returnstate v kD m') ∧
    Compress1PostC x argsC mC tC vC mC' ∧
    OutputSize x.input (compress1 x.input) (compress1Written x.input) ∧
    RoundTripPost x.input ⟨x.bo, x.oo, bo, oo, compress1 x.input, maxout⟩ mC' tD vD mD' :=
  sameMemory_of_specs (compressLevel1_spec_any q hacc hc)
    (decompress_spec_any q hacc hc) (decompress_fun_safe_any q hacc hc)
    (callee_fastlz_compress_level hc) (callee_fastlz_decompress hc)
    (compress1_output_size hpreC.buffers.len_pos)
    (decompress_compress1 hmax) hreachC hpreC hpreC.buffers hevalC
    hwr hdisj hnowrap hmaxint hreachD hevalD

theorem compressLevel2_decompress_sameMemory_any {q : CsyntaxProgram}
    (hacc : CsemTCBAnyWF.SafeCAcceptedWF q)
    (hc : ContainsC q Testing.FastLZAnyClient.FastLZLib)
    {x : CompressVarsC} {bo : Block} {oo : Ptrofs} {maxout : Nat}
    (hmax : x.input.length ≤ maxout)
    {argsC : List Val} {kC : Cont} {mC mC' : Mem} {tC : Trace} {vC : Val}
    (hreachC : ReachableCall q fdC_fastlz_compress_level argsC kC mC)
    (hpreC : CompressLevelPreC 2 mC argsC x)
    (hevalC : CSem_eval_call LibcSpecMay.libcMay q fdC_fastlz_compress_level
      argsC mC tC vC mC')
    (hwr : WritableBytes mC' bo (Ptrofs.unsigned oo) maxout)
    (hdisj : DisjointRanges x.bo (Ptrofs.unsigned x.oo)
      (compress2 x.input).length bo (Ptrofs.unsigned oo) maxout)
    (hnowrap : Ptrofs.unsigned oo + maxout ≤ Ptrofs.maxUnsigned)
    (hmaxint : maxout ≤ 2147483647)
    {kD : Cont} {mD' : Mem} {tD : Trace} {vD : Val}
    (hreachD : ReachableCall q fdC_fastlz_decompress
      (decoderArgs x (compress2 x.input) bo oo maxout) kD mC')
    (hevalD : CSem_eval_call LibcSpecMay.libcMay q fdC_fastlz_decompress
      (decoderArgs x (compress2 x.input) bo oo maxout) mC' tD vD mD') :
    DecompressPreC mC'
      (decoderArgs x (compress2 x.input) bo oo maxout)
      ⟨x.bo, x.oo, bo, oo, compress2 x.input, maxout⟩ ∧
    (∀ (t : Trace) (s : CompCert.CState),
      CSem_call_stops LibcSpecMay.libcMay q fdC_fastlz_decompress
        (decoderArgs x (compress2 x.input) bo oo maxout) kD mC' t s →
      ∃ (v : Val) (m' : Mem), s = .Returnstate v kD m') ∧
    Compress2PostC x argsC mC tC vC mC' ∧
    OutputSize x.input (compress2 x.input) (compress2Written x.input) ∧
    RoundTripPost x.input ⟨x.bo, x.oo, bo, oo, compress2 x.input, maxout⟩ mC' tD vD mD' :=
  sameMemory_of_specs (compressLevel2_spec_any q hacc hc)
    (decompress_spec_any q hacc hc) (decompress_fun_safe_any q hacc hc)
    (callee_fastlz_compress_level hc) (callee_fastlz_decompress hc)
    (compress2_output_size hpreC.buffers.len_pos
      (by have h := hpreC.buffers.len_int; omega))
    (decompress_compress2 hmax (by have h := hpreC.buffers.len_int; omega))
    hreachC hpreC hpreC.buffers hevalC
    hwr hdisj hnowrap hmaxint hreachD hevalD

theorem compress_decompress_sameMemory_any {q : CsyntaxProgram}
    (hacc : CsemTCBAnyWF.SafeCAcceptedWF q)
    (hc : ContainsC q Testing.FastLZAnyClient.FastLZLib)
    {x : CompressVarsC} {bo : Block} {oo : Ptrofs} {maxout : Nat}
    (hmax : x.input.length ≤ maxout)
    {argsC : List Val} {kC : Cont} {mC mC' : Mem} {tC : Trace} {vC : Val}
    (hreachC : ReachableCall q fdC_fastlz_compress argsC kC mC)
    (hpreC : CompressPreC mC argsC x)
    (hevalC : CSem_eval_call LibcSpecMay.libcMay q fdC_fastlz_compress
      argsC mC tC vC mC')
    (hwr : WritableBytes mC' bo (Ptrofs.unsigned oo) maxout)
    (hdisj : DisjointRanges x.bo (Ptrofs.unsigned x.oo)
      (compress x.input).length bo (Ptrofs.unsigned oo) maxout)
    (hnowrap : Ptrofs.unsigned oo + maxout ≤ Ptrofs.maxUnsigned)
    (hmaxint : maxout ≤ 2147483647)
    {kD : Cont} {mD' : Mem} {tD : Trace} {vD : Val}
    (hreachD : ReachableCall q fdC_fastlz_decompress
      (decoderArgs x (compress x.input) bo oo maxout) kD mC')
    (hevalD : CSem_eval_call LibcSpecMay.libcMay q fdC_fastlz_decompress
      (decoderArgs x (compress x.input) bo oo maxout) mC' tD vD mD') :
    DecompressPreC mC'
      (decoderArgs x (compress x.input) bo oo maxout)
      ⟨x.bo, x.oo, bo, oo, compress x.input, maxout⟩ ∧
    (∀ (t : Trace) (s : CompCert.CState),
      CSem_call_stops LibcSpecMay.libcMay q fdC_fastlz_decompress
        (decoderArgs x (compress x.input) bo oo maxout) kD mC' t s →
      ∃ (v : Val) (m' : Mem), s = .Returnstate v kD m') ∧
    CompressPostC x argsC mC tC vC mC' ∧
    OutputSize x.input (compress x.input) (compressWritten x.input) ∧
    RoundTripPost x.input ⟨x.bo, x.oo, bo, oo, compress x.input, maxout⟩ mC' tD vD mD' :=
  sameMemory_of_specs (compress_spec_any q hacc hc)
    (decompress_spec_any q hacc hc) (decompress_fun_safe_any q hacc hc)
    (callee_fastlz_compress hc) (callee_fastlz_decompress hc)
    (compress_output_size hpreC.buffers.len_pos
      (by have h := hpreC.buffers.len_int; omega))
    (decompress_compress hmax (by have h := hpreC.buffers.len_int; omega))
    hreachC hpreC hpreC.buffers hevalC
    hwr hdisj hnowrap hmaxint hreachD hevalD

end SafeCompCert.CsemDirect.FastLZ
