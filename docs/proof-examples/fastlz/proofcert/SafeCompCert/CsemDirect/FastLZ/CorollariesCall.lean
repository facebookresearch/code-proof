import SafeCompCert.CsemDirect.FastLZ.AssembleCompTheorems
import SafeCompCert.CsemDirect.FastLZ.AssembleDecTheorems
import SafeCompCert.CsemDirect.FastLZ.CorollariesPost

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert SafeCompCert.CsemTCB SafeCompCert.Testing.FastLZSpec
open SafeCompCert.FastLZRef SafeCompCert.FastLZ.RefApi

def ReachableCall (q : CsyntaxProgram) (fd : CFundefC) (args : List Val)
    (k : Cont) (m : Mem) : Prop :=
  ∃ (s₀ : CompCert.CState) (t₀ : Trace), CompCert.InitialState q s₀ ∧
    CompCert.Smallstep.Star (CompCert.Step LibcSpecMay.libcMay (globalenvC q))
      s₀ t₀ (.Callstate fd args k m)

theorem post_of_fun_spec {q : CsyntaxProgram} {f : String} {fd : CFundefC}
    {X : Type} {Pre : Mem → List Val → X → Prop}
    {Post : X → List Val → Mem → Trace → Val → Mem → Prop}
    {x : X} {args : List Val} {k : Cont} {m m' : Mem} {t : Trace} {v : Val}
    (h : CSem_fun_spec_holds LibcSpecMay.libcMay q f Pre Post)
    (hfun : AnyClient.LibCallee q f fd) (hreach : ReachableCall q fd args k m)
    (hpre : Pre m args x)
    (heval : CSem_eval_call LibcSpecMay.libcMay q fd args m t v m') :
    Post x args m t v m' := by
  obtain ⟨b, hb, hfd⟩ := hfun
  obtain ⟨s₀, t₀, hs₀, hstar⟩ := hreach
  exact h b fd hb hfd s₀ t₀ k m args x hs₀ hstar hpre t v m' heval

theorem safe_of_fun_safe {q : CsyntaxProgram} {f : String} {fd : CFundefC}
    {X : Type} {Pre : Mem → List Val → X → Prop}
    {x : X} {args : List Val} {k : Cont} {m : Mem}
    (h : CSem_fun_safe LibcSpecMay.libcMay q f Pre)
    (hfun : AnyClient.LibCallee q f fd) (hreach : ReachableCall q fd args k m)
    (hpre : Pre m args x) :
    ∀ (t : Trace) (s : CompCert.CState),
      CSem_call_stops LibcSpecMay.libcMay q fd args k m t s →
      ∃ (v : Val) (m' : Mem), s = .Returnstate v k m' := by
  obtain ⟨b, hb, hfd⟩ := hfun
  obtain ⟨s₀, t₀, hs₀, hstar⟩ := hreach
  exact h b fd hb hfd s₀ t₀ k m args x hs₀ hstar hpre

theorem decompress_call_safe_any {q : CsyntaxProgram}
    (hacc : CsemTCBAnyWF.SafeCAcceptedWF q)
    (hc : ContainsC q Testing.FastLZAnyClient.FastLZLib)
    {y : DecompressVarsC} {args : List Val} {k : Cont} {m : Mem}
    (hreach : ReachableCall q fdC_fastlz_decompress args k m)
    (hpre : DecompressPreC m args y) :
    ∀ (t : Trace) (s : CompCert.CState),
      CSem_call_stops LibcSpecMay.libcMay q fdC_fastlz_decompress args k m t s →
      ∃ (v : Val) (m' : Mem), s = .Returnstate v k m' :=
  safe_of_fun_safe (decompress_fun_safe_any q hacc hc)
    (callee_fastlz_decompress hc) hreach hpre

theorem roundTrip_of_specs {q : CsyntaxProgram} {fname : String}
    {Pre : Mem → List Val → CompressVarsC → Prop}
    {out written : CompressVarsC → List Nat}
    (hcomp : CSem_fun_spec_holds LibcSpecMay.libcMay q fname Pre
      (fun x => CompressPostCOf (out x) (written x) x))
    (hdec : CSem_fun_spec_holds LibcSpecMay.libcMay q "fastlz_decompress"
      DecompressPreC DecompressPostC)
    {fdc fdd : CFundefC} (hfc : AnyClient.LibCallee q fname fdc)
    (hfd : AnyClient.LibCallee q "fastlz_decompress" fdd)
    {x : CompressVarsC} {y : DecompressVarsC}
    (hsize : OutputSize x.input (out x) (written x))
    (hy : y.input = out x)
    (hrt : decompress (out x) y.maxout = ⟨x.input.length, x.input⟩)
    {argsC : List Val} {kC : Cont} {mC mC' : Mem} {tC : Trace} {vC : Val}
    (hreachC : ReachableCall q fdc argsC kC mC) (hpreC : Pre mC argsC x)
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
    decompressPost_roundTrip (by rw [hy]; exact hrt)
      (post_of_fun_spec hdec hfd hreachD hpreD hevalD)⟩

theorem compressLevel1_decompress_any {q : CsyntaxProgram}
    (hacc : CsemTCBAnyWF.SafeCAcceptedWF q)
    (hc : ContainsC q Testing.FastLZAnyClient.FastLZLib)
    {x : CompressVarsC} {y : DecompressVarsC}
    (hy : y.input = compress1 x.input) (hmax : x.input.length ≤ y.maxout)
    {argsC : List Val} {kC : Cont} {mC mC' : Mem} {tC : Trace} {vC : Val}
    (hreachC : ReachableCall q fdC_fastlz_compress_level argsC kC mC)
    (hpreC : CompressLevelPreC 1 mC argsC x)
    (hevalC : CSem_eval_call LibcSpecMay.libcMay q fdC_fastlz_compress_level
      argsC mC tC vC mC')
    {argsD : List Val} {kD : Cont} {mD mD' : Mem} {tD : Trace} {vD : Val}
    (hreachD : ReachableCall q fdC_fastlz_decompress argsD kD mD)
    (hpreD : DecompressPreC mD argsD y)
    (hevalD : CSem_eval_call LibcSpecMay.libcMay q fdC_fastlz_decompress
      argsD mD tD vD mD') :
    Compress1PostC x argsC mC tC vC mC' ∧
    OutputSize x.input (compress1 x.input) (compress1Written x.input) ∧
    RoundTripPost x.input y mD tD vD mD' :=
  roundTrip_of_specs (compressLevel1_spec_any q hacc hc)
    (decompress_spec_any q hacc hc) (callee_fastlz_compress_level hc)
    (callee_fastlz_decompress hc)
    (compress1_output_size hpreC.buffers.len_pos) hy
    (decompress_compress1 hmax) hreachC hpreC hevalC hreachD hpreD hevalD

theorem compressLevel2_decompress_any {q : CsyntaxProgram}
    (hacc : CsemTCBAnyWF.SafeCAcceptedWF q)
    (hc : ContainsC q Testing.FastLZAnyClient.FastLZLib)
    {x : CompressVarsC} {y : DecompressVarsC}
    (hy : y.input = compress2 x.input) (hmax : x.input.length ≤ y.maxout)
    {argsC : List Val} {kC : Cont} {mC mC' : Mem} {tC : Trace} {vC : Val}
    (hreachC : ReachableCall q fdC_fastlz_compress_level argsC kC mC)
    (hpreC : CompressLevelPreC 2 mC argsC x)
    (hevalC : CSem_eval_call LibcSpecMay.libcMay q fdC_fastlz_compress_level
      argsC mC tC vC mC')
    {argsD : List Val} {kD : Cont} {mD mD' : Mem} {tD : Trace} {vD : Val}
    (hreachD : ReachableCall q fdC_fastlz_decompress argsD kD mD)
    (hpreD : DecompressPreC mD argsD y)
    (hevalD : CSem_eval_call LibcSpecMay.libcMay q fdC_fastlz_decompress
      argsD mD tD vD mD') :
    Compress2PostC x argsC mC tC vC mC' ∧
    OutputSize x.input (compress2 x.input) (compress2Written x.input) ∧
    RoundTripPost x.input y mD tD vD mD' :=
  roundTrip_of_specs (compressLevel2_spec_any q hacc hc)
    (decompress_spec_any q hacc hc) (callee_fastlz_compress_level hc)
    (callee_fastlz_decompress hc)
    (compress2_output_size hpreC.buffers.len_pos
      (by have h := hpreC.buffers.len_int; omega)) hy
    (decompress_compress2 hmax (by have h := hpreC.buffers.len_int; omega))
    hreachC hpreC hevalC hreachD hpreD hevalD

theorem compress_decompress_any {q : CsyntaxProgram}
    (hacc : CsemTCBAnyWF.SafeCAcceptedWF q)
    (hc : ContainsC q Testing.FastLZAnyClient.FastLZLib)
    {x : CompressVarsC} {y : DecompressVarsC}
    (hy : y.input = compress x.input) (hmax : x.input.length ≤ y.maxout)
    {argsC : List Val} {kC : Cont} {mC mC' : Mem} {tC : Trace} {vC : Val}
    (hreachC : ReachableCall q fdC_fastlz_compress argsC kC mC)
    (hpreC : CompressPreC mC argsC x)
    (hevalC : CSem_eval_call LibcSpecMay.libcMay q fdC_fastlz_compress
      argsC mC tC vC mC')
    {argsD : List Val} {kD : Cont} {mD mD' : Mem} {tD : Trace} {vD : Val}
    (hreachD : ReachableCall q fdC_fastlz_decompress argsD kD mD)
    (hpreD : DecompressPreC mD argsD y)
    (hevalD : CSem_eval_call LibcSpecMay.libcMay q fdC_fastlz_decompress
      argsD mD tD vD mD') :
    CompressPostC x argsC mC tC vC mC' ∧
    OutputSize x.input (compress x.input) (compressWritten x.input) ∧
    RoundTripPost x.input y mD tD vD mD' :=
  roundTrip_of_specs (compress_spec_any q hacc hc)
    (decompress_spec_any q hacc hc) (callee_fastlz_compress hc)
    (callee_fastlz_decompress hc)
    (compress_output_size hpreC.buffers.len_pos
      (by have h := hpreC.buffers.len_int; omega)) hy
    (decompress_compress hmax (by have h := hpreC.buffers.len_int; omega))
    hreachC hpreC hevalC hreachD hpreD hevalD

end SafeCompCert.CsemDirect.FastLZ
