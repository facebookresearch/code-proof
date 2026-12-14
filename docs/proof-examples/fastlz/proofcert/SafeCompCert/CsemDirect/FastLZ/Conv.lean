import SafeCompCert.CsemDirect.FastLZ.RefDec2
import SafeCompCert.CsemDirect.FastLZ.SpecComp
import SafeCompCert.CsemDirect.FastLZ.SpecDec

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP

variable {m m' : Mem} {args : List Val} {t : Trace} {v : Val}

theorem decPre_of_trusted {x : Testing.FastLZSpec.DecompressVarsC}
    (h : Testing.FastLZSpec.DecompressPreC m args x) : DecPre m args x where
  args_eq := h.args_eq
  input_in := NBytesIn.ofBytesAt h.input_at
  output_wr := writableBytes_iff_spec.2 h.output_wr
  disjoint := h.disjoint
  nowrap_in := h.nowrap_in
  nowrap_out := h.nowrap_out
  len_ge := h.len_ge
  len_int := h.len_int
  maxout_int := h.maxout_int

theorem decPost_trusted_of {r : SafeCompCert.FastLZRef.DecodeResult}
    {x : Testing.FastLZSpec.DecompressVarsC}
    (hle : r.written.length ≤ x.maxout)
    (hret : r.ret = 0 ∨ r.ret = r.written.length)
    (h : DecPost r x m t v m') :
    Testing.FastLZSpec.DecompressPostCOf r x args m t v m' :=
  ⟨h.trace, h.ret, h.written_in.bytesAt, hle, hret, h.input_in.bytesAt,
    h.frame, old_of_pk h.perms, writableBytes_iff_spec.1 h.output_wr⟩

theorem decPost_trusted_of_eq {r : SafeCompCert.FastLZRef.DecodeResult}
    {x : Testing.FastLZSpec.DecompressVarsC}
    (hr : SafeCompCert.FastLZRef.decompress x.input x.maxout = r)
    (hle : r.written.length ≤ x.maxout)
    (hret : r.ret = 0 ∨ r.ret = r.written.length)
    (h : DecPost r x m t v m') :
    Testing.FastLZSpec.DecompressPostC x args m t v m' := by
  unfold Testing.FastLZSpec.DecompressPostC
  rw [hr]
  exact decPost_trusted_of hle hret h

theorem decompress1Post_trusted {x : Testing.FastLZSpec.DecompressVarsC}
    (hn : x.input.length ≠ 0)
    (hl : SafeCompCert.FastLZRef.byteAt x.input 0 / 32 = 0)
    (h : DecPost (SafeCompCert.FastLZRef.decompress1 x.input x.maxout)
      x m t v m') :
    Testing.FastLZSpec.DecompressPostC x args m t v m' :=
  decPost_trusted_of_eq (SafeCompCert.FastLZDec.decompress_level1 hn hl)
    (SafeCompCert.FastLZDec.decompress1_written_length_le _ _)
    (SafeCompCert.FastLZDec.decompress1_ret_eq_zero_or_length _ _) h

theorem decompress2Post_trusted {x : Testing.FastLZSpec.DecompressVarsC}
    (hn : x.input.length ≠ 0)
    (hl : SafeCompCert.FastLZRef.byteAt x.input 0 / 32 = 1)
    (h : DecPost (SafeCompCert.FastLZRef.decompress2 x.input x.maxout)
      x m t v m') :
    Testing.FastLZSpec.DecompressPostC x args m t v m' :=
  decPost_trusted_of_eq (SafeCompCert.FastLZDec.decompress_level2 hn hl)
    (SafeCompCert.FastLZDec.decompress2_written_length_le _ _)
    (SafeCompCert.FastLZDec.decompress2_ret_eq_zero_or_length _ _) h

theorem compBufPre_of_buffers {x : Testing.FastLZSpec.CompressVarsC}
    (hargs : args = [.Vptr x.bi x.oi, .Vint (Wrd.repr 32 x.input.length),
      .Vptr x.bo x.oo])
    (h : Testing.FastLZSpec.CompressBuffersC m x) :
    CompBufPre m args x where
  args_eq := hargs
  input_in := NBytesIn.ofBytesAt h.input_at
  output_wr := writableBytes_iff_spec.2 h.output_wr
  disjoint := h.disjoint
  cap_ge := h.cap_ge
  nowrap_in := h.nowrap_in
  nowrap_out := h.nowrap_out
  len_pos := h.len_pos
  len_int := h.len_int

theorem compBufPre_of_level {lvl : Nat}
    {x : Testing.FastLZSpec.CompressVarsC}
    (h : Testing.FastLZSpec.CompressLevelPreC lvl m args x) :
    CompBufPre m [.Vptr x.bi x.oi, .Vint (Wrd.repr 32 x.input.length),
      .Vptr x.bo x.oo] x :=
  compBufPre_of_buffers rfl h.buffers

theorem compBufPre_of_compress {x : Testing.FastLZSpec.CompressVarsC}
    (h : Testing.FastLZSpec.CompressPreC m args x) :
    CompBufPre m args x :=
  compBufPre_of_buffers h.args_eq h.buffers

theorem compZeroPre_of_level {lvl : Nat}
    {x : Testing.FastLZSpec.ZeroVarsC}
    (h : Testing.FastLZSpec.CompressLevelZeroPreC lvl m args x) :
    CompZeroPre m [x.input, .Vint (Wrd.repr 32 x.length), x.output] x where
  args_eq := rfl
  length_int := h.length_int
  length_zero := h.length_zero
  input_ptr := h.input_ptr
  output_ptr := h.output_ptr

theorem compZeroPre_of_compress {x : Testing.FastLZSpec.ZeroVarsC}
    (h : Testing.FastLZSpec.CompressZeroPreC m args x) :
    CompZeroPre m args x where
  args_eq := h.args_eq
  length_int := h.length_int
  length_zero := h.length_zero
  input_ptr := h.input_ptr
  output_ptr := h.output_ptr

theorem compNegativePre_of_level {lvl : Nat}
    {x : Testing.FastLZSpec.CompressNegativeVarsC}
    (h : Testing.FastLZSpec.CompressLevelNegativePreC lvl m args x) :
    CompNegativePre m [x.input, .Vint (Wrd.repr 32 x.length),
      .Vptr x.bo x.oo] x where
  args_eq := rfl
  length_int := h.length_int
  length_neg := h.length_neg
  input_ptr := h.input_ptr
  output_wr := writableBytes_iff_spec.2 h.output_wr

theorem compNegativePre_of_compress
    {x : Testing.FastLZSpec.CompressNegativeVarsC}
    (h : Testing.FastLZSpec.CompressNegativePreC m args x) :
    CompNegativePre m args x where
  args_eq := h.args_eq
  length_int := h.length_int
  length_neg := h.length_neg
  input_ptr := h.input_ptr
  output_wr := writableBytes_iff_spec.2 h.output_wr

theorem zeroPost_trusted {X : Type} {x : X} (h : ZeroPost m t v m') :
    Testing.FastLZSpec.ReturnZeroPostC x args m t v m' :=
  ⟨h.trace, h.ret, h.frame, old_of_modifies_false h.frame⟩

theorem negativePost_trusted {x : Testing.FastLZSpec.CompressNegativeVarsC}
    (h : CompNegativePost x m t v m') :
    Testing.FastLZSpec.CompressNegativePostC x args m t v m' :=
  ⟨h.trace, h.ret, h.written_in.bytesAt, h.frame, old_of_pk h.perms,
    writableBytes_iff_spec.1 h.output_wr⟩

theorem compBufPost_trusted {out written : List Nat}
    {x : Testing.FastLZSpec.CompressVarsC}
    (hrel : written = out ∨ written = out ++ [31])
    (hbound : written.length ≤ x.input.length + x.input.length / 32 + 2)
    (h : CompBufPost out written x m t v m') :
    Testing.FastLZSpec.CompressPostCOf out written x args m t v m' := by
  have hout : NBytesIn m' x.bo (Ptrofs.unsigned x.oo) out := by
    rcases hrel with h1 | h1
    · rw [h1] at h
      exact h.written_in
    · rw [h1] at h
      exact h.written_in.split_append.1
  exact ⟨h.trace, h.ret, hout.bytesAt, h.written_in.bytesAt, hrel, hbound,
    h.input_in.bytesAt, h.frame, old_of_pk h.perms,
    writableBytes_iff_spec.1 h.output_wr⟩

theorem compress1Post_trusted {x : Testing.FastLZSpec.CompressVarsC}
    (hrel : SafeCompCert.FastLZRef.compress1Written x.input
        = SafeCompCert.FastLZRef.compress1 x.input
      ∨ SafeCompCert.FastLZRef.compress1Written x.input
        = SafeCompCert.FastLZRef.compress1 x.input ++ [31])
    (hbound : (SafeCompCert.FastLZRef.compress1Written x.input).length
      ≤ x.input.length + x.input.length / 32 + 2)
    (h : CompBufPost (SafeCompCert.FastLZRef.compress1 x.input)
      (SafeCompCert.FastLZRef.compress1Written x.input) x m t v m') :
    Testing.FastLZSpec.Compress1PostC x args m t v m' :=
  compBufPost_trusted hrel hbound h

theorem compress2Post_trusted {x : Testing.FastLZSpec.CompressVarsC}
    (hrel : SafeCompCert.FastLZRef.compress2Written x.input
        = SafeCompCert.FastLZRef.compress2 x.input
      ∨ SafeCompCert.FastLZRef.compress2Written x.input
        = SafeCompCert.FastLZRef.compress2 x.input ++ [31])
    (hbound : (SafeCompCert.FastLZRef.compress2Written x.input).length
      ≤ x.input.length + x.input.length / 32 + 2)
    (h : CompBufPost (SafeCompCert.FastLZRef.compress2 x.input)
      (SafeCompCert.FastLZRef.compress2Written x.input) x m t v m') :
    Testing.FastLZSpec.Compress2PostC x args m t v m' :=
  compBufPost_trusted hrel hbound h

theorem compressPost_trusted1 {x : Testing.FastLZSpec.CompressVarsC}
    (hn : x.input.length < 65536)
    (hrel : SafeCompCert.FastLZRef.compress1Written x.input
        = SafeCompCert.FastLZRef.compress1 x.input
      ∨ SafeCompCert.FastLZRef.compress1Written x.input
        = SafeCompCert.FastLZRef.compress1 x.input ++ [31])
    (hbound : (SafeCompCert.FastLZRef.compress1Written x.input).length
      ≤ x.input.length + x.input.length / 32 + 2)
    (h : CompBufPost (SafeCompCert.FastLZRef.compress1 x.input)
      (SafeCompCert.FastLZRef.compress1Written x.input) x m t v m') :
    Testing.FastLZSpec.CompressPostC x args m t v m' := by
  unfold Testing.FastLZSpec.CompressPostC
    SafeCompCert.FastLZRef.compress
    Testing.FastLZSpec.compressWritten
  rw [ite_eq_left hn, ite_eq_left hn]
  exact compBufPost_trusted hrel hbound h

theorem compressPost_trusted2 {x : Testing.FastLZSpec.CompressVarsC}
    (hn : ¬ x.input.length < 65536)
    (hrel : SafeCompCert.FastLZRef.compress2Written x.input
        = SafeCompCert.FastLZRef.compress2 x.input
      ∨ SafeCompCert.FastLZRef.compress2Written x.input
        = SafeCompCert.FastLZRef.compress2 x.input ++ [31])
    (hbound : (SafeCompCert.FastLZRef.compress2Written x.input).length
      ≤ x.input.length + x.input.length / 32 + 2)
    (h : CompBufPost (SafeCompCert.FastLZRef.compress2 x.input)
      (SafeCompCert.FastLZRef.compress2Written x.input) x m t v m') :
    Testing.FastLZSpec.CompressPostC x args m t v m' := by
  unfold Testing.FastLZSpec.CompressPostC
    SafeCompCert.FastLZRef.compress
    Testing.FastLZSpec.compressWritten
  rw [ite_eq_right hn, ite_eq_right hn]
  exact compBufPost_trusted hrel hbound h

end SafeCompCert.CsemDirect.FastLZ
