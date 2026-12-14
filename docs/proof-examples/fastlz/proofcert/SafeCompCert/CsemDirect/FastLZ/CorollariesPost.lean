import SafeCompCert.CsemDirect.FastLZ.RefApi
import SafeCompCert.Testing.FastLZSpec

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert SafeCompCert.CsemTCB SafeCompCert.Testing.FastLZSpec
open SafeCompCert.FastLZRef SafeCompCert.FastLZ.RefApi

private theorem token1_singleton (b maxout : Nat) :
    token1 [b] 1 maxout (b % 32) { ip := 1, out := [] } = none := by
  unfold token1 literalToken
  rw [ite_eq_left (Nat.mod_lt _ (by omega)), ite_eq_right (by simp)]

private theorem token2_singleton (b maxout : Nat) :
    token2 [b] 1 maxout (b % 32) { ip := 1, out := [] } = none := by
  unfold token2 literalToken
  rw [ite_eq_left (Nat.mod_lt _ (by omega)), ite_eq_right (by simp)]

theorem decompress_singleton (b maxout : Nat) :
    decompress [b] maxout = ⟨0, []⟩ := by
  unfold decompress decompress1 decompress2
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, byteAt,
    List.getD_cons_zero]
  by_cases h0 : b / 32 = 0
  · rw [ite_eq_right (by omega), ite_eq_left h0, ite_eq_right (by omega)]
    show decodeLoop1Aux [b] 1 maxout 2 (b % 32) { ip := 1, out := [] } = _
    unfold decodeLoop1Aux
    rw [token1_singleton]
  · by_cases h1 : b / 32 = 1
    · rw [ite_eq_right (by omega), ite_eq_right h0, ite_eq_left h1,
        ite_eq_right (by omega)]
      show decodeLoop2Aux [b] 1 maxout 2 (b % 32) { ip := 1, out := [] } = _
      unfold decodeLoop2Aux
      rw [token2_singleton]
    · rw [ite_eq_right (by omega), ite_eq_right h0, ite_eq_right h1]

theorem length_ge_two_of_decompress {bs input : List Nat} {maxout : Nat}
    (h1 : 1 ≤ input.length)
    (h : decompress bs maxout = ⟨input.length, input⟩) : 2 ≤ bs.length := by
  cases bs with
  | nil =>
      have hz : decompress ([] : List Nat) maxout = ⟨0, []⟩ := rfl
      rw [hz] at h
      have := congrArg DecodeResult.ret h
      simp at this
      omega
  | cons b bs =>
      cases bs with
      | nil =>
          rw [decompress_singleton] at h
          have := congrArg DecodeResult.ret h
          simp at this
          omega
      | cons c bs => simp

abbrev OutputSize (input out written : List Nat) : Prop :=
  2 ≤ out.length ∧
  out.length ≤ input.length + (input.length + 31) / 32 ∧
  out.length ≤ max 66 (input.length + (input.length + 19) / 20) ∧
  written.length ≤ input.length + input.length / 32 + 1

private theorem output_size_of {input out written : List Nat} {maxout : Nat}
    (h1 : 1 ≤ input.length)
    (hrt : decompress out maxout = ⟨input.length, input⟩)
    (hle : out.length ≤ input.length + (input.length + 31) / 32)
    (hwr : written.length ≤ input.length + input.length / 32 + 1) :
    OutputSize input out written := by
  have hc := capacity_header input.length
  exact ⟨length_ge_two_of_decompress h1 hrt, hle, by omega, hwr⟩

theorem headerCapacity_sufficient (n : Nat) :
    n + n / 32 + 2 ≤ max 66 (n + (n + 19) / 20) :=
  capacity_header n

theorem compress1_output_size {input : List Nat} (h1 : 1 ≤ input.length) :
    OutputSize input (compress1 input) (compress1Written input) :=
  output_size_of h1 (decompress_compress1_length input)
    (compress1_length_le_all input) (compress1Written_length_le_all input)

theorem compress2_output_size {input : List Nat} (h1 : 1 ≤ input.length)
    (hx : input.length ≤ 4294967296) :
    OutputSize input (compress2 input) (compress2Written input) :=
  output_size_of h1 (decompress_compress2_length input hx)
    (compress2_length_le_all input) (compress2Written_length_le_all input)

theorem compress_output_size {input : List Nat} (h1 : 1 ≤ input.length)
    (hx : input.length ≤ 4294967296) :
    OutputSize input (compress input) (compressWritten input) := by
  refine output_size_of h1 (decompress_compress_length input hx)
    (compress_length_le_all input) ?_
  unfold compressWritten
  split
  · exact compress1Written_length_le_all input
  · exact compress2Written_length_le_all input

abbrev decoderArgs (x : CompressVarsC) (out : List Nat) (bo : Block)
    (oo : Ptrofs) (maxout : Nat) : List Val :=
  [.Vptr x.bo x.oo, .Vint (Wrd.repr 32 out.length), .Vptr bo oo,
    .Vint (Wrd.repr 32 maxout)]

theorem decompressPre_of_compressPost {out written : List Nat}
    {x : CompressVarsC} {args : List Val} {m m' : Mem} {t : Trace} {v : Val}
    {bo : Block} {oo : Ptrofs} {maxout : Nat}
    (hbuf : CompressBuffersC m x)
    (hpost : CompressPostCOf out written x args m t v m')
    (h2 : 2 ≤ out.length)
    (hwr : WritableBytes m' bo (Ptrofs.unsigned oo) maxout)
    (hdisj : DisjointRanges x.bo (Ptrofs.unsigned x.oo) out.length
      bo (Ptrofs.unsigned oo) maxout)
    (hnowrap : Ptrofs.unsigned oo + maxout ≤ Ptrofs.maxUnsigned)
    (hmaxint : maxout ≤ 2147483647) :
    DecompressPreC m'
      (decoderArgs x out bo oo maxout)
      ⟨x.bo, x.oo, bo, oo, out, maxout⟩ := by
  obtain ⟨-, -, hout, -, hshape, hwritten, -, -, -, -⟩ := hpost
  have hle : out.length ≤ written.length := by
    cases hshape with
    | inl h => rw [h]; exact Nat.le_refl _
    | inr h => rw [h]; simp
  exact
    { args_eq := rfl
      input_at := hout
      output_wr := hwr
      disjoint := hdisj
      nowrap_in := by
        show Ptrofs.unsigned x.oo + out.length ≤ Ptrofs.maxUnsigned
        have h1 := hbuf.nowrap_out
        have h2' := hbuf.cap_ge
        omega
      nowrap_out := hnowrap
      len_ge := h2
      len_int := by
        show out.length ≤ 2147483647
        have := hbuf.len_int
        omega
      maxout_int := hmaxint }

abbrev RoundTripPost (input : List Nat) (y : DecompressVarsC) (m : Mem)
    (t : Trace) (v : Val) (m' : Mem) : Prop :=
  t = E0 ∧ v = .Vint (Wrd.repr 32 input.length) ∧
  BytesAt m' y.bo (Ptrofs.unsigned y.oo) input ∧
  BytesAt m' y.bi (Ptrofs.unsigned y.oi) y.input ∧
  Modifies (locRange y.bo (Ptrofs.unsigned y.oo)
    (Ptrofs.unsigned y.oo + input.length)) m m' ∧
  SafeCompCert.MemOldPerms.OldPermsKept m m' ∧
  WritableBytes m' y.bo (Ptrofs.unsigned y.oo) y.maxout

theorem decompressPost_roundTrip {input : List Nat} {y : DecompressVarsC}
    {args : List Val} {m m' : Mem} {t : Trace} {v : Val}
    (hrt : decompress y.input y.maxout = ⟨input.length, input⟩)
    (hpost : DecompressPostC y args m t v m') :
    RoundTripPost input y m t v m' := by
  unfold DecompressPostC DecompressPostCOf at hpost
  rw [hrt] at hpost
  obtain ⟨h1, h2, h3, -, -, h6, h7, h8, h9⟩ := hpost
  exact ⟨h1, h2, h3, h6, h7, h8, h9⟩

end SafeCompCert.CsemDirect.FastLZ
