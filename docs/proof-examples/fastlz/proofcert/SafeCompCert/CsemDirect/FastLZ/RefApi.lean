import SafeCompCert.CsemDirect.FastLZ.RefContent1
import SafeCompCert.CsemDirect.FastLZ.RefContent2

namespace SafeCompCert.FastLZ.RefApi

open SafeCompCert.FastLZRef
open SafeCompCert.FastLZ.RefComp
open SafeCompCert.FastLZ.RefTokens
open SafeCompCert.FastLZ.RefRoundTrip
open SafeCompCert.FastLZ.RefContent
open SafeCompCert.FastLZ.RefContent1
open SafeCompCert.FastLZ.RefContent2

theorem compress1_ge_four {input : List Nat} (h : 4 ≤ input.length) :
    compress1 input = finalBytes (compress1State input) := by
  unfold compress1
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem compress1Written_ge_four {input : List Nat} (h : 4 ≤ input.length) :
    compress1Written input = finalWritten (compress1State input) := by
  unfold compress1Written
  rw [ite_eq_right (by omega)]

theorem compress1Written_lt_four {input : List Nat} (h : input.length < 4) :
    compress1Written input = compress1 input := by
  unfold compress1Written; rw [ite_eq_left h]

private theorem tokenSeq_input {enc : Nat → Nat → List Nat}
    {ok : Nat → Nat → Prop} {input : List Nat}
    (h0 : 0 < input.length) (h32 : input.length ≤ 32) :
    TokenSeq enc ok input 0 ((input.length - 1) :: input) input.length := by
  have ht := (TokenSeq.nil (enc := enc) (ok := ok) (x := input) 0).append_literal
    (bs := input) h0 h32 (by simp) (by simp)
  simpa using ht

private theorem eq_nil_of_length_zero {input : List Nat} (h : input.length = 0) :
    input = [] := List.length_eq_zero_iff.mp h

theorem decompress1_compress1 {input : List Nat} {maxout : Nat}
    (hmax : input.length ≤ maxout) :
    decompress1 (compress1 input) maxout = ⟨input.length, input⟩ := by
  by_cases h0 : input.length = 0
  · rw [(RefLoop1.compress1_of_length_zero h0).1, eq_nil_of_length_zero h0]
    rfl
  · by_cases h4 : input.length < 4
    · rw [(RefLoop1.compress1_of_length_lt_four (by omega) h4).1]
      exact decompress1_of_tokenSeq (tokenSeq_input (by omega) (by omega))
        (by omega) hmax
    · rw [compress1_ge_four (by omega)]
      exact decompress1_of_tokenSeq (compress1State_final_tokens (by omega))
        (by omega) hmax

theorem decompress_compress1 {input : List Nat} {maxout : Nat}
    (hmax : input.length ≤ maxout) :
    decompress (compress1 input) maxout = ⟨input.length, input⟩ := by
  by_cases h0 : input.length = 0
  · rw [(RefLoop1.compress1_of_length_zero h0).1, eq_nil_of_length_zero h0]
    rfl
  · by_cases h4 : input.length < 4
    · rw [(RefLoop1.compress1_of_length_lt_four (by omega) h4).1]
      exact decompress_of_tokenSeq1 (tokenSeq_input (by omega) (by omega))
        (by omega) hmax
    · rw [compress1_ge_four (by omega)]
      exact decompress_of_tokenSeq1 (compress1State_final_tokens (by omega))
        (by omega) hmax

theorem compress2State_ends_in_literal {input : List Nat}
    (hn : 4 ≤ input.length) :
    ∃ t bs b, finalBytes (compress2State input) = t ++ (bs.length - 1) :: bs
      ∧ TokenSeq2 input 0 t b ∧ 1 ≤ bs.length ∧ bs.length ≤ 32
      ∧ bs = (input.drop b).take bs.length ∧ b + bs.length = input.length := by
  obtain ⟨t, bs, b, hf, ht, h1, h32, hbs, hcov⟩ := (compress2State_content hn).2.2
  rw [(compress2State_content hn).2.1] at hcov
  exact ⟨t, bs, b, hf, ht, h1, h32, hbs, hcov⟩

theorem decompress2_compress2 {input : List Nat} {maxout : Nat}
    (hmax : input.length ≤ maxout) (hx : input.length ≤ 4294967296) :
    decompress2 (compress2 input) maxout = ⟨input.length, input⟩ := by
  by_cases h0 : input.length = 0
  · rw [RefLoop2.compress2_of_length_zero h0, eq_nil_of_length_zero h0]
    rfl
  · by_cases h4 : input.length < 4
    · rw [RefLoop2.compress2_of_lt_four (by omega) h4]
      have h := decompress2_of_tokenSeq_literal (x := input) (s := [])
        (bs := input) (b := 0) (TokenSeq.nil 0) hx (by omega) (by omega)
        (by simp) (by simp) hmax
      simpa using h
    · obtain ⟨t, bs, b, hf, ht, h1, h32, hbs, hcov⟩ :=
        compress2State_ends_in_literal (input := input) (by omega)
      rw [RefLoop2.compress2_ge_four (by omega), hf]
      exact decompress2_mark2_of_tokenSeq_literal ht hx h1 h32 hbs hcov hmax

theorem decompress_compress2 {input : List Nat} {maxout : Nat}
    (hmax : input.length ≤ maxout) (hx : input.length ≤ 4294967296) :
    decompress (compress2 input) maxout = ⟨input.length, input⟩ := by
  by_cases h0 : input.length = 0
  · rw [RefLoop2.compress2_of_length_zero h0, eq_nil_of_length_zero h0]
    rfl
  · by_cases h4 : input.length < 4
    ·
      rw [RefLoop2.compress2_of_lt_four (by omega) h4]
      exact decompress_of_tokenSeq1 (tokenSeq_input (by omega) (by omega))
        (by omega) hmax
    · obtain ⟨t, bs, b, hf, ht, h1, h32, hbs, hcov⟩ :=
        compress2State_ends_in_literal (input := input) (by omega)
      rw [RefLoop2.compress2_ge_four (by omega), hf]
      exact decompress_mark2_of_tokenSeq_literal ht hx h1 h32 hbs hcov hmax

theorem decompress_compress1_length (input : List Nat) :
    decompress (compress1 input) input.length = ⟨input.length, input⟩ :=
  decompress_compress1 (Nat.le_refl _)

theorem decompress_compress2_length (input : List Nat)
    (hx : input.length ≤ 4294967296) :
    decompress (compress2 input) input.length = ⟨input.length, input⟩ :=
  decompress_compress2 (Nat.le_refl _) hx

theorem decompress1_compress1_length (input : List Nat) :
    decompress1 (compress1 input) input.length = ⟨input.length, input⟩ :=
  decompress1_compress1 (Nat.le_refl _)

theorem decompress2_compress2_length (input : List Nat)
    (hx : input.length ≤ 4294967296) :
    decompress2 (compress2 input) input.length = ⟨input.length, input⟩ :=
  decompress2_compress2 (Nat.le_refl _) hx

theorem compress_of_lt {input : List Nat} (h : input.length < 65536) :
    compress input = compress1 input := by
  unfold compress; rw [ite_eq_left h]

theorem compress_of_ge {input : List Nat} (h : 65536 ≤ input.length) :
    compress input = compress2 input := by
  unfold compress; rw [ite_eq_right (by omega)]

theorem decompress_compress {input : List Nat} {maxout : Nat}
    (hmax : input.length ≤ maxout) (hx : input.length ≤ 4294967296) :
    decompress (compress input) maxout = ⟨input.length, input⟩ := by
  by_cases h : input.length < 65536
  · rw [compress_of_lt h]; exact decompress_compress1 hmax
  · rw [compress_of_ge (by omega)]; exact decompress_compress2 hmax hx

theorem decompress_compress_length (input : List Nat)
    (hx : input.length ≤ 4294967296) :
    decompress (compress input) input.length = ⟨input.length, input⟩ :=
  decompress_compress (Nat.le_refl _) hx

theorem decompress_compressLevel_one {input : List Nat} {maxout : Nat}
    (hmax : input.length ≤ maxout) :
    decompress (compressLevel 1 input) maxout = ⟨input.length, input⟩ := by
  unfold compressLevel; rw [ite_eq_left rfl]; exact decompress_compress1 hmax

theorem decompress_compressLevel_two {input : List Nat} {maxout : Nat}
    (hmax : input.length ≤ maxout) (hx : input.length ≤ 4294967296) :
    decompress (compressLevel 2 input) maxout = ⟨input.length, input⟩ := by
  unfold compressLevel
  rw [ite_eq_right (by omega), ite_eq_left rfl]
  exact decompress_compress2 hmax hx

theorem compress1Written_eq_or (input : List Nat) :
    compress1Written input = compress1 input
      ∨ compress1Written input = compress1 input ++ [31] := by
  by_cases h4 : input.length < 4
  · exact Or.inl (compress1Written_lt_four h4)
  · rw [compress1Written_ge_four (by omega), compress1_ge_four (by omega)]
    exact finalWritten_eq_or _

private theorem mark2_append_of_ne {xs ys : List Nat} (h : xs ≠ []) :
    mark2 (xs ++ ys) = mark2 xs ++ ys := by
  cases xs with
  | nil => exact absurd rfl h
  | cons b bs => rfl

theorem compress2Written_eq_or (input : List Nat) :
    compress2Written input = compress2 input
      ∨ compress2Written input = compress2 input ++ [31] := by
  by_cases h4 : input.length < 4
  · exact Or.inl (RefLoop2.compress2Written_of_lt_four h4)
  · obtain ⟨t, bs, b, hf, -⟩ :=
      compress2State_ends_in_literal (input := input) (by omega)
    have hne : finalBytes (compress2State input) ≠ [] := by
      rw [hf]; simp
    rw [RefLoop2.compress2Written_ge_four (by omega),
      RefLoop2.compress2_ge_four (by omega)]
    cases finalWritten_eq_or (compress2State input) with
    | inl h => exact Or.inl (by rw [h])
    | inr h => exact Or.inr (by rw [h, mark2_append_of_ne hne])

theorem compress1Written_length_le_all (input : List Nat) :
    (compress1Written input).length
      ≤ input.length + input.length / 32 + 1 := by
  by_cases h0 : input.length = 0
  · rw [(RefLoop1.compress1_of_length_zero h0).2]; simp [h0]
  · by_cases h4 : input.length < 4
    · rw [(RefLoop1.compress1_of_length_lt_four (by omega) h4).2]; simp
    · rw [compress1Written_ge_four (by omega), finalWritten_length]
      exact (compress1State_content (by omega)).1.physLen_le

theorem compress2Written_length_le_all (input : List Nat) :
    (compress2Written input).length
      ≤ input.length + input.length / 32 + 1 := by
  by_cases h0 : input.length = 0
  · rw [RefLoop2.compress2Written_of_lt_four (by omega),
      RefLoop2.compress2_of_length_zero h0]; simp [h0]
  · by_cases h4 : input.length < 4
    · rw [RefLoop2.compress2Written_of_lt_four h4,
        RefLoop2.compress2_of_lt_four (by omega) h4]; simp
    · rw [RefLoop2.compress2Written_ge_four (by omega), RefLoop2.mark2_length,
        finalWritten_length]
      exact (compress2State_content (by omega)).1.physLen_le

theorem compress1Written_length_le_add_two (input : List Nat) :
    (compress1Written input).length
      ≤ input.length + input.length / 32 + 2 := by
  have := compress1Written_length_le_all input; omega

theorem compress2Written_length_le_add_two (input : List Nat) :
    (compress2Written input).length
      ≤ input.length + input.length / 32 + 2 := by
  have := compress2Written_length_le_all input; omega

theorem compress1_length_le_all (input : List Nat) :
    (compress1 input).length ≤ input.length + (input.length + 31) / 32 := by
  by_cases h0 : input.length = 0
  · rw [(RefLoop1.compress1_of_length_zero h0).1]; simp [h0]
  · by_cases h4 : input.length < 4
    · rw [(RefLoop1.compress1_of_length_lt_four (by omega) h4).1]; simp; omega
    · rw [compress1_ge_four (by omega)]
      exact (compress1State_content (by omega)).1.finalBytes_length_le

theorem compress2_length_le_all (input : List Nat) :
    (compress2 input).length ≤ input.length + (input.length + 31) / 32 := by
  by_cases h0 : input.length = 0
  · rw [RefLoop2.compress2_of_length_zero h0]; simp [h0]
  · by_cases h4 : input.length < 4
    · rw [RefLoop2.compress2_of_lt_four (by omega) h4]; simp; omega
    · rw [RefLoop2.compress2_ge_four (by omega), RefLoop2.mark2_length]
      exact (compress2State_content (by omega)).1.finalBytes_length_le

theorem compress_length_le_all (input : List Nat) :
    (compress input).length ≤ input.length + (input.length + 31) / 32 := by
  by_cases h : input.length < 65536
  · rw [compress_of_lt h]; exact compress1_length_le_all input
  · rw [compress_of_ge (by omega)]; exact compress2_length_le_all input

theorem capacity_header (n : Nat) :
    n + n / 32 + 2 ≤ max 66 (n + (n + 19) / 20) := by omega

theorem capacity_header_sharp :
    64 + 64 / 32 + 2 = max 66 (64 + (64 + 19) / 20) := rfl

theorem compress1Written_length_le_header (input : List Nat) :
    (compress1Written input).length
      ≤ max 66 (input.length + (input.length + 19) / 20) :=
  Nat.le_trans (compress1Written_length_le_add_two input)
    (capacity_header input.length)

theorem compress2Written_length_le_header (input : List Nat) :
    (compress2Written input).length
      ≤ max 66 (input.length + (input.length + 19) / 20) :=
  Nat.le_trans (compress2Written_length_le_add_two input)
    (capacity_header input.length)

end SafeCompCert.FastLZ.RefApi
