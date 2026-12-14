import SafeCompCert.CsemDirect.FastLZ.MainBuffers

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP

set_option maxRecDepth 100000

private def memByte (m : Mem) (b : Block) (i : Nat) : Nat :=
  match Mem.load .Mint8unsigned m b i with
  | some (.Vint w) => (Wrd.unsigned w).toNat
  | _ => 0

def mainInitBytes (m : Mem) (b : Block) (n : Nat) : List Nat :=
  (List.range n).map (memByte m b)

private def memByteOk (m : Mem) (b : Block) (i : Nat) : Bool :=
  match Mem.load .Mint8unsigned m b i with
  | some (.Vint w) => decide (0 ≤ Wrd.unsigned w ∧ Wrd.unsigned w < 256 ∧
      w = Wrd.repr 32 (Wrd.unsigned w))
  | _ => false

private def memBytesOk (m : Mem) (b : Block) (n : Nat) : Bool :=
  (List.range n).all fun i => memByteOk m b i

def mainInitCheck : Option Mem → Bool
  | some m => memBytesOk m fastlz_in1_blk 64 &&
      (memBytesOk m fastlz_in2_blk 64 &&
      (memBytesOk m fastlz_in3_blk 32 &&
      (memBytesOk m fastlz_dec1_blk 11 &&
      (memBytesOk m fastlz_dec2_blk 11 &&
      (Mem.rangePerm m fastlz_out1_blk 0 (0 + 68) .Cur .Writable &&
      (Mem.rangePerm m fastlz_out2_blk 0 (0 + 68) .Cur .Writable &&
      (Mem.rangePerm m fastlz_out3_blk 0 (0 + 35) .Cur .Writable &&
      (Mem.rangePerm m fastlz_neg_out1_blk 0 (0 + 1) .Cur .Writable &&
      (Mem.rangePerm m fastlz_neg_out2_blk 0 (0 + 1) .Cur .Writable &&
      (Mem.rangePerm m fastlz_neg_out3_blk 0 (0 + 1) .Cur .Writable &&
      (Mem.rangePerm m fastlz_dec1_out_blk 0 (0 + 64) .Cur .Writable &&
        Mem.rangePerm m fastlz_dec2_out_blk 0 (0 + 64) .Cur .Writable)))))))))))
  | none => false

theorem mainInitCheck_p : mainInitCheck (Genv.initMem p.toProgram) = true := by
  decide +kernel

private theorem memByte_spec {m : Mem} {b : Block} {i : Nat}
    (h : memByteOk m b i = true) :
    memByte m b i < 256 ∧ Mem.load .Mint8unsigned m b i =
      some (.Vint (Wrd.repr 32 (memByte m b i))) := by
  unfold memByteOk at h
  split at h
  · rename_i _ w heq
    obtain ⟨h0, h256, hw⟩ := of_decide_eq_true h
    have hb : memByte m b i = (Wrd.unsigned w).toNat := by
      unfold memByte; rw [heq]
    rw [hb, heq]
    exact ⟨by omega, by rw [Int.toNat_of_nonneg h0]; exact congrArg (fun z => some (Val.Vint z)) hw⟩
  · cases h

private theorem nBytesIn_of_memBytesOk {m : Mem} {b : Block} {n : Nat}
    (h : memBytesOk m b n = true) : NBytesIn m b 0 (mainInitBytes m b n) := by
  have hbyte : ∀ i, i < n → memByte m b i < 256 ∧
      Mem.load .Mint8unsigned m b i =
        some (.Vint (Wrd.repr 32 (memByte m b i))) := fun i hi =>
    memByte_spec (List.all_eq_true.1 h i (List.mem_range.2 hi))
  refine NBytesIn.ofBytesAt ⟨fun x hx => ?_, fun i hi => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := by
      simpa [mainInitBytes] using hx
    exact (hbyte i hi).1
  · have hi' : i < n := by simpa [mainInitBytes] using hi
    have hget : (mainInitBytes m b n)[i] = memByte m b i := by
      simp [mainInitBytes]
    rw [hget]
    simpa using (hbyte i hi').2

theorem mainInit_initMem {m₀ : Mem} (hm : Genv.initMem p.toProgram = some m₀) :
    ∃ x, MainInit m₀ x := by
  have h := mainInitCheck_p
  rw [hm] at h
  simp only [mainInitCheck, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact ⟨⟨mainInitBytes m₀ fastlz_in1_blk 64, mainInitBytes m₀ fastlz_in2_blk 64,
      mainInitBytes m₀ fastlz_in3_blk 32, mainInitBytes m₀ fastlz_dec1_blk 11,
      mainInitBytes m₀ fastlz_dec2_blk 11⟩,
    { in1_length := by simp [mainInitBytes]
      in2_length := by simp [mainInitBytes]
      in3_length := by simp [mainInitBytes]
      dec1_length := by simp [mainInitBytes]
      dec2_length := by simp [mainInitBytes]
      in1_at := nBytesIn_of_memBytesOk h1
      in2_at := nBytesIn_of_memBytesOk h2
      in3_at := nBytesIn_of_memBytesOk h3
      dec1_at := nBytesIn_of_memBytesOk h4
      dec2_at := nBytesIn_of_memBytesOk h5
      out1_wr := h6
      out2_wr := h7
      out3_wr := h8
      neg_out1_wr := h9
      neg_out2_wr := h10
      neg_out3_wr := h11
      dec1_out_wr := h12
      dec2_out_wr := h13 }⟩

theorem initMem_mainInit :
    ∃ m₀ x, Genv.initMem p.toProgram = some m₀ ∧ MainInit m₀ x := by
  cases hm : Genv.initMem p.toProgram with
  | none =>
    have h := mainInitCheck_p
    rw [hm] at h
    cases h
  | some m₀ =>
    obtain ⟨x, hx⟩ := mainInit_initMem hm
    exact ⟨m₀, x, rfl, hx⟩

end SafeCompCert.CsemDirect.FastLZ
