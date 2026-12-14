import SafeCompCert.CsemDirect.FastLZ.RefDec1

namespace SafeCompCert.FastLZDec

open SafeCompCert.FastLZRef

theorem lengthChainAux_zero (input : List Nat) (n len ip : Nat) :
    lengthChainAux input n 0 len ip = none := rfl

theorem lengthChainAux_succ_none {input : List Nat} {n f len ip : Nat}
    (h : ¬ ip + 2 ≤ n) : lengthChainAux input n (f + 1) len ip = none := by
  simp [lengthChainAux, h]

theorem lengthChainAux_succ_255 {input : List Nat} {n f len ip : Nat}
    (h : ip + 2 ≤ n) (hb : byteAt input ip = 255) :
    lengthChainAux input n (f + 1) len ip
      = lengthChainAux input n f (len + 255) (ip + 1) := by
  simp [lengthChainAux, h, hb]

theorem lengthChainAux_succ_final {input : List Nat} {n f len ip : Nat}
    (h : ip + 2 ≤ n) (hb : byteAt input ip ≠ 255) :
    lengthChainAux input n (f + 1) len ip
      = some (len + byteAt input ip, ip + 1) := by
  simp [lengthChainAux, h, hb]

structure ChainSpec (input : List Nat) (n len ip len' ip' : Nat) : Prop where
  ip_lt : ip < ip'
  ip_lt_n : ip' < n
  len_le : len ≤ len'
  length_le : IsBytes input → len' ≤ len + 255 * (ip' - ip)

theorem lengthChainAux_spec {input : List Nat} {n f len ip len' ip' : Nat}
    (h : lengthChainAux input n f len ip = some (len', ip')) :
    ChainSpec input n len ip len' ip' := by
  induction f generalizing len ip with
  | zero => simp [lengthChainAux] at h
  | succ f ih =>
    by_cases hb : ip + 2 ≤ n
    · by_cases h255 : byteAt input ip = 255
      · rw [lengthChainAux_succ_255 hb h255] at h
        have sp := ih h
        exact ⟨by have := sp.ip_lt; omega, sp.ip_lt_n,
          by have := sp.len_le; omega,
          fun hi => by have := sp.length_le hi; have := sp.ip_lt; omega⟩
      · rw [lengthChainAux_succ_final hb h255] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by omega, by omega, by omega,
          fun hi => by have := byteAt_lt_256 hi ip; omega⟩
    · rw [lengthChainAux_succ_none hb] at h; cases h

private theorem lengthChainAux_succ_of_some {input : List Nat} {n f len ip : Nat}
    {p : Nat × Nat} (h : lengthChainAux input n f len ip = some p) :
    lengthChainAux input n (f + 1) len ip = some p := by
  induction f generalizing len ip with
  | zero => simp [lengthChainAux] at h
  | succ f ih =>
    by_cases hb : ip + 2 ≤ n
    · by_cases h255 : byteAt input ip = 255
      · rw [lengthChainAux_succ_255 hb h255] at h ⊢; exact ih h
      · rw [lengthChainAux_succ_final hb h255] at h ⊢; exact h
    · rw [lengthChainAux_succ_none hb] at h; cases h

theorem lengthChainAux_of_le_of_some {input : List Nat} {n f g len ip : Nat}
    {p : Nat × Nat} (h : lengthChainAux input n f len ip = some p)
    (hfg : f ≤ g) : lengthChainAux input n g len ip = some p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hfg
  induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [show f + (d + 1) = (f + d) + 1 by omega]
    exact lengthChainAux_succ_of_some (ih (by omega))

theorem token2_literal {input : List Nat} {n maxout ctrl : Nat} {s : DState}
    (h : ctrl < 32) :
    token2 input n maxout ctrl s = literalToken input n maxout ctrl s := by
  simp [token2, h]

theorem token2_first (input : List Nat) (n maxout ctrl : Nat) (s : DState) :
    token2 input n maxout (ctrl % 32) s
      = literalToken input n maxout (ctrl % 32) s :=
  token2_literal (Nat.mod_lt _ (by omega))

theorem token2_short_none {input : List Nat} {n maxout ctrl : Nat} {s : DState}
    (h : 32 ≤ ctrl) (h6 : ctrl / 32 - 1 ≠ 6) (hip : n ≤ s.ip) :
    token2 input n maxout ctrl s = none := by
  simp [token2, show ¬ ctrl < 32 by omega, h6, show ¬ s.ip < n by omega]

theorem token2_short_near {input : List Nat} {n maxout ctrl : Nat} {s : DState}
    (h : 32 ≤ ctrl) (h6 : ctrl / 32 - 1 ≠ 6) (hip : s.ip < n)
    (hnear : ¬ (byteAt input s.ip = 255 ∧ ctrl % 32 = 31)) :
    token2 input n maxout ctrl s
      = decodedMatch maxout s (s.ip + 1) ((ctrl / 32 - 1 + 3) % 4294967296)
          ((ctrl % 32) * 256 + 1 + byteAt input s.ip) := by
  simp [token2, show ¬ ctrl < 32 by omega, h6, hip, hnear]

theorem token2_short_far {input : List Nat} {n maxout ctrl : Nat} {s : DState}
    (h : 32 ≤ ctrl) (h6 : ctrl / 32 - 1 ≠ 6) (hip : s.ip < n)
    (hfar : byteAt input s.ip = 255 ∧ ctrl % 32 = 31) (hb : s.ip + 1 + 2 < n) :
    token2 input n maxout ctrl s
      = decodedMatch maxout s (s.ip + 3) ((ctrl / 32 - 1 + 3) % 4294967296)
          (8192 + byteAt input (s.ip + 1) * 256 + byteAt input (s.ip + 2)) := by
  simp [token2, show ¬ ctrl < 32 by omega, h6, hip, hfar, hb]

theorem token2_short_far_none {input : List Nat} {n maxout ctrl : Nat} {s : DState}
    (h : 32 ≤ ctrl) (h6 : ctrl / 32 - 1 ≠ 6) (hip : s.ip < n)
    (hfar : byteAt input s.ip = 255 ∧ ctrl % 32 = 31) (hb : ¬ s.ip + 1 + 2 < n) :
    token2 input n maxout ctrl s = none := by
  simp [token2, show ¬ ctrl < 32 by omega, h6, hip, hfar, hb]

theorem token2_long_none {input : List Nat} {n maxout ctrl : Nat} {s : DState}
    (h6 : ctrl / 32 - 1 = 6)
    (hch : lengthChainAux input n (n + 1) 6 s.ip = none) :
    token2 input n maxout ctrl s = none := by
  simp [token2, not_lt_32_of_long h6, h6, hch]

theorem token2_long_near {input : List Nat} {n maxout ctrl len ip : Nat} {s : DState}
    (h6 : ctrl / 32 - 1 = 6)
    (hch : lengthChainAux input n (n + 1) 6 s.ip = some (len, ip))
    (hnear : ¬ (byteAt input ip = 255 ∧ ctrl % 32 = 31)) :
    token2 input n maxout ctrl s
      = decodedMatch maxout s (ip + 1) ((len + 3) % 4294967296)
          ((ctrl % 32) * 256 + 1 + byteAt input ip) := by
  simp [token2, not_lt_32_of_long h6, h6, hch, (lengthChainAux_spec hch).ip_lt_n,
    hnear]

theorem token2_long_far {input : List Nat} {n maxout ctrl len ip : Nat} {s : DState}
    (h6 : ctrl / 32 - 1 = 6)
    (hch : lengthChainAux input n (n + 1) 6 s.ip = some (len, ip))
    (hfar : byteAt input ip = 255 ∧ ctrl % 32 = 31) (hb : ip + 1 + 2 < n) :
    token2 input n maxout ctrl s
      = decodedMatch maxout s (ip + 3) ((len + 3) % 4294967296)
          (8192 + byteAt input (ip + 1) * 256 + byteAt input (ip + 2)) := by
  simp [token2, not_lt_32_of_long h6, h6, hch, (lengthChainAux_spec hch).ip_lt_n,
    hfar, hb]

theorem token2_long_far_none {input : List Nat} {n maxout ctrl len ip : Nat}
    {s : DState} (h6 : ctrl / 32 - 1 = 6)
    (hch : lengthChainAux input n (n + 1) 6 s.ip = some (len, ip))
    (hfar : byteAt input ip = 255 ∧ ctrl % 32 = 31) (hb : ¬ ip + 1 + 2 < n) :
    token2 input n maxout ctrl s = none := by
  simp [token2, not_lt_32_of_long h6, h6, hch, (lengthChainAux_spec hch).ip_lt_n,
    hfar, hb]

theorem token2_spec {input : List Nat} {n maxout ctrl : Nat} {s s' : DState}
    (h : token2 input n maxout ctrl s = some s') :
    TokenSpec input n maxout s s' := by
  by_cases h32 : ctrl < 32
  · rw [token2_literal h32] at h; exact literalToken_spec h
  · by_cases h6 : ctrl / 32 - 1 = 6
    · cases hch : lengthChainAux input n (n + 1) 6 s.ip with
      | none => rw [token2_long_none h6 hch] at h; cases h
      | some p =>
        obtain ⟨len, ip⟩ := p
        have sp := lengthChainAux_spec hch
        by_cases hfar : byteAt input ip = 255 ∧ ctrl % 32 = 31
        · by_cases hb : ip + 1 + 2 < n
          · rw [token2_long_far h6 hch hfar hb] at h
            exact decodedMatch_spec (by have := sp.ip_lt; omega) (by omega) h
          · rw [token2_long_far_none h6 hch hfar hb] at h; cases h
        · rw [token2_long_near h6 hch hfar] at h
          exact decodedMatch_spec (by have := sp.ip_lt; omega)
            (by have := sp.ip_lt_n; omega) h
    · by_cases hip : s.ip < n
      · by_cases hfar : byteAt input s.ip = 255 ∧ ctrl % 32 = 31
        · by_cases hb : s.ip + 1 + 2 < n
          · rw [token2_short_far (by omega) h6 hip hfar hb] at h
            exact decodedMatch_spec (by omega) (by omega) h
          · rw [token2_short_far_none (by omega) h6 hip hfar hb] at h; cases h
        · rw [token2_short_near (by omega) h6 hip hfar] at h
          exact decodedMatch_spec (by omega) (by omega) h
      · rw [token2_short_none (by omega) h6 (by omega)] at h; cases h

theorem decodeLoop2Aux_zero (input : List Nat) (n maxout ctrl : Nat) (s : DState) :
    decodeLoop2Aux input n maxout 0 ctrl s = ⟨0, s.out⟩ := rfl

theorem decodeLoop2Aux_none {input : List Nat} {n maxout f ctrl : Nat} {s : DState}
    (h : token2 input n maxout ctrl s = none) :
    decodeLoop2Aux input n maxout (f + 1) ctrl s = ⟨0, s.out⟩ := by
  simp [decodeLoop2Aux, h]

theorem decodeLoop2Aux_stop {input : List Nat} {n maxout f ctrl : Nat}
    {s s' : DState} (h : token2 input n maxout ctrl s = some s')
    (hstop : n ≤ s'.ip) :
    decodeLoop2Aux input n maxout (f + 1) ctrl s = ⟨s'.out.length, s'.out⟩ := by
  simp [decodeLoop2Aux, h, hstop]

theorem decodeLoop2Aux_cont {input : List Nat} {n maxout f ctrl : Nat}
    {s s' : DState} (h : token2 input n maxout ctrl s = some s')
    (hc : s'.ip < n) :
    decodeLoop2Aux input n maxout (f + 1) ctrl s
      = decodeLoop2Aux input n maxout f (byteAt input s'.ip)
          { s' with ip := s'.ip + 1 } := by
  simp [decodeLoop2Aux, h, show ¬ n ≤ s'.ip by omega]

theorem decodeLoop2Aux_spec {input : List Nat} {n maxout f ctrl : Nat}
    {s : DState} (h : s.out.length ≤ maxout) :
    LoopSpec input maxout s (decodeLoop2Aux input n maxout f ctrl s) := by
  induction f generalizing ctrl s with
  | zero => exact LoopSpec.error h
  | succ f ih =>
    cases htok : token2 input n maxout ctrl s with
    | none => rw [decodeLoop2Aux_none htok]; exact LoopSpec.error h
    | some s' =>
      by_cases hstop : n ≤ s'.ip
      · rw [decodeLoop2Aux_stop htok hstop]; exact LoopSpec.stop (token2_spec htok)
      · rw [decodeLoop2Aux_cont htok (by omega)]
        exact LoopSpec.cont (s'' := { s' with ip := s'.ip + 1 }) (token2_spec htok) rfl
          (ih (s := { s' with ip := s'.ip + 1 }) (token2_spec htok).out_le_maxout)

private theorem decodeLoop2Aux_succ_of_sufficient {input : List Nat}
    {n maxout f ctrl : Nat} {s : DState} (h : n - s.ip + 1 ≤ f) :
    decodeLoop2Aux input n maxout (f + 1) ctrl s
      = decodeLoop2Aux input n maxout f ctrl s := by
  induction f generalizing ctrl s with
  | zero => omega
  | succ f ih =>
    cases htok : token2 input n maxout ctrl s with
    | none => rw [decodeLoop2Aux_none htok, decodeLoop2Aux_none htok]
    | some s' =>
      by_cases hstop : n ≤ s'.ip
      · rw [decodeLoop2Aux_stop htok hstop, decodeLoop2Aux_stop htok hstop]
      · rw [decodeLoop2Aux_cont htok (by omega), decodeLoop2Aux_cont htok (by omega)]
        exact ih (s := { s' with ip := s'.ip + 1 })
          (show n - (s'.ip + 1) + 1 ≤ f from by
            have := (token2_spec htok).ip_lt; omega)

theorem decodeLoop2Aux_fuel_irrel {input : List Nat} {n maxout f g ctrl : Nat}
    {s : DState} (hf : n - s.ip + 1 ≤ f) (hg : n - s.ip + 1 ≤ g) :
    decodeLoop2Aux input n maxout f ctrl s
      = decodeLoop2Aux input n maxout g ctrl s :=
  fuel_irrel_of_succ (F := fun f => decodeLoop2Aux input n maxout f ctrl s)
    (fun _ hm => decodeLoop2Aux_succ_of_sufficient hm) hf hg

theorem decompress2_empty {input : List Nat} {maxout : Nat}
    (h : input.length = 0) : decompress2 input maxout = ⟨0, []⟩ := by
  simp [decompress2, h]

theorem decompress2_of_ne {input : List Nat} {maxout : Nat}
    (h : input.length ≠ 0) :
    decompress2 input maxout
      = decodeLoop2Aux input input.length maxout (input.length + 1)
          (byteAt input 0 % 32) { ip := 1, out := [] } := by
  simp [decompress2, h]

theorem decompress2_eq_loop_fuel {input : List Nat} {maxout f : Nat}
    (h : input.length ≠ 0) (hf : input.length ≤ f) :
    decompress2 input maxout
      = decodeLoop2Aux input input.length maxout f
          (byteAt input 0 % 32) { ip := 1, out := [] } := by
  rw [decompress2_of_ne h]
  exact decodeLoop2Aux_fuel_irrel
    (by show input.length - 1 + 1 ≤ input.length + 1; omega)
    (by show input.length - 1 + 1 ≤ f; omega)

theorem decompress2_spec (input : List Nat) (maxout : Nat) :
    LoopSpec input maxout { ip := 1, out := [] } (decompress2 input maxout) := by
  by_cases h : input.length = 0
  · rw [decompress2_empty h]; exact LoopSpec.error (by simp)
  · rw [decompress2_of_ne h]; exact decodeLoop2Aux_spec (by simp)

theorem decompress2_written_length_le (input : List Nat) (maxout : Nat) :
    (decompress2 input maxout).written.length ≤ maxout :=
  (decompress2_spec input maxout).written_le_maxout

theorem decompress2_ret_eq_zero_or_length (input : List Nat) (maxout : Nat) :
    (decompress2 input maxout).ret = 0
      ∨ (decompress2 input maxout).ret = (decompress2 input maxout).written.length :=
  (decompress2_spec input maxout).ret_eq_zero_or_length

theorem isBytes_decompress2 {input : List Nat} (h : IsBytes input) (maxout : Nat) :
    IsBytes (decompress2 input maxout).written :=
  (decompress2_spec input maxout).isBytes h (fun b hb => by cases hb)

theorem decompress_empty {input : List Nat} {maxout : Nat}
    (h : input.length = 0) : decompress input maxout = ⟨0, []⟩ := by
  simp [decompress, h]

theorem decompress_level1 {input : List Nat} {maxout : Nat}
    (h : input.length ≠ 0) (hl : byteAt input 0 / 32 = 0) :
    decompress input maxout = decompress1 input maxout := by
  simp [decompress, h, hl]

theorem decompress_level2 {input : List Nat} {maxout : Nat}
    (h : input.length ≠ 0) (hl : byteAt input 0 / 32 = 1) :
    decompress input maxout = decompress2 input maxout := by
  simp [decompress, h, hl]

theorem decompress_unknown {input : List Nat} {maxout : Nat}
    (h : input.length ≠ 0) (h0 : byteAt input 0 / 32 ≠ 0)
    (h1 : byteAt input 0 / 32 ≠ 1) : decompress input maxout = ⟨0, []⟩ := by
  simp [decompress, h, h0, h1]

theorem decompress_spec (input : List Nat) (maxout : Nat) :
    LoopSpec input maxout { ip := 1, out := [] } (decompress input maxout) := by
  by_cases h : input.length = 0
  · rw [decompress_empty h]; exact LoopSpec.error (by simp)
  · by_cases h0 : byteAt input 0 / 32 = 0
    · rw [decompress_level1 h h0]; exact decompress1_spec _ _
    · by_cases h1 : byteAt input 0 / 32 = 1
      · rw [decompress_level2 h h1]; exact decompress2_spec _ _
      · rw [decompress_unknown h h0 h1]; exact LoopSpec.error (by simp)

theorem decompress_written_length_le (input : List Nat) (maxout : Nat) :
    (decompress input maxout).written.length ≤ maxout :=
  (decompress_spec input maxout).written_le_maxout

theorem decompress_ret_eq_zero_or_length (input : List Nat) (maxout : Nat) :
    (decompress input maxout).ret = 0
      ∨ (decompress input maxout).ret = (decompress input maxout).written.length :=
  (decompress_spec input maxout).ret_eq_zero_or_length

theorem isBytes_decompress {input : List Nat} (h : IsBytes input) (maxout : Nat) :
    IsBytes (decompress input maxout).written :=
  (decompress_spec input maxout).isBytes h (fun b hb => by cases hb)

theorem decompress2C_of_ok {input : List Nat} {length maxout : Int}
    (h1 : 0 < length) (h2 : 0 ≤ maxout) :
    decompress2C input length maxout
      = decompress2 (input.take length.toNat) maxout.toNat := by
  simp [decompress2C, show ¬ (length ≤ 0 ∨ maxout < 0) by omega]

theorem decompress2C_eq_zero {input : List Nat} {length maxout : Int}
    (h : length ≤ 0 ∨ maxout < 0) : decompress2C input length maxout = ⟨0, []⟩ := by
  simp [decompress2C, h]

theorem decompressC_of_ok {input : List Nat} {length maxout : Int}
    (h1 : 0 < length) (h2 : 0 ≤ maxout) :
    decompressC input length maxout
      = decompress (input.take length.toNat) maxout.toNat := by
  simp [decompressC, show ¬ (length ≤ 0 ∨ maxout < 0) by omega]

theorem decompressC_eq_zero {input : List Nat} {length maxout : Int}
    (h : length ≤ 0 ∨ maxout < 0) : decompressC input length maxout = ⟨0, []⟩ := by
  simp [decompressC, h]

end SafeCompCert.FastLZDec
