import SafeCompCert.CsemDirect.FastLZ.RefDec

namespace SafeCompCert.FastLZDec

open SafeCompCert.FastLZRef

theorem long1_length_bounds {b : Nat} (hb : b < 256) :
    9 ≤ 6 + b + 3 ∧ 6 + b + 3 ≤ 264 := by omega

theorem token1_literal {input : List Nat} {n maxout ctrl : Nat} {s : DState}
    (h : ctrl < 32) :
    token1 input n maxout ctrl s = literalToken input n maxout ctrl s := by
  simp [token1, h]

theorem token1_first (input : List Nat) (n maxout ctrl : Nat) (s : DState) :
    token1 input n maxout (ctrl % 32) s
      = literalToken input n maxout (ctrl % 32) s :=
  token1_literal (Nat.mod_lt _ (by omega))

theorem token1_short {input : List Nat} {n maxout ctrl : Nat} {s : DState}
    (h : 32 ≤ ctrl) (h6 : ctrl / 32 - 1 ≠ 6) (hip : s.ip < n) :
    token1 input n maxout ctrl s
      = decodedMatch maxout s (s.ip + 1) (ctrl / 32 - 1 + 3)
          ((ctrl % 32) * 256 + 1 + byteAt input s.ip) := by
  simp [token1, show ¬ ctrl < 32 by omega, h6, hip]

theorem token1_short_none {input : List Nat} {n maxout ctrl : Nat} {s : DState}
    (h : 32 ≤ ctrl) (h6 : ctrl / 32 - 1 ≠ 6) (hip : n ≤ s.ip) :
    token1 input n maxout ctrl s = none := by
  simp [token1, show ¬ ctrl < 32 by omega, h6, show ¬ s.ip < n by omega]

theorem token1_long {input : List Nat} {n maxout ctrl : Nat} {s : DState}
    (h6 : ctrl / 32 - 1 = 6) (hb : s.ip + 2 ≤ n) :
    token1 input n maxout ctrl s
      = decodedMatch maxout s (s.ip + 1 + 1) (6 + byteAt input s.ip + 3)
          ((ctrl % 32) * 256 + 1 + byteAt input (s.ip + 1)) := by
  simp [token1, not_lt_32_of_long h6, h6, hb, show s.ip + 1 < n by omega]

theorem token1_long_none {input : List Nat} {n maxout ctrl : Nat} {s : DState}
    (h6 : ctrl / 32 - 1 = 6) (hb : ¬ s.ip + 2 ≤ n) :
    token1 input n maxout ctrl s = none := by
  simp [token1, not_lt_32_of_long h6, h6, hb]

theorem token1_spec {input : List Nat} {n maxout ctrl : Nat} {s s' : DState}
    (h : token1 input n maxout ctrl s = some s') :
    TokenSpec input n maxout s s' := by
  by_cases h32 : ctrl < 32
  · rw [token1_literal h32] at h; exact literalToken_spec h
  · by_cases h6 : ctrl / 32 - 1 = 6
    · by_cases hb : s.ip + 2 ≤ n
      · rw [token1_long h6 hb] at h
        exact decodedMatch_spec (by omega) (by omega) h
      · rw [token1_long_none h6 hb] at h; cases h
    · by_cases hip : s.ip < n
      · rw [token1_short (by omega) h6 hip] at h
        exact decodedMatch_spec (by omega) (by omega) h
      · rw [token1_short_none (by omega) h6 (by omega)] at h; cases h

theorem decodeLoop1Aux_zero (input : List Nat) (n maxout ctrl : Nat) (s : DState) :
    decodeLoop1Aux input n maxout 0 ctrl s = ⟨0, s.out⟩ := rfl

theorem decodeLoop1Aux_none {input : List Nat} {n maxout f ctrl : Nat} {s : DState}
    (h : token1 input n maxout ctrl s = none) :
    decodeLoop1Aux input n maxout (f + 1) ctrl s = ⟨0, s.out⟩ := by
  simp [decodeLoop1Aux, h]

theorem decodeLoop1Aux_stop {input : List Nat} {n maxout f ctrl : Nat}
    {s s' : DState} (h : token1 input n maxout ctrl s = some s')
    (hstop : n < s'.ip + 2) :
    decodeLoop1Aux input n maxout (f + 1) ctrl s = ⟨s'.out.length, s'.out⟩ := by
  simp [decodeLoop1Aux, h, hstop]

theorem decodeLoop1Aux_cont {input : List Nat} {n maxout f ctrl : Nat}
    {s s' : DState} (h : token1 input n maxout ctrl s = some s')
    (hc : s'.ip + 2 ≤ n) :
    decodeLoop1Aux input n maxout (f + 1) ctrl s
      = decodeLoop1Aux input n maxout f (byteAt input s'.ip)
          { s' with ip := s'.ip + 1 } := by
  simp [decodeLoop1Aux, h, show ¬ n < s'.ip + 2 by omega]

theorem decodeLoop1Aux_spec {input : List Nat} {n maxout f ctrl : Nat}
    {s : DState} (h : s.out.length ≤ maxout) :
    LoopSpec input maxout s (decodeLoop1Aux input n maxout f ctrl s) := by
  induction f generalizing ctrl s with
  | zero => exact LoopSpec.error h
  | succ f ih =>
    cases htok : token1 input n maxout ctrl s with
    | none => rw [decodeLoop1Aux_none htok]; exact LoopSpec.error h
    | some s' =>
      by_cases hstop : n < s'.ip + 2
      · rw [decodeLoop1Aux_stop htok hstop]; exact LoopSpec.stop (token1_spec htok)
      · rw [decodeLoop1Aux_cont htok (by omega)]
        exact LoopSpec.cont (s'' := { s' with ip := s'.ip + 1 }) (token1_spec htok) rfl
          (ih (s := { s' with ip := s'.ip + 1 }) (token1_spec htok).out_le_maxout)

private theorem decodeLoop1Aux_succ_of_sufficient {input : List Nat}
    {n maxout f ctrl : Nat} {s : DState} (h : n - s.ip + 1 ≤ f) :
    decodeLoop1Aux input n maxout (f + 1) ctrl s
      = decodeLoop1Aux input n maxout f ctrl s := by
  induction f generalizing ctrl s with
  | zero => omega
  | succ f ih =>
    cases htok : token1 input n maxout ctrl s with
    | none => rw [decodeLoop1Aux_none htok, decodeLoop1Aux_none htok]
    | some s' =>
      by_cases hstop : n < s'.ip + 2
      · rw [decodeLoop1Aux_stop htok hstop, decodeLoop1Aux_stop htok hstop]
      · rw [decodeLoop1Aux_cont htok (by omega), decodeLoop1Aux_cont htok (by omega)]
        exact ih (s := { s' with ip := s'.ip + 1 })
          (show n - (s'.ip + 1) + 1 ≤ f from by
            have := (token1_spec htok).ip_lt; omega)

theorem decodeLoop1Aux_fuel_irrel {input : List Nat} {n maxout f g ctrl : Nat}
    {s : DState} (hf : n - s.ip + 1 ≤ f) (hg : n - s.ip + 1 ≤ g) :
    decodeLoop1Aux input n maxout f ctrl s
      = decodeLoop1Aux input n maxout g ctrl s :=
  fuel_irrel_of_succ (F := fun f => decodeLoop1Aux input n maxout f ctrl s)
    (fun _ hm => decodeLoop1Aux_succ_of_sufficient hm) hf hg

theorem decompress1_empty {input : List Nat} {maxout : Nat}
    (h : input.length = 0) : decompress1 input maxout = ⟨0, []⟩ := by
  simp [decompress1, h]

theorem decompress1_of_ne {input : List Nat} {maxout : Nat}
    (h : input.length ≠ 0) :
    decompress1 input maxout
      = decodeLoop1Aux input input.length maxout (input.length + 1)
          (byteAt input 0 % 32) { ip := 1, out := [] } := by
  simp [decompress1, h]

theorem decompress1_eq_loop_fuel {input : List Nat} {maxout f : Nat}
    (h : input.length ≠ 0) (hf : input.length ≤ f) :
    decompress1 input maxout
      = decodeLoop1Aux input input.length maxout f
          (byteAt input 0 % 32) { ip := 1, out := [] } := by
  rw [decompress1_of_ne h]
  exact decodeLoop1Aux_fuel_irrel
    (by show input.length - 1 + 1 ≤ input.length + 1; omega)
    (by show input.length - 1 + 1 ≤ f; omega)

theorem decompress1_spec (input : List Nat) (maxout : Nat) :
    LoopSpec input maxout { ip := 1, out := [] } (decompress1 input maxout) := by
  by_cases h : input.length = 0
  · rw [decompress1_empty h]; exact LoopSpec.error (by simp)
  · rw [decompress1_of_ne h]; exact decodeLoop1Aux_spec (by simp)

theorem decompress1_written_length_le (input : List Nat) (maxout : Nat) :
    (decompress1 input maxout).written.length ≤ maxout :=
  (decompress1_spec input maxout).written_le_maxout

theorem decompress1_ret_eq_zero_or_length (input : List Nat) (maxout : Nat) :
    (decompress1 input maxout).ret = 0
      ∨ (decompress1 input maxout).ret = (decompress1 input maxout).written.length :=
  (decompress1_spec input maxout).ret_eq_zero_or_length

theorem isBytes_decompress1 {input : List Nat} (h : IsBytes input) (maxout : Nat) :
    IsBytes (decompress1 input maxout).written :=
  (decompress1_spec input maxout).isBytes h (fun b hb => by cases hb)

theorem decompress1C_of_ok {input : List Nat} {length maxout : Int}
    (h1 : 0 < length) (h2 : 0 ≤ maxout) :
    decompress1C input length maxout
      = decompress1 (input.take length.toNat) maxout.toNat := by
  simp [decompress1C, show ¬ (length ≤ 0 ∨ maxout < 0) by omega]

theorem decompress1C_eq_zero {input : List Nat} {length maxout : Int}
    (h : length ≤ 0 ∨ maxout < 0) : decompress1C input length maxout = ⟨0, []⟩ := by
  simp [decompress1C, h]

end SafeCompCert.FastLZDec
