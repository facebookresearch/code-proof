import SafeCompCert.CsemDirect.FastLZ.RefStep1

namespace SafeCompCert.FastLZ.RefLoop1

open SafeCompCert.FastLZRef
open SafeCompCert.FastLZ.RefEncode
open SafeCompCert.FastLZ.RefComp
open SafeCompCert.FastLZ.RefStep1
open SafeCompCert.FastLZ.RefLoopGen

theorem compLoop1Aux_zero (input : List Nat) (n : Nat) (s : CState) :
    compLoop1Aux input n 0 s = s := rfl

theorem compLoop1Aux_succ (input : List Nat) (n fuel : Nat) (s : CState) :
    compLoop1Aux input n (fuel + 1) s =
      if s.ip + 13 < n then compLoop1Aux input n fuel (step1 input n s)
      else s := rfl

theorem compLoop1Aux_of_not_guard {input : List Nat} {n : Nat} {s : CState}
    (fuel : Nat) (h : ¬ s.ip + 13 < n) : compLoop1Aux input n fuel s = s :=
  guardedAux_of_not_guard (compLoop1Aux_zero input n) (compLoop1Aux_succ input n) fuel h

theorem cInv_compLoop1Aux {input : List Nat} {n : Nat} (hb : IsBytes input) :
    ∀ (fuel : Nat) {s : CState}, CInv n s →
      CInv n (compLoop1Aux input n fuel s) ∧ s.ip ≤ (compLoop1Aux input n fuel s).ip
        ∧ physLen s ≤ physLen (compLoop1Aux input n fuel s)
        ∧ s.out <+: (compLoop1Aux input n fuel s).out := fun fuel {s} h =>
  guardedAux_preserve (compLoop1Aux_zero input n) (compLoop1Aux_succ input n)
    (P := fun t => CInv n t ∧ s.ip ≤ t.ip ∧ physLen s ≤ physLen t ∧ s.out <+: t.out)
    (fun t hg ht => by
      have hs := cInv_step1 ht.1 hb hg
      exact ⟨hs.1, by omega, by omega, ht.2.2.2.trans (step1_out_prefix input n t)⟩)
    fuel ⟨h, Nat.le_refl _, Nat.le_refl _, ⟨[], List.append_nil _⟩⟩

theorem physLen_compLoop1Aux_le {input : List Nat} {n fuel : Nat} {s : CState}
    (h : CInv n s) (hb : IsBytes input) :
    physLen (compLoop1Aux input n fuel s) ≤ n + n / 32 + 1 :=
  physLen_le_of_cInv (cInv_compLoop1Aux hb fuel h).1

theorem compLoop1Aux_ip_add_le {input : List Nat} {n k : Nat} (hb : IsBytes input)
    (hk : k ≤ 3) :
    ∀ (fuel : Nat) {s : CState}, CInv n s → s.ip + k ≤ n →
      (compLoop1Aux input n fuel s).ip + k ≤ n := fun fuel {s} h hphase =>
  (guardedAux_preserve (compLoop1Aux_zero input n) (compLoop1Aux_succ input n)
    (P := fun t => CInv n t ∧ t.ip + k ≤ n)
    (fun t hg ht => by
      have hs := cInv_step1 ht.1 hb hg
      exact ⟨hs.1, by omega⟩)
    fuel ⟨h, hphase⟩).2

theorem compLoop1Aux_exit {input : List Nat} {n : Nat} (hb : IsBytes input) :
    ∀ (fuel : Nat) {s : CState}, CInv n s → n ≤ s.ip + fuel →
      ¬ (compLoop1Aux input n fuel s).ip + 13 < n := fun fuel {s} h hf =>
  (guardedAux_exit (compLoop1Aux_zero input n) (compLoop1Aux_succ input n)
    (fun _ hg => by omega)
    (fun _ hg h => by have hs := cInv_step1 h hb hg; exact ⟨hs.1, hs.2.1⟩)
    fuel h hf).2

theorem compLoop1Aux_succ_of_exit {input : List Nat} {n : Nat} :
    ∀ (fuel : Nat) {s : CState}, ¬ (compLoop1Aux input n fuel s).ip + 13 < n →
      compLoop1Aux input n (fuel + 1) s = compLoop1Aux input n fuel s :=
  guardedAux_succ_of_exit (compLoop1Aux_zero input n) (compLoop1Aux_succ input n)

theorem compLoop1Aux_add_of_exit {input : List Nat} {n fuel : Nat} {s : CState}
    (h : ¬ (compLoop1Aux input n fuel s).ip + 13 < n) :
    ∀ k : Nat, compLoop1Aux input n (fuel + k) s = compLoop1Aux input n fuel s :=
  guardedAux_add_of_exit (compLoop1Aux_zero input n) (compLoop1Aux_succ input n) h

theorem compLoop1Aux_fuel_irrel {input : List Nat} {n f g : Nat} {s : CState}
    (h : CInv n s) (hb : IsBytes input) (hf : n ≤ s.ip + f) (hg : n ≤ s.ip + g) :
    compLoop1Aux input n f s = compLoop1Aux input n g s :=
  guardedAux_fuel_irrel_of_exit (compLoop1Aux_zero input n) (compLoop1Aux_succ input n)
    (compLoop1Aux_exit hb f h hf) (compLoop1Aux_exit hb g h hg)

theorem compLoop1_initial_spec {input : List Nat} (hb : IsBytes input)
    (hn : 4 ≤ input.length) :
    CInv input.length (compLoop1Aux input input.length (input.length + 1)
        { ip := 2, out := [], pending := [byteAt input 0, byteAt input 1],
          htab := fun _ => 0 })
      ∧ ¬ (compLoop1Aux input input.length (input.length + 1)
          { ip := 2, out := [], pending := [byteAt input 0, byteAt input 1],
            htab := fun _ => 0 }).ip + 13 < input.length
      ∧ (compLoop1Aux input input.length (input.length + 1)
          { ip := 2, out := [], pending := [byteAt input 0, byteAt input 1],
            htab := fun _ => 0 }).ip + 2 ≤ input.length := by
  have h0 := cInv_initial (by omega) hb
  exact ⟨(cInv_compLoop1Aux hb _ h0).1,
    compLoop1Aux_exit hb _ h0 (by show input.length ≤ 2 + (input.length + 1); omega),
    compLoop1Aux_ip_add_le hb (by omega) _ h0 (by show 2 + 2 ≤ input.length; omega)⟩

theorem cInv_compress1State {input : List Nat} (hb : IsBytes input)
    (hn : 2 ≤ input.length) : CInv input.length (compress1State input) := by
  unfold compress1State
  dsimp only
  exact (cInv_leftoverAux hb _
    (cInv_compLoop1Aux hb _ (cInv_initial hn hb)).1).1

theorem compress1State_ip {input : List Nat} (hb : IsBytes input)
    (hn : 2 ≤ input.length) : (compress1State input).ip = input.length := by
  unfold compress1State
  dsimp only
  have hloop := (cInv_compLoop1Aux hb (input.length + 1) (cInv_initial hn hb)).1
  exact leftoverAux_ip _ hloop.ip_le (by omega)

theorem physLen_compress1State_le {input : List Nat} (hb : IsBytes input)
    (hn : 2 ≤ input.length) :
    physLen (compress1State input)
      ≤ input.length + input.length / 32 + 1 :=
  physLen_le_of_cInv (cInv_compress1State hb hn)

theorem leftoverAux_of_pending_take {input : List Nat} (hn : input.length < 32) :
    ∀ (fuel : Nat) {s : CState}, s.pending = input.take s.ip →
      s.ip ≤ input.length → input.length ≤ s.ip + fuel →
      leftoverAux input input.length fuel s =
        { s with ip := input.length, pending := input }
  | 0, s, hpend, hle, hf => by
    have hip : s.ip = input.length := by omega
    have hp : s.pending = input := by
      rw [hpend, hip, List.take_of_length_le (Nat.le_refl _)]
    show s = { s with ip := input.length, pending := input }
    cases s; simp_all
  | fuel + 1, s, hpend, hle, hf => by
    rw [leftoverAux_succ]
    by_cases hg : s.ip < input.length
    · simp only [hg, ↓reduceIte]
      have hplen : s.pending.length = s.ip := by
        rw [hpend, List.length_take]; omega
      rw [pushLiteral_of_length_ne (by omega)]
      exact leftoverAux_of_pending_take hn fuel
        (s := { { s with pending := s.pending ++ [byteAt input s.ip] } with
          ip := s.ip + 1 })
        (by show s.pending ++ [byteAt input s.ip] = input.take (s.ip + 1)
            rw [hpend]; exact (take_succ_byteAt hg).symm)
        (by show s.ip + 1 ≤ input.length; omega)
        (by show input.length ≤ s.ip + 1 + fuel; omega)
    · simp only [hg, ↓reduceIte]
      have hip : s.ip = input.length := by omega
      have hp : s.pending = input := by
        rw [hpend, hip, List.take_of_length_le (Nat.le_refl _)]
      cases s; simp_all

theorem compress1State_of_length_le_fifteen {input : List Nat}
    (h2 : 2 ≤ input.length) (h15 : input.length ≤ 15) :
    compress1State input =
      { ip := input.length, out := [], pending := input, htab := fun _ => 0 } := by
  have htake1 : input.take 1 = [byteAt input 0] := by
    have h := take_succ_byteAt (xs := input) (i := 0) (by omega)
    simpa using h
  have htake : [byteAt input 0, byteAt input 1] = input.take 2 := by
    have h := take_succ_byteAt (xs := input) (i := 1) (by omega)
    rw [htake1] at h
    exact h.symm
  unfold compress1State
  dsimp only
  rw [compLoop1Aux_of_not_guard _ (by show ¬ 2 + 13 < input.length; omega)]
  exact leftoverAux_of_pending_take (by omega) _ htake (by omega) (by omega)

theorem compress1_of_length_zero {input : List Nat} (h : input.length = 0) :
    compress1 input = [] ∧ compress1Written input = [] := by
  unfold compress1Written compress1
  simp [h]

theorem compress1_of_length_lt_four {input : List Nat} (h0 : 0 < input.length)
    (h4 : input.length < 4) :
    compress1 input = (input.length - 1) :: input
      ∧ compress1Written input = (input.length - 1) :: input := by
  unfold compress1Written compress1
  simp [show input.length ≠ 0 by omega, h4]

theorem compress1_literal_of_length_le_fifteen {input : List Nat}
    (h4 : 4 ≤ input.length) (h15 : input.length ≤ 15) :
    compress1 input = (input.length - 1) :: input
      ∧ compress1Written input = (input.length - 1) :: input := by
  have hne : input ≠ [] := by
    intro h; rw [h] at h4; simp at h4
  have hstate := compress1State_of_length_le_fifteen (by omega) h15
  constructor
  · unfold compress1
    simp only [show input.length ≠ 0 by omega, show ¬ input.length < 4 by omega,
      ↓reduceIte]
    rw [hstate, finalBytes_of_pending_ne hne]; rfl
  · unfold compress1Written
    simp only [show ¬ input.length < 4 by omega, ↓reduceIte]
    rw [hstate, finalWritten_of_pending_ne hne]; rfl

theorem compress1_literal_4_12 {input : List Nat} (h4 : 4 ≤ input.length)
    (h12 : input.length ≤ 12) :
    compress1 input = (input.length - 1) :: input
      ∧ compress1Written input = (input.length - 1) :: input :=
  compress1_literal_of_length_le_fifteen h4 (by omega)

theorem compress1Written_length_le {input : List Nat} (hb : IsBytes input) :
    (compress1Written input).length
      ≤ input.length + input.length / 32 + 1 := by
  by_cases h4 : input.length < 4
  · by_cases h0 : input.length = 0
    · rw [(compress1_of_length_zero h0).2]; simp
    · rw [(compress1_of_length_lt_four (by omega) h4).2]; simp
  · unfold compress1Written
    simp only [h4, ↓reduceIte]
    exact finalWritten_length_le (cInv_compress1State hb (by omega))

theorem compress1_length_le {input : List Nat} (hb : IsBytes input) :
    (compress1 input).length ≤ input.length + (input.length + 31) / 32 := by
  by_cases h4 : input.length < 4
  · by_cases h0 : input.length = 0
    · rw [(compress1_of_length_zero h0).1]; simp [h0]
    · rw [(compress1_of_length_lt_four (by omega) h4).1]; simp; omega
  · unfold compress1
    simp only [show input.length ≠ 0 by omega, h4, ↓reduceIte]
    exact finalBytes_length_le (cInv_compress1State hb (by omega))

theorem compress1Written_length_of_length_ge {input : List Nat}
    (h4 : 4 ≤ input.length) :
    (compress1Written input).length = physLen (compress1State input) := by
  unfold compress1Written
  simp only [show ¬ input.length < 4 by omega, ↓reduceIte]
  exact finalWritten_length _

theorem compress1_isBytes {input : List Nat} (hb : IsBytes input) :
    IsBytes (compress1 input) := by
  by_cases h4 : input.length < 4
  · by_cases h0 : input.length = 0
    · rw [(compress1_of_length_zero h0).1]; exact isBytes_nil
    · rw [(compress1_of_length_lt_four (by omega) h4).1]
      exact isBytes_cons (by omega) hb
  · unfold compress1
    simp only [show input.length ≠ 0 by omega, h4, ↓reduceIte]
    exact finalBytes_isBytes (cInv_compress1State hb (by omega))

theorem compress1Written_isBytes {input : List Nat} (hb : IsBytes input) :
    IsBytes (compress1Written input) := by
  by_cases h4 : input.length < 4
  · by_cases h0 : input.length = 0
    · rw [(compress1_of_length_zero h0).2]; exact isBytes_nil
    · rw [(compress1_of_length_lt_four (by omega) h4).2]
      exact isBytes_cons (by omega) hb
  · unfold compress1Written
    simp only [h4, ↓reduceIte]
    exact finalWritten_isBytes (cInv_compress1State hb (by omega))

end SafeCompCert.FastLZ.RefLoop1
