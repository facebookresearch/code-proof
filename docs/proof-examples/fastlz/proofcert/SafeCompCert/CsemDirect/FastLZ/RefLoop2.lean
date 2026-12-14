import SafeCompCert.CsemDirect.FastLZ.RefStep2

namespace SafeCompCert.FastLZ.RefLoop2

open SafeCompCert.FastLZRef
open SafeCompCert.FastLZ.RefEncode
open SafeCompCert.FastLZ.RefComp
open SafeCompCert.FastLZ.RefStep2
open SafeCompCert.FastLZ.RefLoopGen

theorem compLoop2Aux_zero (input : List Nat) (n : Nat) (s : CState) :
    compLoop2Aux input n 0 s = s := rfl

theorem compLoop2Aux_succ (input : List Nat) (n fuel : Nat) (s : CState) :
    compLoop2Aux input n (fuel + 1) s =
      if s.ip + 13 < n then compLoop2Aux input n fuel (step2 input n s) else s := rfl

theorem compLoop2Aux_guard {input : List Nat} {n fuel : Nat} {s : CState}
    (h : s.ip + 13 < n) :
    compLoop2Aux input n (fuel + 1) s = compLoop2Aux input n fuel (step2 input n s) := by
  rw [compLoop2Aux_succ, ite_eq_left h]

theorem compLoop2Aux_of_not_guard {input : List Nat} {n : Nat} {s : CState}
    (fuel : Nat) (h : ¬ s.ip + 13 < n) : compLoop2Aux input n fuel s = s :=
  guardedAux_of_not_guard (compLoop2Aux_zero input n) (compLoop2Aux_succ input n) fuel h

theorem compLoop2Aux_ok {input : List Nat} {n : Nat} (hb : IsBytes input) :
    ∀ (fuel : Nat) (s : CState), CInv n s → HeadOk s → s.ip + 2 ≤ n →
      CInv n (compLoop2Aux input n fuel s) ∧ HeadOk (compLoop2Aux input n fuel s)
        ∧ s.ip ≤ (compLoop2Aux input n fuel s).ip
        ∧ (compLoop2Aux input n fuel s).ip + 2 ≤ n
        ∧ physLen s ≤ physLen (compLoop2Aux input n fuel s)
        ∧ s.out <+: (compLoop2Aux input n fuel s).out := fun fuel s h hh hp =>
  guardedAux_preserve (compLoop2Aux_zero input n) (compLoop2Aux_succ input n)
    (P := fun t => CInv n t ∧ HeadOk t ∧ s.ip ≤ t.ip ∧ t.ip + 2 ≤ n
      ∧ physLen s ≤ physLen t ∧ s.out <+: t.out)
    (fun t hg ht => by
      have hs := cInv_step2 ht.1 hb hg
      exact ⟨hs.1, headOk_step2 ht.1.pending_lt ht.2.1, by omega, hs.2.2.1, by omega,
        ht.2.2.2.2.2.trans (step2_out_prefix input n t)⟩)
    fuel ⟨h, hh, Nat.le_refl _, hp, Nat.le_refl _, ⟨[], List.append_nil _⟩⟩

theorem cInv_compLoop2Aux {input : List Nat} {n : Nat} (hb : IsBytes input) :
    ∀ (fuel : Nat) (s : CState), CInv n s → CInv n (compLoop2Aux input n fuel s) :=
  fun fuel _ h => guardedAux_preserve (compLoop2Aux_zero input n)
    (compLoop2Aux_succ input n) (fun _ hg h => (cInv_step2 h hb hg).1) fuel h

theorem compLoop2Aux_exit {input : List Nat} {n : Nat} (hb : IsBytes input) :
    ∀ (fuel : Nat) (s : CState), CInv n s → n ≤ s.ip + fuel →
      ¬ (compLoop2Aux input n fuel s).ip + 13 < n := fun fuel _ h hf =>
  (guardedAux_exit (compLoop2Aux_zero input n) (compLoop2Aux_succ input n)
    (fun _ hg => by omega)
    (fun _ hg h => by have hs := cInv_step2 h hb hg; exact ⟨hs.1, hs.2.1⟩)
    fuel h hf).2

abbrev initial2 (input : List Nat) : CState :=
  { ip := 2, out := [], pending := [byteAt input 0, byteAt input 1], htab := fun _ => 0 }

theorem headOk_initial2 (input : List Nat) : HeadOk (initial2 input) :=
  Or.inl ⟨rfl, by simp⟩

theorem compLoop2_initial_ok {input : List Nat} (hb : IsBytes input)
    (hn : 4 ≤ input.length) :
    CInv input.length
        (compLoop2Aux input input.length (input.length + 1) (initial2 input))
      ∧ HeadOk (compLoop2Aux input input.length (input.length + 1) (initial2 input))
      ∧ 2 ≤ (compLoop2Aux input input.length (input.length + 1) (initial2 input)).ip
      ∧ (compLoop2Aux input input.length (input.length + 1) (initial2 input)).ip + 2
          ≤ input.length
      ∧ ¬ (compLoop2Aux input input.length (input.length + 1) (initial2 input)).ip + 13
          < input.length := by
  have h0 := cInv_initial (by omega) hb
  have hok := compLoop2Aux_ok hb (input.length + 1) _ h0 (headOk_initial2 input)
    (by show 2 + 2 ≤ _; omega)
  exact ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1,
    compLoop2Aux_exit hb _ _ h0 (by show input.length ≤ 2 + (input.length + 1); omega)⟩

theorem compress2State_ok {input : List Nat} (hb : IsBytes input)
    (hn : 4 ≤ input.length) :
    CInv input.length (compress2State input) ∧ HeadOk (compress2State input)
      ∧ (compress2State input).ip = input.length := by
  unfold compress2State; dsimp only
  have hloop := compLoop2_initial_ok hb hn
  have htail := cInv_leftoverAux hb (input.length + 1) hloop.1
  exact ⟨htail.1, htail.2.2.2.2 hloop.2.1, leftoverAux_ip _ hloop.1.ip_le (by omega)⟩

theorem drop_take_succ {xs : List Nat} {i n : Nat} (h : i < n) (hn : n ≤ xs.length) :
    (xs.drop i).take (n - i) = byteAt xs i :: (xs.drop (i + 1)).take (n - (i + 1)) := by
  have hne : xs.drop i ≠ [] := by rw [Ne, List.drop_eq_nil_iff]; omega
  cases hd : xs.drop i with
  | nil => exact absurd hd hne
  | cons b bs =>
    have hbyte : byteAt xs i = b := by
      unfold byteAt
      rw [List.getD_eq_getElem?_getD]
      have h0 := List.getElem?_drop (xs := xs) (i := i) (j := 0)
      rw [hd] at h0
      rw [show xs[i]? = some b from by simpa using h0.symm]; rfl
    rw [hbyte, List.drop_add_one_eq_tail_drop, hd,
      show n - i = (n - (i + 1)) + 1 by omega]
    rfl

theorem leftoverAux_no_flush {input : List Nat} {n : Nat} :
    ∀ (fuel : Nat) (s : CState), s.ip ≤ n → n ≤ s.ip + fuel → n ≤ input.length →
      s.pending.length + (n - s.ip) < 32 →
      leftoverAux input n fuel s =
        { s with ip := n, pending := s.pending ++ (input.drop s.ip).take (n - s.ip) }
  | 0, s, hle, hf, _, _ => by
    have : s.ip = n := by omega
    rw [← this]; simp [leftoverAux]
  | fuel + 1, s, hle, hf, hn, hpend => by
    by_cases hg : s.ip < n
    · rw [leftoverAux_lt hg, pushLiteral_of_length_ne (by omega),
        leftoverAux_no_flush fuel _ (by show s.ip + 1 ≤ n; omega)
          (by show n ≤ s.ip + 1 + fuel; omega) hn
          (by show (s.pending ++ [byteAt input s.ip]).length + (n - (s.ip + 1)) < 32
              simp; omega),
        drop_take_succ hg hn]
      simp [List.append_assoc]
    · have : s.ip = n := by omega
      rw [leftoverAux_succ, ite_eq_right hg, ← this]; simp

private theorem two_bytes_append_drop {xs : List Nat} (h : 2 ≤ xs.length) :
    [byteAt xs 0, byteAt xs 1] ++ (xs.drop 2).take (xs.length - 2) = xs := by
  cases xs with
  | nil => simp at h
  | cons a xs => cases xs with
    | nil => simp at h
    | cons b xs => simp [byteAt]

theorem compress2State_small {input : List Nat} (h4 : 4 ≤ input.length)
    (h15 : input.length ≤ 15) :
    compress2State input = { initial2 input with ip := input.length, pending := input } := by
  unfold compress2State; dsimp only
  rw [compLoop2Aux_of_not_guard _ (by show ¬ 2 + 13 < input.length; omega),
    leftoverAux_no_flush _ _ (by show 2 ≤ input.length; omega)
      (by show input.length ≤ 2 + (input.length + 1); omega) (Nat.le_refl _)
      (by show 2 + (input.length - 2) < 32; omega),
    two_bytes_append_drop (by omega)]

theorem mark2_length (xs : List Nat) : (mark2 xs).length = xs.length := by
  cases xs with
  | nil => rfl
  | cons b bs => rfl

theorem mark2_isBytes {xs : List Nat} (h : IsBytes xs)
    (hh : ∃ b bs, xs = b :: bs ∧ b ≤ 31) : IsBytes (mark2 xs) := by
  obtain ⟨b, bs, rfl, hb⟩ := hh
  exact isBytes_cons (by omega) (fun x hx => h x (List.mem_cons_of_mem b hx))

theorem compress2_of_length_zero {input : List Nat} (h : input.length = 0) :
    compress2 input = [] := by unfold compress2; rw [ite_eq_left h]

theorem compress2_of_lt_four {input : List Nat} (h0 : 0 < input.length)
    (h4 : input.length < 4) : compress2 input = (input.length - 1) :: input := by
  unfold compress2
  rw [ite_eq_right (by omega), ite_eq_left h4]

theorem compress2_ge_four {input : List Nat} (h : 4 ≤ input.length) :
    compress2 input = mark2 (finalBytes (compress2State input)) := by
  unfold compress2
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem compress2Written_of_lt_four {input : List Nat} (h : input.length < 4) :
    compress2Written input = compress2 input := by
  unfold compress2Written; rw [ite_eq_left h]

theorem compress2Written_ge_four {input : List Nat} (h : 4 ≤ input.length) :
    compress2Written input = mark2 (finalWritten (compress2State input)) := by
  unfold compress2Written; rw [ite_eq_right (by omega)]

theorem compress2_of_le_fifteen {input : List Nat} (h4 : 4 ≤ input.length)
    (h15 : input.length ≤ 15) : compress2 input = (input.length + 31) :: input := by
  have hne : input ≠ [] := by intro e; rw [e] at h4; simp at h4
  have e : input.length - 1 + 32 = input.length + 31 := by omega
  rw [compress2_ge_four h4, compress2State_small h4 h15]
  simp [finalBytes, mark2, hne, e]

theorem compress2Written_of_le_fifteen {input : List Nat} (h4 : 4 ≤ input.length)
    (h15 : input.length ≤ 15) :
    compress2Written input = (input.length + 31) :: input := by
  have hne : input ≠ [] := by intro e; rw [e] at h4; simp at h4
  have e : input.length - 1 + 32 = input.length + 31 := by omega
  rw [compress2Written_ge_four h4, compress2State_small h4 h15]
  simp [finalWritten, mark2, hne, e]

theorem compress2_head {input : List Nat} (hb : IsBytes input)
    (hn : 4 ≤ input.length) :
    ∃ b bs, compress2 input = (b + 32) :: bs ∧ b ≤ 31 := by
  have hst := compress2State_ok hb hn
  obtain ⟨b, bs, hhead, hb31⟩ := finalBytes_head hst.1 hst.2.1
  exact ⟨b, bs, by rw [compress2_ge_four hn, hhead]; rfl, hb31⟩

theorem compress2Written_head {input : List Nat} (hb : IsBytes input)
    (hn : 4 ≤ input.length) :
    ∃ b bs, compress2Written input = (b + 32) :: bs ∧ b ≤ 31 := by
  have hst := compress2State_ok hb hn
  obtain ⟨b, bs, hhead, hb31⟩ := finalWritten_head hst.1 hst.2.1
  exact ⟨b, bs, by rw [compress2Written_ge_four hn, hhead]; rfl, hb31⟩

theorem compress2_byteAt_zero {input : List Nat} (hb : IsBytes input)
    (hn : 4 ≤ input.length) :
    32 ≤ byteAt (compress2 input) 0 ∧ byteAt (compress2 input) 0 ≤ 63
      ∧ byteAt (compress2 input) 0 / 32 = 1 := by
  obtain ⟨b, bs, hhead, hb31⟩ := compress2_head hb hn
  rw [hhead]; simp [byteAt]; omega

theorem compress2_isBytes {input : List Nat} (hb : IsBytes input) :
    IsBytes (compress2 input) := by
  by_cases h0 : input.length = 0
  · rw [compress2_of_length_zero h0]; exact isBytes_nil
  · by_cases h4 : input.length < 4
    · rw [compress2_of_lt_four (by omega) h4]
      exact isBytes_cons (by omega) hb
    · have hst := compress2State_ok hb (by omega)
      rw [compress2_ge_four (by omega)]
      exact mark2_isBytes (finalBytes_isBytes hst.1) (finalBytes_head hst.1 hst.2.1)

theorem compress2Written_isBytes {input : List Nat} (hb : IsBytes input) :
    IsBytes (compress2Written input) := by
  by_cases h4 : input.length < 4
  · rw [compress2Written_of_lt_four h4]; exact compress2_isBytes hb
  · have hst := compress2State_ok hb (by omega)
    rw [compress2Written_ge_four (by omega)]
    exact mark2_isBytes (finalWritten_isBytes hst.1)
      (finalWritten_head hst.1 hst.2.1)

theorem compress2_length_ge_four {input : List Nat} (h : 4 ≤ input.length) :
    (compress2 input).length = (finalBytes (compress2State input)).length := by
  rw [compress2_ge_four h, mark2_length]

theorem compress2Written_length_ge_four {input : List Nat} (h : 4 ≤ input.length) :
    (compress2Written input).length = physLen (compress2State input) := by
  rw [compress2Written_ge_four h, mark2_length, finalWritten_length]

theorem compress2_length_le {input : List Nat} (hb : IsBytes input) :
    (compress2 input).length ≤ input.length + (input.length + 31) / 32 := by
  by_cases h0 : input.length = 0
  · rw [compress2_of_length_zero h0]; simp [h0]
  · by_cases h4 : input.length < 4
    · rw [compress2_of_lt_four (by omega) h4]; simp; omega
    · rw [compress2_length_ge_four (by omega)]
      exact finalBytes_length_le (compress2State_ok hb (by omega)).1

theorem compress2Written_length_le {input : List Nat} (hb : IsBytes input) :
    (compress2Written input).length ≤ input.length + input.length / 32 + 1 := by
  by_cases h0 : input.length = 0
  · rw [compress2Written_of_lt_four (by omega), compress2_of_length_zero h0]
    simp [h0]
  · by_cases h4 : input.length < 4
    · rw [compress2Written_of_lt_four h4, compress2_of_lt_four (by omega) h4]
      simp
    · rw [compress2Written_ge_four (by omega), mark2_length]
      exact finalWritten_length_le (compress2State_ok hb (by omega)).1

theorem compress2Written_length_bounds (input : List Nat) :
    (compress2 input).length ≤ (compress2Written input).length
      ∧ (compress2Written input).length ≤ (compress2 input).length + 1 := by
  by_cases h4 : input.length < 4
  · rw [compress2Written_of_lt_four h4]; omega
  · have h1 := finalBytes_length (compress2State input)
    have h2 := finalWritten_length (compress2State input)
    rw [compress2_length_ge_four (by omega),
      compress2Written_ge_four (by omega), mark2_length]
    by_cases hp : (compress2State input).pending = [] <;>
      simp [hp] at h1 <;> omega

theorem compress2_length_pos {input : List Nat} (hb : IsBytes input)
    (h : 0 < input.length) : 0 < (compress2 input).length := by
  by_cases h4 : input.length < 4
  · rw [compress2_of_lt_four h h4]; simp
  · obtain ⟨b, bs, hhead, -⟩ := compress2_head hb (by omega)
    rw [hhead]; simp

theorem compress2Written_length_pos {input : List Nat} (hb : IsBytes input)
    (h : 0 < input.length) : 0 < (compress2Written input).length := by
  have h1 := compress2_length_pos hb h
  have h2 := (compress2Written_length_bounds input).1
  omega

end SafeCompCert.FastLZ.RefLoop2
