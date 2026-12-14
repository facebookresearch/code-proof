import SafeCompCert.CsemDirect.FastLZ.RefComp
import SafeCompCert.CsemDirect.FastLZ.RefLoopGen

namespace SafeCompCert.FastLZ.RefComp

open SafeCompCert.FastLZRef
open SafeCompCert.FastLZ.RefEncode
open SafeCompCert.FastLZ.RefLoopGen

theorem take_succ_byteAt {xs : List Nat} {i : Nat} (h : i < xs.length) :
    xs.take (i + 1) = xs.take i ++ [byteAt xs i] := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp [byteAt]
    | succ i =>
      have hih := ih (i := i) (by simpa using h)
      simp [byteAt, List.getD] at hih ⊢
      exact hih

theorem pushLiteral_of_length_ne {s : CState} {b : Nat}
    (h : s.pending.length ≠ 31) :
    pushLiteral s b = { s with pending := s.pending ++ [b] } := by
  unfold pushLiteral
  dsimp only
  have hc : ¬ (s.pending ++ [b]).length = 32 := by simp; omega
  simp only [hc, ↓reduceIte]

theorem pushLiteral_of_length_eq {s : CState} {b : Nat}
    (h : s.pending.length = 31) :
    pushLiteral s b =
      { s with out := s.out ++ 31 :: (s.pending ++ [b]), pending := [] } := by
  unfold pushLiteral
  dsimp only
  have hc : (s.pending ++ [b]).length = 32 := by simp [h]
  simp only [hc, ↓reduceIte]

theorem finishMatch_of_pending_nil {input : List Nat} {s : CState} {e : Nat}
    {enc : List Nat} (h : s.pending = []) :
    finishMatch input s e enc =
      { ip := e - 1, out := s.out ++ enc, pending := [],
        htab := htabUpdate (htabUpdate s.htab (hashAt input (e - 3)) (e - 3))
                  (hashAt input (e - 3 + 1)) (e - 3 + 1) } := by
  unfold finishMatch
  dsimp only
  simp only [h, ↓reduceIte]

theorem finishMatch_of_pending_ne {input : List Nat} {s : CState} {e : Nat}
    {enc : List Nat} (h : s.pending ≠ []) :
    finishMatch input s e enc =
      { ip := e - 1,
        out := (s.out ++ (s.pending.length - 1) :: s.pending) ++ enc,
        pending := [],
        htab := htabUpdate (htabUpdate s.htab (hashAt input (e - 3)) (e - 3))
                  (hashAt input (e - 3 + 1)) (e - 3 + 1) } := by
  unfold finishMatch
  dsimp only
  simp only [h, ↓reduceIte]

theorem physLen_pushLiteral_ge (s : CState) (b : Nat) :
    physLen s ≤ physLen (pushLiteral s b) := by
  rw [physLen_pushLiteral]
  by_cases h : s.pending.length = 31 <;> simp [h]

theorem physLen_finishMatch_ge (input : List Nat) (s : CState) (e : Nat)
    (enc : List Nat) : physLen s ≤ physLen (finishMatch input s e enc) := by
  rw [physLen_finishMatch]
  show s.out.length + 1 + s.pending.length ≤ _
  by_cases h : s.pending = []
  · simp only [h, ↓reduceIte, List.length_nil]; omega
  · simp only [h, ↓reduceIte]; omega

theorem pushLiteral_out_prefix (s : CState) (b : Nat) :
    s.out <+: (pushLiteral s b).out := by
  unfold pushLiteral; dsimp only; split
  · exact List.prefix_append _ _
  · exact ⟨[], by simp⟩

theorem finishMatch_out_prefix (input : List Nat) (s : CState) (e : Nat)
    (enc : List Nat) : s.out <+: (finishMatch input s e enc).out := by
  unfold finishMatch; dsimp only; split
  · exact List.prefix_append _ _
  · exact ⟨(s.pending.length - 1) :: s.pending ++ enc, by simp [List.append_assoc]⟩

def HeadOk (s : CState) : Prop :=
  (s.out = [] ∧ s.pending ≠ []) ∨ ∃ b bs, s.out = b :: bs ∧ b ≤ 31

theorem headOk_pushLiteral {s : CState} {b : Nat} (h : HeadOk s) :
    HeadOk (pushLiteral s b) := by
  unfold pushLiteral; dsimp only
  by_cases hf : (s.pending ++ [b]).length = 32
  · rw [ite_eq_left hf]
    cases h with
    | inl h => exact Or.inr ⟨31, s.pending ++ [b], by simp [h.1], by omega⟩
    | inr h =>
      obtain ⟨c, cs, hout, hc⟩ := h
      exact Or.inr ⟨c, cs ++ 31 :: (s.pending ++ [b]), by simp [hout], hc⟩
  · rw [ite_eq_right hf]
    cases h with
    | inl h => exact Or.inl ⟨h.1, by simp⟩
    | inr h => exact Or.inr h

theorem headOk_finishMatch {input : List Nat} {s : CState} {e : Nat}
    {enc : List Nat} (hpend : s.pending.length < 32) (h : HeadOk s) :
    HeadOk (finishMatch input s e enc) := by
  unfold finishMatch; dsimp only
  cases h with
  | inl h =>
    rw [ite_eq_right h.2]
    exact Or.inr ⟨s.pending.length - 1, s.pending ++ enc,
      by simp [h.1], by omega⟩
  | inr h =>
    obtain ⟨c, cs, hout, hc⟩ := h
    by_cases hp : s.pending = []
    · rw [ite_eq_left hp]
      exact Or.inr ⟨c, cs ++ enc, by simp [hout], hc⟩
    · rw [ite_eq_right hp]
      exact Or.inr ⟨c, (cs ++ (s.pending.length - 1) :: s.pending) ++ enc,
        by simp [hout], hc⟩

theorem extendMatch_covered_of_pre {input : List Nat} {bound a r k : Nat}
    (hpre : ∀ j, j < k → byteAt input (r + j) = byteAt input (a + j)) :
    ∀ j, j < extendMatch input bound 8 (r + k) (a + k) - 1 - a →
      byteAt input (r + j) = byteAt input (a + j) := by
  intro j hj
  by_cases hk : j < k
  · exact hpre j hk
  · have h := extendMatch_byteAt input bound 8 (r + k) (a + k) (j - k) (by omega)
    rwa [show r + k + (j - k) = r + j by omega,
      show a + k + (j - k) = a + j by omega] at h

theorem match3_covered_of {input : List Nat} {bound a r : Nat}
    (h0 : byteAt input r = byteAt input a)
    (h1 : byteAt input (r + 1) = byteAt input (a + 1))
    (h2 : byteAt input (r + 2) = byteAt input (a + 2)) :
    ∀ j, j < extendMatch input bound 8 (r + 3) (a + 3) - 1 - a →
      byteAt input (r + j) = byteAt input (a + j) :=
  extendMatch_covered_of_pre (fun j hj => by
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    cases this with
    | inl h => subst h; simpa using h0
    | inr h => cases h with
      | inl h => subst h; exact h1
      | inr h => subst h; exact h2)

theorem run_byteAt_of {input : List Nat} {bound a i : Nat} (ha : 1 ≤ a)
    (hm1 : byteAt input (a - 1) = byteAt input (a + 2))
    (h0 : byteAt input a = byteAt input (a + 2))
    (h1 : byteAt input (a + 1) = byteAt input (a + 2))
    (hlo : a - 1 ≤ i)
    (hhi : i < extendRun input bound (byteAt input (a + 2)) (a + 2) (a + 3) - 1) :
    byteAt input i = byteAt input (a + 2) := by
  by_cases h : a + 2 ≤ i
  · have hb := extendRun_byteAt (input := input) (j := i - (a + 2))
      (show a + 3 + (i - (a + 2))
        < extendRun input bound (byteAt input (a + 2)) (a + 2) (a + 3) by omega)
    rwa [show a + 2 + (i - (a + 2)) = i by omega] at hb
  · have : i = a - 1 ∨ i = a ∨ i = a + 1 := by omega
    cases this with
    | inl e => subst e; exact hm1
    | inr e => cases e with
      | inl e => subst e; exact h0
      | inr e => subst e; exact h1

theorem run_covered_of {input : List Nat} {bound a : Nat} (ha : 1 ≤ a)
    (hm1 : byteAt input (a - 1) = byteAt input (a + 2))
    (h0 : byteAt input a = byteAt input (a + 2))
    (h1 : byteAt input (a + 1) = byteAt input (a + 2)) :
    ∀ j, j < extendRun input bound (byteAt input (a + 2)) (a + 2) (a + 3) - 1 - a →
      byteAt input (a - 1 + j) = byteAt input (a + j) := by
  intro j hj
  rw [run_byteAt_of (bound := bound) (i := a - 1 + j) ha hm1 h0 h1 (by omega) (by omega),
    run_byteAt_of (bound := bound) (i := a + j) ha hm1 h0 h1 (by omega) (by omega)]

theorem leftoverAux_zero (input : List Nat) (n : Nat) (s : CState) :
    leftoverAux input n 0 s = s := rfl

theorem leftoverAux_succ (input : List Nat) (n fuel : Nat) (s : CState) :
    leftoverAux input n (fuel + 1) s =
      if s.ip < n then
        leftoverAux input n fuel { pushLiteral s (byteAt input s.ip) with
          ip := s.ip + 1 }
      else s := rfl

theorem leftoverAux_lt {input : List Nat} {n fuel : Nat} {s : CState} (h : s.ip < n) :
    leftoverAux input n (fuel + 1) s =
      leftoverAux input n fuel { pushLiteral s (byteAt input s.ip) with ip := s.ip + 1 } := by
  rw [leftoverAux_succ, ite_eq_left h]

theorem leftoverAux_of_not_guard {input : List Nat} {n : Nat} {s : CState}
    (fuel : Nat) (h : ¬ s.ip < n) : leftoverAux input n fuel s = s :=
  guardedAux_of_not_guard (leftoverAux_zero input n) (leftoverAux_succ input n) fuel h

theorem leftoverAux_of_le {input : List Nat} {n : Nat} {s : CState}
    (fuel : Nat) (h : n ≤ s.ip) : leftoverAux input n fuel s = s :=
  leftoverAux_of_not_guard fuel (by omega)

theorem cInv_leftoverAux {input : List Nat} {n : Nat} (hb : IsBytes input) :
    ∀ (fuel : Nat) {s : CState}, CInv n s →
      CInv n (leftoverAux input n fuel s) ∧ s.ip ≤ (leftoverAux input n fuel s).ip
        ∧ physLen s ≤ physLen (leftoverAux input n fuel s)
        ∧ s.out <+: (leftoverAux input n fuel s).out
        ∧ (HeadOk s → HeadOk (leftoverAux input n fuel s)) := fun fuel {s} h =>
  guardedAux_preserve (leftoverAux_zero input n) (leftoverAux_succ input n)
    (P := fun t => CInv n t ∧ s.ip ≤ t.ip ∧ physLen s ≤ physLen t ∧ s.out <+: t.out
      ∧ (HeadOk s → HeadOk t))
    (fun t hg ht => ⟨cInv_literal ht.1 hg (byteAt_lt hb t.ip),
      by have := ht.2.1; show s.ip ≤ t.ip + 1; omega,
      Nat.le_trans ht.2.2.1 (physLen_pushLiteral_ge t _),
      ht.2.2.2.1.trans (pushLiteral_out_prefix t _),
      fun hh => headOk_pushLiteral (ht.2.2.2.2 hh)⟩)
    fuel ⟨h, Nat.le_refl _, Nat.le_refl _, ⟨[], List.append_nil _⟩, id⟩

theorem physLen_leftoverAux_le {input : List Nat} {n fuel : Nat} {s : CState}
    (h : CInv n s) (hb : IsBytes input) :
    physLen (leftoverAux input n fuel s) ≤ n + n / 32 + 1 :=
  physLen_le_of_cInv (cInv_leftoverAux hb fuel h).1

theorem leftoverAux_ip {input : List Nat} {n : Nat} :
    ∀ (fuel : Nat) {s : CState}, s.ip ≤ n → n ≤ s.ip + fuel →
      (leftoverAux input n fuel s).ip = n := fun fuel {s} hle hf => by
  have h := guardedAux_exit (leftoverAux_zero input n) (leftoverAux_succ input n)
    (P := fun t => t.ip ≤ n) (fun _ hg => hg)
    (fun t hg _ => ⟨by show t.ip + 1 ≤ n; omega, by show t.ip < t.ip + 1; omega⟩)
    fuel hle hf
  omega

theorem leftoverAux_succ_of_exit {input : List Nat} {n : Nat} :
    ∀ (fuel : Nat) {s : CState}, ¬ (leftoverAux input n fuel s).ip < n →
      leftoverAux input n (fuel + 1) s = leftoverAux input n fuel s :=
  guardedAux_succ_of_exit (leftoverAux_zero input n) (leftoverAux_succ input n)

theorem leftoverAux_add_of_exit {input : List Nat} {n fuel : Nat} {s : CState}
    (h : ¬ (leftoverAux input n fuel s).ip < n) :
    ∀ k : Nat, leftoverAux input n (fuel + k) s = leftoverAux input n fuel s :=
  guardedAux_add_of_exit (leftoverAux_zero input n) (leftoverAux_succ input n) h

theorem leftoverAux_fuel_irrel {input : List Nat} {n f g : Nat} {s : CState}
    (hle : s.ip ≤ n) (hf : n ≤ s.ip + f) (hg : n ≤ s.ip + g) :
    leftoverAux input n f s = leftoverAux input n g s :=
  guardedAux_fuel_irrel_of_exit (leftoverAux_zero input n) (leftoverAux_succ input n)
    (by rw [leftoverAux_ip f hle hf]; omega) (by rw [leftoverAux_ip g hle hg]; omega)

theorem finalBytes_of_pending_nil {s : CState} (h : s.pending = []) :
    finalBytes s = s.out := by unfold finalBytes; simp only [h, ↓reduceIte]

theorem finalBytes_of_pending_ne {s : CState} (h : s.pending ≠ []) :
    finalBytes s = s.out ++ (s.pending.length - 1) :: s.pending := by
  unfold finalBytes; simp only [h, ↓reduceIte]

theorem finalWritten_of_pending_nil {s : CState} (h : s.pending = []) :
    finalWritten s = s.out ++ [31] := by
  unfold finalWritten; simp only [h, ↓reduceIte]

theorem finalWritten_of_pending_ne {s : CState} (h : s.pending ≠ []) :
    finalWritten s = s.out ++ (s.pending.length - 1) :: s.pending := by
  unfold finalWritten; simp only [h, ↓reduceIte]

theorem finalWritten_eq (s : CState) :
    finalWritten s = finalBytes s ++ if s.pending = [] then [31] else [] := by
  by_cases h : s.pending = []
  · rw [finalWritten_of_pending_nil h, finalBytes_of_pending_nil h]
    simp only [h, ↓reduceIte]
  · rw [finalWritten_of_pending_ne h, finalBytes_of_pending_ne h]
    simp [h]

theorem finalWritten_eq_or (s : CState) :
    finalWritten s = finalBytes s ∨ finalWritten s = finalBytes s ++ [31] := by
  rw [finalWritten_eq]
  by_cases h : s.pending = [] <;> simp [h]

theorem finalBytes_isBytes {n : Nat} {s : CState} (h : CInv n s) :
    IsBytes (finalBytes s) := by
  by_cases hp : s.pending = []
  · rw [finalBytes_of_pending_nil hp]; exact h.out_bytes
  · rw [finalBytes_of_pending_ne hp]
    exact isBytes_append h.out_bytes
      (isBytes_cons (by have := h.pending_lt; omega) h.pending_bytes)

theorem finalWritten_isBytes {n : Nat} {s : CState} (h : CInv n s) :
    IsBytes (finalWritten s) := by
  rw [finalWritten_eq]
  apply isBytes_append (finalBytes_isBytes h)
  split
  · exact isBytes_cons (by omega) isBytes_nil
  · exact isBytes_nil

theorem physical_isBytes {n : Nat} {s : CState} (h : CInv n s) :
    IsBytes (physical s) :=
  isBytes_append h.out_bytes (isBytes_cons (by omega) h.pending_bytes)

theorem finalBytes_head {n : Nat} {s : CState} (h : CInv n s) (hh : HeadOk s) :
    ∃ b bs, finalBytes s = b :: bs ∧ b ≤ 31 := by
  cases hh with
  | inl hh =>
    exact ⟨s.pending.length - 1, s.pending, by
      unfold finalBytes; rw [ite_eq_right hh.2]; simp [hh.1],
      by have := h.pending_lt; omega⟩
  | inr hh =>
    obtain ⟨c, cs, hout, hc⟩ := hh
    by_cases hp : s.pending = []
    · exact ⟨c, cs, by unfold finalBytes; rw [ite_eq_left hp, hout], hc⟩
    · exact ⟨c, cs ++ (s.pending.length - 1) :: s.pending, by
        unfold finalBytes; rw [ite_eq_right hp]; simp [hout], hc⟩

theorem finalWritten_head {n : Nat} {s : CState} (h : CInv n s) (hh : HeadOk s) :
    ∃ b bs, finalWritten s = b :: bs ∧ b ≤ 31 := by
  obtain ⟨b, bs, hb, h31⟩ := finalBytes_head h hh
  exact ⟨b, bs ++ if s.pending = [] then [31] else [], by
    rw [finalWritten_eq, hb]; rfl, h31⟩

end SafeCompCert.FastLZ.RefComp
