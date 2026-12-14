import SafeCompCert.Testing.FastLZRef

namespace SafeCompCert.FastLZ.RefLoopGen

open SafeCompCert.FastLZRef

variable {aux : Nat → CState → CState} {step : CState → CState}
  {G : CState → Prop} [∀ s, Decidable (G s)]
variable (hzero : ∀ s, aux 0 s = s)
  (hsucc : ∀ fuel s, aux (fuel + 1) s = if G s then aux fuel (step s) else s)
include hzero hsucc

theorem guardedAux_of_not_guard {s : CState} (fuel : Nat) (h : ¬ G s) :
    aux fuel s = s := by
  cases fuel with
  | zero => exact hzero s
  | succ fuel => rw [hsucc, ite_eq_right h]

theorem guardedAux_preserve {P : CState → Prop}
    (hstep : ∀ s, G s → P s → P (step s)) :
    ∀ (fuel : Nat) {s : CState}, P s → P (aux fuel s)
  | 0, s, h => by rw [hzero]; exact h
  | fuel + 1, s, h => by
    rw [hsucc]
    by_cases hg : G s
    · rw [ite_eq_left hg]
      exact guardedAux_preserve hstep fuel (hstep s hg h)
    · rw [ite_eq_right hg]; exact h

theorem guardedAux_exit {P : CState → Prop} {n : Nat}
    (hguard : ∀ s, G s → s.ip < n)
    (hstep : ∀ s, G s → P s → P (step s) ∧ s.ip < (step s).ip) :
    ∀ (fuel : Nat) {s : CState}, P s → n ≤ s.ip + fuel →
      P (aux fuel s) ∧ ¬ G (aux fuel s)
  | 0, s, h, hf => by
      rw [hzero]
      exact ⟨h, fun hg => by have := hguard s hg; omega⟩
  | fuel + 1, s, h, hf => by
    rw [hsucc]
    by_cases hg : G s
    · rw [ite_eq_left hg]
      have hs := hstep s hg h
      exact guardedAux_exit hguard hstep fuel hs.1 (by omega)
    · rw [ite_eq_right hg]; exact ⟨h, hg⟩

theorem guardedAux_succ_of_exit :
    ∀ (fuel : Nat) {s : CState}, ¬ G (aux fuel s) →
      aux (fuel + 1) s = aux fuel s
  | 0, s, h => by
      rw [hzero] at h ⊢
      exact guardedAux_of_not_guard hzero hsucc 1 h
  | fuel + 1, s, h => by
    rw [hsucc fuel s] at h
    rw [hsucc (fuel + 1) s, hsucc fuel s]
    by_cases hg : G s
    · simp only [hg, ↓reduceIte] at h ⊢
      exact guardedAux_succ_of_exit fuel h
    · simp only [hg, ↓reduceIte]

theorem guardedAux_add_of_exit {fuel : Nat} {s : CState}
    (h : ¬ G (aux fuel s)) :
    ∀ k : Nat, aux (fuel + k) s = aux fuel s
  | 0 => rfl
  | k + 1 => by
    have ih := guardedAux_add_of_exit h k
    rw [show fuel + (k + 1) = (fuel + k) + 1 by omega,
      guardedAux_succ_of_exit hzero hsucc (fuel + k) (by rw [ih]; exact h), ih]

theorem guardedAux_fuel_irrel_of_exit {f g : Nat} {s : CState}
    (hf : ¬ G (aux f s)) (hg : ¬ G (aux g s)) : aux f s = aux g s := by
  have e1 := guardedAux_add_of_exit hzero hsucc hf g
  have e2 := guardedAux_add_of_exit hzero hsucc hg f
  rw [← e1, ← e2, Nat.add_comm f g]

end SafeCompCert.FastLZ.RefLoopGen
