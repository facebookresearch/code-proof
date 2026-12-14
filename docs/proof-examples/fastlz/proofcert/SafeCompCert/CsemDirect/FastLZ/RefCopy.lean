import SafeCompCert.Testing.FastLZRef

namespace SafeCompCert.FastLZDec

open SafeCompCert.FastLZRef

theorem byteAt_eq_zero_of_le_length {xs : List Nat} {i : Nat}
    (h : xs.length ≤ i) : byteAt xs i = 0 := by
  simp [byteAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr h]

theorem byteAt_eq_getElem {xs : List Nat} {i : Nat} (h : i < xs.length) :
    byteAt xs i = xs[i] := by
  simp [byteAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem byteAt_mem_or_zero (xs : List Nat) (i : Nat) :
    byteAt xs i ∈ xs ∨ byteAt xs i = 0 := by
  by_cases h : i < xs.length
  · exact Or.inl (byteAt_eq_getElem h ▸ List.getElem_mem h)
  · exact Or.inr (byteAt_eq_zero_of_le_length (by omega))

theorem byteAt_lt_256 {xs : List Nat} (h : IsBytes xs) (i : Nat) :
    byteAt xs i < 256 := by
  rcases byteAt_mem_or_zero xs i with hm | h0
  · exact h _ hm
  · omega

theorem byteAt_append_left {xs ys : List Nat} {i : Nat} (h : i < xs.length) :
    byteAt (xs ++ ys) i = byteAt xs i := by
  simp [byteAt, List.getD_eq_getElem?_getD, List.getElem?_append, h]

theorem byteAt_append_length_add (xs ys : List Nat) (j : Nat) :
    byteAt (xs ++ ys) (xs.length + j) = byteAt ys j := by
  simp [byteAt, List.getD_eq_getElem?_getD, List.getElem?_append,
    show ¬ xs.length + j < xs.length by omega]

theorem byteAt_append_right {xs ys : List Nat} {i : Nat} (h : xs.length ≤ i) :
    byteAt (xs ++ ys) i = byteAt ys (i - xs.length) := by
  simp [byteAt, List.getD_eq_getElem?_getD, List.getElem?_append,
    show ¬ i < xs.length by omega]

theorem isBytes_append {xs ys : List Nat} (hx : IsBytes xs) (hy : IsBytes ys) :
    IsBytes (xs ++ ys) := by
  intro b hb
  rcases List.mem_append.mp hb with h | h
  · exact hx b h
  · exact hy b h

theorem isBytes_take {xs : List Nat} (h : IsBytes xs) (k : Nat) :
    IsBytes (xs.take k) :=
  fun b hb => h b (List.mem_of_mem_take hb)

theorem isBytes_drop {xs : List Nat} (h : IsBytes xs) (i : Nat) :
    IsBytes (xs.drop i) :=
  fun b hb => h b (List.mem_of_mem_drop hb)

theorem list_ext_byteAt {xs ys : List Nat} (hlen : xs.length = ys.length)
    (h : ∀ i, i < xs.length → byteAt xs i = byteAt ys i) : xs = ys := by
  apply List.ext_getElem hlen
  intro i hi hi'
  rw [← byteAt_eq_getElem hi, ← byteAt_eq_getElem hi']
  exact h i hi

theorem slice_length_le (xs : List Nat) (i k : Nat) :
    ((xs.drop i).take k).length ≤ k := by
  simp only [List.length_take, List.length_drop]
  omega

theorem slice_length_of_le {xs : List Nat} {i k : Nat}
    (h : i + k ≤ xs.length) : ((xs.drop i).take k).length = k := by
  simp [List.length_take, List.length_drop]
  omega

theorem byteAt_slice {xs : List Nat} {i k j : Nat} (h : j < k) :
    byteAt ((xs.drop i).take k) j = byteAt xs (i + j) := by
  simp [byteAt, List.getD_eq_getElem?_getD, List.getElem?_drop, h]

theorem isBytes_slice {xs : List Nat} (h : IsBytes xs) (i k : Nat) :
    IsBytes ((xs.drop i).take k) :=
  isBytes_take (isBytes_drop h i) k

theorem copyMatch_zero (out : List Nat) (ref : Nat) :
    copyMatch out ref 0 = out := rfl

theorem copyMatch_succ (out : List Nat) (ref k : Nat) :
    copyMatch out ref (k + 1) = copyMatch (out ++ [byteAt out ref]) (ref + 1) k :=
  rfl

theorem copyMatch_length (out : List Nat) (ref k : Nat) :
    (copyMatch out ref k).length = out.length + k := by
  induction k generalizing out ref with
  | zero => simp [copyMatch_zero]
  | succ k ih =>
    rw [copyMatch_succ, ih]
    simp [List.length_append]
    omega

theorem copyMatch_exists_append (out : List Nat) (ref k : Nat) :
    ∃ t, copyMatch out ref k = out ++ t ∧ t.length = k := by
  induction k generalizing out ref with
  | zero => exact ⟨[], by simp [copyMatch_zero], rfl⟩
  | succ k ih =>
    obtain ⟨t, ht, hlen⟩ := ih (out := out ++ [byteAt out ref]) (ref := ref + 1)
    refine ⟨byteAt out ref :: t, ?_, by simp [hlen]⟩
    rw [copyMatch_succ, ht, List.append_assoc]
    rfl

theorem copyMatch_take_length (out : List Nat) (ref k : Nat) :
    (copyMatch out ref k).take out.length = out := by
  obtain ⟨t, ht, -⟩ := copyMatch_exists_append out ref k
  rw [ht, List.take_append_of_le_length (Nat.le_refl _), List.take_length]

theorem byteAt_copyMatch_of_lt {out : List Nat} {ref k i : Nat}
    (h : i < out.length) : byteAt (copyMatch out ref k) i = byteAt out i := by
  obtain ⟨t, ht, -⟩ := copyMatch_exists_append out ref k
  rw [ht]
  exact byteAt_append_left h

theorem isBytes_copyMatch {out : List Nat} (h : IsBytes out) (ref k : Nat) :
    IsBytes (copyMatch out ref k) := by
  induction k generalizing out ref with
  | zero => exact h
  | succ k ih =>
    rw [copyMatch_succ]
    apply ih
    apply isBytes_append h
    intro b hb
    simp at hb
    rw [hb]
    exact byteAt_lt_256 h ref

theorem copyMatch_add (out : List Nat) (ref k m : Nat) :
    copyMatch out ref (k + m) = copyMatch (copyMatch out ref k) (ref + k) m := by
  induction k generalizing out ref with
  | zero => simp [copyMatch_zero]
  | succ k ih =>
    rw [show k + 1 + m = (k + m) + 1 by omega, copyMatch_succ, copyMatch_succ,
      ih]
    rw [show ref + 1 + k = ref + (k + 1) by omega]

theorem copyMatch_succ_right (out : List Nat) (ref k : Nat) :
    copyMatch out ref (k + 1)
      = copyMatch out ref k ++ [byteAt (copyMatch out ref k) (ref + k)] := by
  rw [copyMatch_add out ref k 1]
  rfl

theorem copyMatch_prefix_of_le {out : List Nat} {ref k K : Nat} (h : k ≤ K) :
    ∃ t, copyMatch out ref K = copyMatch out ref k ++ t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [copyMatch_add]
  obtain ⟨t, ht, -⟩ := copyMatch_exists_append _ (ref + k) m
  exact ⟨t, ht⟩

theorem byteAt_copyMatch_mono {out : List Nat} {ref k K i : Nat} (h : k ≤ K)
    (hi : i < (copyMatch out ref k).length) :
    byteAt (copyMatch out ref K) i = byteAt (copyMatch out ref k) i := by
  obtain ⟨t, ht⟩ := copyMatch_prefix_of_le (out := out) (ref := ref) h
  rw [ht]
  exact byteAt_append_left hi

theorem byteAt_copyMatch_new {out : List Nat} {ref k j : Nat}
    (href : ref ≤ out.length) (hj : j < k) :
    byteAt (copyMatch out ref k) (out.length + j)
      = byteAt (copyMatch out ref k) (ref + j) := by
  by_cases he : ref = out.length
  · rw [he]
  · have hlt : ref < out.length := by omega
    have hnew : byteAt (copyMatch out ref k) (out.length + j)
        = byteAt (copyMatch out ref j) (ref + j) := by
      rw [byteAt_copyMatch_mono (show j + 1 ≤ k by omega)
            (by rw [copyMatch_length]; omega),
        copyMatch_succ_right,
        show out.length + j = (copyMatch out ref j).length + 0 by
          rw [copyMatch_length]; omega,
        byteAt_append_length_add]
      rfl
    rw [hnew,
      byteAt_copyMatch_mono (show j ≤ k by omega)
        (by rw [copyMatch_length]; omega)]

theorem byteAt_copyMatch_periodic_dist {out : List Nat} {dist k j : Nat}
    (hd0 : 0 < dist) (hd : dist ≤ out.length) (hj : j < k) :
    byteAt (copyMatch out (out.length - dist) k) (out.length + j)
      = byteAt out (out.length - dist + j % dist) := by
  revert hj
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro hj
    rw [byteAt_copyMatch_new (by omega) hj]
    by_cases h : j < dist
    · rw [byteAt_copyMatch_of_lt (by omega), Nat.mod_eq_of_lt h]
    · have e : out.length - dist + j = out.length + (j - dist) := by omega
      rw [e, ih (j - dist) (by omega) (by omega), Nat.mod_eq_sub_mod (a := j) (b := dist) (by omega)]

theorem byteAt_copyMatch_periodic {out : List Nat} {ref k j : Nat}
    (href : ref < out.length) (hj : j < k) :
    byteAt (copyMatch out ref k) (out.length + j)
      = byteAt out (ref + j % (out.length - ref)) := by
  have h := byteAt_copyMatch_periodic_dist (out := out)
    (dist := out.length - ref) (k := k) (j := j) (by omega) (by omega) hj
  rwa [show out.length - (out.length - ref) = ref by omega] at h

theorem copyMatch_nonoverlap {out : List Nat} {ref k : Nat}
    (h : ref + k ≤ out.length) :
    copyMatch out ref k = out ++ (out.drop ref).take k := by
  apply list_ext_byteAt
  · rw [copyMatch_length, List.length_append, slice_length_of_le h]
  · intro i hi
    rw [copyMatch_length] at hi
    by_cases hlt : i < out.length
    · rw [byteAt_copyMatch_of_lt hlt, byteAt_append_left hlt]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show out.length ≤ i by omega)
      rw [byteAt_copyMatch_new (by omega) (by omega : j < k),
        byteAt_copyMatch_of_lt (by omega), byteAt_append_length_add,
        byteAt_slice (by omega : j < k)]

theorem copyMatch_nonoverlap_dist {out : List Nat} {dist k : Nat}
    (hd : dist ≤ out.length) (hk : k ≤ dist) :
    copyMatch out (out.length - dist) k
      = out ++ (out.drop (out.length - dist)).take k :=
  copyMatch_nonoverlap (by omega)

end SafeCompCert.FastLZDec
