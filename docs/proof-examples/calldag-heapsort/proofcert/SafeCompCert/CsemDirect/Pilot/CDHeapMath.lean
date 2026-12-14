import SafeCompCert.CsemDirect.Pilot.CDHeapSpec
import SafeCompCert.ListSegments

namespace SafeCompCert
namespace CsemDirect
namespace Pilot
namespace CDHeap

open SafeCompCert.Testing.CDSortsSpec

theorem getD_eq_getElem {l : List Int} {k : Nat} (h : k < l.length) (d : Int) :
    l.getD k d = l[k] := by
  simp [List.getD, List.getElem?_eq_getElem h]

theorem getElem_eq_getD {l : List Int} {k : Nat} (h : k < l.length) (d : Int) :
    l[k] = l.getD k d := (getD_eq_getElem h d).symm

theorem getD_of_ge_length {l : List Int} {k : Nat} (h : l.length ≤ k) (d : Int) :
    l.getD k d = d := by
  simp [List.getD, List.getElem?_eq_none h]

theorem getD_set_of_lt (l : List Int) (i k : Nat) (x d : Int) (hk : k < l.length)
    (hi : i < l.length) :
    (l.set i x).getD k d = if k = i then x else l.getD k d := by
  simp only [List.getD, List.getElem?_set, List.getElem?_eq_getElem hk]
  by_cases h : i = k
  · subst h; simp [hi]
  · have h2 : k ≠ i := fun e => h e.symm
    simp [h, h2]

theorem getD_set_self {l : List Int} {i : Nat} (hi : i < l.length) (x d : Int) :
    (l.set i x).getD i d = x := by
  rw [getD_set_of_lt l i i x d hi hi]; simp

theorem getD_set_ne {l : List Int} {i k : Nat} (h : k ≠ i) (x d : Int) :
    (l.set i x).getD k d = l.getD k d := by
  simp only [List.getD, List.getElem?_set]
  have h' : i ≠ k := fun e => h e.symm
  simp [h']

theorem getD_set_ne_of_lt {l : List Int} {i k : Nat} (_hk : k < l.length)
    (_hi : i < l.length) (h : k ≠ i) (x d : Int) :
    (l.set i x).getD k d = l.getD k d :=
  getD_set_ne h x d

theorem eq_of_getD {l l' : List Int} (hlen : l'.length = l.length)
    (h : ∀ k : Nat, k < l.length → l'.getD k 0 = l.getD k 0) : l' = l := by
  apply List.ext_getElem hlen
  intro k hk' hk
  rw [getElem_eq_getD hk' 0, getElem_eq_getD hk 0, h k hk]

theorem getD_eq_of_len_getElem {l l' : List Int} (hlen : l'.length = l.length)
    (h : ∀ k (hk : k < l.length) (hk' : k < l'.length), l'[k] = l[k])
    (k : Nat) (d : Int) : l'.getD k d = l.getD k d := by
  by_cases hk : k < l.length
  · have hk' : k < l'.length := by rw [hlen]; exact hk
    rw [getD_eq_getElem hk' d, getD_eq_getElem hk d, h k hk hk']
  · have hk1 : l.length ≤ k := Nat.le_of_not_lt hk
    have hk2 : l'.length ≤ k := by rw [hlen]; exact hk1
    rw [getD_of_ge_length hk2 d, getD_of_ge_length hk1 d]

theorem length_swapList (l : List Int) (i j : Nat) :
    (swapList l i j).length = l.length := by
  simp [swapList]

theorem getD_swapList_ne {l : List Int} {i j k : Nat} (hki : k ≠ i) (hkj : k ≠ j)
    (d : Int) : (swapList l i j).getD k d = l.getD k d := by
  unfold swapList
  rw [getD_set_ne hkj, getD_set_ne hki]

theorem getD_swapList_of_lt {l : List Int} {i j k : Nat} (hk : k < l.length)
    (hi : i < l.length) (hj : j < l.length) :
    (swapList l i j).getD k 0 =
      if k = i then l.getD j 0 else if k = j then l.getD i 0 else l.getD k 0 := by
  unfold swapList
  by_cases hkj : k = j
  · subst hkj
    have h1 : k < (l.set i (l.getD k 0)).length := by
      rw [List.length_set]; exact hk
    rw [getD_set_of_lt _ k k _ 0 h1 h1]
    by_cases hki : k = i <;> simp [hki]
  · have hk1 : k < (l.set i (l.getD j 0)).length := by
      rw [List.length_set]; exact hk
    have hj1 : j < (l.set i (l.getD j 0)).length := by
      rw [List.length_set]; exact hj
    rw [getD_set_of_lt _ j k _ 0 hk1 hj1, ite_eq_right hkj, getD_set_of_lt l i k _ 0 hk hi]
    by_cases hki : k = i <;> simp [hki, hkj]

theorem getD_swapList_i {l : List Int} {i j : Nat} (hi : i < l.length)
    (hj : j < l.length) : (swapList l i j).getD i 0 = l.getD j 0 := by
  rw [getD_swapList_of_lt hi hi hj]; simp

theorem getD_swapList_j {l : List Int} {i j : Nat} (hi : i < l.length)
    (hj : j < l.length) : (swapList l i j).getD j 0 = l.getD i 0 := by
  rw [getD_swapList_of_lt hj hi hj]
  by_cases h : j = i <;> simp [h]

theorem getD_swapList_of_ne {l : List Int} {i j k : Nat} (_hk : k < l.length)
    (_hi : i < l.length) (_hj : j < l.length) (hki : k ≠ i) (hkj : k ≠ j) :
    (swapList l i j).getD k 0 = l.getD k 0 :=
  getD_swapList_ne hki hkj 0

theorem perm_swapList {l : List Int} {i j : Nat} (hi : i < l.length)
    (hj : j < l.length) : (swapList l i j).Perm l := by
  unfold swapList
  rw [getD_eq_getElem hj 0, getD_eq_getElem hi 0]
  exact List.set_set_perm hi hj

theorem swapList_self {l : List Int} {i : Nat} (hi : i < l.length) :
    swapList l i i = l := by
  apply eq_of_getD (length_swapList l i i)
  intro k hk
  rw [getD_swapList_of_lt hk hi hi]
  by_cases h : k = i <;> simp [h]

theorem swapList_of_getD_eq {l : List Int} {i j : Nat} (hi : i < l.length)
    (hj : j < l.length) (h : l.getD i 0 = l.getD j 0) :
    swapList l i j = l := by
  apply eq_of_getD (length_swapList l i j)
  intro k hk
  rw [getD_swapList_of_lt hk hi hj]
  by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all

theorem swapList_comm {l : List Int} {i j : Nat} (hi : i < l.length)
    (hj : j < l.length) : swapList l i j = swapList l j i := by
  have hlen : (swapList l i j).length = (swapList l j i).length := by
    rw [length_swapList, length_swapList]
  apply List.ext_getElem hlen
  intro k hk _
  have hk0 : k < l.length := by
    rw [length_swapList] at hk; exact hk
  rw [getElem_eq_getD hk 0, getD_swapList_of_lt hk0 hi hj,
    getElem_eq_getD (l := swapList l j i) (by rw [length_swapList]; exact hk0) 0,
    getD_swapList_of_lt hk0 hj hi]
  by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all

theorem swapList_swapList {l : List Int} {i j : Nat} (hi : i < l.length)
    (hj : j < l.length) : swapList (swapList l i j) i j = l := by
  have hlen : (swapList (swapList l i j) i j).length = l.length := by
    rw [length_swapList, length_swapList]
  apply eq_of_getD hlen
  intro k hk
  have hi' : i < (swapList l i j).length := by rw [length_swapList]; exact hi
  have hj' : j < (swapList l i j).length := by rw [length_swapList]; exact hj
  have hk' : k < (swapList l i j).length := by rw [length_swapList]; exact hk
  rw [getD_swapList_of_lt hk' hi' hj', getD_swapList_j hi hj, getD_swapList_i hi hj,
    getD_swapList_of_lt hk hi hj]
  by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all

theorem child1_gt (i : Nat) : i < 2 * i + 1 := by omega

theorem child2_gt (i : Nat) : i < 2 * i + 2 := by omega

theorem inSub_self (rt : Nat) : InSub rt rt := InSub.root

theorem inSub_left_child (rt : Nat) : InSub rt (2 * rt + 1) := InSub.left InSub.root

theorem inSub_right_child (rt : Nat) : InSub rt (2 * rt + 2) :=
  InSub.right InSub.root

theorem inSub_of_child {i c : Nat} (h : c = 2 * i + 1 ∨ c = 2 * i + 2) :
    InSub i c := by
  rcases h with rfl | rfl
  · exact inSub_left_child i
  · exact inSub_right_child i

theorem inSub_child_of_inSub {rt i c : Nat} (hi : InSub rt i)
    (h : c = 2 * i + 1 ∨ c = 2 * i + 2) : InSub rt c := by
  rcases h with rfl | rfl
  · exact InSub.left hi
  · exact InSub.right hi

theorem inSub_trans {rt i k : Nat} (h₁ : InSub rt i) (h₂ : InSub i k) :
    InSub rt k := by
  induction h₂ with
  | root => exact h₁
  | left _ ih => exact InSub.left ih
  | right _ ih => exact InSub.right ih

theorem inSub_le {rt i : Nat} (h : InSub rt i) : rt ≤ i := by
  induction h with
  | root => exact Nat.le_refl _
  | left _ ih => omega
  | right _ ih => omega

theorem inSub_lt_of_ne {rt i : Nat} (h : InSub rt i) (hne : i ≠ rt) : rt < i :=
  Nat.lt_of_le_of_ne (inSub_le h) (fun e => hne e.symm)

theorem inSub_decomp {rt i : Nat} (h : InSub rt i) :
    i = rt ∨ InSub (2 * rt + 1) i ∨ InSub (2 * rt + 2) i := by
  induction h with
  | root => exact Or.inl rfl
  | left _ ih =>
    rcases ih with rfl | hL | hR
    · exact Or.inr (Or.inl InSub.root)
    · exact Or.inr (Or.inl (InSub.left hL))
    · exact Or.inr (Or.inr (InSub.left hR))
  | right _ ih =>
    rcases ih with rfl | hL | hR
    · exact Or.inr (Or.inr InSub.root)
    · exact Or.inr (Or.inl (InSub.right hL))
    · exact Or.inr (Or.inr (InSub.right hR))

theorem inSub_left_pred {rt i : Nat} (h : InSub rt (2 * i + 1)) :
    rt = 2 * i + 1 ∨ InSub rt i := by
  have gen : ∀ {m : Nat}, InSub rt m → ∀ {i : Nat}, m = 2 * i + 1 →
      rt = 2 * i + 1 ∨ InSub rt i := by
    intro m hm
    induction hm with
    | root =>
      intro i hm_eq
      exact Or.inl hm_eq
    | left hm _ih =>
      rename_i i₀
      intro i hm_eq
      have hi0 : i₀ = i := by omega
      exact Or.inr (hi0 ▸ hm)
    | right _hm _ih =>
      rename_i i₀
      intro i hm_eq
      omega
  exact gen h rfl

theorem inSub_right_pred {rt i : Nat} (h : InSub rt (2 * i + 2)) :
    rt = 2 * i + 2 ∨ InSub rt i := by
  have gen : ∀ {m : Nat}, InSub rt m → ∀ {i : Nat}, m = 2 * i + 2 →
      rt = 2 * i + 2 ∨ InSub rt i := by
    intro m hm
    induction hm with
    | root =>
      intro i hm_eq
      exact Or.inl hm_eq
    | left _hm _ih =>
      rename_i i₀
      intro i hm_eq
      omega
    | right hm _ih =>
      rename_i i₀
      intro i hm_eq
      have hi0 : i₀ = i := by omega
      exact Or.inr (hi0 ▸ hm)
  exact gen h rfl

theorem inSub_comparable {a b k : Nat} (ha : InSub a k) (hb : InSub b k) :
    InSub a b ∨ InSub b a := by
  induction ha with
  | root => exact Or.inr hb
  | left ha ih =>
    rcases inSub_left_pred hb with rfl | hb'
    · exact Or.inl (InSub.left ha)
    · exact ih hb'
  | right ha ih =>
    rcases inSub_right_pred hb with rfl | hb'
    · exact Or.inl (InSub.right ha)
    · exact ih hb'

theorem inSub_of_inSub_both {rt j k : Nat} (hjk : InSub j k) (hrtk : InSub rt k)
    (h : rt < j) : InSub rt j := by
  rcases inSub_comparable hjk hrtk with h1 | h1
  · have := inSub_le h1
    omega
  · exact h1

theorem not_inSub_of_inSub {rt j k : Nat} (h : rt < j) (hnot : ¬ InSub rt j)
    (hjk : InSub j k) : ¬ InSub rt k :=
  fun hrtk => hnot (inSub_of_inSub_both hjk hrtk h)

theorem subtree_disjoint_of_lt_not_inSub {rt j : Nat} (h : rt < j)
    (hnot : ¬ InSub rt j) : ∀ k : Nat, InSub j k → ¬ InSub rt k :=
  fun k hjk => not_inSub_of_inSub h hnot hjk

theorem inSub_zero (i : Nat) : InSub 0 i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h0 : i = 0
    · subst h0; exact InSub.root
    · have hp : (i - 1) / 2 < i := by omega
      have hc : i = 2 * ((i - 1) / 2) + 1 ∨ i = 2 * ((i - 1) / 2) + 2 := by omega
      rcases hc with h | h
      · rw [h]; exact InSub.left (ih _ hp)
      · rw [h]; exact InSub.right (ih _ hp)

theorem heapAt_of_heap {l : List Int} {bnd : Nat} (h : Heap l bnd) (rt : Nat) :
    HeapAt l bnd rt :=
  fun i _ c hc hb => h i c hc hb

theorem heap_of_heapAt_zero {l : List Int} {bnd : Nat} (h : HeapAt l bnd 0) :
    Heap l bnd :=
  fun i c hc hb => h i (inSub_zero i) c hc hb

theorem heap_iff_heapAt_zero {l : List Int} {bnd : Nat} :
    Heap l bnd ↔ HeapAt l bnd 0 :=
  ⟨fun h => heapAt_of_heap h 0, heap_of_heapAt_zero⟩

theorem heapExc_of_heapAt {l : List Int} {bnd rt : Nat} (h : HeapAt l bnd rt) :
    HeapExc l bnd rt :=
  fun i hi _ c hc hb => h i hi c hc hb

theorem heapAt_of_heapExc {l : List Int} {bnd rt : Nat} (h : HeapExc l bnd rt)
    (hrt : ∀ c : Nat, (c = 2 * rt + 1 ∨ c = 2 * rt + 2) → c < bnd →
      l.getD c 0 ≤ l.getD rt 0) : HeapAt l bnd rt := by
  intro i hi c hc hb
  by_cases hirt : i = rt
  · subst hirt; exact hrt c hc hb
  · exact h i hi hirt c hc hb

theorem heapExc_of_heapAt_succ {l : List Int} {bnd rt : Nat}
    (h : ∀ j : Nat, rt < j → HeapAt l bnd j) : HeapExc l bnd rt := by
  intro i hi hne c hc hb
  exact h i (inSub_lt_of_ne hi hne) i InSub.root c hc hb

theorem heapExc_child_heapAt {l : List Int} {bnd rt c : Nat}
    (h : HeapExc l bnd rt) (hc : c = 2 * rt + 1 ∨ c = 2 * rt + 2) :
    HeapAt l bnd c := by
  intro i hi d hd hb
  have hrt_c : InSub rt c := inSub_child_of_inSub InSub.root hc
  have hi_rt : InSub rt i := inSub_trans hrt_c hi
  have hrt_lt_c : rt < c := by rcases hc with rfl | rfl <;> omega
  have hc_le_i : c ≤ i := inSub_le hi
  have hi_ne : i ≠ rt := by omega
  exact h i hi_rt hi_ne d hd hb

theorem heapExc_left_heapAt {l : List Int} {bnd rt : Nat}
    (h : HeapExc l bnd rt) : HeapAt l bnd (2 * rt + 1) :=
  heapExc_child_heapAt h (Or.inl rfl)

theorem heapExc_right_heapAt {l : List Int} {bnd rt : Nat}
    (h : HeapExc l bnd rt) : HeapAt l bnd (2 * rt + 2) :=
  heapExc_child_heapAt h (Or.inr rfl)

theorem heapExc_of_child_heapAt {l : List Int} {bnd rt : Nat}
    (hL : HeapAt l bnd (2 * rt + 1)) (hR : HeapAt l bnd (2 * rt + 2)) :
    HeapExc l bnd rt := by
  intro i hi hne c hc hb
  rcases inSub_decomp hi with rfl | hL' | hR'
  · exact absurd rfl hne
  · exact hL i hL' c hc hb
  · exact hR i hR' c hc hb

theorem heapAt_mono_bnd {l : List Int} {bnd bnd' rt : Nat} (h : HeapAt l bnd rt)
    (hle : bnd' ≤ bnd) : HeapAt l bnd' rt :=
  fun i hi c hc hb => h i hi c hc (Nat.lt_of_lt_of_le hb hle)

theorem heapExc_mono_bnd {l : List Int} {bnd bnd' rt : Nat}
    (h : HeapExc l bnd rt) (hle : bnd' ≤ bnd) : HeapExc l bnd' rt :=
  fun i hi hne c hc hb => h i hi hne c hc (Nat.lt_of_lt_of_le hb hle)

theorem heap_mono_bnd {l : List Int} {bnd bnd' : Nat} (h : Heap l bnd)
    (hle : bnd' ≤ bnd) : Heap l bnd' :=
  fun i c hc hb => h i c hc (Nat.lt_of_lt_of_le hb hle)

theorem heapAt_of_agree_lt {l l' : List Int} {bnd rt : Nat}
    (hag : ∀ k : Nat, k < bnd → l'.getD k 0 = l.getD k 0)
    (h : HeapAt l bnd rt) : HeapAt l' bnd rt := by
  intro i hi c hc hb
  have hic : i < c := by rcases hc with rfl | rfl <;> omega
  rw [hag c hb, hag i (Nat.lt_trans hic hb)]
  exact h i hi c hc hb

theorem heapExc_of_agree_lt {l l' : List Int} {bnd rt : Nat}
    (hag : ∀ k : Nat, k < bnd → l'.getD k 0 = l.getD k 0)
    (h : HeapExc l bnd rt) : HeapExc l' bnd rt := by
  intro i hi hne c hc hb
  have hic : i < c := by rcases hc with rfl | rfl <;> omega
  rw [hag c hb, hag i (Nat.lt_trans hic hb)]
  exact h i hi hne c hc hb

theorem heap_of_agree_lt {l l' : List Int} {bnd : Nat}
    (hag : ∀ k : Nat, k < bnd → l'.getD k 0 = l.getD k 0)
    (h : Heap l bnd) : Heap l' bnd := by
  intro i c hc hb
  have hic : i < c := by rcases hc with rfl | rfl <;> omega
  rw [hag c hb, hag i (Nat.lt_trans hic hb)]
  exact h i c hc hb

theorem heapAt_of_agree {l l' : List Int} {bnd rt : Nat}
    (hag : ∀ k : Nat, l'.getD k 0 = l.getD k 0) (h : HeapAt l bnd rt) :
    HeapAt l' bnd rt :=
  heapAt_of_agree_lt (fun k _ => hag k) h

theorem heapExc_of_agree {l l' : List Int} {bnd rt : Nat}
    (hag : ∀ k : Nat, l'.getD k 0 = l.getD k 0) (h : HeapExc l bnd rt) :
    HeapExc l' bnd rt :=
  heapExc_of_agree_lt (fun k _ => hag k) h

theorem heap_of_agree {l l' : List Int} {bnd : Nat}
    (hag : ∀ k : Nat, l'.getD k 0 = l.getD k 0) (h : Heap l bnd) :
    Heap l' bnd :=
  heap_of_agree_lt (fun k _ => hag k) h

theorem heapAt_preserved_of_agree_outside {l l' : List Int} {bnd rt j : Nat}
    (hag : ∀ k : Nat, ¬ (InSub rt k ∧ k < bnd) → l'.getD k 0 = l.getD k 0)
    (hdisj : ∀ k : Nat, InSub j k → ¬ InSub rt k)
    (h : HeapAt l bnd j) : HeapAt l' bnd j := by
  intro i hi c hc hb
  have hc_sub : InSub j c := inSub_trans hi (inSub_of_child hc)
  rw [hag c (fun hcand => hdisj c hc_sub hcand.1),
    hag i (fun hcand => hdisj i hi hcand.1)]
  exact h i hi c hc hb

theorem heapExc_preserved_of_agree_outside {l l' : List Int} {bnd rt j : Nat}
    (hag : ∀ k : Nat, ¬ (InSub rt k ∧ k < bnd) → l'.getD k 0 = l.getD k 0)
    (hdisj : ∀ k : Nat, InSub j k → ¬ InSub rt k)
    (h : HeapExc l bnd j) : HeapExc l' bnd j := by
  intro i hi hne c hc hb
  have hc_sub : InSub j c := inSub_trans hi (inSub_of_child hc)
  rw [hag c (fun hcand => hdisj c hc_sub hcand.1),
    hag i (fun hcand => hdisj i hi hcand.1)]
  exact h i hi hne c hc hb

theorem agree_off_sub_refl (l : List Int) (rt bnd : Nat) :
    ∀ k : Nat, ¬ (InSub rt k ∧ k < bnd) → l.getD k 0 = l.getD k 0 :=
  fun _ _ => rfl

theorem agree_off_sub_trans {l₁ l₂ l₃ : List Int} {rt bnd : Nat}
    (h₁ : ∀ k : Nat, ¬ (InSub rt k ∧ k < bnd) → l₂.getD k 0 = l₁.getD k 0)
    (h₂ : ∀ k : Nat, ¬ (InSub rt k ∧ k < bnd) → l₃.getD k 0 = l₂.getD k 0) :
    ∀ k : Nat, ¬ (InSub rt k ∧ k < bnd) → l₃.getD k 0 = l₁.getD k 0 :=
  fun k hk => (h₂ k hk).trans (h₁ k hk)

theorem agree_off_sub_mono {l l' : List Int} {rt₀ rt bnd : Nat}
    (hsub : InSub rt₀ rt)
    (h : ∀ k : Nat, ¬ (InSub rt k ∧ k < bnd) → l'.getD k 0 = l.getD k 0) :
    ∀ k : Nat, ¬ (InSub rt₀ k ∧ k < bnd) → l'.getD k 0 = l.getD k 0 :=
  fun k hk => h k (fun hcand => hk ⟨inSub_trans hsub hcand.1, hcand.2⟩)

theorem agree_ge_of_agree_off_sub {l l' : List Int} {rt bnd : Nat}
    (h : ∀ k : Nat, ¬ (InSub rt k ∧ k < bnd) → l'.getD k 0 = l.getD k 0) :
    ∀ k : Nat, bnd ≤ k → l'.getD k 0 = l.getD k 0 :=
  fun k hk => h k (fun hcand => Nat.not_lt_of_ge hk hcand.2)

theorem swapList_agree_off_sub {l : List Int} {rt i j bnd : Nat}
    (hi_sub : InSub rt i) (hi_bnd : i < bnd)
    (hj_sub : InSub rt j) (hj_bnd : j < bnd) :
    ∀ k : Nat, ¬ (InSub rt k ∧ k < bnd) →
      (swapList l i j).getD k 0 = l.getD k 0 := by
  intro k hk
  have hki : k ≠ i := fun e => hk ⟨e ▸ hi_sub, e ▸ hi_bnd⟩
  have hkj : k ≠ j := fun e => hk ⟨e ▸ hj_sub, e ▸ hj_bnd⟩
  exact getD_swapList_ne hki hkj 0

theorem heapAt_getD_le_root {l : List Int} {bnd rt i : Nat}
    (h : HeapAt l bnd rt) (hi : InSub rt i) (hb : i < bnd) :
    l.getD i 0 ≤ l.getD rt 0 := by
  induction hi with
  | root => exact Int.le_refl _
  | left hstep ih =>
    rename_i i₀
    have hi₀b : i₀ < bnd := by omega
    have hedge : l.getD (2 * i₀ + 1) 0 ≤ l.getD i₀ 0 :=
      h i₀ hstep (2 * i₀ + 1) (Or.inl rfl) hb
    exact Int.le_trans hedge (ih hi₀b)
  | right hstep ih =>
    rename_i i₀
    have hi₀b : i₀ < bnd := by omega
    have hedge : l.getD (2 * i₀ + 2) 0 ≤ l.getD i₀ 0 :=
      h i₀ hstep (2 * i₀ + 2) (Or.inr rfl) hb
    exact Int.le_trans hedge (ih hi₀b)

theorem heap_getD_le_root {l : List Int} {bnd k : Nat} (h : Heap l bnd)
    (hb : k < bnd) : l.getD k 0 ≤ l.getD 0 0 :=
  heapAt_getD_le_root (heapAt_of_heap h 0) (inSub_zero k) hb

theorem sift_swap_heapExc {l : List Int} {bnd rt c : Nat}
    (hExc : HeapExc l bnd rt) (hc : c = 2 * rt + 1 ∨ c = 2 * rt + 2)
    (_hc_bnd : c < bnd) : HeapExc (swapList l rt c) bnd c := by
  intro i hi hne d hd hb
  have hrt_c : InSub rt c := inSub_child_of_inSub InSub.root hc
  have hi_rt : InSub rt i := inSub_trans hrt_c hi
  have hrt_lt_c : rt < c := by rcases hc with rfl | rfl <;> omega
  have hc_le_i : c ≤ i := inSub_le hi
  have hi_ne_rt : i ≠ rt := by omega
  have hi_lt_d : i < d := by rcases hd with rfl | rfl <;> omega
  have hd_ne_c : d ≠ c := by omega
  have hd_ne_rt : d ≠ rt := by omega
  rw [getD_swapList_ne hd_ne_rt hd_ne_c 0, getD_swapList_ne hi_ne_rt hne 0]
  exact hExc i hi_rt hi_ne_rt d hd hb

theorem sift_swap_rt_children_le {l : List Int} {bnd rt c : Nat}
    (hc : c = 2 * rt + 1 ∨ c = 2 * rt + 2)
    (hother : ∀ d : Nat, (d = 2 * rt + 1 ∨ d = 2 * rt + 2) → d < bnd →
      l.getD d 0 ≤ l.getD c 0)
    (hle : l.getD rt 0 ≤ l.getD c 0)
    (hrt_len : rt < l.length) (hc_len : c < l.length) :
    ∀ d : Nat, (d = 2 * rt + 1 ∨ d = 2 * rt + 2) → d < bnd →
      (swapList l rt c).getD d 0 ≤ (swapList l rt c).getD rt 0 := by
  intro d hd hb
  rw [getD_swapList_i hrt_len hc_len]
  by_cases hdc : d = c
  · subst hdc
    rw [getD_swapList_j hrt_len hc_len]
    exact hle
  · have hdrt : d ≠ rt := by rcases hd with rfl | rfl <;> omega
    rw [getD_swapList_ne hdrt hdc 0]
    exact hother d hd hb

theorem sift_swap_agree_off_sub {l : List Int} {bnd rt c : Nat}
    (hc : c = 2 * rt + 1 ∨ c = 2 * rt + 2) (hc_bnd : c < bnd) :
    ∀ k : Nat, ¬ (InSub rt k ∧ k < bnd) →
      (swapList l rt c).getD k 0 = l.getD k 0 := by
  have hrt_bnd : rt < bnd := by
    have : rt < c := by rcases hc with rfl | rfl <;> omega
    omega
  exact swapList_agree_off_sub InSub.root hrt_bnd
    (inSub_child_of_inSub InSub.root hc) hc_bnd

theorem sift_swap_step {l : List Int} {bnd rt c : Nat}
    (hExc : HeapExc l bnd rt) (hc : c = 2 * rt + 1 ∨ c = 2 * rt + 2)
    (hc_bnd : c < bnd)
    (hother : ∀ d : Nat, (d = 2 * rt + 1 ∨ d = 2 * rt + 2) → d < bnd →
      l.getD d 0 ≤ l.getD c 0)
    (hle : l.getD rt 0 ≤ l.getD c 0)
    (hrt_len : rt < l.length) (hc_len : c < l.length) :
    HeapExc (swapList l rt c) bnd c ∧
      (∀ d : Nat, (d = 2 * rt + 1 ∨ d = 2 * rt + 2) → d < bnd →
        (swapList l rt c).getD d 0 ≤ (swapList l rt c).getD rt 0) ∧
      (∀ k : Nat, ¬ (InSub rt k ∧ k < bnd) →
        (swapList l rt c).getD k 0 = l.getD k 0) ∧
      (swapList l rt c).Perm l ∧ (swapList l rt c).length = l.length :=
  ⟨sift_swap_heapExc hExc hc hc_bnd,
    sift_swap_rt_children_le hc hother hle hrt_len hc_len,
    sift_swap_agree_off_sub hc hc_bnd,
    perm_swapList hrt_len hc_len, length_swapList l rt c⟩

theorem sift_finish_leaf {l : List Int} {bnd rt : Nat}
    (hExc : HeapExc l bnd rt) (hleaf : bnd ≤ 2 * rt + 1) :
    HeapAt l bnd rt := by
  apply heapAt_of_heapExc hExc
  intro c hc hb
  rcases hc with rfl | rfl <;> omega

theorem sift_finish_le {l : List Int} {bnd rt c : Nat}
    (hExc : HeapExc l bnd rt)
    (_hc : c = 2 * rt + 1 ∨ c = 2 * rt + 2)
    (hother : ∀ d : Nat, (d = 2 * rt + 1 ∨ d = 2 * rt + 2) → d < bnd →
      l.getD d 0 ≤ l.getD c 0)
    (hle : l.getD c 0 ≤ l.getD rt 0) : HeapAt l bnd rt := by
  apply heapAt_of_heapExc hExc
  intro d hd hb
  exact Int.le_trans (hother d hd hb) hle

theorem sift_swap_edges_off_child {l : List Int} {bnd rt c : Nat}
    (hExc : HeapExc l bnd rt) (hc : c = 2 * rt + 1 ∨ c = 2 * rt + 2)
    (hother : ∀ d : Nat, (d = 2 * rt + 1 ∨ d = 2 * rt + 2) → d < bnd →
      l.getD d 0 ≤ l.getD c 0)
    (hle : l.getD rt 0 ≤ l.getD c 0)
    (hrt_len : rt < l.length) (hc_len : c < l.length) :
    ∀ i : Nat, InSub rt i → ¬ InSub c i → ∀ d : Nat,
      (d = 2 * i + 1 ∨ d = 2 * i + 2) → d < bnd →
      (swapList l rt c).getD d 0 ≤ (swapList l rt c).getD i 0 := by
  intro i hi hi_off d hd hb
  by_cases hirt : i = rt
  · subst hirt
    exact sift_swap_rt_children_le hc hother hle hrt_len hc_len d hd hb
  · have hi_ne_c : i ≠ c := by
      intro e
      subst e
      exact hi_off InSub.root
    have hrt_le_i : rt ≤ i := inSub_le hi
    have hi_lt_d : i < d := by rcases hd with rfl | rfl <;> omega
    have hd_ne_rt : d ≠ rt := by omega
    have hd_ne_c : d ≠ c := by
      intro hde
      apply hirt
      rcases hd with hd | hd <;> rcases hc with hc | hc <;> omega
    rw [getD_swapList_ne hd_ne_rt hd_ne_c 0, getD_swapList_ne hirt hi_ne_c 0]
    exact hExc i hi hirt d hd hb

theorem sift_swap_rt_max {l : List Int} {bnd rt c : Nat}
    (hExc : HeapExc l bnd rt) (hc : c = 2 * rt + 1 ∨ c = 2 * rt + 2)
    (hother : ∀ d : Nat, (d = 2 * rt + 1 ∨ d = 2 * rt + 2) → d < bnd →
      l.getD d 0 ≤ l.getD c 0)
    (hle : l.getD rt 0 ≤ l.getD c 0)
    (hrt_len : rt < l.length) (hc_len : c < l.length) :
    ∀ k : Nat, InSub rt k → k < bnd →
      (swapList l rt c).getD k 0 ≤ (swapList l rt c).getD rt 0 := by
  intro k hk hkb
  have key : ∀ ch : Nat, (ch = 2 * rt + 1 ∨ ch = 2 * rt + 2) → InSub ch k →
      (swapList l rt c).getD k 0 ≤ l.getD c 0 := by
    intro ch hch hkch
    have h1 : l.getD k 0 ≤ l.getD ch 0 :=
      heapAt_getD_le_root (heapExc_child_heapAt hExc hch) hkch hkb
    have hch_bnd : ch < bnd := Nat.lt_of_le_of_lt (inSub_le hkch) hkb
    have hkc_le : l.getD k 0 ≤ l.getD c 0 :=
      Int.le_trans h1 (hother ch hch hch_bnd)
    by_cases hkc : k = c
    · subst hkc
      rw [getD_swapList_j hrt_len hc_len]
      exact hle
    · have hrt_lt_ch : rt < ch := by rcases hch with rfl | rfl <;> omega
      have hch_le_k : ch ≤ k := inSub_le hkch
      have hkrt : k ≠ rt := by omega
      rw [getD_swapList_ne hkrt hkc 0]
      exact hkc_le
  rcases inSub_decomp hk with rfl | hL | hR
  · exact Int.le_refl _
  · rw [getD_swapList_i hrt_len hc_len]
    exact key _ (Or.inl rfl) hL
  · rw [getD_swapList_i hrt_len hc_len]
    exact key _ (Or.inr rfl) hR

theorem heapAt_of_heapAt_sub_of_edges_off {l : List Int} {bnd rt cur : Nat}
    (hsub : HeapAt l bnd cur)
    (hoff : ∀ i : Nat, InSub rt i → ¬ InSub cur i → ∀ d : Nat,
      (d = 2 * i + 1 ∨ d = 2 * i + 2) → d < bnd → l.getD d 0 ≤ l.getD i 0) :
    HeapAt l bnd rt := by
  intro i hi d hd hb
  by_cases hic : InSub cur i
  · exact hsub i hic d hd hb
  · exact hoff i hi hic d hd hb

theorem getD_le_of_sorted_drop {l : List Int} {lo i j : Nat}
    (h : ListSegments.Sorted (l.drop lo)) (hlo : lo ≤ i) (hij : i ≤ j)
    (hj : j < l.length) : l.getD i 0 ≤ l.getD j 0 := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact Int.le_refl _
  · have hi_len : i < l.length := Nat.lt_of_lt_of_le hlt (Nat.le_of_lt hj)
    have h1 : i - lo < (l.drop lo).length := by
      rw [List.length_drop]; omega
    have h2 : j - lo < (l.drop lo).length := by
      rw [List.length_drop]; omega
    have hle := (List.pairwise_iff_getElem.mp h) (i - lo) (j - lo) h1 h2 (by omega)
    rw [List.getElem_drop, List.getElem_drop] at hle
    have e1 : lo + (i - lo) = i := by omega
    have e2 : lo + (j - lo) = j := by omega
    simp only [e1, e2] at hle
    rw [getD_eq_getElem hi_len 0, getD_eq_getElem hj 0]
    exact hle

theorem sorted_drop_of_sorted_drop_succ {l : List Int} {e : Nat}
    (he : e < l.length) (h : ListSegments.Sorted (l.drop (e + 1)))
    (hcross : ∀ k : Nat, e < k → k < l.length → l.getD e 0 ≤ l.getD k 0) :
    ListSegments.Sorted (l.drop e) := by
  rw [List.drop_eq_getElem_cons he]
  refine List.pairwise_cons.mpr ⟨fun x hx => ?_, h⟩
  rcases List.mem_iff_getElem.mp hx with ⟨p, hp, rfl⟩
  simp only [List.getElem_drop]
  have h1 : e + 1 + p < l.length := by
    rw [List.length_drop] at hp; omega
  have hle := hcross (e + 1 + p) (by omega) h1
  rw [getD_eq_getElem he 0, getD_eq_getElem h1 0] at hle
  exact hle

theorem sorted_of_sorted_tail_zero {l : List Int}
    (h : ListSegments.Sorted (l.drop 1))
    (hcross : ∀ k : Nat, 0 < k → k < l.length → l.getD 0 0 ≤ l.getD k 0) :
    ListSegments.Sorted l := by
  by_cases hlen : 0 < l.length
  · have hs := sorted_drop_of_sorted_drop_succ hlen h
      (fun k hk hkl => hcross k (by omega) hkl)
    simpa using hs
  · have : l.length ≤ 1 := by omega
    exact ListSegments.sorted_of_length_le_one this

theorem sorted_of_heap_tail {l : List Int} {n e : Nat}
    (h : ListSegments.Sorted (l.drop (e + 1)))
    (hcross : ∀ i : Nat, i ≤ e → ∀ k : Nat, e < k → k < n →
      l.getD i 0 ≤ l.getD k 0)
    (hlen : l.length = n) (he : e = 0) : ListSegments.Sorted l := by
  subst he
  apply sorted_of_sorted_tail_zero h
  intro k hk0 hkl
  exact hcross 0 (Nat.zero_le 0) k hk0 (by rw [← hlen]; exact hkl)

theorem drop_eq_of_getD_agree_ge {l l' : List Int} {e : Nat}
    (hlen : l'.length = l.length)
    (hag : ∀ k : Nat, e ≤ k → k < l.length → l'.getD k 0 = l.getD k 0) :
    l'.drop e = l.drop e := by
  have hdl : (l'.drop e).length = (l.drop e).length := by
    rw [List.length_drop, List.length_drop, hlen]
  apply List.ext_getElem hdl
  intro p hp' hp
  have hkp : e + p < l.length := by
    rw [List.length_drop] at hp; omega
  have hkp' : e + p < l'.length := by rw [hlen]; exact hkp
  simp only [List.getElem_drop]
  have hag2 := hag (e + p) (by omega) hkp
  rw [getD_eq_getElem hkp' 0, getD_eq_getElem hkp 0] at hag2
  exact hag2

theorem sorted_drop_of_getD_agree_ge {l l' : List Int} {e : Nat}
    (hlen : l'.length = l.length)
    (hag : ∀ k : Nat, e ≤ k → k < l.length → l'.getD k 0 = l.getD k 0)
    (h : ListSegments.Sorted (l.drop e)) : ListSegments.Sorted (l'.drop e) := by
  rw [drop_eq_of_getD_agree_ge hlen hag]
  exact h

theorem heapExc_swapList_zero_of_heap {l : List Int} {e : Nat}
    (h : Heap l (e + 1)) : HeapExc (swapList l 0 e) e 0 := by
  intro i _hi hne c hc hb
  have hi_ne_e : i ≠ e := by
    intro hie
    subst hie
    rcases hc with rfl | rfl <;> omega
  have hc_ne_zero : c ≠ 0 := by rcases hc with rfl | rfl <;> omega
  have hc_ne_e : c ≠ e := by omega
  rw [getD_swapList_ne hc_ne_zero hc_ne_e 0, getD_swapList_ne hne hi_ne_e 0]
  exact h i c hc (by omega)

theorem sorted_drop_swapList_zero {l : List Int} {e : Nat} (he : e < l.length)
    (h : ListSegments.Sorted (l.drop (e + 1)))
    (hcross0 : ∀ k : Nat, e < k → k < l.length → l.getD 0 0 ≤ l.getD k 0) :
    ListSegments.Sorted ((swapList l 0 e).drop e) := by
  refine sorted_drop_of_sorted_drop_succ (by rw [length_swapList]; exact he) ?_ ?_
  · exact sorted_drop_of_getD_agree_ge (length_swapList l 0 e)
      (fun k hk _ => getD_swapList_ne (by omega) (by omega) 0) h
  · intro k hk hkl
    have hkl0 : k < l.length := by rwa [length_swapList] at hkl
    have h0len : 0 < l.length := Nat.lt_of_le_of_lt (Nat.zero_le e) he
    rw [getD_swapList_j h0len he,
      getD_swapList_ne (show k ≠ 0 by omega) (show k ≠ e by omega) 0]
    exact hcross0 k hk hkl0

theorem exists_getD_prefix_of_perm_of_agree_ge {l l' : List Int} {e : Nat}
    (hperm : l'.Perm l)
    (hag : ∀ k : Nat, e ≤ k → l'.getD k 0 = l.getD k 0)
    (he : e ≤ l.length) :
    ∀ i : Nat, i < e → ∃ j : Nat, j < e ∧ l'.getD i 0 = l.getD j 0 := by
  have hlen : l'.length = l.length := hperm.length_eq
  have hAgree : ListSegments.AgreeOut l l' 0 e := by
    refine ⟨hlen, fun idx hidx hidx' hout => ?_⟩
    rcases hout with hlt | hge
    · exact (Nat.not_lt_zero idx hlt).elim
    · have hge' := hag idx hge
      rwa [getD_eq_getElem hidx' 0, getD_eq_getElem hidx 0] at hge'
  have hseg := hAgree.seg_perm_of_perm hperm (Nat.zero_le e) he
  intro i hi_e
  have hi_len' : i < l'.length := by rw [hlen]; omega
  have hmem : l'[i] ∈ ListSegments.seg l' 0 e :=
    ListSegments.getElem_mem_seg (Nat.zero_le i) hi_e hi_len'
  have hmem2 := hseg.subset hmem
  rcases ListSegments.mem_seg.mp hmem2 with ⟨j, hj_len, _hj0, hj_e, hjeq⟩
  refine ⟨j, hj_e, ?_⟩
  rw [getD_eq_getElem hi_len' 0, getD_eq_getElem hj_len 0]
  exact hjeq.symm

theorem heap_sort_step_cross {l l'' : List Int} {e : Nat}
    (he : e < l.length) (hHeap : Heap l (e + 1))
    (hcross : ∀ i : Nat, i ≤ e → ∀ k : Nat, e < k → k < l.length →
      l.getD i 0 ≤ l.getD k 0)
    (hperm : l''.Perm (swapList l 0 e))
    (hag : ∀ k : Nat, ¬ (InSub 0 k ∧ k < e) →
      l''.getD k 0 = (swapList l 0 e).getD k 0) :
    ∀ i : Nat, i < e → ∀ k : Nat, e ≤ k → k < l''.length →
      l''.getD i 0 ≤ l''.getD k 0 := by
  have hlenS : (swapList l 0 e).length = l.length := length_swapList l 0 e
  have hlen'' : l''.length = l.length := hperm.length_eq.trans hlenS
  have hag_ge : ∀ k : Nat, e ≤ k → l''.getD k 0 = (swapList l 0 e).getD k 0 :=
    agree_ge_of_agree_off_sub hag
  have hprefix := exists_getD_prefix_of_perm_of_agree_ge hperm hag_ge
    (by rw [hlenS]; omega)
  have h0len : 0 < l.length := Nat.lt_of_le_of_lt (Nat.zero_le e) he
  intro i hi_e k hk_ge hk_len''
  have hk_len : k < l.length := by rwa [hlen''] at hk_len''
  rcases hprefix i hi_e with ⟨j, hj_e, hij⟩
  rw [hij, hag_ge k hk_ge]
  by_cases hj0 : j = 0
  · subst hj0
    rw [getD_swapList_i h0len he]
    by_cases hke : k = e
    · subst hke
      rw [getD_swapList_j h0len he]
      exact heap_getD_le_root hHeap (by omega)
    · rw [getD_swapList_ne (show k ≠ 0 by omega) hke 0]
      exact hcross e (Nat.le_refl e) k (by omega) hk_len
  · have hswapj : (swapList l 0 e).getD j 0 = l.getD j 0 :=
      getD_swapList_ne hj0 (by omega) 0
    rw [hswapj]
    by_cases hke : k = e
    · subst hke
      rw [getD_swapList_j h0len he]
      exact heap_getD_le_root hHeap (by omega)
    · rw [getD_swapList_ne (show k ≠ 0 by omega) hke 0]
      exact hcross j (by omega) k (by omega) hk_len

theorem heap_sort_step_sorted_drop {l l'' : List Int} {e : Nat}
    (he : e < l.length)
    (hsorted : ListSegments.Sorted (l.drop (e + 1)))
    (hcross : ∀ i : Nat, i ≤ e → ∀ k : Nat, e < k → k < l.length →
      l.getD i 0 ≤ l.getD k 0)
    (hperm : l''.Perm (swapList l 0 e))
    (hag : ∀ k : Nat, ¬ (InSub 0 k ∧ k < e) →
      l''.getD k 0 = (swapList l 0 e).getD k 0) :
    ListSegments.Sorted (l''.drop e) := by
  have hs_swap := sorted_drop_swapList_zero he hsorted
    (fun k hk hkl => hcross 0 (Nat.zero_le e) k hk hkl)
  exact sorted_drop_of_getD_agree_ge hperm.length_eq
    (fun k hk _ => agree_ge_of_agree_off_sub hag k hk) hs_swap

theorem heap_sort_step_tail {l l'' : List Int} {e : Nat}
    (he : e < l.length) (hHeap : Heap l (e + 1))
    (hsorted : ListSegments.Sorted (l.drop (e + 1)))
    (hcross : ∀ i : Nat, i ≤ e → ∀ k : Nat, e < k → k < l.length →
      l.getD i 0 ≤ l.getD k 0)
    (hperm : l''.Perm (swapList l 0 e))
    (hag : ∀ k : Nat, ¬ (InSub 0 k ∧ k < e) →
      l''.getD k 0 = (swapList l 0 e).getD k 0) :
    ListSegments.Sorted (l''.drop e) ∧
      (∀ i : Nat, i < e → ∀ k : Nat, e ≤ k → k < l''.length →
        l''.getD i 0 ≤ l''.getD k 0) ∧
      l''.Perm l :=
  ⟨heap_sort_step_sorted_drop he hsorted hcross hperm hag,
    heap_sort_step_cross he hHeap hcross hperm hag,
    hperm.trans (perm_swapList (Nat.lt_of_le_of_lt (Nat.zero_le e) he) he)⟩

end CDHeap
end Pilot
end CsemDirect
end SafeCompCert
