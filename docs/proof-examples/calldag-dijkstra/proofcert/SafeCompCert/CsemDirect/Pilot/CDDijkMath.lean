import SafeCompCert.Testing.CDGraphSpec

namespace SafeCompCert
namespace CsemDirect
namespace Pilot
namespace CDDijk

open SafeCompCert.Testing.CDGraph (cell)
open SafeCompCert.Testing.CDGraph2 (WCSR)
open SafeCompCert.Testing.CDDijkstraInv (Walk DGraphOk)

theorem getD_set_eq {l : List Int} {i : Nat} (hi : i < l.length) (v : Int) :
    (l.set i v).getD i 0 = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set]
  simp [hi]

theorem getD_set_ne {l : List Int} {i j : Nat} (h : i ≠ j) (v : Int) :
    (l.set i v).getD j 0 = l.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

theorem getD_set_length {l : List Int} {i : Nat} (v : Int) :
    (l.set i v).length = l.length := List.length_set

theorem getD_replicate {n i : Nat} (hi : i < n) (v : Int) :
    (List.replicate n v).getD i 0 = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  simp [hi]

theorem cell_set_eq {l : List Int} {v : Int} (hv : 0 ≤ v) (hl : v.toNat < l.length) (z : Int) :
    cell (l.set v.toNat z) v = z := by
  unfold cell
  rw [getD_set_eq hl]

theorem cell_set_ne {l : List Int} {u v : Int} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u ≠ v)
    (z : Int) : cell (l.set v.toNat z) u = cell l u := by
  unfold cell
  apply getD_set_ne
  intro hh
  apply h
  rw [← Int.toNat_of_nonneg hu, ← Int.toNat_of_nonneg hv, hh]

def swapL (l : List Int) (i j : Nat) : List Int :=
  (l.set i (l.getD j 0)).set j (l.getD i 0)

theorem swapL_length (l : List Int) (i j : Nat) : (swapL l i j).length = l.length := by
  unfold swapL; rw [List.length_set, List.length_set]

theorem swapL_getD_self (l : List Int) (i : Nat) (hi : i < l.length) :
    swapL l i i = l := by
  unfold swapL
  rw [List.set_set]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

def parentD (i : Nat) : Nat := (i - 1) / 2

def upD : Nat → Nat → Nat
  | 0, d => d
  | n + 1, d => upD n (parentD d)

def AncD (a d : Nat) : Prop := ∃ n, upD n d = a

theorem ancD_refl (d : Nat) : AncD d d := ⟨0, rfl⟩

theorem ancD_parent (d : Nat) : AncD (parentD d) d := ⟨1, rfl⟩

theorem upD_add (m n d : Nat) : upD (m + n) d = upD n (upD m d) := by
  induction m generalizing d with
  | zero => simp [upD]
  | succ m ih => rw [Nat.succ_add, upD, upD, ih]

theorem ancD_zero (d : Nat) : AncD 0 d := by
  induction d using Nat.strongRecOn with
  | _ d ih =>
    by_cases hd : d = 0
    · subst hd; exact ⟨0, rfl⟩
    · obtain ⟨n, hn⟩ := ih (parentD d) (by unfold parentD; omega)
      exact ⟨n + 1, hn⟩

theorem ancD_le {a d : Nat} (h : AncD a d) : a ≤ d := by
  obtain ⟨n, hn⟩ := h
  induction n generalizing d with
  | zero => simp [upD] at hn; omega
  | succ n ih =>
    have : a ≤ parentD d := ih (d := parentD d) hn
    unfold parentD at this; omega

theorem ancD_lt {a d : Nat} (h : AncD a d) (hne : a ≠ d) : a < d := by
  have := ancD_le h; omega

theorem ancD_trans {a b d : Nat} (h1 : AncD a b) (h2 : AncD b d) : AncD a d := by
  obtain ⟨n, hn⟩ := h1
  obtain ⟨m, hm⟩ := h2
  exact ⟨m + n, by rw [upD_add, hm, hn]⟩

theorem ancD_parent_step {a d : Nat} (h : AncD a (parentD d)) : AncD a d :=
  ancD_trans h (ancD_parent d)

theorem ancD_of_parent {a d : Nat} (h : AncD a d) (hne : a ≠ d) : AncD a (parentD d) := by
  obtain ⟨n, hn⟩ := h
  cases n with
  | zero => simp [upD] at hn; exact absurd hn.symm hne
  | succ n => exact ⟨n, hn⟩

theorem parentD_lt {i : Nat} (hi : 0 < i) : parentD i < i := by unfold parentD; omega

theorem parentD_mul_add (i : Nat) : parentD (2 * i + 1) = i ∧ parentD (2 * i + 2) = i := by
  unfold parentD; omega

theorem parentD_cases {j : Nat} (hj : 0 < j) :
    j = 2 * parentD j + 1 ∨ j = 2 * parentD j + 2 := by
  unfold parentD; omega

def HeapOrd (ks : List Int) (sz : Nat) : Prop :=
  ∀ a d, AncD a d → d < sz → ks.getD a 0 ≤ ks.getD d 0

def UpInv (ks : List Int) (sz i : Nat) : Prop :=
  ∀ a d, AncD a d → d < sz → ¬ (AncD a i ∧ a ≠ i ∧ AncD i d) → ks.getD a 0 ≤ ks.getD d 0

def DownInv (ks : List Int) (sz i : Nat) : Prop :=
  ∀ a d, AncD a d → d < sz → ¬ (a = i ∧ d ≠ i) → ks.getD a 0 ≤ ks.getD d 0

def InHeap (ks vs : List Int) (sz : Nat) (k v : Int) : Prop :=
  ∃ i, i < sz ∧ ks.getD i 0 = k ∧ vs.getD i 0 = v

theorem heapOrd_root_le {ks : List Int} {sz i : Nat} (h : HeapOrd ks sz) (hi : i < sz) :
    ks.getD 0 0 ≤ ks.getD i 0 := h 0 i (ancD_zero i) hi

theorem heapOrd_mono_sz {ks : List Int} {sz sz' : Nat} (h : HeapOrd ks sz) (hle : sz' ≤ sz) :
    HeapOrd ks sz' := fun a d ha hd => h a d ha (by omega)

theorem heapOrd_of_edges {ks : List Int} {sz : Nat}
    (h : ∀ j, 0 < j → j < sz → ks.getD (parentD j) 0 ≤ ks.getD j 0) : HeapOrd ks sz := by
  intro a d ha hd
  obtain ⟨n, hn⟩ := ha
  induction n generalizing d with
  | zero => simp only [upD] at hn; subst hn; omega
  | succ n ih =>
    rw [upD] at hn
    by_cases hd0 : d = 0
    · subst hd0
      have hle : a ≤ parentD 0 := ancD_le ⟨n, hn⟩
      simp only [parentD] at hle
      have : a = 0 := by omega
      subst this; omega
    · have h1 : ks.getD a 0 ≤ ks.getD (parentD d) 0 :=
        ih (d := parentD d) (by have := parentD_lt (by omega : 0 < d); omega) hn
      have h2 := h d (by omega) hd
      omega

theorem heapOrd_edges {ks : List Int} {sz j : Nat} (h : HeapOrd ks sz) (hj : j < sz) :
    ks.getD (parentD j) 0 ≤ ks.getD j 0 := h (parentD j) j (ancD_parent j) hj

def degOf (G : WCSR) (u : Int) : Nat := (cell G.off (u + 1) - cell G.off u).toNat

def degSum (G : WCSR) (dn : List Int) : Nat :=
  ((List.range G.n).map (fun v : Nat => if cell dn (v : Int) = 0 then 0 else degOf G (v : Int))).sum

def relaxGo (G : WCSR) (ds : List Int) (u d : Int) : Nat → List Int
  | 0 => ds
  | k + 1 =>
    if cell (relaxGo G ds u d k) (cell G.dst (cell G.off u + (k : Int))) = -1 ∨
        d + cell G.wt (cell G.off u + (k : Int)) <
          cell (relaxGo G ds u d k) (cell G.dst (cell G.off u + (k : Int)))
      then (relaxGo G ds u d k).set (cell G.dst (cell G.off u + (k : Int))).toNat
        (d + cell G.wt (cell G.off u + (k : Int)))
      else relaxGo G ds u d k

def relaxL (G : WCSR) (ds : List Int) (u d : Int) : List Int :=
  relaxGo G ds u d (degOf G u)

theorem relaxGo_length (G : WCSR) (ds : List Int) (u d : Int) (k : Nat) :
    (relaxGo G ds u d k).length = ds.length := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (relaxGo G ds u d (k + 1)).length = ds.length
    unfold relaxGo
    split
    · rw [List.length_set]; exact ih
    · exact ih

theorem relaxL_length (G : WCSR) (ds : List Int) (u d : Int) :
    (relaxL G ds u d).length = ds.length := relaxGo_length _ _ _ _ _

theorem swapL_getD_i {l : List Int} {i j : Nat} (hi : i < l.length) (hj : j < l.length) :
    (swapL l i j).getD i 0 = l.getD j 0 := by
  unfold swapL
  by_cases h : i = j
  · subst h; rw [List.getD_eq_getElem?_getD, List.getElem?_set]
    simp [hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · rw [getD_set_ne (by omega), getD_set_eq hi]

theorem swapL_getD_j {l : List Int} {i j : Nat} (hi : i < l.length) (hj : j < l.length) :
    (swapL l i j).getD j 0 = l.getD i 0 := by
  unfold swapL
  rw [getD_set_eq (by rw [List.length_set]; exact hj)]

theorem swapL_getD_other {l : List Int} {i j k : Nat} (hi : k ≠ i) (hj : k ≠ j) :
    (swapL l i j).getD k 0 = l.getD k 0 := by
  unfold swapL
  rw [getD_set_ne (Ne.symm hj), getD_set_ne (Ne.symm hi)]

theorem swapL_getD_cases {l : List Int} {i j k : Nat}
    (hi : i < l.length) (hj : j < l.length) :
    (swapL l i j).getD k 0 =
      if k = i then l.getD j 0 else if k = j then l.getD i 0 else l.getD k 0 := by
  by_cases hki : k = i
  · rw [if_pos hki, hki, swapL_getD_i hi hj]
  · by_cases hkj : k = j
    · rw [if_neg hki, if_pos hkj, hkj, swapL_getD_j hi hj]
    · rw [if_neg hki, if_neg hkj, swapL_getD_other hki hkj]

private theorem getD_of_lt {l : List Int} {i : Nat} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

theorem list_ext_getD {l₁ l₂ : List Int} (hlen : l₁.length = l₂.length)
    (h : ∀ i, i < l₁.length → l₁.getD i 0 = l₂.getD i 0) : l₁ = l₂ := by
  apply List.ext_getElem hlen
  intro i h₁ h₂
  rw [← getD_of_lt h₁, ← getD_of_lt h₂]
  exact h i h₁

theorem swapL_comm (l : List Int) (i j : Nat) {len : Nat}
    (hi : i < len) (hj : j < len) (hlen : l.length = len) :
    swapL l i j = swapL l j i := by
  apply list_ext_getD
  · rw [swapL_length, swapL_length]
  · intro k _
    have hi' : i < l.length := by rw [hlen]; exact hi
    have hj' : j < l.length := by rw [hlen]; exact hj
    rw [swapL_getD_cases hi' hj', swapL_getD_cases hj' hi']
    by_cases hki : k = i
    · rw [if_pos hki]
      by_cases hik : i = j
      · rw [if_pos (hki.trans hik), hik]
      · have hkj : k ≠ j := fun hh => hik (hki ▸ hh)
        rw [if_neg hkj, if_pos hki]
    · by_cases hkj : k = j
      · rw [if_neg hki, if_pos hkj, if_pos hkj]
      · rw [if_neg hki, if_neg hkj, if_neg hkj, if_neg hki]

theorem swapL_involutive (l : List Int) (i j : Nat) {len : Nat}
    (hi : i < len) (hj : j < len) (hlen : l.length = len) :
    swapL (swapL l i j) i j = l := by
  have hi' : i < l.length := by omega
  have hj' : j < l.length := by omega
  have hi2 : i < (swapL l i j).length := by rw [swapL_length]; exact hi'
  have hj2 : j < (swapL l i j).length := by rw [swapL_length]; exact hj'
  apply list_ext_getD
  · rw [swapL_length, swapL_length]
  · intro k _
    rw [swapL_getD_cases hi2 hj2]
    by_cases hki : k = i
    · rw [if_pos hki]; subst hki; rw [swapL_getD_j hi' hj']
    · by_cases hkj : k = j
      · rw [if_neg hki, if_pos hkj]; subst hkj; rw [swapL_getD_i hi' hj']
      · rw [if_neg hki, if_neg hkj, swapL_getD_other hki hkj]

theorem inHeap_swapL {ks vs : List Int} {sz i j : Nat}
    (hi : i < sz) (hj : j < sz) (hik : i < ks.length) (hiv : i < vs.length)
    (hjk : j < ks.length) (hjv : j < vs.length) (k w : Int) :
    InHeap (swapL ks i j) (swapL vs i j) sz k w ↔ InHeap ks vs sz k w := by
  constructor
  · rintro ⟨n, hn, hk, hv⟩
    by_cases hni : n = i
    · subst hni
      exact ⟨j, hj, by rw [swapL_getD_i hik hjk] at hk; exact hk,
        by rw [swapL_getD_i hiv hjv] at hv; exact hv⟩
    · by_cases hnj : n = j
      · subst hnj
        exact ⟨i, hi, by rw [swapL_getD_j hik hjk] at hk; exact hk,
          by rw [swapL_getD_j hiv hjv] at hv; exact hv⟩
      · exact ⟨n, hn, by rw [swapL_getD_other hni hnj] at hk; exact hk,
          by rw [swapL_getD_other hni hnj] at hv; exact hv⟩
  · rintro ⟨n, hn, hk, hv⟩
    by_cases hni : n = i
    · subst hni
      exact ⟨j, hj, by rw [swapL_getD_j hik hjk]; exact hk,
        by rw [swapL_getD_j hiv hjv]; exact hv⟩
    · by_cases hnj : n = j
      · subst hnj
        exact ⟨i, hi, by rw [swapL_getD_i hik hjk]; exact hk,
          by rw [swapL_getD_i hiv hjv]; exact hv⟩
      · exact ⟨n, hn, by rw [swapL_getD_other hni hnj]; exact hk,
          by rw [swapL_getD_other hni hnj]; exact hv⟩

theorem anc_child_of_parent_eq {p d : Nat} (h : parentD d = p) (hd : 0 < d) :
    d = 2 * p + 1 ∨ d = 2 * p + 2 := by
  obtain hc | hc := parentD_cases hd
  · left
    rw [hc, h]
  · right
    rw [hc, h]

private theorem ancD_self_eq {c d : Nat} (h : d = c) : AncD c d := by
  rw [h]
  exact ⟨0, rfl⟩

theorem parentD_child_cases {p d : Nat} (h : AncD p d) (hne : d ≠ p) :
    AncD (2 * p + 1) d ∨ AncD (2 * p + 2) d := by
  obtain ⟨n, hn⟩ := h
  induction n generalizing d with
  | zero =>
    simp only [upD] at hn
    exact absurd hn hne
  | succ n ih =>
    rw [upD] at hn
    by_cases hpd : parentD d = p
    · have hdpos : 0 < d := by
        by_cases hz : d = 0
        · rw [hz] at hpd
          unfold parentD at hpd
          omega
        · omega
      obtain hcd | hcd := anc_child_of_parent_eq hpd hdpos
      · exact Or.inl (ancD_self_eq hcd)
      · exact Or.inr (ancD_self_eq hcd)
    · obtain hc | hc := ih (d := parentD d) (by intro hh; exact hpd hh) hn
      · obtain ⟨m, hm⟩ := hc
        refine Or.inl ⟨m + 1, ?_⟩
        rw [upD]
        exact hm
      · obtain ⟨m, hm⟩ := hc
        refine Or.inr ⟨m + 1, ?_⟩
        rw [upD]
        exact hm

theorem anc_child_of_anc_parent {p d : Nat} (h : AncD p d) (hne : d ≠ p) :
    ∃ c, (c = 2 * p + 1 ∨ c = 2 * p + 2) ∧ AncD c d := by
  obtain h | h := parentD_child_cases h hne
  · exact ⟨2 * p + 1, Or.inl rfl, h⟩
  · exact ⟨2 * p + 2, Or.inr rfl, h⟩

theorem ancD_antisymm_dj {a b : Nat} (h1 : AncD a b) (h2 : AncD b a) : a = b := by
  have hle1 : a ≤ b := ancD_le h1
  have hle2 : b ≤ a := ancD_le h2
  omega

private theorem ancD_parent_one {p : Nat} : AncD p (2 * p + 1) := by
  refine ⟨1, ?_⟩
  show upD 0 (parentD (2 * p + 1)) = p
  simp only [upD]
  exact (parentD_mul_add p).1

private theorem ancD_parent_two {p : Nat} : AncD p (2 * p + 2) := by
  refine ⟨1, ?_⟩
  show upD 0 (parentD (2 * p + 2)) = p
  simp only [upD]
  exact (parentD_mul_add p).2

theorem ancD_parent_of_child {p : Nat} :
    AncD p (2 * p + 1) ∧ AncD p (2 * p + 2) := ⟨ancD_parent_one, ancD_parent_two⟩

theorem ancD_of_child {p d c : Nat} (hc : c = 2 * p + 1 ∨ c = 2 * p + 2) (h : AncD c d) :
    AncD p d := by
  rcases hc with rfl | rfl
  · exact ancD_trans ancD_parent_one h
  · exact ancD_trans ancD_parent_two h

def UpInvSub (ks : List Int) (sz i : Nat) : Prop :=
  UpInv ks sz i ∧
    ∀ d, AncD i d → d < sz → d ≠ i → ks.getD (parentD i) 0 ≤ ks.getD d 0

theorem upInv_self_le {ks : List Int} {sz i d : Nat} (h : UpInv ks sz i)
    (hid : AncD i d) (hd : d < sz) : ks.getD i 0 ≤ ks.getD d 0 := by
  refine h i d hid hd ?_
  rintro ⟨_, hne, _⟩
  exact hne rfl

theorem upInv_of_heapOrd {ks : List Int} {sz i : Nat} (h : HeapOrd ks sz) :
    UpInvSub ks sz i :=
  ⟨fun a d had hd _ => h a d had hd,
   fun d hid hd _ => h _ _ (ancD_trans (ancD_parent i) hid) hd⟩

theorem upInv_set_snoc {ks : List Int} {sz : Nat} (k : Int)
    (hord : HeapOrd ks sz) (hsz : sz < ks.length) :
    UpInv (ks.set sz k) (sz + 1) sz := by
  intro a d had hd hnb
  by_cases hds : d = sz
  · have ha : a = sz := by
      by_cases hne : a = sz
      · exact hne
      · have hbad : AncD a sz ∧ a ≠ sz ∧ AncD sz d := by
          refine ⟨?_, hne, ?_⟩
          · rw [hds] at had
            exact had
          · rw [hds]
            exact ancD_refl sz
        exact absurd hbad hnb
    rw [ha, hds]
    exact Int.le_refl _
  · have hdsz : d < sz := by omega
    by_cases hasz : a = sz
    · rw [hasz] at had
      have hle : sz ≤ d := ancD_le had
      omega
    · rw [getD_set_ne (i := sz) (j := a) (fun hh => hasz hh.symm),
        getD_set_ne (i := sz) (j := d) (fun hh => hds hh.symm)]
      exact hord a d had hdsz

theorem upInvSub_set_snoc {ks : List Int} {sz : Nat} (k : Int)
    (hord : HeapOrd ks sz) (hsz : sz < ks.length) :
    UpInvSub (ks.set sz k) (sz + 1) sz := by
  refine ⟨upInv_set_snoc k hord hsz, ?_⟩
  intro d hid hd hdne
  have hle : sz ≤ d := ancD_le hid
  omega

theorem heapOrd_of_upInv {ks : List Int} {sz i : Nat}
    (h : UpInv ks sz i)
    (hexit : i = 0 ∨ ks.getD (parentD i) 0 ≤ ks.getD i 0) :
    HeapOrd ks sz := by
  intro a d had hd
  by_cases hbad : AncD a i ∧ a ≠ i ∧ AncD i d
  · obtain ⟨hai, hane, hid⟩ := hbad
    have h1 : ks.getD a 0 ≤ ks.getD i 0 := by
      by_cases hi0 : i = 0
      · have ha0 : a = 0 := by
          have hle : a ≤ i := ancD_le hai
          omega
        rw [ha0, hi0]
        exact Int.le_refl _
      · obtain hpar | hpar := hexit
        · exact absurd hpar hi0
        · have hap : AncD a (parentD i) := ancD_of_parent hai hane
          have hpsz : parentD i < sz := by
            have h1 : parentD i ≤ i := ancD_le (ancD_parent i)
            have h2 : i ≤ d := ancD_le hid
            omega
          have hstep : ks.getD a 0 ≤ ks.getD (parentD i) 0 := by
            refine h a (parentD i) hap hpsz ?_
            rintro ⟨_, _, hpi⟩
            have h1 : i ≤ parentD i := ancD_le hpi
            have h2 : parentD i < i := parentD_lt (by omega)
            omega
          omega
    have h2 : ks.getD i 0 ≤ ks.getD d 0 := by
      refine h i d hid hd ?_
      rintro ⟨_, hne, _⟩
      exact hne rfl
    omega
  · exact h a d had hd hbad

private theorem upInvSub_parent_le_all {ks : List Int} {sz i : Nat}
    (hup : UpInv ks sz i)
    (hsub : ∀ d, AncD i d → d < sz → d ≠ i → ks.getD (parentD i) 0 ≤ ks.getD d 0)
    {d : Nat} (hpd : AncD (parentD i) d) (hd : d < sz) (hdne : d ≠ parentD i)
    (hdi : d ≠ i) :
    ks.getD (parentD i) 0 ≤ ks.getD d 0 := by
  by_cases hid : AncD i d
  · exact hsub d hid hd hdi
  · refine hup (parentD i) d hpd hd ?_
    rintro ⟨_, _, hid'⟩
    exact hid hid'

theorem upInv_swap {ks : List Int} {sz i : Nat}
    (hi0 : 0 < i) (hi : i < sz) (hilen : i < ks.length)
    (hplen : parentD i < ks.length)
    (h : UpInvSub ks sz i)
    (hlt : ks.getD i 0 < ks.getD (parentD i) 0) :
    UpInvSub (swapL ks i (parentD i)) sz (parentD i) := by
  obtain ⟨hup, hsub⟩ := h
  have hple : ∀ d, AncD (parentD i) d → d < sz → d ≠ parentD i → d ≠ i →
      ks.getD (parentD i) 0 ≤ ks.getD d 0 :=
    fun d hpd hd hdne hdi => upInvSub_parent_le_all hup hsub hpd hd hdne hdi
  have hpi : parentD i < i := parentD_lt hi0
  have hanc : AncD (parentD i) i := ancD_parent i
  have hpsz : parentD i < sz := by omega
  refine ⟨?_, ?_⟩
  · intro a d had hd hnb
    by_cases hai : a = i
    · rw [hai, swapL_getD_i hilen hplen]
      by_cases hdii : d = i
      · rw [hdii, swapL_getD_i hilen hplen]
        exact Int.le_refl _
      · have hdp : d ≠ parentD i := by
          intro hh
          rw [hai, hh] at had
          have hle : i ≤ parentD i := ancD_le had
          omega
        rw [swapL_getD_other hdii hdp]
        refine hple d ?_ hd hdp hdii
        rw [hai] at had
        exact ancD_trans hanc had
    · by_cases hap : a = parentD i
      · rw [hap, swapL_getD_j hilen hplen]
        by_cases hdii : d = i
        · rw [hdii, swapL_getD_i hilen hplen]
          exact Int.le_of_lt hlt
        · by_cases hdp : d = parentD i
          · rw [hdp, swapL_getD_j hilen hplen]
            exact Int.le_refl _
          · rw [swapL_getD_other hdii hdp]
            by_cases hid : AncD i d
            · exact upInv_self_le hup hid hd
            · have hold : ks.getD (parentD i) 0 ≤ ks.getD d 0 := by
                refine hple d ?_ hd hdp hdii
                rw [hap] at had
                exact had
              exact Int.le_trans (Int.le_of_lt hlt) hold
      · rw [swapL_getD_other hai hap]
        by_cases hdii : d = i
        · rw [hdii] at had
          have hap' : AncD a (parentD i) := ancD_of_parent had hai
          have hbad : AncD a (parentD i) ∧ a ≠ parentD i ∧ AncD (parentD i) d := by
            rw [hdii]
            exact ⟨hap', hap, hanc⟩
          exact absurd hbad hnb
        · by_cases hdp : d = parentD i
          · rw [hdp, swapL_getD_j hilen hplen]
            by_cases haid : AncD a i
            · have hap' : AncD a (parentD i) := ancD_of_parent haid hai
              have hbad : AncD a (parentD i) ∧ a ≠ parentD i ∧ AncD (parentD i) d := by
                rw [hdp]
                exact ⟨hap', hap, ancD_refl _⟩
              exact absurd hbad hnb
            · exact hup a i (ancD_trans (by rw [hdp] at had; exact had) hanc) hi
                (by
                  rintro ⟨hai', _, _⟩
                  exact haid hai')
          · rw [swapL_getD_other hdii hdp]
            by_cases hbad : AncD a i ∧ a ≠ i ∧ AncD i d
            · obtain ⟨haid, _, hid⟩ := hbad
              have hap' : AncD a (parentD i) := ancD_of_parent haid hai
              have hpd2 : AncD (parentD i) d := ancD_trans hanc hid
              exact absurd ⟨hap', hap, hpd2⟩ hnb
            · exact hup a d had hd hbad
  · intro d hpd hd hdne
    have hgple : ks.getD (parentD (parentD i)) 0 ≤ ks.getD (parentD i) 0 := by
      refine hup _ _ (ancD_parent _) hpsz ?_
      rintro ⟨_, _, hip⟩
      have hle : i ≤ parentD i := ancD_le hip
      omega
    by_cases hp0 : parentD i = 0
    · have hpp : parentD (parentD i) = parentD i := by
        rw [hp0]
        rfl
      rw [hpp, swapL_getD_j hilen hplen]
      by_cases hdii : d = i
      · rw [hdii, swapL_getD_i hilen hplen]
        exact Int.le_of_lt hlt
      · by_cases hdp : d = parentD i
        · exact absurd hdp hdne
        · rw [swapL_getD_other hdii hdp]
          by_cases hid : AncD i d
          · exact upInv_self_le hup hid hd
          · have hold : ks.getD (parentD i) 0 ≤ ks.getD d 0 :=
              hple d hpd hd hdp hdii
            exact Int.le_trans (Int.le_of_lt hlt) hold
    · have hgp : parentD (parentD i) < parentD i :=
        parentD_lt (by omega)
      have hgp_ne_i : parentD (parentD i) ≠ i := by omega
      have hgp_ne_p : parentD (parentD i) ≠ parentD i := by omega
      rw [swapL_getD_other hgp_ne_i hgp_ne_p]
      by_cases hdii : d = i
      · rw [hdii, swapL_getD_i hilen hplen]
        exact hgple
      · by_cases hdp : d = parentD i
        · exact absurd hdp hdne
        · rw [swapL_getD_other hdii hdp]
          by_cases hid : AncD i d
          · exact Int.le_trans hgple (hsub d hid hd hdii)
          · refine hup _ _ (ancD_trans (ancD_parent _) hpd) hd ?_
            rintro ⟨_, _, hid'⟩
            exact hid hid'

theorem upInv_swap' {ks : List Int} {sz i : Nat}
    (hi0 : 0 < i) (hi : i < sz) (hilen : i < ks.length)
    (hplen : parentD i < ks.length)
    (h : UpInv ks sz i)
    (hsub : ∀ d, AncD i d → d < sz → d ≠ i → ks.getD (parentD i) 0 ≤ ks.getD d 0)
    (hlt : ks.getD i 0 < ks.getD (parentD i) 0) :
    UpInv (swapL ks i (parentD i)) sz (parentD i) :=
  (upInv_swap hi0 hi hilen hplen ⟨h, hsub⟩ hlt).1

theorem heapOrd_set0_downInv {ks : List Int} {sz sz' : Nat} (x : Int)
    (h : HeapOrd ks sz) (hle : sz' ≤ sz) :
    DownInv (ks.set 0 x) sz' 0 := by
  intro a d had hd hnb
  by_cases ha0 : a = 0
  · have hd0 : d = 0 := by
      by_cases hh : d = 0
      · exact hh
      · exact absurd ⟨ha0, hh⟩ hnb
    rw [ha0, hd0]
    exact Int.le_refl _
  · have hd0 : d ≠ 0 := by
      intro hh
      rw [hh] at had
      have hle2 : a ≤ 0 := ancD_le had
      omega
    rw [getD_set_ne (i := 0) (j := a) (fun hh => ha0 hh.symm),
      getD_set_ne (i := 0) (j := d) (fun hh => hd0 hh.symm)]
    exact h a d had (by omega)

theorem downInv_swap {ks : List Int} {sz i s : Nat}
    (hilen : i < ks.length) (hslen : s < ks.length)
    (h : DownInv ks sz i)
    (hs : s = 2 * i + 1 ∨ s = 2 * i + 2) (hsz : s < sz)
    (hmin : (2 * i + 1 < sz → ks.getD s 0 ≤ ks.getD (2 * i + 1) 0) ∧
      (2 * i + 2 < sz → ks.getD s 0 ≤ ks.getD (2 * i + 2) 0))
    (hlt : ks.getD s 0 < ks.getD i 0) :
    DownInv (swapL ks i s) sz s := by
  intro a d had hd hnb
  have hanc_is : AncD i s := by
    rcases hs with rfl | rfl
    · exact ancD_parent_one
    · exact ancD_parent_two
  have hgt : i < s := by rcases hs with hh | hh <;> omega
  have hsne : s ≠ i := by omega
  have hisz : i < sz := by omega
  by_cases ha_s : a = s
  · have hd_s : d = s := by
      by_cases hh : d = s
      · exact hh
      · exact absurd ⟨ha_s, hh⟩ hnb
    rw [ha_s, hd_s, swapL_getD_j hilen hslen]
    exact Int.le_refl _
  · by_cases ha_i : a = i
    · rw [ha_i, swapL_getD_i hilen hslen]
      by_cases hd_s : d = s
      · rw [hd_s, swapL_getD_j hilen hslen]
        exact Int.le_of_lt hlt
      · by_cases hd_i : d = i
        · rw [hd_i, swapL_getD_i hilen hslen]
          exact Int.le_refl _
        · rw [swapL_getD_other hd_i hd_s]
          rw [ha_i] at had
          by_cases hsd : AncD s d
          · have h1 : ks.getD s 0 ≤ ks.getD d 0 := by
              refine h s d hsd hd ?_
              rintro ⟨hh, _⟩
              exact hsne hh
            exact h1
          · obtain ⟨c, hc, hcd⟩ := anc_child_of_anc_parent had hd_i
            have hcne : c ≠ s := by
              intro hh
              rw [hh] at hcd
              exact hsd hcd
            have hcs : ks.getD s 0 ≤ ks.getD c 0 := by
              have hcsz : c < sz := by
                have hle : c ≤ d := ancD_le hcd
                omega
              rcases hc with rfl | rfl
              · exact hmin.1 hcsz
              · exact hmin.2 hcsz
            have h2 : ks.getD c 0 ≤ ks.getD d 0 := by
              refine h c d hcd hd ?_
              rintro ⟨hh, _⟩
              rw [hh] at hc
              rcases hc with hh | hh <;> omega
            exact Int.le_trans hcs h2
    · rw [swapL_getD_other ha_i ha_s]
      by_cases hd_s : d = s
      · rw [hd_s, swapL_getD_j hilen hslen]
        have hpar : parentD s = i := by
          rcases hs with rfl | rfl
          · exact (parentD_mul_add i).1
          · exact (parentD_mul_add i).2
        have hai : AncD a i := by
          have h1 : AncD a (parentD s) := by
            refine ancD_of_parent ?_ ha_s
            rw [hd_s] at had
            exact had
          rw [hpar] at h1
          exact h1
        refine h a i hai hisz ?_
        rintro ⟨hh, _⟩
        exact ha_i hh
      · by_cases hd_i : d = i
        · rw [hd_i, swapL_getD_i hilen hslen]
          exact h a s (ancD_trans (by rw [hd_i] at had; exact had) hanc_is) hsz
            (fun hh => ha_i hh.1)
        · rw [swapL_getD_other hd_i hd_s]
          refine h a d had hd ?_
          rintro ⟨hh, _⟩
          exact ha_i hh

theorem heapOrd_of_downInv {ks : List Int} {sz i : Nat}
    (h : DownInv ks sz i)
    (hexit : 2 * i + 1 ≥ sz ∨
      (ks.getD i 0 ≤ ks.getD (2 * i + 1) 0 ∧
        (2 * i + 2 < sz → ks.getD i 0 ≤ ks.getD (2 * i + 2) 0))) :
    HeapOrd ks sz := by
  intro a d had hd
  by_cases hai : a = i
  · rw [hai] at had ⊢
    by_cases hdi : d = i
    · rw [hdi]
      exact Int.le_refl _
    · obtain ⟨c, hc, hcd⟩ := anc_child_of_anc_parent had hdi
      have hcsz : c < sz := by
        have hle : c ≤ d := ancD_le hcd
        omega
      have h1 : ks.getD i 0 ≤ ks.getD c 0 := by
        rcases hexit with hge | ⟨h1c, h2c⟩
        · rcases hc with rfl | rfl <;> omega
        · rcases hc with rfl | rfl
          · exact h1c
          · exact h2c hcsz
      have h2 : ks.getD c 0 ≤ ks.getD d 0 := by
        refine h c d hcd hd ?_
        rintro ⟨hh, _⟩
        rw [hh] at hc
        rcases hc with hh | hh <;> omega
      exact Int.le_trans h1 h2
  · refine h a d had hd ?_
    rintro ⟨hh, _⟩
    exact hai hh

theorem inHeap_mono_sz {ks vs : List Int} {sz sz' : Nat} {k w : Int}
    (hle : sz ≤ sz') (h : InHeap ks vs sz k w) : InHeap ks vs sz' k w := by
  obtain ⟨n, hn, hk, hv⟩ := h
  exact ⟨n, by omega, hk, hv⟩

theorem heapOrd_inHeap_min {ks vs : List Int} {sz : Nat} {k w : Int}
    (hord : HeapOrd ks sz) (h : InHeap ks vs sz k w) :
    ks.getD 0 0 ≤ k := by
  obtain ⟨n, hn, hk, _⟩ := h
  rw [← hk]
  exact hord 0 n (ancD_zero n) hn

theorem inHeap_set_extend {ks vs : List Int} {sz : Nat} {kv wv : Int}
    (hk : sz < ks.length) (hv : sz < vs.length) (k w : Int) :
    InHeap (ks.set sz kv) (vs.set sz wv) (sz + 1) k w ↔
      InHeap ks vs sz k w ∨ (k = kv ∧ w = wv) := by
  constructor
  · rintro ⟨n, hn, hkk, hvv⟩
    by_cases hns : n = sz
    · refine Or.inr ⟨?_, ?_⟩
      · rw [hns, getD_set_eq hk] at hkk
        exact hkk.symm
      · rw [hns, getD_set_eq hv] at hvv
        exact hvv.symm
    · refine Or.inl ⟨n, by omega, ?_, ?_⟩
      · rw [getD_set_ne (i := sz) (j := n) (fun hh => hns hh.symm)] at hkk
        exact hkk
      · rw [getD_set_ne (i := sz) (j := n) (fun hh => hns hh.symm)] at hvv
        exact hvv
  · rintro (⟨n, hn, hkk, hvv⟩ | ⟨rfl, rfl⟩)
    · have hns : n ≠ sz := by omega
      refine ⟨n, by omega, ?_, ?_⟩
      · rw [getD_set_ne (i := sz) (j := n) (fun hh => hns hh.symm)]
        exact hkk
      · rw [getD_set_ne (i := sz) (j := n) (fun hh => hns hh.symm)]
        exact hvv
    · exact ⟨sz, by omega, getD_set_eq hk _, getD_set_eq hv _⟩

theorem dgraphOk_off_mono_step {G : WCSR} {src u : Int} (hG : DGraphOk G src)
    (hu : 0 ≤ u) (hun : u < (G.n : Int)) :
    cell G.off u ≤ cell G.off (u + 1) := hG.2.2.2.1 u hu hun

theorem off_le_off {G : WCSR} {src u w : Int} (hG : DGraphOk G src)
    (hu : 0 ≤ u) (huw : u ≤ w) (hwn : w ≤ (G.n : Int)) :
    cell G.off u ≤ cell G.off w := by
  have hstep : ∀ (k : Nat) (u0 : Int), 0 ≤ u0 → u0 + (k : Int) ≤ (G.n : Int) →
      cell G.off u0 ≤ cell G.off (u0 + (k : Int)) := by
    intro k
    induction k with
    | zero =>
      intro u0 _ _
      simp
    | succ k ih =>
      intro u0 hu0 hk
      have hk' : u0 + (k : Int) ≤ (G.n : Int) := by omega
      have h1 : cell G.off u0 ≤ cell G.off (u0 + (k : Int)) := ih u0 hu0 hk'
      have h2 : cell G.off (u0 + (k : Int)) ≤ cell G.off (u0 + (k : Int) + 1) := by
        refine dgraphOk_off_mono_step hG (by omega) ?_
        omega
      have h3 : u0 + ((k + 1 : Nat) : Int) = u0 + (k : Int) + 1 := by omega
      rw [h3]
      exact Int.le_trans h1 h2
  have hkw : w = u + ((w - u).toNat : Int) := by
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  rw [hkw]
  exact hstep (w - u).toNat u hu (by rw [Int.toNat_of_nonneg (by omega)]; omega)

theorem off_nonneg {G : WCSR} {src u : Int} (hG : DGraphOk G src)
    (hu : 0 ≤ u) (hun : u ≤ (G.n : Int)) : 0 ≤ cell G.off u := by
  have h1 : cell G.off 0 ≤ cell G.off u := off_le_off hG (Int.le_refl 0) hu hun
  rw [hG.2.2.1] at h1
  exact h1

theorem off_le_m {G : WCSR} {src u : Int} (hG : DGraphOk G src)
    (hu : 0 ≤ u) (hun : u ≤ (G.n : Int)) : cell G.off u ≤ (G.m : Int) := by
  have h1 : cell G.off u ≤ cell G.off (G.n : Int) :=
    off_le_off hG hu hun (Int.le_refl _)
  rw [hG.2.2.2.2.1] at h1
  exact h1

theorem wedge_e_range {G : WCSR} {src u e : Int} (hG : DGraphOk G src)
    (hu : 0 ≤ u) (hun : u < (G.n : Int))
    (he1 : cell G.off u ≤ e) (he2 : e < cell G.off (u + 1)) :
    0 ≤ e ∧ e < (G.m : Int) := by
  have h0 : 0 ≤ cell G.off u := off_nonneg hG hu (Int.le_of_lt hun)
  have hm : cell G.off (u + 1) ≤ (G.m : Int) :=
    off_le_m hG (by omega) (by omega)
  exact ⟨Int.le_trans h0 he1, by omega⟩

theorem wedge_dst_range {G : WCSR} {src u v w : Int} (hG : DGraphOk G src)
    (h : G.WEdge u v w) : 0 ≤ v ∧ v < (G.n : Int) ∧ 0 ≤ w := by
  obtain ⟨hu, hun, e, he1, he2, hdst, hwt⟩ := h
  obtain ⟨h0, hm⟩ := wedge_e_range hG hu hun he1 he2
  obtain ⟨hd1, hd2, hw⟩ := hG.2.2.2.2.2 e h0 hm
  rw [hdst] at hd1 hd2
  rw [hwt] at hw
  exact ⟨hd1, hd2, hw⟩

theorem walk_nonneg {G : WCSR} {src v d : Int} (hG : DGraphOk G src)
    (hw : Walk G src v d) : 0 ≤ d := by
  induction hw with
  | nil => exact Int.le_refl 0
  | cons _ he ih =>
    have hw0 := (wedge_dst_range hG he).2.2
    omega

theorem walk_vertex {G : WCSR} {src v d : Int} (hG : DGraphOk G src)
    (hw : Walk G src v d) : 0 ≤ v ∧ v < (G.n : Int) := by
  induction hw with
  | nil => exact ⟨hG.1, hG.2.1⟩
  | cons _ he _ =>
    have h1 := wedge_dst_range hG he
    exact ⟨h1.1, h1.2.1⟩

theorem degOf_eq {G : WCSR} {src u : Int} (hG : DGraphOk G src)
    (hu : 0 ≤ u) (hun : u < (G.n : Int)) :
    degOf G u = (cell G.off (u + 1) - cell G.off u).toNat ∧
      (degOf G u : Int) = cell G.off (u + 1) - cell G.off u := by
  refine ⟨rfl, ?_⟩
  unfold degOf
  rw [Int.toNat_of_nonneg]
  have h1 : cell G.off u ≤ cell G.off (u + 1) := dgraphOk_off_mono_step hG hu hun
  omega

theorem degSum_eq_sum (G : WCSR) (dn : List Int) :
    degSum G dn =
      ((List.range G.n).map (fun v : Nat =>
        if cell dn (v : Int) = 0 then 0 else degOf G (v : Int))).sum := rfl

private theorem sum_map_le_of_le {m : Nat} {f g : Nat → Nat}
    (h : ∀ v, v < m → f v ≤ g v) :
    ((List.range m).map f).sum ≤ ((List.range m).map g).sum := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append,
      List.sum_append]
    have h1 : ((List.range m).map f).sum ≤ ((List.range m).map g).sum :=
      ih (fun v hv => h v (by omega))
    have h2 : f m ≤ g m := h m (by omega)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero]
    omega

private theorem degSum_telescope {G : WCSR} {src : Int} (hG : DGraphOk G src) :
    ∀ (k : Nat), k ≤ G.n →
      (((List.range k).map (fun v : Nat => degOf G (v : Int))).sum : Int) =
        cell G.off (k : Int) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [List.range_zero, List.map_nil, List.sum_nil]
    show (0 : Int) = cell G.off 0
    rw [hG.2.2.1]
  | succ k ih =>
    intro hk
    have ih' : (((List.range k).map (fun v : Nat => degOf G (v : Int))).sum : Int) =
        cell G.off (k : Int) := ih (by omega)
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero]
    have hdeg : (degOf G (k : Int) : Int) = cell G.off ((k : Int) + 1) - cell G.off (k : Int) :=
      (degOf_eq hG (by omega) (by omega)).2
    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hcast]
    omega

theorem degSum_le_m {G : WCSR} {src : Int} (hG : DGraphOk G src) (dn : List Int) :
    degSum G dn ≤ G.m := by
  unfold degSum
  have hle : ((List.range G.n).map (fun v : Nat =>
        if cell dn (v : Int) = 0 then 0 else degOf G (v : Int))).sum ≤
      ((List.range G.n).map (fun v : Nat => degOf G (v : Int))).sum := by
    refine sum_map_le_of_le (fun v _ => ?_)
    by_cases hh : cell dn (v : Int) = 0
    · rw [if_pos hh]
      exact Nat.zero_le _
    · rw [if_neg hh]
      exact Nat.le_refl _
  have htel : (((List.range G.n).map (fun v : Nat => degOf G (v : Int))).sum : Int) =
      cell G.off (G.n : Int) := degSum_telescope hG G.n (Nat.le_refl _)
  rw [hG.2.2.2.2.1] at htel
  have hcast : ((List.range G.n).map (fun v : Nat => degOf G (v : Int))).sum = G.m := by
    have h2 : (((List.range G.n).map (fun v : Nat => degOf G (v : Int))).sum : Int) =
        (G.m : Int) := htel
    omega
  omega

theorem degSum_set_done {G : WCSR} {dn : List Int} {u : Int}
    (hu : 0 ≤ u) (hun : u < (G.n : Int)) (hdn : u.toNat < dn.length)
    (h0 : cell dn u = 0) :
    degSum G (dn.set u.toNat 1) = degSum G dn + degOf G u := by
  have hsum : ∀ (m : Nat) (f g : Nat → Nat),
      (∀ v, v < m → v ≠ u.toNat → f v = g v) → u.toNat < m →
      ((List.range m).map f).sum = ((List.range m).map g).sum - g u.toNat + f u.toNat := by
    intro m
    induction m with
    | zero =>
      intro f g _ hu2
      omega
    | succ m ih =>
      intro f g hfg hu2
      rw [List.range_succ, List.map_append, List.map_append, List.sum_append,
        List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero]
      by_cases hmu : m = u.toNat
      · have hprefix : ((List.range m).map f).sum = ((List.range m).map g).sum := by
          have heq : ∀ v, v < m → f v = g v :=
            fun v hv => hfg v (by omega) (by omega)
          apply Nat.le_antisymm
          · exact sum_map_le_of_le (fun v hv => (heq v hv) ▸ Nat.le_refl _)
          · exact sum_map_le_of_le (fun v hv => (heq v hv).symm ▸ Nat.le_refl _)
        rw [hprefix, hmu]
        omega
      · have h1 : ((List.range m).map f).sum =
            ((List.range m).map g).sum - g u.toNat + f u.toNat :=
          ih f g (fun v hv => hfg v (by omega)) (by omega)
        have h2 : f m = g m := hfg m (by omega) hmu
        have hge : g u.toNat ≤ ((List.range m).map g).sum := by
          have hle : ∀ (m0 : Nat) (g0 : Nat → Nat), u.toNat < m0 →
              g0 u.toNat ≤ ((List.range m0).map g0).sum := by
            intro m0
            induction m0 with
            | zero => intro g0 hh; omega
            | succ m0 ih0 =>
              intro g0 hh
              rw [List.range_succ, List.map_append, List.sum_append]
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                Nat.add_zero]
              by_cases hmu0 : m0 = u.toNat
              · rw [hmu0]
                omega
              · have := ih0 g0 (by omega)
                omega
          exact hle m g (by omega)
        omega
  unfold degSum
  have hterm : ∀ v : Nat, v < G.n → v ≠ u.toNat →
      (if cell (dn.set u.toNat 1) (v : Int) = 0 then 0 else degOf G (v : Int)) =
        (if cell dn (v : Int) = 0 then 0 else degOf G (v : Int)) := by
    intro v _ hv
    have hcell : cell (dn.set u.toNat 1) (v : Int) = cell dn (v : Int) := by
      unfold cell
      rw [getD_set_ne]
      have h1 : (v : Int).toNat = v := by omega
      rw [h1]
      intro hh
      exact hv hh.symm
    rw [hcell]
  have hun2 : u.toNat < G.n := by
    have h3 : (u.toNat : Int) < (G.n : Int) := by
      rw [Int.toNat_of_nonneg hu]
      exact hun
    omega
  have hnew : (if cell (dn.set u.toNat 1) ((u.toNat : Nat) : Int) = 0 then 0
        else degOf G ((u.toNat : Nat) : Int)) = degOf G u := by
    have hcast : ((u.toNat : Nat) : Int) = u := Int.toNat_of_nonneg hu
    rw [hcast, cell_set_eq hu hdn]
    exact if_neg (by omega)
  have hold : (if cell dn ((u.toNat : Nat) : Int) = 0 then 0
        else degOf G ((u.toNat : Nat) : Int)) = 0 := by
    have hcast : ((u.toNat : Nat) : Int) = u := Int.toNat_of_nonneg hu
    rw [hcast, h0]
    exact if_pos rfl
  have hmain := hsum G.n
    (fun v : Nat => if cell (dn.set u.toNat 1) (v : Int) = 0 then 0 else degOf G (v : Int))
    (fun v : Nat => if cell dn (v : Int) = 0 then 0 else degOf G (v : Int))
    hterm hun2
  rw [hmain]
  rw [hnew, hold]
  omega

theorem relaxGo_zero (G : WCSR) (ds : List Int) (u d : Int) :
    relaxGo G ds u d 0 = ds := rfl

theorem relaxGo_succ (G : WCSR) (ds : List Int) (u d : Int) (k : Nat) :
    relaxGo G ds u d (k + 1) =
      if cell (relaxGo G ds u d k) (cell G.dst (cell G.off u + (k : Int))) = -1 ∨
          d + cell G.wt (cell G.off u + (k : Int)) <
            cell (relaxGo G ds u d k) (cell G.dst (cell G.off u + (k : Int)))
        then (relaxGo G ds u d k).set (cell G.dst (cell G.off u + (k : Int))).toNat
          (d + cell G.wt (cell G.off u + (k : Int)))
        else relaxGo G ds u d k := rfl

private theorem cell_set_cases {l : List Int} {v z : Int} (hv : 0 ≤ v) (hl : v.toNat < l.length)
    {x : Int} (hx0 : 0 ≤ x) :
    cell (l.set v.toNat z) x = if x = v then z else cell l x := by
  by_cases hx : x = v
  · rw [if_pos hx, hx, cell_set_eq hv hl]
  · rw [if_neg hx]
    exact cell_set_ne hx0 hv hx z

private theorem relaxGo_step_cell {G : WCSR} {ds : List Int} {src u d v : Int} {k : Nat}
    (hds : ds.length = G.n) (hG : DGraphOk G src) (hu : 0 ≤ u) (hun : u < (G.n : Int))
    (hv0 : 0 ≤ v)
    (hk : cell G.off u + (k : Int) < cell G.off (u + 1)) :
    cell (relaxGo G ds u d (k + 1)) v = cell (relaxGo G ds u d k) v ∨
      (v = cell G.dst (cell G.off u + (k : Int)) ∧
        cell (relaxGo G ds u d (k + 1)) v = d + cell G.wt (cell G.off u + (k : Int))) := by
  rw [relaxGo_succ]
  have he : cell G.off u ≤ cell G.off u + (k : Int) := by omega
  obtain ⟨he0, hem⟩ := wedge_e_range hG hu hun he hk
  obtain ⟨hd1, hd2, _⟩ := hG.2.2.2.2.2 _ he0 hem
  by_cases hcond : cell (relaxGo G ds u d k) (cell G.dst (cell G.off u + (k : Int))) = -1 ∨
      d + cell G.wt (cell G.off u + (k : Int)) <
        cell (relaxGo G ds u d k) (cell G.dst (cell G.off u + (k : Int)))
  · rw [if_pos hcond]
    have hlen : (cell G.dst (cell G.off u + (k : Int))).toNat <
        (relaxGo G ds u d k).length := by
      rw [relaxGo_length, hds]
      have h1 : ((cell G.dst (cell G.off u + (k : Int))).toNat : Int) < (G.n : Int) := by
        rw [Int.toNat_of_nonneg hd1]
        exact hd2
      omega
    rw [cell_set_cases hd1 hlen hv0]
    by_cases hv : v = cell G.dst (cell G.off u + (k : Int))
    · rw [if_pos hv]
      exact Or.inr ⟨hv, rfl⟩
    · rw [if_neg hv]
      exact Or.inl rfl
  · rw [if_neg hcond]
    exact Or.inl rfl

theorem relaxGo_cell_cases {G : WCSR} {ds : List Int} {src u d : Int} {k : Nat}
    (hds : ds.length = G.n) (hG : DGraphOk G src) (hu : 0 ≤ u) (hun : u < (G.n : Int))
    (hk : (k : Int) ≤ cell G.off (u + 1) - cell G.off u) {v : Int} (hv0 : 0 ≤ v) :
    cell (relaxGo G ds u d k) v = cell ds v ∨
      ∃ e, cell G.off u ≤ e ∧ e < cell G.off u + (k : Int) ∧
        v = cell G.dst e ∧ cell (relaxGo G ds u d k) v = d + cell G.wt e := by
  induction k generalizing v with
  | zero =>
    exact Or.inl rfl
  | succ k ih =>
    have hk' : (k : Int) ≤ cell G.off (u + 1) - cell G.off u := by omega
    have hstep := relaxGo_step_cell (G := G) (d := d) hds hG hu hun (v := v) (k := k) hv0 (by omega)
    rcases hstep with hstep | ⟨hv, hval⟩
    · rw [hstep]
      rcases ih hk' hv0 with h0 | ⟨e, he1, he2, hv2, hval2⟩
      · exact Or.inl h0
      · refine Or.inr ⟨e, he1, ?_, hv2, hval2⟩
        omega
    · refine Or.inr ⟨cell G.off u + (k : Int), ?_, ?_, hv, hval⟩
      · omega
      · omega

theorem relaxGo_cell_mono {G : WCSR} {ds : List Int} {src u d : Int} {k : Nat}
    (hds : ds.length = G.n) (hG : DGraphOk G src) (hu : 0 ≤ u) (hun : u < (G.n : Int))
    (hk : (k : Int) ≤ cell G.off (u + 1) - cell G.off u) (hd : 0 ≤ d) {v : Int}
    (hv0 : 0 ≤ v)
    (hv : cell ds v ≠ -1) (hvn : 0 ≤ cell ds v ∨ cell ds v = -1) :
    cell (relaxGo G ds u d k) v ≤ cell ds v ∧ cell (relaxGo G ds u d k) v ≠ -1 := by
  induction k generalizing v with
  | zero => exact ⟨Int.le_refl _, hv⟩
  | succ k ih =>
    have hk' : (k : Int) ≤ cell G.off (u + 1) - cell G.off u := by omega
    obtain ⟨ih1, ih2⟩ := ih hk' hv0 hv hvn
    rw [relaxGo_succ]
    have hke : cell G.off u + (k : Int) < cell G.off (u + 1) := by
      have hk2 : (k : Int) ≤ cell G.off (u + 1) - cell G.off u - 1 := by omega
      omega
    have he : cell G.off u ≤ cell G.off u + (k : Int) := by omega
    obtain ⟨he0, hem⟩ := wedge_e_range hG hu hun he hke
    obtain ⟨hd1, hd2, hwt0⟩ := hG.2.2.2.2.2 _ he0 hem
    by_cases hcond : cell (relaxGo G ds u d k) (cell G.dst (cell G.off u + (k : Int))) = -1 ∨
        d + cell G.wt (cell G.off u + (k : Int)) <
          cell (relaxGo G ds u d k) (cell G.dst (cell G.off u + (k : Int)))
    · rw [if_pos hcond]
      have hlen : (cell G.dst (cell G.off u + (k : Int))).toNat <
          (relaxGo G ds u d k).length := by
        rw [relaxGo_length, hds]
        have h1 : ((cell G.dst (cell G.off u + (k : Int))).toNat : Int) < (G.n : Int) := by
          rw [Int.toNat_of_nonneg hd1]
          exact hd2
        omega
      rw [cell_set_cases hd1 hlen hv0]
      by_cases hvv : v = cell G.dst (cell G.off u + (k : Int))
      · rw [if_pos hvv]
        rcases hcond with hc | hc
        · rw [← hvv] at hc
          exact absurd hc ih2
        · rw [← hvv] at hc
          refine ⟨Int.le_trans (Int.le_of_lt hc) ih1, ?_⟩
          intro hh
          rw [hh] at hc
          have hcellk : cell (relaxGo G ds u d k) v ≠ -1 := ih2
          omega
      · rw [if_neg hvv]
        exact ⟨ih1, ih2⟩
    · rw [if_neg hcond]
      exact ⟨ih1, ih2⟩

theorem relaxGo_edge_bound {G : WCSR} {ds : List Int} {src u d e : Int} {k : Nat}
    (hdnn : ∀ x : Int, 0 ≤ x → x < (G.n : Int) → cell ds x = -1 ∨ 0 ≤ cell ds x)
    (hds : ds.length = G.n) (hG : DGraphOk G src) (hu : 0 ≤ u) (hun : u < (G.n : Int))
    (hk : (k : Int) ≤ cell G.off (u + 1) - cell G.off u)
    (hd : 0 ≤ d)
    (he1 : cell G.off u ≤ e) (he2 : e < cell G.off u + (k : Int)) :
    cell (relaxGo G ds u d k) (cell G.dst e) ≠ -1 ∧
      cell (relaxGo G ds u d k) (cell G.dst e) ≤ d + cell G.wt e := by
  induction k generalizing e with
  | zero =>
    omega
  | succ k ih =>
    have hk' : (k : Int) ≤ cell G.off (u + 1) - cell G.off u := by omega
    by_cases hek : e = cell G.off u + (k : Int)
    · rw [hek]
      rw [relaxGo_succ]
      have hke : cell G.off u + (k : Int) < cell G.off (u + 1) := by omega
      obtain ⟨he0, hem⟩ := wedge_e_range hG hu hun he1 (by rw [hek]; exact hke)
      obtain ⟨hd1, hd2, hwt0⟩ := hG.2.2.2.2.2 _ he0 hem
      rw [hek] at hd1 hd2 hwt0
      by_cases hcond : cell (relaxGo G ds u d k) (cell G.dst (cell G.off u + (k : Int))) = -1 ∨
          d + cell G.wt (cell G.off u + (k : Int)) <
            cell (relaxGo G ds u d k) (cell G.dst (cell G.off u + (k : Int)))
      · rw [if_pos hcond]
        have hlen : (cell G.dst (cell G.off u + (k : Int))).toNat <
            (relaxGo G ds u d k).length := by
          rw [relaxGo_length, hds]
          have h1 : ((cell G.dst (cell G.off u + (k : Int))).toNat : Int) < (G.n : Int) := by
            rw [Int.toNat_of_nonneg hd1]
            exact hd2
          omega
        rw [cell_set_eq hd1 hlen]
        refine ⟨fun hh => by omega, Int.le_refl _⟩
      · rw [if_neg hcond]
        have hne1 : cell (relaxGo G ds u d k) (cell G.dst (cell G.off u + (k : Int))) ≠ -1 :=
          fun hh => hcond (Or.inl hh)
        have hge : cell (relaxGo G ds u d k) (cell G.dst (cell G.off u + (k : Int))) ≤
            d + cell G.wt (cell G.off u + (k : Int)) := by
          by_cases hh : cell (relaxGo G ds u d k) (cell G.dst (cell G.off u + (k : Int))) ≤
              d + cell G.wt (cell G.off u + (k : Int))
          · exact hh
          · exact absurd (Or.inr (by omega)) hcond
        have hcellk : cell (relaxGo G ds u d k) (cell G.dst (cell G.off u + (k : Int))) ≠ -1 := hne1
        refine ⟨?_, hge⟩
        by_cases hds0 : cell ds (cell G.dst (cell G.off u + (k : Int))) = -1
        · have hcases := relaxGo_cell_cases (d := d) hds hG hu hun hk'
            (v := cell G.dst (cell G.off u + (k : Int))) hd1
          rcases hcases with h0 | ⟨e2, he21, he22, hx2, hval⟩
          · rw [h0, hds0] at hcellk
            exact absurd rfl hcellk
          · rw [hval]
            intro hh
            have hwt2 : 0 ≤ cell G.wt e2 := by
              have he22' : e2 < cell G.off (u + 1) := by omega
              obtain ⟨he02, hem2⟩ := wedge_e_range hG hu hun he21 he22'
              exact (hG.2.2.2.2.2 _ he02 hem2).2.2
            omega
        · have hmk := (relaxGo_cell_mono hds hG hu hun hk' hd hd1 hds0 (Or.inl (by
              obtain h1 | h1 := hdnn _ hd1 hd2
              · exact absurd h1 hds0
              · exact h1))).2
          exact hmk
    · have he2' : e < cell G.off u + (k : Int) := by omega
      obtain ⟨ih1, ih2⟩ := ih hk' he1 he2'
      have hdste : 0 ≤ cell G.dst e := by
        obtain ⟨he0e, heme⟩ := wedge_e_range hG hu hun he1 (by omega)
        exact (hG.2.2.2.2.2 _ he0e heme).1
      have hstep := relaxGo_step_cell (G := G) (d := d) hds hG hu hun
        (v := cell G.dst e) (k := k) hdste (by omega)
      rcases hstep with h0 | ⟨hv, hval⟩
      · rw [h0]
        exact ⟨ih1, ih2⟩
      · rw [hval]
        have hke : cell G.off u + (k : Int) < cell G.off (u + 1) := by omega
        obtain ⟨he0k, hemk⟩ := wedge_e_range hG hu hun (by omega) hke
        have hwt0 : 0 ≤ cell G.wt (cell G.off u + (k : Int)) :=
          (hG.2.2.2.2.2 _ he0k hemk).2.2
        refine ⟨fun hh => by omega, ?_⟩
        have hcond2 : d + cell G.wt (cell G.off u + (k : Int)) ≤
            cell (relaxGo G ds u d k) (cell G.dst e) := by

          rw [relaxGo_succ] at hval
          by_cases hcond : cell (relaxGo G ds u d k) (cell G.dst (cell G.off u + (k : Int))) = -1 ∨
              d + cell G.wt (cell G.off u + (k : Int)) <
                cell (relaxGo G ds u d k) (cell G.dst (cell G.off u + (k : Int)))
          · rcases hcond with hc | hc
            · rw [← hv] at hc
              exact absurd hc ih1
            · rw [← hv] at hc
              exact Int.le_of_lt hc
          · rw [if_neg hcond] at hval
            rw [hval] at ih1
            have hge : 0 ≤ d + cell G.wt e := by
              obtain ⟨he0e, heme⟩ := wedge_e_range hG hu hun he1 (by omega)
              have := (hG.2.2.2.2.2 _ he0e heme).2.2
              omega
            omega
        exact Int.le_trans hcond2 ih2

theorem relaxL_deg_bound {G : WCSR} {src u : Int} (hG : DGraphOk G src)
    (hu : 0 ≤ u) (hun : u < (G.n : Int)) :
    ((degOf G u : Nat) : Int) ≤ cell G.off (u + 1) - cell G.off u := by
  have h := (degOf_eq hG hu hun).2
  omega

theorem relaxL_cell_cases {G : WCSR} {ds : List Int} {src u d : Int}
    (hds : ds.length = G.n) (hG : DGraphOk G src) (hu : 0 ≤ u) (hun : u < (G.n : Int))
    {v : Int} (hv0 : 0 ≤ v) :
    cell (relaxL G ds u d) v = cell ds v ∨
      ∃ e, cell G.off u ≤ e ∧ e < cell G.off (u + 1) ∧
        v = cell G.dst e ∧ cell (relaxL G ds u d) v = d + cell G.wt e := by
  unfold relaxL
  have hk := relaxL_deg_bound hG hu hun
  rcases relaxGo_cell_cases hds hG hu hun hk hv0 with h0 | ⟨e, he1, he2, hv, hval⟩
  · exact Or.inl h0
  · refine Or.inr ⟨e, he1, ?_, hv, hval⟩
    have hdeg : ((degOf G u : Nat) : Int) = cell G.off (u + 1) - cell G.off u :=
      (degOf_eq hG hu hun).2
    omega

theorem relaxL_cell_mono {G : WCSR} {ds : List Int} {src u d v : Int}
    (hds : ds.length = G.n) (hG : DGraphOk G src) (hu : 0 ≤ u) (hun : u < (G.n : Int))
    (hd : 0 ≤ d) (hv0 : 0 ≤ v) (hv : cell ds v ≠ -1)
    (hvn : 0 ≤ cell ds v ∨ cell ds v = -1) :
    cell (relaxL G ds u d) v ≤ cell ds v ∧ cell (relaxL G ds u d) v ≠ -1 := by
  unfold relaxL
  exact relaxGo_cell_mono hds hG hu hun
    (relaxL_deg_bound hG hu hun) hd hv0 hv hvn

theorem relaxL_edge_bound {G : WCSR} {ds : List Int} {src u d v w : Int}
    (hdnn : ∀ x : Int, 0 ≤ x → x < (G.n : Int) → cell ds x = -1 ∨ 0 ≤ cell ds x)
    (hds : ds.length = G.n) (hG : DGraphOk G src)
    (hd : 0 ≤ d) (h : G.WEdge u v w) :
    cell (relaxL G ds u d) v ≠ -1 ∧ cell (relaxL G ds u d) v ≤ d + w := by
  obtain ⟨hu, hun, e, he1, he2, hdst, hwt⟩ := h
  unfold relaxL
  have hk := relaxL_deg_bound hG hu hun
  have hdeg : ((degOf G u : Nat) : Int) = cell G.off (u + 1) - cell G.off u :=
    (degOf_eq hG hu hun).2
  have hbound := relaxGo_edge_bound hdnn hds hG hu hun hk hd
    he1 (by omega)
  rw [hdst, hwt] at hbound
  exact hbound

theorem walk_first_notdone {G : WCSR} {src : Int} (hG : DGraphOk G src)
    {ds dn : List Int}
    (hB : ∀ u, cell dn u ≠ 0 → Walk G src u (cell ds u) ∧
      ∀ d', Walk G src u d' → cell ds u ≤ d')
    (hH : ∀ u v w, cell dn u ≠ 0 → G.WEdge u v w →
      cell ds v ≠ -1 ∧ cell ds v ≤ cell ds u + w)
    (hsrc0 : cell ds src = 0)
    {v d : Int} (hw : Walk G src v d) (hv : cell dn v = 0) :
    ∃ x, 0 ≤ x ∧ x < (G.n : Int) ∧ cell dn x = 0 ∧ cell ds x ≠ -1 ∧ cell ds x ≤ d := by
  have aux : ∀ {v d : Int}, Walk G src v d → cell dn v = 0 →
      ∃ x, 0 ≤ x ∧ x < (G.n : Int) ∧ cell dn x = 0 ∧ cell ds x ≠ -1 ∧
        cell ds x ≤ d := by
    intro v d hw
    induction hw with
    | nil =>
      intro hv
      exact ⟨src, hG.1, hG.2.1, hv, by rw [hsrc0]; omega, by omega⟩
    | cons hwu he ih =>
      rename_i u vv dd w
      intro hv
      by_cases hdu : cell dn u = 0
      · obtain ⟨x, hx0, hxn, hdx, hdsx, hlex⟩ := ih hdu
        have hw0 : 0 ≤ w := (wedge_dst_range hG he).2.2
        exact ⟨x, hx0, hxn, hdx, hdsx, by omega⟩
      · obtain ⟨hdv1, hdv2⟩ := hH u vv w hdu he
        have hle : cell ds u ≤ dd := (hB u hdu).2 dd hwu
        have hvx : 0 ≤ vv ∧ vv < (G.n : Int) := by
          have h1 := wedge_dst_range hG he
          exact ⟨h1.1, h1.2.1⟩
        exact ⟨vv, hvx.1, hvx.2, hv, hdv1, by omega⟩
  exact aux hw hv

end CDDijk
end Pilot
end CsemDirect
end SafeCompCert
