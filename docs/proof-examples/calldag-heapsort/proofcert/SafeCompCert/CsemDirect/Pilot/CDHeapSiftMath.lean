import SafeCompCert.CsemDirect.Pilot.CDHeapSpec
import SafeCompCert.CsemDirect.Pilot.CDHeapMath
import SafeCompCert.CsemDirect.Pilot.CDHeapMem

namespace SafeCompCert.CsemDirect.Pilot.CDHeap

open CompCert SafeCompCert.Testing.CDHeapSortSrc
open WP
open SafeCompCert.Testing.CDSortsSpec

set_option maxRecDepth 100000

def Off (l : List Int) (bnd rt cur : Nat) : Prop :=
  ∀ i : Nat, InSub rt i → ¬ InSub cur i → ∀ d : Nat,
    (d = 2 * i + 1 ∨ d = 2 * i + 2) → d < bnd → ¬ InSub cur d →
    l.getD d 0 ≤ l.getD i 0

theorem sift_off_self (l : List Int) (bnd rt : Nat) : Off l bnd rt rt :=
  fun i hi hi_off => (hi_off hi).elim

theorem sift_inSub_le {rt i : Nat} (h : InSub rt i) : rt ≤ i := by
  induction h with
  | root => exact Nat.le_refl _
  | left _ ih => omega
  | right _ ih => omega

theorem sift_off_pres {l : List Int} {bnd rt0 rt c : Nat}
    (hrt0 : InSub rt0 rt)
    (hExc : HeapExc l bnd rt) (hOff : Off l bnd rt0 rt)
    (hc : c = 2 * rt + 1 ∨ c = 2 * rt + 2)
    (hother : ∀ d : Nat, (d = 2 * rt + 1 ∨ d = 2 * rt + 2) → d < bnd →
      l.getD d 0 ≤ l.getD c 0)
    (hle : l.getD rt 0 ≤ l.getD c 0)
    (hcb : c < bnd)
    (hmax : ∀ (i : Nat), InSub rt0 i → InSub i rt → i ≠ rt → ∀ k : Nat, InSub rt k → k < bnd →
      l.getD k 0 ≤ l.getD i 0)
    (hrt_len : rt < l.length) (hc_len : c < l.length) :
    Off (swapList l rt c) bnd rt0 c := by
  intro i hi0 hi_off d hd hb hdoff
  by_cases hsub : InSub rt i
  · exact sift_swap_edges_off_child hExc hc hother hle hrt_len hc_len i hsub hi_off d hd hb
  · have hi_ne_c : i ≠ c := fun e => hi_off (e ▸ InSub.root)
    have hd_ne_c : d ≠ c := fun e => hdoff (e ▸ InSub.root)
    have hi_ne_rt : i ≠ rt := fun e => hsub (e ▸ InSub.root)
    by_cases hdrt : d = rt
    · subst hdrt

      rw [getD_swapList_i hrt_len hc_len,
        getD_swapList_ne hi_ne_rt hi_ne_c 0]
      exact hmax i hi0 (inSub_of_child hd) hi_ne_rt c (inSub_of_child hc) hcb
    · have hd_not_rt_sub' : ¬ InSub rt d := by
        intro hrd
        have peel : ∀ {j : Nat}, InSub rt j → ∀ {d' : Nat},
            (d' = 2 * i + 1 ∨ d' = 2 * i + 2) → j = d' → InSub rt i ∨ rt = d' := by
          intro j hj
          induction hj with
          | root => intro d' _ hjd; exact Or.inr hjd
          | left hj ih =>
            intro d' hd' hjd
            subst hjd
            rcases hd' with h | h
            · have h2 : ∀ a b : Nat, 2 * a + 1 = 2 * b + 1 → a = b := by omega
              obtain rfl : _ = i := h2 _ _ h
              exact Or.inl hj
            · omega
          | right hj ih =>
            intro d' hd' hjd
            subst hjd
            rcases hd' with h | h
            · omega
            · have h2 : ∀ a b : Nat, 2 * a + 2 = 2 * b + 2 → a = b := by omega
              obtain rfl : _ = i := h2 _ _ h
              exact Or.inl hj
        rcases peel hrd hd rfl with h | h
        · exact hsub h
        · exact hdrt h.symm
      rw [getD_swapList_ne hdrt hd_ne_c 0, getD_swapList_ne hi_ne_rt hi_ne_c 0]
      exact hOff i hi0 hsub d hd hb hd_not_rt_sub'

theorem sift_exit_cell {m mi m' : Mem} {b : Block} {ofs : Ptrofs} {cur : List Int}
    (hb1 : b < m.nextblock) (hbmi : b < mi.nextblock)
    (hAi : ArrayAt mi b (Ptrofs.unsigned ofs) cur)
    (hu' : Mem.UnchangedOn (fun b _ => b < m.nextblock) mi m') :
    ArrayAt m' b (Ptrofs.unsigned ofs) cur :=
  arrayAt_unchanged hAi hu'
    (by simp only [Mem.validBlock, decide_eq_true_eq]; exact hbmi)
    (fun _ _ _ => hb1)

theorem sift_post_wrap {m m' : Mem} {b : Block} {ofs : Ptrofs} {args : List Val}
    {l cur : List Int} {bnd rt : Nat}
    (hA' : ArrayAt m' b (Ptrofs.unsigned ofs) cur) (hperm : cur.Perm l)
    (hheap : HeapAt cur bnd rt)
    (hag : ∀ k : Nat, ¬ (InSub rt k ∧ k < bnd) → cur.getD k 0 = l.getD k 0)
    (hu : Mem.UnchangedOn (fun b' o => ¬ ArrFP b ofs l.length b' o) m m')
    (hpk' : PermsGe (fun _ _ => True) m m') :
    siftSpec.Post ⟨b, ofs, l, rt, bnd⟩ args m E0 .Vundef m' :=
  ⟨rfl, rfl, cur, hA', hperm, hheap, hag, ⟨hu⟩, hpk'⟩

def HMax (l : List Int) (bnd rt0 rtn : Nat) : Prop :=
  ∀ i : Nat, InSub rt0 i → InSub i rtn → i ≠ rtn → ∀ k : Nat, InSub rtn k →
    k < bnd → l.getD k 0 ≤ l.getD i 0

theorem sift_heapAt_rt0 {l : List Int} {bnd rt0 rtn : Nat}
    (hsub : HeapAt l bnd rtn) (hoff : Off l bnd rt0 rtn)
    (hmax : HMax l bnd rt0 rtn) : HeapAt l bnd rt0 := by
  intro i hi d hd hb
  by_cases hic : InSub rtn i
  · exact hsub i hic d hd hb
  · by_cases hdc : InSub rtn d
    ·

      have peel : ∀ {j : Nat}, InSub rtn j → ∀ {d' : Nat},
          (d' = 2 * i + 1 ∨ d' = 2 * i + 2) → j = d' → InSub rtn i ∨ rtn = d' := by
        intro j hj
        induction hj with
        | root => intro d' _ hjd; exact Or.inr hjd
        | left hj ih =>
          intro d' hd' hjd
          subst hjd
          rcases hd' with h | h
          · have h2 : ∀ a b : Nat, 2 * a + 1 = 2 * b + 1 → a = b := by omega
            obtain rfl : _ = i := h2 _ _ h
            exact Or.inl hj
          · omega
        | right hj ih =>
          intro d' hd' hjd
          subst hjd
          rcases hd' with h | h
          · omega
          · have h2 : ∀ a b : Nat, 2 * a + 2 = 2 * b + 2 → a = b := by omega
            obtain rfl : _ = i := h2 _ _ h
            exact Or.inl hj
      rcases peel hdc hd rfl with h | h
      · exact (hic h).elim
      · subst h
        exact hmax i hi (inSub_of_child hd) (by
          have hlt : i < rtn := by rcases hd with hd | hd <;> omega
          omega) rtn InSub.root hb
    · exact hoff i hi hic d hd hb hdc

theorem sift_hmax_pres {l : List Int} {bnd rt0 rt c : Nat}
    (hExc : HeapExc l bnd rt) (hmax : HMax l bnd rt0 rt) (hrt0 : InSub rt0 rt)
    (hc : c = 2 * rt + 1 ∨ c = 2 * rt + 2)
    (hother : ∀ d : Nat, (d = 2 * rt + 1 ∨ d = 2 * rt + 2) → d < bnd →
      l.getD d 0 ≤ l.getD c 0)
    (hle : l.getD rt 0 ≤ l.getD c 0)
    (hrt_len : rt < l.length) (hc_len : c < l.length)
    (hroot : ∀ (x k : Nat), InSub x k → k < bnd → HeapAt l bnd x →
      l.getD k 0 ≤ l.getD x 0)
    (hchild : ∀ x : Nat, (x = 2 * rt + 1 ∨ x = 2 * rt + 2) → HeapAt l bnd x) :
    HMax (swapList l rt c) bnd rt0 c := by
  intro i hi0 hanc hi_ne k hk hb
  have hrt_lt_c : rt < c := by rcases hc with rfl | rfl <;> omega
  by_cases hirt : i = rt
  · subst hirt
    rw [getD_swapList_i hrt_len hc_len]
    by_cases hkc : k = c
    · subst hkc
      rw [getD_swapList_j hrt_len hc_len]
      exact hle
    · have hk_ne_rt : k ≠ i := by
        intro e
        have := sift_inSub_le hk
        omega
      rw [getD_swapList_ne hk_ne_rt hkc 0]
      exact hroot c k hk hb (hchild c hc)
  · have hi_ne_c : i ≠ c := by
      intro e
      subst e
      exact hirt (by
        have h1 := sift_inSub_le hanc
        omega)
    have hanc_rt : InSub i rt := by

      have peel : ∀ {j : Nat}, InSub i j → ∀ {d' : Nat},
          (d' = 2 * rt + 1 ∨ d' = 2 * rt + 2) → j = d' →
          InSub i rt ∨ i = d' := by
        intro j hj
        induction hj with
        | root => intro d' _ hjd; exact Or.inr hjd
        | left hj ih =>
          intro d' hd' hjd
          subst hjd
          rcases hd' with h | h
          · have h2 : ∀ a b : Nat, 2 * a + 1 = 2 * b + 1 → a = b := by omega
            obtain rfl : _ = rt := h2 _ _ h
            exact Or.inl hj
          · omega
        | right hj ih =>
          intro d' hd' hjd
          subst hjd
          rcases hd' with h | h
          · omega
          · have h2 : ∀ a b : Nat, 2 * a + 2 = 2 * b + 2 → a = b := by omega
            obtain rfl : _ = rt := h2 _ _ h
            exact Or.inl hj
      rcases peel hanc hc rfl with h | h
      · exact h
      · omega
    rw [getD_swapList_ne hirt hi_ne_c 0]
    by_cases hkc : k = c
    · subst hkc
      rw [getD_swapList_j hrt_len hc_len]
      exact hmax i hi0 hanc_rt hirt rt InSub.root (by omega)
    · have hk_ne_rt : k ≠ rt := by
        intro e
        have := sift_inSub_le hk
        omega
      have hk_rt : InSub rt k := inSub_trans (inSub_of_child hc) hk
      rw [getD_swapList_ne hk_ne_rt hkc 0]
      exact hmax i hi0 hanc_rt hirt k hk_rt hb

end SafeCompCert.CsemDirect.Pilot.CDHeap
