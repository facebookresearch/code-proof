import SafeCompCert.CsemDirect.Pilot.CDHeapSift
import SafeCompCert.CsemDirect.Pilot.CDHeapHeapifyMath
import SafeCompCert.CsemDirect.Pilot.CDHeapMem
import SafeCompCert.CsemDirect.Pilot.CDHeapMath
import SafeCompCert.CsemDirect.WP.Div
import SafeCompCert.CsemDirect.WP.Tactics
import SafeCompCert.CsemDirect.AnyClient.Fields

namespace SafeCompCert
namespace CsemDirect
namespace Pilot
namespace CDHeap

open CompCert SafeCompCert.Testing.CDHeapSortSrc
open SafeCompCert.Testing.CDHeapSortCsem
open WP

set_option maxRecDepth 100000

theorem heapify_body (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true)
    (h_swap : AnyClient.LibCallee p "swap" fdC_swap)
    (h_sift_down : AnyClient.LibCallee p "sift_down" fdC_sift_down) :
    ∀ m args x, heapifySpec.Pre m args x → Flat (globalenvC p) fdC_heapify m args → ∀ n,
      Wp (AnyClient.Ctx.ofClient S hS p hp) (heapifySpec.Post x args m) n E0
        (.Callstate fdC_heapify args .Kstop m) := by
  rintro m args ⟨bb, oo, l⟩ ⟨rfl, hA, hbnd, hlen⟩ hflat n
  dsimp only at hA hbnd hlen
  obtain ⟨bsift, hsym_sift, hfun_sift⟩ := unpack_sift_down h_sift_down
  have hdiv : ∀ m', semBinaryOperation (globalenvC p).genvCenv .Odiv
      (.Vint (Wrd.repr 32 (l.length : Int))) (.Tint .I32 .Signed noattr)
      (.Vint (Wrd.repr 32 2)) (.Tint .I32 .Signed noattr) m' =
      some (.Vint (Wrd.repr 32 ((l.length / 2 : Nat) : Int))) :=
    fun m' => hfy_div2_sem _ m' hlen
  have hb1 : bb < m.nextblock := by
    by_cases h0 : 0 < l.length
    · exact ArrayAt.lt_next hflat.1 hA h0
    · exact (LocalStore.valOk_ptr.1
        (hflat.2.2.1 (.Vptr bb oo) List.mem_cons_self)).1
  have hNl : (l.length : Int) ≤ 2147483647 := by omega
  unfold fdC_heapify
  refine AnyClient.wp_entry_loc_client (f := fn_heapify) (ce₀ := PTree.empty)
    entry0_heapify frame0_heapify
    (by rw [tags_heapify]; exact AnyClient.ceAgree_nil _ _) rfl hflat.1 fun e m₂ hL => ?_
  csp_steps
  csp_set
  · exact hdiv _
  · rfl
  · rfl
  intro m₃ hL₃
  try simp only [castIntInt_I32, loadResult_int32] at hL₃
  csp_int at hL₃
  have hidx_h : idx fn_heapify 81 = 2 := by decide
  rw [hidx_h] at hL₃
  have hL₃' : Loc (globalenvC p) fn_heapify e m (fun _ _ => False) m₃
      [some (.Vptr bb oo), some (.Vint (Wrd.repr 32 (l.length : Int))),
        some (.Vint (Wrd.repr 32 (((l.length / 2 : Nat) : Int) - 1)))] := hL₃
  have hA₃ : ArrayAt m₃ bb (Ptrofs.unsigned oo) l :=
    WP.arrayAt_loc hL₃' hA (fun _ _ _ h => h)
  have hpk₃ : PermsGe (fun _ _ => True) m m₃ := hL₃'.pk_entry
  have hinit : ∀ j : Nat, (((l.length / 2 : Nat) : Int) - 1) < (j : Int) →
      HeapAt l l.length j := fun j hj => hfy_heapAt_of_leaf (by omega)
  csp_steps
  refine wp_loop (m₀ := m₃) (Inv := fun t mi => t = E0 ∧ ∃ (hv : Int) (cur : List Int),
      -1 ≤ hv ∧ hv + 1 ≤ ((l.length / 2 : Nat) : Int) ∧ cur.length = l.length ∧
      cur.Perm l ∧
      (∀ j : Nat, hv < (j : Int) → HeapAt cur l.length j) ∧
      ArrayAt mi bb (Ptrofs.unsigned oo) cur ∧
      Loc (globalenvC p) fn_heapify e m (ArrFP bb oo l.length) mi
        [some (.Vptr bb oo), some (.Vint (Wrd.repr 32 (l.length : Int))),
          some (.Vint (Wrd.repr 32 hv))] ∧
      PermsGe (fun _ _ => True) m mi)
    ?_ ⟨rfl, (((l.length / 2 : Nat) : Int) - 1), l, by omega, by omega, rfl,
      List.Perm.refl _, hinit, hA₃, hL₃'.mono (fun _ _ h => h.elim), hpk₃⟩
  rintro n ih t mi ⟨rfl, hv, cur, hvlo, hhv, hclen, hperm, hheap, hAi, hLi, hpki⟩
  have hSRhv : SR 32 hv := ⟨by omega, by omega⟩
  have hSR0 : SR 32 (0 : Int) := by decide
  apply wp_det_later det_while
  csp_simple
  csp_int
  apply wp_val_while (boolVal_ofBool _ _ _ _)
  · intro hge
    have hge0 : 0 ≤ hv := by
      simp only [decide_eq_true_eq] at hge
      omega
    have hrt : hv.toNat < l.length := by omega
    have hArg : Wrd.repr 32 (hv.toNat : Int) = Wrd.repr 32 hv := by
      rw [Int.toNat_of_nonneg hge0]
    have hExc : HeapExc cur l.length hv.toNat :=
      heapExc_of_heapAt_succ fun j hj => hheap j (by
        have e1 : (hv.toNat : Int) = hv := Int.toNat_of_nonneg hge0
        omega)
    csp_steps
    csp_call (sift_down_ok_lib S hS hp h_swap)
    refine ⟨⟨bb, oo, cur, hv.toNat, l.length⟩, ⟨by rw [hArg], hAi, ?_, ?_, by show l.length ≤ cur.length; omega,
      hrt, hExc⟩, ?_⟩
    · rw [hclen]; exact hbnd
    · rw [hclen]; exact hlen
    · rintro t₁ v mc ⟨rfl, rfl, cur', hAc, hperm', hheapAt, hag, hmod, hpkc⟩ -
      have hclen' : cur'.length = l.length := hperm'.length_eq.trans hclen
      have hLc : Loc (globalenvC p) fn_heapify e m (fun b o => ArrFP bb oo l.length b o ∨
          ArrFP bb oo cur.length b o) mc
          [some (.Vptr bb oo), some (.Vint (Wrd.repr 32 (l.length : Int))),
            some (.Vint (Wrd.repr 32 hv))] :=
        loc_modifies hLi hmod.unchanged fun i _ o hfp => by
          simp only [ArrFP, locRange] at hfp
          have h1 := hfp.1
          bomega
      have hLc' : Loc (globalenvC p) fn_heapify e m (ArrFP bb oo l.length) mc
          [some (.Vptr bb oo), some (.Vint (Wrd.repr 32 (l.length : Int))),
            some (.Vint (Wrd.repr 32 hv))] :=
        hLc.mono fun b o h => by
          rcases h with h | h
          · exact h
          · rwa [hclen] at h
      have hpkc' : PermsGe (fun _ _ => True) m mc :=
        hLi.pk_call hpki hmod.unchanged (hpkc.mono fun _ _ _ => trivial)
      have hheap' : ∀ j : Nat, hv - 1 < (j : Int) → HeapAt cur' l.length j := by
        intro j hj
        have e1 : (hv.toNat : Int) = hv := Int.toNat_of_nonneg hge0
        have hjN : hv.toNat ≤ j := by omega
        by_cases hsub : InSub hv.toNat j
        · exact hfy_heapAt_sub hsub hheapAt
        · by_cases heq : j = hv.toNat
          · subst heq
            exact hheapAt
          · have hlt : hv.toNat < j := Nat.lt_of_le_of_ne hjN (fun e => heq e.symm)
            refine heapAt_preserved_of_agree_outside hag ?_ (hheap j (by omega))
            exact subtree_disjoint_of_lt_not_inSub hlt hsub
      clear hLc hLi
      csp_steps
      csp_set'
      intro md hLd hs
      try simp only [castIntInt_I32, loadResult_int32] at hLd
      csp_int at hLd
      rw [hidx_h] at hLd hs
      have hLd' : Loc (globalenvC p) fn_heapify e m (ArrFP bb oo l.length) md
          [some (.Vptr bb oo), some (.Vint (Wrd.repr 32 (l.length : Int))),
            some (.Vint (Wrd.repr 32 (hv - 1)))] := hLd
      have hneb : bb ≠ m.nextblock + 2 := by bomega
      have hAd : ArrayAt md bb (Ptrofs.unsigned oo) cur' :=
        arrayAt_store_other' hAc hs (by bomega) (fun _ => hneb)
      csp_steps
      exact ih E0 md ⟨rfl, hv - 1, cur', by omega, by omega, hclen', hperm'.trans hperm,
        hheap', hAd, hLd', pk_store hpkc' hs⟩
  · intro hltz
    have hlt0 : hv < 0 := by
      simp only [decide_eq_false_iff_not] at hltz
      omega
    have hheap0 : Heap cur l.length :=
      heap_of_heapAt_zero (hheap 0 (by omega))
    csp_steps
    refine wp_skip_ret_loc hLi fun m' hu hu' => ?_
    have hmod' : Modifies (ArrFP bb oo l.length) m m' := ⟨hu⟩
    have hpk' : PermsGe (fun _ _ => True) m m' := hLi.pk_ret hpki hu'
    have hA' : ArrayAt m' bb (Ptrofs.unsigned oo) cur := by
      by_cases h0 : 0 < l.length
      · have hb2 : bb < mi.nextblock := Nat.lt_of_lt_of_le hb1 hLi.fr.nextblock
        have hvmi : Mem.validBlock mi bb = true := by
          simp only [Mem.validBlock, decide_eq_true_eq]; exact hb2
        exact arrayAt_unchanged hAi hu' hvmi (fun _ _ _ => hb1)
      · have hlen0 : l.length = 0 := by omega
        have hcur : cur = [] := List.eq_nil_of_length_eq_zero (by rw [hclen, hlen0])
        subst hcur
        exact ArrayAt.nil
    exact ⟨rfl, rfl, cur, hA', hperm, hheap0, hmod', hpk'⟩

theorem heapify_ok_lib (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true)
    (h_swap : AnyClient.LibCallee p "swap" fdC_swap)
    (h_sift_down : AnyClient.LibCallee p "sift_down" fdC_sift_down) :
    Transport.SpecOK S p fdC_heapify (heapifySpec.full (globalenvC p) fdC_heapify) :=
  AnyClient.specOK_client (heapify_body S hS hp h_swap h_sift_down)

end CDHeap
end Pilot
end CsemDirect
end SafeCompCert
