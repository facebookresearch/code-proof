import SafeCompCert.CsemDirect.Pilot.CDHeapSort
import SafeCompCert.CsemDirect.Pilot.CDHeapMem
import SafeCompCert.CsemDirect.Pilot.CDHeapMath
import SafeCompCert.CsemDirect.WP.Tactics
import SafeCompCert.CsemDirect.AnyClient.Fields
import SafeCompCert.CsemDirect.WP.SpecImp

namespace SafeCompCert
namespace CsemDirect
namespace Pilot
namespace CDHeap

open CompCert SafeCompCert.Testing.CDHeapSortSrc
open SafeCompCert.Testing.CDHeapSortCsem
open WP

def mainFp : Mem.LocPred := fun b o => locRange data_blk 0 32 b o

theorem main_load_index {m : Mem} {b : Block} {l : List Int}
    (hA : ArrayRO m b (Ptrofs.unsigned Ptrofs.zero) l)
    (hb : Ptrofs.unsigned Ptrofs.zero + 4 * l.length ≤ 18446744073709551616)
    (hn : l.length ≤ 2147483647) {i : Nat} (hi : i < l.length) :
    Mem.loadv .Mint32 m (.Vptr b (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr 4)
      (Ptrofs.ofInts (Wrd.repr 32 i))))) = some (.Vint (Wrd.repr 32 l[i])) := by
  simp only [Mem.loadv]
  rw [unsigned_index Ptrofs.zero (by omega) (by omega) (by omega)]
  exact hA.load i hi

theorem main_exp_store {m m' : Mem} {b' : Block} {o' : Int} {v : Val} {chunk : MemoryChunk}
    (h : WP.ArrayRO m expected_blk 0 expected0)
    (hs : Mem.store chunk m b' o' v = some m') (hpos : 1 ≤ b') (hne : expected_blk ≠ b') :
    WP.ArrayRO m' expected_blk 0 expected0 :=
  arrayRO_store_other h hs hpos hne

theorem main_body (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    ∀ m args x, mainSpec0.Pre m args x → Flat ge fdC_main m args → ∀ n,
      Wp (ctx S hS) (mainSpec0.Post x args m) n E0 (.Callstate fdC_main args .Kstop m) := by
  rintro m args ⟨⟩ ⟨rfl, hdata, hexp⟩ hflat n
  unfold fdC_main
  refine wp_entry_loc (f := fn_main) entry_main frame_main rfl hflat.1 fun e m₂ hL => ?_

  have hdata₂ : WP.ArrayAt m₂ data_blk 0 data0 :=
    arrayAt_loc hL hdata (fun _ _ _ h => h)
  have hexp₂ : WP.ArrayRO m₂ expected_blk 0 expected0 :=
    arrayRO_loc hL hexp (fun _ _ _ h => h)

  csp_steps
  csp_call heap_sort_okI S hS
  refine ⟨⟨data_blk, Ptrofs.zero, data0⟩, ⟨rfl, hdata₂, by decide, by decide⟩, ?_⟩
  rintro t₁ v m₃ ⟨⟨rfl, rfl, l', hA₃, hsorted, hperm, hmod⟩, hpermge⟩ -

  have hl' : l' = expected0 :=
    SafeCompCert.ListSegments.eq_of_perm_of_sorted (hperm.trans (by decide)) hsorted (by decide)
  subst hl'

  have hL₃ : Loc ge fn_main e m (fun b o => False ∨ mainFp b o) m₃ [none] :=
    loc_modifies hL hmod.unchanged (fun i _ o hfp => by
      obtain ⟨hb, -, -⟩ := hfp
      have hb2 : data_blk < m.nextblock := ArrayAt.lt_next hflat.1 hdata (by decide)
      bomega)

  have hexp₃ : WP.ArrayRO m₃ expected_blk 0 expected0 :=
    arrayRO_unchanged hexp₂ hmod.unchanged
      (by have hb2 : expected_blk < m.nextblock := ArrayRO.lt_next hflat.1 hexp (by decide)
          have hn2 := hL.next
          simp [Mem.validBlock]; bomega)
      (fun x _ _ hfp => by obtain ⟨hb, -, -⟩ := hfp; simp [data_blk, expected_blk] at hb)

  csp_steps
  csp_set'
  intro m₄ hL₄ hs₄
  have hA₄ : WP.ArrayAt m₄ data_blk 0 expected0 := by
    refine arrayAt_store_other hA₃ hs₄ ?_ ?_
    · have := hflat.1.nextblockPos; bomega
    · have hb2 : data_blk < m.nextblock := ArrayAt.lt_next hflat.1 hdata (by decide)
      bomega
  have hexp₄ : WP.ArrayRO m₄ expected_blk 0 expected0 := by
    refine main_exp_store hexp₃ hs₄ ?_ ?_
    · have := hflat.1.nextblockPos; bomega
    · have hb2 : expected_blk < m.nextblock := ArrayRO.lt_next hflat.1 hexp (by decide)
      bomega
  csp_steps
  refine wp_loop (m₀ := m₄) (Inv := fun t mi => t = E0 ∧ ∃ i : Nat, i ≤ 8 ∧
      WP.ArrayAt mi data_blk 0 expected0 ∧ WP.ArrayRO mi expected_blk 0 expected0 ∧
      Loc ge fn_main e m (fun b o => False ∨ mainFp b o) mi
        [some (.Vint (Wrd.repr 32 i))])
    ?_ ⟨rfl, 0, Nat.zero_le _, hA₄, hexp₄, hL₄⟩
  rintro n ih t mi ⟨rfl, i, hi8, hAi, hexpi, hLi⟩
  apply wp_det_later det_for
  csp_simple
  csp_int
  apply wp_val_for (boolVal_ofBool _ _ _ _)
  · intro hlt
    simp only [decide_eq_true_eq] at hlt
    have hlt8 : i < 8 := by omega
    have hi : i < expected0.length := by
      have hlen : expected0.length = 8 := rfl; omega
    csp_steps
    have hd := main_load_index hAi.toRO (by decide) (by decide) hi
    have he := main_load_index hexpi (by decide) (by decide) hi
    csp_simple
    rw [ne_repr32 (hAi.ints _ (List.getElem_mem hi)) (hexpi.ints _ (List.getElem_mem hi))]
    csp_step
    · intro hne
      simp only [decide_eq_true_eq] at hne
      exact absurd rfl hne
    · intro _
      csp_steps
      csp_incr'
      intro mi' hLi' hs'
      have hAi' : WP.ArrayAt mi' data_blk 0 expected0 := by
        refine arrayAt_store_other hAi hs' ?_ ?_
        · have := hflat.1.nextblockPos; bomega
        · have hb2 : data_blk < m.nextblock := ArrayAt.lt_next hflat.1 hdata (by decide)
          bomega
      have hexpi' : WP.ArrayRO mi' expected_blk 0 expected0 := by
        refine main_exp_store hexpi hs' ?_ ?_
        · have := hflat.1.nextblockPos; bomega
        · have hb2 : expected_blk < m.nextblock := ArrayRO.lt_next hflat.1 hexp (by decide)
          bomega
      csp_steps
      refine ih E0 mi' ⟨rfl, i + 1, hlt8, hAi', hexpi', ?_⟩
      · rw [Int.natCast_add, Int.cast_ofNat_Int]
        exact hLi'
  · intro hge
    simp only [decide_eq_false_iff_not, Int.not_lt] at hge
    csp_steps
    csp_ret
    intro m' _ _
    exact ⟨rfl, rfl⟩

theorem main_ok0 (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_main (mainSpec0.full ge fdC_main) :=
  specOK_of_wp (c := ctx S hS) (fun _ => trivial) (main_body S hS)

theorem main_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_main (mainSpec.full ge fdC_main) :=
  WP.specOK_imp (main_ok0 S hS) (fun _ _ _ hp => hp)
    (fun _ _ _ _ _ _ hp hq => ⟨hq.1, _, hq.2⟩)

theorem mainPre_init {m0 : Mem} (hm : Genv.initMem p.toProgram = some m0) :
    mainSpec.Pre m0 [] () :=
  ⟨rfl, initMem_data hm, initMem_expected hm⟩

end CDHeap
end Pilot
end CsemDirect
end SafeCompCert
