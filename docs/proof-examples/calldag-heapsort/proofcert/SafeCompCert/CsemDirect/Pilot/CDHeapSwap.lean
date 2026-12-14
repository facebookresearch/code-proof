import SafeCompCert.CsemDirect.Pilot.CDHeapMem

namespace SafeCompCert.CsemDirect.Pilot.CDHeap

open CompCert SafeCompCert.Testing.CDHeapSortSrc
open WP

set_option maxRecDepth 100000

theorem swap_body (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true) :
    ∀ m args x, swapSpec.Pre m args x → Flat (globalenvC p) fdC_swap m args → ∀ n,
      Wp (AnyClient.Ctx.ofClient S hS p hp) (swapSpec.Post x args m) n E0
        (.Callstate fdC_swap args .Kstop m) := by
  rintro m args ⟨b, ofs, l, i, j⟩ ⟨rfl, hA, hbnd, hi, hj, hn⟩ hflat n
  dsimp only at hA hbnd hi hj hn
  have hlen0 : 0 < l.length := by omega
  have hbv : b < m.nextblock := ArrayAt.lt_next hflat.1 hA hlen0
  have hpos : 1 ≤ b := ArrayAt.pos hflat.1 hA hlen0
  unfold fdC_swap
  refine AnyClient.wp_entry_loc_client (f := fn_swap) (ce₀ := PTree.empty) entry0_swap frame0_swap
    (by rw [tags_swap]; exact AnyClient.ceAgree_nil _ _) rfl hflat.1 fun e m₂ hL => ?_
  have hA₂ : ArrayAt m₂ b (Ptrofs.unsigned ofs) l := arrayAt_loc hL hA (fun _ _ _ h => h)
  have hli := arrayAt_loadv_sz hA₂ hbnd (ce := (globalenvC p).genvCenv) (i := (i : Int))
    (by omega) (by omega) (by simpa using hi)
  simp only [Int.toNat_natCast] at hli
  csp_steps
  csp_set'
  intro m₃ hL₃ hs₃
  have hidx : idx fn_swap 93 = 3 := rfl
  rw [hidx] at hs₃
  have hA₃ : ArrayAt m₃ b (Ptrofs.unsigned ofs) l := by
    apply arrayAt_store_other hA₂ hs₃ (by bomega)
    bomega
  have hlj₃ := arrayAt_loadv_sz hA₃ hbnd (ce := (globalenvC p).genvCenv) (i := (j : Int))
    (by omega) (by omega) (by simpa using hj)
  have hli₃ := arrayAt_loadv_sz hA₃ hbnd (ce := (globalenvC p).genvCenv) (i := (i : Int))
    (by omega) (by omega) (by simpa using hi)
  simp only [Int.toNat_natCast] at hlj₃ hli₃
  csp_steps
  csp_store
  · exact arrayAt_writable_sz hA₃ hbnd (ce := (globalenvC p).genvCenv) (i := (i : Int))
      (by omega) (by omega) (by simpa using hi)
  · intro m₄ hs₄
    have hL₄ := loc_store_caller hL₃ hs₄ hpos hbv
    csp_steps
    csp_store
    · have hA₄ : ArrayAt m₄ b (Ptrofs.unsigned ofs) (l.set i l[j]) :=
        arrayAt_storeC hA₃ (i := (i : Int)) (by omega) (by omega) (by simpa using hi) hbnd
          (hA.ints _ (List.getElem_mem hj)) hpos (by simpa using hs₄)
      exact arrayAt_writable_sz hA₄ (by simp only [List.length_set]; exact hbnd)
        (ce := (globalenvC p).genvCenv)
        (i := (j : Int)) (by omega) (by omega) (by simpa using hj)
    · intro m₅ hs₅
      have hL₅ := loc_store_caller hL₄ hs₅ hpos hbv
      have hA₅ : ArrayAt m₅ b (Ptrofs.unsigned ofs)
          (SafeCompCert.Testing.CDSortsSpec.swapList l i j) := by
        have h := arrayAt_swapC hA₃ hbnd (i := (i : Int)) (j := (j : Int)) (by omega) (by omega)
          (by simpa using hi) (by omega) (by omega) (by simpa using hj) hpos (hA.int hi)
          (hA.int hj) hli₃ hlj₃ hs₄ hs₅
        simpa only [Int.toNat_natCast] using h
      have hpk := pk_store (pk_store (pk_store hL.pk_entry hs₃) hs₄) hs₅
      csp_steps
      refine wp_skip_ret_loc hL₅ fun m' hu hu' => ?_
      have hpk' := hL₅.pk_ret hpk hu'
      refine ⟨rfl, rfl, ?_, ⟨Mem.unchangedOn_mono hu fun b' o' h _ hW => ?_⟩, hpk'⟩
      · have hv₅ : Mem.validBlock m₅ b = true := by
          simp only [Mem.validBlock, decide_eq_true_eq]
          have := hL₅.next; bomega
        exact arrayAt_unchanged hA₅ hu' hv₅ fun _ _ _ => hbv
      · apply h
        dsimp only [ArrFP, locRange]
        obtain (h2 | h2) := hW
        · obtain (h2 | h2) := h2
          · exact h2.elim
          · obtain ⟨rfl, h1, h2⟩ := h2
            have hoi : Ptrofs.unsigned (Ptrofs.add ofs
                (Ptrofs.mul (Ptrofs.repr (sizeof (AnyClient.Ctx.ofClient S hS p hp).ge.genvCenv
                  SafeCompCert.Testing.CDHeapSortSrc.T7))
                  (ptrofsOfInt .Signed (Wrd.repr 32 (i : Int))))) =
                Ptrofs.unsigned ofs + 4 * (i : Int) := by
              rw [index_offset_sz ofs (sizeof_int _) (by omega) (by omega)
                (by simpa using hi) hbnd]
              simp
            simp only [MemoryChunk.size] at h2
            exact ⟨rfl, by omega, by omega⟩
        · obtain ⟨rfl, h1, h2⟩ := h2
          have hoj : Ptrofs.unsigned (Ptrofs.add ofs
              (Ptrofs.mul (Ptrofs.repr (sizeof (AnyClient.Ctx.ofClient S hS p hp).ge.genvCenv
                SafeCompCert.Testing.CDHeapSortSrc.T7))
                (ptrofsOfInt .Signed (Wrd.repr 32 (j : Int))))) =
              Ptrofs.unsigned ofs + 4 * (j : Int) := by
            rw [index_offset_sz ofs (sizeof_int _) (by omega) (by omega)
              (by simpa using hj) hbnd]
            simp
          simp only [MemoryChunk.size] at h2
          exact ⟨rfl, by omega, by omega⟩

theorem swap_ok_lib (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true) :
    Transport.SpecOK S p fdC_swap (swapSpec.full (globalenvC p) fdC_swap) :=
  AnyClient.specOK_client (swap_body S hS hp)

end SafeCompCert.CsemDirect.Pilot.CDHeap
