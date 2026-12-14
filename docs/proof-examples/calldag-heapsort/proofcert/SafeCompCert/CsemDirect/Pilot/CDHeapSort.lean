import SafeCompCert.CsemDirect.Pilot.CDHeapHeapify
import SafeCompCert.CsemDirect.Pilot.CDHeapSift
import SafeCompCert.CsemDirect.Pilot.CDHeapSwap
import SafeCompCert.CsemDirect.Pilot.CDHeapMem
import SafeCompCert.CsemDirect.Pilot.CDHeapMath
import SafeCompCert.CsemDirect.WP.SpecImp
import SafeCompCert.CsemDirect.WP.Tactics
import SafeCompCert.CsemDirect.AnyClient.Fields

namespace SafeCompCert.CsemDirect.Pilot.CDHeap

open CompCert SafeCompCert.Testing.CDHeapSortSrc SafeCompCert.Testing.CDHeapSortCsem
open WP

set_option maxRecDepth 100000

theorem heap_sort_body (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true)
    (h_swap : AnyClient.LibCallee p "swap" fdC_swap)
    (h_sift_down : AnyClient.LibCallee p "sift_down" fdC_sift_down)
    (h_heapify : AnyClient.LibCallee p "heapify" fdC_heapify) :
    ∀ m args x, heapSortSpecI.Pre m args x → Flat (globalenvC p) fdC_heap_sort m args → ∀ n,
      Wp (AnyClient.Ctx.ofClient S hS p hp) (heapSortSpecI.Post x args m) n E0
        (.Callstate fdC_heap_sort args .Kstop m) := by
  have hswapOK := swap_ok_lib S hS hp
  have hsiftOK := sift_down_ok_lib S hS hp h_swap
  have hheapifyOK := heapify_ok_lib S hS hp h_swap h_sift_down
  rintro m args x hpre hflat n
  obtain ⟨hargs_eq, harr, hnw, hlenb⟩ := hpre
  obtain ⟨bsw, hsym_sw, hfun_sw⟩ := unpack_swap h_swap
  obtain ⟨bsd, hsym_sd, hfun_sd⟩ := unpack_sift_down h_sift_down
  obtain ⟨bhy, hsym_hy, hfun_hy⟩ := unpack_heapify h_heapify
  have hnbpos := hflat.1.nextblockPos
  subst hargs_eq
  unfold fdC_heap_sort
  refine AnyClient.wp_entry_loc_client (f := fn_heap_sort) (ce₀ := PTree.empty) entry0_heap_sort
    frame0_heap_sort (by rw [tags_heap_sort]; exact AnyClient.ceAgree_nil _ _) rfl hflat.1
    fun e m₂ hL => ?_
  have harr₂ : ArrayAt m₂ x.b (Ptrofs.unsigned x.ofs) x.l :=
    arrayAt_loc hL harr (fun _ _ _ h => h)
  have hnot : ∀ i, i < (decls fn_heap_sort).length → ∀ o,
      ¬ ArrFP x.b x.ofs x.l.length (m.nextblock + i) o := by
    intro i _ o hfp
    obtain ⟨hb, h1, h2⟩ := hfp
    have hpos : 0 < x.l.length := by omega
    have hblt := ArrayAt.lt_next hflat.1 harr hpos
    bomega
  csp_steps
  csp_call hheapifyOK
  refine ⟨x, ⟨rfl, harr₂, hnw, hlenb⟩, ?_⟩
  rintro t₁ v m₃ ⟨rfl, rfl, cur₀, harr₃, hperm₀, hheap₀, hmod₃, hpk₃⟩ -
  have hlen₀ : cur₀.length = x.l.length := hperm₀.length_eq
  have hL₃ : Loc (AnyClient.Ctx.ofClient S hS p hp).ge fn_heap_sort e m
      (ArrFP x.b x.ofs x.l.length) m₃
      [some (.Vptr x.b x.ofs), some (.Vint (Wrd.repr 32 x.l.length)), none] :=
    (loc_modifies hL hmod₃.unchanged hnot).mono fun b o h => h.elim (fun hf => hf.elim) id
  have hpk₃' : PermsGe (fun _ _ => True) m m₃ :=
    hL.pk_call hL.pk_entry hmod₃.unchanged (hpk₃.mono fun _ _ _ => trivial)
  csp_steps
  csp_set'
  intro m₄ hL₄ hs₄
  csp_steps
  refine wp_loop (m₀ := m₄) (Inv := fun t mi => t = E0 ∧ ∃ (cur : List Int) (eI : Int),
      (-1 : Int) ≤ eI ∧ eI ≤ (x.l.length : Int) - 1 ∧
      cur.length = x.l.length ∧ cur.Perm x.l ∧
      ArrayAt mi x.b (Ptrofs.unsigned x.ofs) cur ∧
      Loc (AnyClient.Ctx.ofClient S hS p hp).ge fn_heap_sort e m (ArrFP x.b x.ofs x.l.length) mi
        [some (.Vptr x.b x.ofs), some (.Vint (Wrd.repr 32 x.l.length)),
          some (.Vint (Wrd.repr 32 eI))] ∧
      Heap cur (eI.toNat + 1) ∧ SafeCompCert.ListSegments.Sorted (cur.drop (eI.toNat + 1)) ∧
      (∀ i k : Nat, i ≤ eI.toNat → eI.toNat < k → k < x.l.length → cur.getD i 0 ≤ cur.getD k 0) ∧
      PermsGe (fun _ _ => True) m mi) ?_ ?_
  · rintro n ih t mi ⟨rfl, cur, eI, hge1, hle, hlenC, hperm, harrM, hLi, hheap, hsrt, hcross, hpk⟩
    have heIn : InInt eI := ⟨by omega, by omega⟩
    have h1In : InInt (1 : Int) := ⟨by decide, by decide⟩
    apply wp_det_later det_while
    csp_simple
    csp_int
    apply wp_val_while (boolVal_ofBool _ _ _ _)
    · intro ht
      simp only [decide_eq_true_eq] at ht
      have heI1 : (1 : Int) ≤ eI := ht
      have heI_eq : (eI.toNat : Int) = eI := Int.toNat_of_nonneg (by omega)
      have hen_len : eI.toNat < x.l.length := by omega
      have hlenpos : 0 < x.l.length := by omega
      have hbv : x.b < m.nextblock := ArrayAt.lt_next hflat.1 harr hlenpos
      have hnotin : ∀ (nn : Nat) (i : Nat), i < (decls fn_heap_sort).length → ∀ o,
          ¬ ArrFP x.b x.ofs nn (m.nextblock + i) o := by
        intro nn i _ o hfp
        obtain ⟨hb, h1, h2⟩ := hfp
        bomega
      csp_steps
      csp_call hswapOK
      refine ⟨⟨x.b, x.ofs, cur, 0, eI.toNat⟩,
        ⟨by simp [heI_eq], harrM, by rw [hlenC]; exact hnw,
          by show 0 < cur.length; omega,
          by show eI.toNat < cur.length; omega,
          by show cur.length ≤ 2147483647; omega⟩, ?_⟩
      rintro t₂ v₂ msw ⟨rfl, rfl, harrSW, hmodSW, hpkSW⟩ -
      rw [hlenC] at hmodSW
      have hLsw : Loc (AnyClient.Ctx.ofClient S hS p hp).ge fn_heap_sort e m
          (ArrFP x.b x.ofs x.l.length) msw
          [some (.Vptr x.b x.ofs), some (.Vint (Wrd.repr 32 x.l.length)),
            some (.Vint (Wrd.repr 32 eI))] :=
        (loc_modifies hLi hmodSW.unchanged (hnotin x.l.length)).mono
          fun b o h => h.elim id id
      have hpksw : PermsGe (fun _ _ => True) m msw :=
        hLi.pk_call hpk hmodSW.unchanged (hpkSW.mono fun _ _ _ => trivial)
      csp_steps
      csp_call hsiftOK
      have hsift_len : (SafeCompCert.Testing.CDSortsSpec.swapList cur 0 eI.toNat).length ≤ 1073741824 := by
        rw [length_swapList]; omega
      have hsift_bnd : eI.toNat ≤ (SafeCompCert.Testing.CDSortsSpec.swapList cur 0 eI.toNat).length := by
        rw [length_swapList]; omega
      have hsift_rt : 0 < eI.toNat := by omega
      refine ⟨⟨x.b, x.ofs, SafeCompCert.Testing.CDSortsSpec.swapList cur 0 eI.toNat, 0, eI.toNat⟩,
        ⟨by simp [heI_eq], harrSW,
          by rw [length_swapList, hlenC]; exact hnw,
          hsift_len, hsift_bnd, hsift_rt,
          heapExc_swapList_zero_of_heap hheap⟩, ?_⟩
      rintro t₃ v₃ msf ⟨rfl, rfl, cur', harrSF, hpermSF, hheapSF, hagSF, hmodSF, hpkSF⟩ -
      rw [length_swapList cur 0 eI.toNat, hlenC] at hmodSF
      have hLsf : Loc (AnyClient.Ctx.ofClient S hS p hp).ge fn_heap_sort e m
          (ArrFP x.b x.ofs x.l.length) msf
          [some (.Vptr x.b x.ofs), some (.Vint (Wrd.repr 32 x.l.length)),
            some (.Vint (Wrd.repr 32 eI))] :=
        (loc_modifies hLsw hmodSF.unchanged (hnotin x.l.length)).mono
          fun b o h => h.elim id id
      have hpksf : PermsGe (fun _ _ => True) m msf :=
        hLsw.pk_call hpksw hmodSF.unchanged (hpkSF.mono fun _ _ _ => trivial)
      have hlen' : cur'.length = x.l.length :=
        hpermSF.length_eq.trans ((length_swapList cur 0 eI.toNat).trans hlenC)
      have hen_cur : eI.toNat < cur.length := by omega
      have hcross_cur : ∀ i : Nat, i ≤ eI.toNat → ∀ k : Nat, eI.toNat < k →
          k < cur.length → cur.getD i 0 ≤ cur.getD k 0 :=
        fun i hi k hk hkl => hcross i k hi hk (by omega)
      obtain ⟨hsrt', hcross', hperm'⟩ :=
        heap_sort_step_tail hen_cur hheap hsrt hcross_cur hpermSF hagSF
      csp_steps
      csp_set'
      intro m₅ hL₅ hs₅
      have hidx : idx fn_heap_sort 78 = 2 := rfl
      rw [hidx] at hs₅
      have harr₅ : ArrayAt m₅ x.b (Ptrofs.unsigned x.ofs) cur' :=
        arrayAt_store_other' harrSF hs₅ (by bomega) (fun _ => by bomega)
      have hpk₅ : PermsGe (fun _ _ => True) m m₅ := pk_store hpksf hs₅
      csp_steps
      refine ih E0 m₅ ⟨rfl, cur', eI - 1, by omega, by omega, hlen', hperm'.trans hperm,
        harr₅, ?_, ?_, ?_, ?_, hpk₅⟩
      · rw [hidx] at hL₅
        exact hL₅
      · have htn : (eI - 1).toNat + 1 = eI.toNat := by omega
        rw [htn]
        exact heap_of_heapAt_zero hheapSF
      · have htn : (eI - 1).toNat + 1 = eI.toNat := by omega
        rw [htn]
        exact hsrt'
      · intro i k hi hk hkl
        exact hcross' i (by omega) k (by omega) (by omega)
    · intro hf
      simp only [decide_eq_false_iff_not] at hf
      have heI0 : eI ≤ 0 := by omega
      have htn0 : eI.toNat = 0 := Int.toNat_eq_zero.mpr heI0
      have hsorted : SafeCompCert.ListSegments.Sorted cur :=
        sorted_of_heap_tail hsrt (fun i hi k hk hkl => hcross i k hi hk hkl) hlenC htn0
      refine wp_skip_ret_loc hLi fun m' hu hu' => ?_
      have harr' : ArrayAt m' x.b (Ptrofs.unsigned x.ofs) cur := by
        refine arrayAt_unchanged' harrM hu' (fun hl => ?_) (fun y hy1 hy2 => ?_)
        · have hbv : x.b < m.nextblock :=
            ArrayAt.lt_next hflat.1 harr (by omega)
          simp only [Mem.validBlock, decide_eq_true_eq]
          have hnext := hLi.next
          bomega
        · exact ArrayAt.lt_next hflat.1 harr (by omega)
      have hmod : Modifies
          (locRange x.b (Ptrofs.unsigned x.ofs) (Ptrofs.unsigned x.ofs + 4 * x.l.length)) m m' :=
        ⟨hu⟩
      exact ⟨⟨rfl, rfl, cur, harr', hsorted, hperm, hmod⟩, hLi.pk_ret hpk hu'⟩
  · have hidx : idx fn_heap_sort 78 = 2 := rfl
    rw [hidx] at hs₄
    have harr₄ : ArrayAt m₄ x.b (Ptrofs.unsigned x.ofs) cur₀ :=
      arrayAt_store_other' harr₃ hs₄ (by bomega) (fun _ => by
        have hbv : x.b < m.nextblock := ArrayAt.lt_next hflat.1 harr (by omega)
        bomega)
    have hpk₄ : PermsGe (fun _ _ => True) m m₄ := pk_store hpk₃' hs₄
    refine ⟨rfl, cur₀, (x.l.length : Int) - 1, by omega, by omega, hlen₀, hperm₀, harr₄,
      ?_, ?_, ?_, ?_, hpk₄⟩
    · rw [hidx] at hL₄
      exact hL₄
    · by_cases hl0 : x.l.length = 0
      · intro i c hc hb
        rcases hc with rfl | rfl <;> omega
      · have htn : ((x.l.length : Int) - 1).toNat + 1 = x.l.length := by omega
        rw [htn]
        exact hheap₀
    · by_cases hl0 : x.l.length = 0
      · have hnil : cur₀ = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [hnil]
        exact List.Pairwise.nil
      · have htn : ((x.l.length : Int) - 1).toNat + 1 = x.l.length := by omega
        have hdrop : cur₀.drop (((x.l.length : Int) - 1).toNat + 1) = [] := by
          rw [htn, ← hlen₀]
          exact List.drop_length
        rw [hdrop]
        exact List.Pairwise.nil
    · intro i k _ hk hkl
      have htn : ((x.l.length : Int) - 1).toNat = x.l.length - 1 := by omega
      omega

theorem heap_sort_ok_libI (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true)
    (h_swap : AnyClient.LibCallee p "swap" fdC_swap)
    (h_sift_down : AnyClient.LibCallee p "sift_down" fdC_sift_down)
    (h_heapify : AnyClient.LibCallee p "heapify" fdC_heapify) :
    Transport.SpecOK S p fdC_heap_sort (heapSortSpecI.full (globalenvC p) fdC_heap_sort) :=
  AnyClient.specOK_client (heap_sort_body S hS hp h_swap h_sift_down h_heapify)

theorem heap_sort_ok_lib (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true)
    (h_swap : AnyClient.LibCallee p "swap" fdC_swap)
    (h_sift_down : AnyClient.LibCallee p "sift_down" fdC_sift_down)
    (h_heapify : AnyClient.LibCallee p "heapify" fdC_heapify) :
    Transport.SpecOK S p fdC_heap_sort (heapSortSpec.full (globalenvC p) fdC_heap_sort) :=
  WP.specOK_imp (heap_sort_ok_libI S hS hp h_swap h_sift_down h_heapify)
    (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _hp hq => hq.1)

theorem heap_sort_okI (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_heap_sort (heapSortSpecI.full ge fdC_heap_sort) :=
  heap_sort_ok_libI S hS check_p callee_swap callee_sift_down callee_heapify

theorem heap_sort_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_heap_sort (heapSortSpec.full ge fdC_heap_sort) :=
  heap_sort_ok_lib S hS check_p callee_swap callee_sift_down callee_heapify

end SafeCompCert.CsemDirect.Pilot.CDHeap
