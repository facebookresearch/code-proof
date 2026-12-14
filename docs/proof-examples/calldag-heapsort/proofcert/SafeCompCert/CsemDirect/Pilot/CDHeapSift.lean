import SafeCompCert.CsemDirect.Pilot.CDHeapSwap
import SafeCompCert.CsemDirect.Pilot.CDHeapMem
import SafeCompCert.CsemDirect.Pilot.CDHeapMath
import SafeCompCert.CsemDirect.Pilot.CDHeapSiftMath
import SafeCompCert.CsemDirect.WP.Tactics
import SafeCompCert.CsemDirect.AnyClient.Fields

namespace SafeCompCert.CsemDirect.Pilot.CDHeap

open CompCert SafeCompCert.Testing.CDHeapSortSrc
open WP

abbrev siftCond : Expr := (Expr.Ebinop BinaryOperation.Olt (Expr.Ebinop BinaryOperation.Oadd
                (Expr.Ebinop BinaryOperation.Omul (Expr.Eval (Val.Vint (Wrd.repr 32 2))
                  SafeCompCert.Testing.CDHeapSortSrc.T7)
                  (Expr.Evalof (Expr.Evar 5979 SafeCompCert.Testing.CDHeapSortSrc.T7)
                    SafeCompCert.Testing.CDHeapSortSrc.T7)
                  SafeCompCert.Testing.CDHeapSortSrc.T7)
                (Expr.Eval (Val.Vint (Wrd.repr 32 1))
                  SafeCompCert.Testing.CDHeapSortSrc.T7)
                SafeCompCert.Testing.CDHeapSortSrc.T7)
              (Expr.Evalof (Expr.Evar 316875 SafeCompCert.Testing.CDHeapSortSrc.T7)
                SafeCompCert.Testing.CDHeapSortSrc.T7)
              SafeCompCert.Testing.CDHeapSortSrc.T7)

abbrev siftBody : Statement :=
  match fn_sift_down.fnBody with
  | .Swhile _ s => s
  | _ => .Sskip

set_option maxRecDepth 100000
theorem sift_down_body (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true)
    (h_swap : AnyClient.LibCallee p "swap" fdC_swap) :
    ∀ m args x, siftSpec.Pre m args x → Flat (globalenvC p) fdC_sift_down m args → ∀ n,
      Wp (AnyClient.Ctx.ofClient S hS p hp) (siftSpec.Post x args m) n E0
        (.Callstate fdC_sift_down args .Kstop m) := by
  rintro m args ⟨bb, oo, l, rt0, bnd⟩ ⟨rfl, hA, hbnd, hlen, hbndle, hrt0bnd, hExc0⟩ hflat n
  dsimp only at hA hbnd hlen hbndle hrt0bnd hExc0
  obtain ⟨bswap, hsym_swap, hfun_swap⟩ := unpack_swap h_swap
  have hlen0 : 0 < l.length := by omega
  have hbv : bb < m.nextblock := ArrayAt.lt_next hflat.1 hA hlen0
  have hpos : 1 ≤ bb := ArrayAt.pos hflat.1 hA hlen0
  have hrt0len : rt0 < l.length := by omega
  have hidx_rt : idx fn_sift_down 5979 = 1 := by decide
  have hidx_c : idx fn_sift_down 76 = 3 := by decide
  unfold fdC_sift_down
  refine AnyClient.wp_entry_loc_client (f := fn_sift_down) (ce₀ := PTree.empty)
    entry0_sift_down frame0_sift_down
    (by rw [tags_sift_down]; exact AnyClient.ceAgree_nil _ _) rfl hflat.1 fun e m₂ hL => ?_
  have hA₂ : ArrayAt m₂ bb (Ptrofs.unsigned oo) l := arrayAt_loc hL hA (fun _ _ _ h => h)
  have hpk₂ : PermsGe (fun _ _ => True) m m₂ := hL.pk_entry
  have hL₂' : Loc (globalenvC p) fn_sift_down e m (ArrFP bb oo l.length) m₂
      (entryVals fn_sift_down [.Vptr bb oo, .Vint (Wrd.repr 32 (rt0 : Int)),
        .Vint (Wrd.repr 32 (bnd : Int))]) :=
    hL.mono (fun _ _ h => h.elim)
  refine wp_loop (m₀ := m₂) (Inv := fun t mi => t = E0 ∧ ∃ (cur : List Int) (rtn : Nat),
      cur.length = l.length ∧ cur.Perm l ∧ ArrayAt mi bb (Ptrofs.unsigned oo) cur ∧
      InSub rt0 rtn ∧ rtn < bnd ∧ HeapExc cur bnd rtn ∧ Off cur bnd rt0 rtn ∧
      HMax cur bnd rt0 rtn ∧
      (∀ k : Nat, ¬ (InSub rt0 k ∧ k < bnd) → cur.getD k 0 = l.getD k 0) ∧
      PermsGe (fun _ _ => True) m mi ∧
      Loc (globalenvC p) fn_sift_down e m (ArrFP bb oo l.length) mi
        [some (.Vptr bb oo), some (.Vint (Wrd.repr 32 (rtn : Int))),
          some (.Vint (Wrd.repr 32 (bnd : Int))), none])
    ?_ ⟨rfl, l, rt0, rfl, List.Perm.refl _, hA₂, InSub.root, hrt0bnd, hExc0,
      sift_off_self l bnd rt0, by
      intro i hi0 hi hine k hk hb2
      exfalso
      have h1 := sift_inSub_le hi0
      have h2 := sift_inSub_le hi
      exact hine (by omega), fun _ _ => rfl, hpk₂, hL₂'⟩
  rintro n ih t mi ⟨rfl, cur, rtn, hclen, hperm, hAi, hsub, hrtnbnd, hExc, hOff, hmaxI, hag, hpki, hLi⟩
  apply wp_det_later det_while
  csp_simple
  csp_int
  apply wp_val_while (boolVal_ofBool _ _ _ _)
  case h2 =>
    intro hle
    simp only [decide_eq_false_iff_not] at hle
    have hle' : bnd ≤ 2 * rtn + 1 := by omega
    have hHeap : HeapAt cur bnd rtn := sift_finish_leaf hExc hle'
    have hHeap0 : HeapAt cur bnd rt0 := sift_heapAt_rt0 hHeap hOff hmaxI
    csp_steps
    refine wp_skip_ret_loc hLi fun m' hu hu' => ?_
    have hpk' : PermsGe (fun _ _ => True) m m' := hLi.pk_ret hpki hu'
    have hbmi : bb < mi.nextblock := Nat.lt_of_lt_of_le hbv hLi.fr.nextblock
    have hA' : ArrayAt m' bb (Ptrofs.unsigned oo) cur :=
      sift_exit_cell hbv hbmi hAi hu'
    exact sift_post_wrap hA' hperm hHeap0 hag hu hpk'
  intro hlt
  simp only [decide_eq_true_eq] at hlt
  have hlt' : 2 * rtn + 1 < bnd := by omega
  have hrtnlen : rtn < cur.length := by omega
  csp_steps
  csp_set'
  intro m₃ hL₃ hs₃
  try simp only [castIntInt_I32, loadResult_int32] at hL₃
  csp_int at hL₃
  rw [hidx_c] at hL₃ hs₃
  have hL₃' : Loc (globalenvC p) fn_sift_down e m (ArrFP bb oo l.length) m₃
      [some (.Vptr bb oo), some (.Vint (Wrd.repr 32 (rtn : Int))),
        some (.Vint (Wrd.repr 32 (bnd : Int))),
        some (.Vint (Wrd.repr 32 ((2 * rtn + 1 : Nat) : Int)))] := hL₃
  have hneb : bb ≠ m.nextblock + 3 := by bomega
  have hA₃ : ArrayAt m₃ bb (Ptrofs.unsigned oo) cur := by
    apply arrayAt_store_other hAi hs₃ (by bomega)
    bomega
  have hpk₃ : PermsGe (fun _ _ => True) m m₃ := pk_store hpki hs₃
  clear hL₃ hLi

  have hpk_c : PermsGe (fun _ _ => True) m m₃ := hpk₃

  csp_steps
  have hload_c : Mem.loadv .Mint32 m₃ (.Vptr bb (Ptrofs.add oo
      (Ptrofs.mul (Ptrofs.repr (sizeof (globalenvC p).genvCenv
        SafeCompCert.Testing.CDHeapSortSrc.T7))
        (ptrofsOfInt .Signed (Wrd.repr 32 (((2 * rtn + 1 : Nat) : Int))))))) =
      some (.Vint (Wrd.repr 32 (cur[2 * rtn + 1]'(by omega)))) := by
    have h := arrayAt_loadv_sz hA₃ (by rw [hclen]; exact hbnd)
      (ce := (globalenvC p).genvCenv) (i := (((2 * rtn + 1 : Nat) : Int)))
      (by omega) (by omega) (by simp only [Int.toNat_natCast]; omega)
    simp only [Int.toNat_natCast] at h
    exact h
  have hcidx : ∀ (h2 : 2 * rtn + 2 < bnd),
      (ptrofsOfInt .Signed (Wrd.repr 32 (((2 * rtn + 1 : Nat) : Int) + 1))) =
      (ptrofsOfInt .Signed (Wrd.repr 32 (((2 * rtn + 2 : Nat) : Int)))) := fun h2 => by
    rw [show (((2 * rtn + 1 : Nat) : Int) + 1) = (((2 * rtn + 2 : Nat) : Int)) by omega]
  have hload_r : ∀ (h2 : 2 * rtn + 2 < bnd), Mem.loadv .Mint32 m₃ (.Vptr bb (Ptrofs.add oo
      (Ptrofs.mul (Ptrofs.repr (sizeof (AnyClient.Ctx.ofClient S hS p hp).ge.genvCenv
        SafeCompCert.Testing.CDHeapSortSrc.T7))
        (ptrofsOfInt .Signed (Wrd.repr 32 (((2 * rtn + 1 : Nat) : Int) + 1)))))) =
      some (.Vint (Wrd.repr 32 (cur[2 * rtn + 2]'(by omega)))) := by
    intro h2
    rw [hcidx h2]
    have h := arrayAt_loadv_sz hA₃ (by rw [hclen]; exact hbnd)
      (ce := (globalenvC p).genvCenv) (i := (((2 * rtn + 2 : Nat) : Int)))
      (by omega) (by omega) (by simp only [Int.toNat_natCast]; omega)
    simp only [Int.toNat_natCast] at h
    exact h
  apply wp_seqand_at (b := decide ((2 * rtn + 2 : Nat) < bnd)) rfl
  csp_side
  csp_norm
  · csp_int
    rw [show (((2 * rtn + 1 : Nat) : Int) + 1) = (((2 * rtn + 2 : Nat) : Int)) by omega]
    rw [show (SafeCompCert.Testing.CDHeapSortSrc.T7) =
      CType.Tint Intsize.I32 Signedness.Signed noattr from rfl,
      boolVal_ofBool]
    have hdec : decide ((((2 * rtn + 2 : Nat) : Int)) < (bnd : Int)) =
        decide (2 * rtn + 2 < bnd) := by
      rw [decide_eq_decide]
      constructor <;> intro h <;> omega
    rw [hdec]
  by_cases h2lt : (2 * rtn + 2 : Nat) < bnd
  · simp only [h2lt, decide_true, ↓reduceIte]
    apply wp_paren_at rfl
    csp_side
    csp_norm
    · csp_eval
      rw [hload_r h2lt]
    · csp_eval
    · csp_eval
    have hsr_c := hA₃.int (by omega : 2 * rtn + 1 < cur.length)
    have hsr_r := hA₃.int (by omega : 2 * rtn + 2 < cur.length)
    refine wp_val_if (b := decide (cur[2 * rtn + 1]'(by omega) < (cur[2 * rtn + 2]'(by omega))))
      (by try simp only [castIntInt_I32]; csp_int; rw [show (SafeCompCert.Testing.CDHeapSortSrc.T7) = CType.Tint Intsize.I32 Signedness.Signed noattr from rfl, boolVal_ofBool]; congr 1; exact cmp_repr32 hsr_r hsr_c _) ?_ ?_
    · intro hgt
      simp only [decide_eq_true_eq] at hgt
      have hgtD : cur.getD (2 * rtn + 1) 0 < cur.getD (2 * rtn + 2) 0 := by
        rw [getD_eq_getElem (by omega : 2 * rtn + 1 < cur.length) 0,
          getD_eq_getElem (by omega : 2 * rtn + 2 < cur.length) 0]
        exact hgt
      csp_steps
      csp_set'
      intro m₄ hL₄ hs₄
      try simp only [castIntInt_I32, loadResult_int32] at hL₄
      csp_int at hL₄
      rw [hidx_c] at hL₄ hs₄
      have hL₄' : Loc (globalenvC p) fn_sift_down e m (ArrFP bb oo l.length) m₄
          [some (.Vptr bb oo), some (.Vint (Wrd.repr 32 (rtn : Int))),
            some (.Vint (Wrd.repr 32 (bnd : Int))),
            some (.Vint (Wrd.repr 32 ((2 * rtn + 2 : Nat) : Int)))] := hL₄
      have hA₄ : ArrayAt m₄ bb (Ptrofs.unsigned oo) cur := by
        apply arrayAt_store_other hA₃ hs₄ (by bomega)
        bomega
      have hpk₄ : PermsGe (fun _ _ => True) m m₄ := pk_store hpk₃ hs₄
      clear hL₄ hL₃'

      have hcv2 : ∀ mc, ArrayAt mc bb (Ptrofs.unsigned oo) cur →
          Loc (globalenvC p) fn_sift_down e m (ArrFP bb oo l.length) mc
              [some (.Vptr bb oo), some (.Vint (Wrd.repr 32 (rtn : Int))),
                some (.Vint (Wrd.repr 32 (bnd : Int))),
                some (.Vint (Wrd.repr 32 ((2 * rtn + 2 : Nat) : Int)))] →
          PermsGe (fun _ _ => True) m mc →
          Wp (AnyClient.Ctx.ofClient S hS p hp) (siftSpec.Post ⟨bb, oo, l, rt0, bnd⟩
              [.Vptr bb oo, .Vint (Wrd.repr 32 (rt0 : Int)),
                .Vint (Wrd.repr 32 (bnd : Int))] m) n E0
            (.State fn_sift_down
              (Statement.Sifthenelse (Expr.Ebinop BinaryOperation.Ogt
                (Expr.Evalof (Expr.Ederef (Expr.Ebinop BinaryOperation.Oadd
                  (Expr.Evalof (Expr.Evar 74 SafeCompCert.Testing.CDHeapSortSrc.T14)
                    SafeCompCert.Testing.CDHeapSortSrc.T14)
                  (Expr.Evalof (Expr.Evar 76 SafeCompCert.Testing.CDHeapSortSrc.T7)
                    SafeCompCert.Testing.CDHeapSortSrc.T7)
                  SafeCompCert.Testing.CDHeapSortSrc.T14)
                  SafeCompCert.Testing.CDHeapSortSrc.T7)
                  SafeCompCert.Testing.CDHeapSortSrc.T7)
                (Expr.Evalof (Expr.Ederef (Expr.Ebinop BinaryOperation.Oadd
                  (Expr.Evalof (Expr.Evar 74 SafeCompCert.Testing.CDHeapSortSrc.T14)
                    SafeCompCert.Testing.CDHeapSortSrc.T14)
                  (Expr.Evalof (Expr.Evar 5979 SafeCompCert.Testing.CDHeapSortSrc.T7)
                    SafeCompCert.Testing.CDHeapSortSrc.T7)
                  SafeCompCert.Testing.CDHeapSortSrc.T14)
                  SafeCompCert.Testing.CDHeapSortSrc.T7)
                  SafeCompCert.Testing.CDHeapSortSrc.T7)
                SafeCompCert.Testing.CDHeapSortSrc.T7)
              (Statement.Ssequence
                (Statement.Sdo (Expr.Ecall
                  (Expr.Evalof (Expr.Evar 23373852
                    SafeCompCert.Testing.CDHeapSortSrc.T15)
                    SafeCompCert.Testing.CDHeapSortSrc.T15)
                  (Exprlist.Econs
                    (Expr.Evalof (Expr.Evar 74 SafeCompCert.Testing.CDHeapSortSrc.T14)
                      SafeCompCert.Testing.CDHeapSortSrc.T14)
                    (Exprlist.Econs
                      (Expr.Evalof (Expr.Evar 5979 SafeCompCert.Testing.CDHeapSortSrc.T7)
                        SafeCompCert.Testing.CDHeapSortSrc.T7)
                      (Exprlist.Econs
                        (Expr.Evalof (Expr.Evar 76 SafeCompCert.Testing.CDHeapSortSrc.T7)
                          SafeCompCert.Testing.CDHeapSortSrc.T7)
                        Exprlist.Enil)))
                  SafeCompCert.Testing.CDHeapSortSrc.T0))
                (Statement.Sdo (Expr.Eassign (Expr.Evar 5979
                  SafeCompCert.Testing.CDHeapSortSrc.T7)
                  (Expr.Evalof (Expr.Evar 76 SafeCompCert.Testing.CDHeapSortSrc.T7)
                    SafeCompCert.Testing.CDHeapSortSrc.T7)
                  SafeCompCert.Testing.CDHeapSortSrc.T7)))
              (Statement.Sreturn none))
            (.Kwhile2 siftCond siftBody .Kstop) e mc) := by
        intro mc hAc hLc hpkc
        have hc_eq : (2 * rtn + 2 : Nat) = 2 * rtn + 2 ∨ (2 * rtn + 2 : Nat) = 2 * rtn + 1 := Or.inl rfl
        have hclen' : cur.length = l.length := hclen
        have hother2 : ∀ d : Nat, (d = 2 * rtn + 1 ∨ d = 2 * rtn + 2) → d < bnd →
            cur.getD d 0 ≤ cur.getD (2 * rtn + 2) 0 := by
          intro d hd _
          rcases hd with rfl | rfl
          · exact Int.le_of_lt hgtD
          · exact Int.le_refl _
        have hload_c2 : Mem.loadv .Mint32 mc (.Vptr bb (Ptrofs.add oo
            (Ptrofs.mul (Ptrofs.repr (sizeof (globalenvC p).genvCenv
              SafeCompCert.Testing.CDHeapSortSrc.T7))
              (ptrofsOfInt .Signed (Wrd.repr 32 (((2 * rtn + 2 : Nat) : Int))))))) =
            some (.Vint (Wrd.repr 32 (cur[2 * rtn + 2]'(by omega)))) := by
          have h := arrayAt_loadv_sz hAc (by rw [hclen']; exact hbnd)
            (ce := (globalenvC p).genvCenv) (i := (((2 * rtn + 2 : Nat) : Int)))
            (by omega) (by omega) (by simp only [Int.toNat_natCast]; omega)
          simp only [Int.toNat_natCast] at h
          exact h
        have hload_rt : Mem.loadv .Mint32 mc (.Vptr bb (Ptrofs.add oo
            (Ptrofs.mul (Ptrofs.repr (sizeof (globalenvC p).genvCenv
              SafeCompCert.Testing.CDHeapSortSrc.T7))
              (ptrofsOfInt .Signed (Wrd.repr 32 (rtn : Int)))))) =
            some (.Vint (Wrd.repr 32 (cur[rtn]'(by omega)))) := by
          have h := arrayAt_loadv_sz hAc (by rw [hclen']; exact hbnd)
            (ce := (globalenvC p).genvCenv) (i := (rtn : Int))
            (by omega) (by omega) (by simp only [Int.toNat_natCast]; omega)
          simp only [Int.toNat_natCast] at h
          exact h
        csp_steps
        csp_simple
        csp_norm
        have hsr_rt := hAc.int (by omega : rtn < cur.length)
        have hsr_c2 := hAc.int (by omega : 2 * rtn + 2 < cur.length)
        refine wp_val_if (b := decide (cur[rtn]'(by omega) < (cur[2 * rtn + 2]'(by omega)))) (by csp_int; rw [show (SafeCompCert.Testing.CDHeapSortSrc.T7) = CType.Tint Intsize.I32 Signedness.Signed noattr from rfl, boolVal_ofBool]) ?_ ?_
        · intro hgt2
          simp only [decide_eq_true_eq] at hgt2
          have hle2 : cur.getD rtn 0 ≤ cur.getD (2 * rtn + 2) 0 := by
            rw [getD_eq_getElem (by omega : rtn < cur.length) 0,
              getD_eq_getElem (by omega : 2 * rtn + 2 < cur.length) 0]
            exact Int.le_of_lt hgt2
          have hnotin2 : ∀ (nn : Nat) (i : Nat), i < (decls fn_sift_down).length → ∀ o,
              ¬ ArrFP bb oo nn (m.nextblock + i) o := by
            intro nn i _ o hfp
            dsimp only [ArrFP, locRange] at hfp
            obtain ⟨hbx, h1, h2⟩ := hfp
            bomega
          csp_steps
          csp_call (swap_ok_lib S hS hp)
          refine ⟨⟨bb, oo, cur, rtn, 2 * rtn + 2⟩,
            ⟨rfl, hAc, by rw [hclen']; exact hbnd,
              by show rtn < cur.length; omega,
              by show 2 * rtn + 2 < cur.length; omega,
              by show cur.length ≤ 2147483647; omega⟩, ?_⟩
          rintro t₂ v₂ msw ⟨rfl, rfl, hAsw, hmodsw, hpksw⟩ -
          rw [hclen'] at hmodsw
          have hLsw : Loc (globalenvC p) fn_sift_down e m (ArrFP bb oo l.length) msw
              [some (.Vptr bb oo), some (.Vint (Wrd.repr 32 (rtn : Int))),
                some (.Vint (Wrd.repr 32 (bnd : Int))),
                some (.Vint (Wrd.repr 32 ((2 * rtn + 2 : Nat) : Int)))] :=
            (loc_modifies hLc hmodsw.unchanged (hnotin2 l.length)).mono
              fun b o h => h.elim id id
          have hpksw' : PermsGe (fun _ _ => True) m msw :=
            hLc.pk_call hpkc hmodsw.unchanged (hpksw.mono fun _ _ _ => trivial)
          have hclen2 : (SafeCompCert.Testing.CDSortsSpec.swapList cur rtn
              (2 * rtn + 2)).length = l.length := by rw [length_swapList]; omega
          have hperm2 : (SafeCompCert.Testing.CDSortsSpec.swapList cur rtn
              (2 * rtn + 2)).Perm l :=
            (perm_swapList (by omega : rtn < cur.length)
              (by omega : 2 * rtn + 2 < cur.length)).trans hperm
          have ⟨hExc2, hrest, hagsw, hpermsw, hlensw⟩ :=
            sift_swap_step hExc (Or.inr rfl) h2lt hother2 hle2
              (by omega : rtn < cur.length) (by omega : 2 * rtn + 2 < cur.length)
          have hOff2 : Off (SafeCompCert.Testing.CDSortsSpec.swapList cur rtn
              (2 * rtn + 2)) bnd rt0 (2 * rtn + 2) :=
            sift_off_pres hsub hExc hOff (Or.inr rfl) hother2 hle2 h2lt
              (fun i hi0 hanc hine k hk hb2 => hmaxI i hi0 hanc hine k hk hb2)
              (by omega : rtn < cur.length) (by omega : 2 * rtn + 2 < cur.length)
          have hmax2 : HMax (SafeCompCert.Testing.CDSortsSpec.swapList cur rtn
              (2 * rtn + 2)) bnd rt0 (2 * rtn + 2) :=
            sift_hmax_pres hExc hmaxI hsub (Or.inr rfl) hother2 hle2
              (by omega : rtn < cur.length) (by omega : 2 * rtn + 2 < cur.length)
              (fun x k hk hb2 hx => heapAt_getD_le_root hx hk hb2)
              (fun x hx => heapExc_child_heapAt hExc hx)
          have hsub2 : InSub rt0 (2 * rtn + 2) := inSub_trans hsub (inSub_of_child (Or.inr rfl))
          have hag2 : ∀ k : Nat, ¬ (InSub rt0 k ∧ k < bnd) →
              (SafeCompCert.Testing.CDSortsSpec.swapList cur rtn (2 * rtn + 2)).getD k 0 =
                l.getD k 0 := by
            intro k hk
            exact (agree_off_sub_mono hsub (sift_swap_agree_off_sub (Or.inr rfl) h2lt) k hk).trans
              (hag k hk)
          csp_steps
          csp_set'
          intro m₅ hL₅ hs₅
          try simp only [castIntInt_I32, loadResult_int32] at hL₅
          rw [hidx_rt] at hL₅ hs₅
          have hneb1 : bb ≠ m.nextblock + 1 := by bomega
          have hA₅ : ArrayAt m₅ bb (Ptrofs.unsigned oo)
              (SafeCompCert.Testing.CDSortsSpec.swapList cur rtn (2 * rtn + 2)) := by
            apply arrayAt_store_other hAsw hs₅ (by bomega)
            bomega
          have hpk₅ : PermsGe (fun _ _ => True) m m₅ := pk_store hpksw' hs₅
          have hL₅' : Loc (globalenvC p) fn_sift_down e m (ArrFP bb oo l.length) m₅
              [some (.Vptr bb oo), some (.Vint (Wrd.repr 32 ((2 * rtn + 2 : Nat) : Int))),
                some (.Vint (Wrd.repr 32 (bnd : Int))), none] := (hL₅.forget 3).mono (fun _ _ h => h)
          csp_steps
          exact ih E0 m₅ ⟨rfl, _, 2 * rtn + 2, hclen2, hperm2, hA₅, hsub2, h2lt, hExc2,
            hOff2, hmax2, hag2, hpk₅, hL₅'⟩
        · intro hge2
          simp only [decide_eq_false_iff_not] at hge2
          have hle2' : cur.getD (2 * rtn + 2) 0 ≤ cur.getD rtn 0 := by
            rw [getD_eq_getElem (by omega : 2 * rtn + 2 < cur.length) 0,
              getD_eq_getElem (by omega : rtn < cur.length) 0]
            omega
          have hHeap : HeapAt cur bnd rtn :=
            sift_finish_le hExc (Or.inr rfl) hother2 hle2'
          have hHeap0 : HeapAt cur bnd rt0 := sift_heapAt_rt0 hHeap hOff hmaxI
          obtain ⟨_, _, hent⟩ := hLc.ent
          obtain ⟨m', hfree, hun⟩ := frame_free hent hLc.frame
          apply wp_det (det_return_none hfree)
          have hk : ∀ (c : Expr) (s : Statement),
              callCont (.Kwhile2 c s .Kstop) = .Kstop := fun c s => rfl
          rw [hk]
          exact wp_kret (sift_post_wrap
            (sift_exit_cell hbv (Nat.lt_of_lt_of_le hbv hLc.fr.nextblock) hAc hun)
            hperm hHeap0 hag (frw_close hLc.fr hun)
            (hLc.pk_ret hpkc hun))
      repeat (first | exact hcv2 m₄ hA₄ hL₄' hpk₄ | csp_step)
    · intro hge
      simp only [decide_eq_false_iff_not] at hge
      have hleD : cur.getD (2 * rtn + 2) 0 ≤ cur.getD (2 * rtn + 1) 0 := by
        rw [getD_eq_getElem (by omega : 2 * rtn + 2 < cur.length) 0,
          getD_eq_getElem (by omega : 2 * rtn + 1 < cur.length) 0]
        omega

      have hcv1 : ∀ mc, ArrayAt mc bb (Ptrofs.unsigned oo) cur →
          Loc (globalenvC p) fn_sift_down e m (ArrFP bb oo l.length) mc
              [some (.Vptr bb oo), some (.Vint (Wrd.repr 32 (rtn : Int))),
                some (.Vint (Wrd.repr 32 (bnd : Int))),
                some (.Vint (Wrd.repr 32 ((2 * rtn + 1 : Nat) : Int)))] →
          PermsGe (fun _ _ => True) m mc →
          ∀ (cv : Nat), cv = 2 * rtn + 1 → Wp (AnyClient.Ctx.ofClient S hS p hp)
            (siftSpec.Post ⟨bb, oo, l, rt0, bnd⟩
              [.Vptr bb oo, .Vint (Wrd.repr 32 (rt0 : Int)),
                .Vint (Wrd.repr 32 (bnd : Int))] m) n E0
            (.State fn_sift_down
              (Statement.Sifthenelse (Expr.Ebinop BinaryOperation.Ogt
                (Expr.Evalof (Expr.Ederef (Expr.Ebinop BinaryOperation.Oadd
                  (Expr.Evalof (Expr.Evar 74 SafeCompCert.Testing.CDHeapSortSrc.T14)
                    SafeCompCert.Testing.CDHeapSortSrc.T14)
                  (Expr.Evalof (Expr.Evar 76 SafeCompCert.Testing.CDHeapSortSrc.T7)
                    SafeCompCert.Testing.CDHeapSortSrc.T7)
                  SafeCompCert.Testing.CDHeapSortSrc.T14)
                  SafeCompCert.Testing.CDHeapSortSrc.T7)
                  SafeCompCert.Testing.CDHeapSortSrc.T7)
                (Expr.Evalof (Expr.Ederef (Expr.Ebinop BinaryOperation.Oadd
                  (Expr.Evalof (Expr.Evar 74 SafeCompCert.Testing.CDHeapSortSrc.T14)
                    SafeCompCert.Testing.CDHeapSortSrc.T14)
                  (Expr.Evalof (Expr.Evar 5979 SafeCompCert.Testing.CDHeapSortSrc.T7)
                    SafeCompCert.Testing.CDHeapSortSrc.T7)
                  SafeCompCert.Testing.CDHeapSortSrc.T14)
                  SafeCompCert.Testing.CDHeapSortSrc.T7)
                  SafeCompCert.Testing.CDHeapSortSrc.T7)
                SafeCompCert.Testing.CDHeapSortSrc.T7)
              (Statement.Ssequence
                (Statement.Sdo (Expr.Ecall
                  (Expr.Evalof (Expr.Evar 23373852
                    SafeCompCert.Testing.CDHeapSortSrc.T15)
                    SafeCompCert.Testing.CDHeapSortSrc.T15)
                  (Exprlist.Econs
                    (Expr.Evalof (Expr.Evar 74 SafeCompCert.Testing.CDHeapSortSrc.T14)
                      SafeCompCert.Testing.CDHeapSortSrc.T14)
                    (Exprlist.Econs
                      (Expr.Evalof (Expr.Evar 5979 SafeCompCert.Testing.CDHeapSortSrc.T7)
                        SafeCompCert.Testing.CDHeapSortSrc.T7)
                      (Exprlist.Econs
                        (Expr.Evalof (Expr.Evar 76 SafeCompCert.Testing.CDHeapSortSrc.T7)
                          SafeCompCert.Testing.CDHeapSortSrc.T7)
                        Exprlist.Enil)))
                  SafeCompCert.Testing.CDHeapSortSrc.T0))
                (Statement.Sdo (Expr.Eassign (Expr.Evar 5979
                  SafeCompCert.Testing.CDHeapSortSrc.T7)
                  (Expr.Evalof (Expr.Evar 76 SafeCompCert.Testing.CDHeapSortSrc.T7)
                    SafeCompCert.Testing.CDHeapSortSrc.T7)
                  SafeCompCert.Testing.CDHeapSortSrc.T7)))
              (Statement.Sreturn none))
            (.Kwhile2
              (Expr.Ebinop BinaryOperation.Olt (Expr.Ebinop BinaryOperation.Oadd
                (Expr.Ebinop BinaryOperation.Omul (Expr.Eval (Val.Vint (Wrd.repr 32 2))
                  SafeCompCert.Testing.CDHeapSortSrc.T7)
                  (Expr.Evalof (Expr.Evar 5979 SafeCompCert.Testing.CDHeapSortSrc.T7)
                    SafeCompCert.Testing.CDHeapSortSrc.T7)
                  SafeCompCert.Testing.CDHeapSortSrc.T7)
                (Expr.Eval (Val.Vint (Wrd.repr 32 1))
                  SafeCompCert.Testing.CDHeapSortSrc.T7)
                SafeCompCert.Testing.CDHeapSortSrc.T7)
              (Expr.Evalof (Expr.Evar 316875 SafeCompCert.Testing.CDHeapSortSrc.T7)
                SafeCompCert.Testing.CDHeapSortSrc.T7)
              SafeCompCert.Testing.CDHeapSortSrc.T7)
              siftBody .Kstop) e mc) := by
        intro mc hAc hLc hpkc cv hcv
        subst hcv
        have hother1 : ∀ d : Nat, (d = 2 * rtn + 1 ∨ d = 2 * rtn + 2) → d < bnd →
            cur.getD d 0 ≤ cur.getD (2 * rtn + 1) 0 := by
          intro d hd hb
          rcases hd with rfl | rfl
          · exact Int.le_refl _
          · have hb2 : 2 * rtn + 2 < bnd := hb
            exact hleD
        have hload_c1 : Mem.loadv .Mint32 mc (.Vptr bb (Ptrofs.add oo
            (Ptrofs.mul (Ptrofs.repr (sizeof (globalenvC p).genvCenv
              SafeCompCert.Testing.CDHeapSortSrc.T7))
              (ptrofsOfInt .Signed (Wrd.repr 32 (((2 * rtn + 1 : Nat) : Int))))))) =
            some (.Vint (Wrd.repr 32 (cur[2 * rtn + 1]'(by omega)))) := by
          have h := arrayAt_loadv_sz hAc (by rw [hclen]; exact hbnd)
            (ce := (globalenvC p).genvCenv) (i := (((2 * rtn + 1 : Nat) : Int)))
            (by omega) (by omega) (by simp only [Int.toNat_natCast]; omega)
          simp only [Int.toNat_natCast] at h
          exact h
        have hload_rt : Mem.loadv .Mint32 mc (.Vptr bb (Ptrofs.add oo
            (Ptrofs.mul (Ptrofs.repr (sizeof (globalenvC p).genvCenv
              SafeCompCert.Testing.CDHeapSortSrc.T7))
              (ptrofsOfInt .Signed (Wrd.repr 32 (rtn : Int)))))) =
            some (.Vint (Wrd.repr 32 (cur[rtn]'(by omega)))) := by
          have h := arrayAt_loadv_sz hAc (by rw [hclen]; exact hbnd)
            (ce := (globalenvC p).genvCenv) (i := (rtn : Int))
            (by omega) (by omega) (by simp only [Int.toNat_natCast]; omega)
          simp only [Int.toNat_natCast] at h
          exact h
        csp_steps
        csp_simple
        csp_norm
        have hsr_rt := hAc.int (by omega : rtn < cur.length)
        have hsr_c1 := hAc.int (by omega : 2 * rtn + 1 < cur.length)
        refine wp_val_if (b := decide (cur[rtn]'(by omega) < (cur[2 * rtn + 1]'(by omega)))) (by csp_int; rw [show (SafeCompCert.Testing.CDHeapSortSrc.T7) = CType.Tint Intsize.I32 Signedness.Signed noattr from rfl, boolVal_ofBool]) ?_ ?_
        · intro hgt1
          simp only [decide_eq_true_eq] at hgt1
          have hle1 : cur.getD rtn 0 ≤ cur.getD (2 * rtn + 1) 0 := by
            rw [getD_eq_getElem (by omega : rtn < cur.length) 0,
              getD_eq_getElem (by omega : 2 * rtn + 1 < cur.length) 0]
            exact Int.le_of_lt hgt1
          have hnotin1 : ∀ (nn : Nat) (i : Nat), i < (decls fn_sift_down).length → ∀ o,
              ¬ ArrFP bb oo nn (m.nextblock + i) o := by
            intro nn i _ o hfp
            dsimp only [ArrFP, locRange] at hfp
            obtain ⟨hbx, h1, h2⟩ := hfp
            bomega
          csp_steps
          csp_call (swap_ok_lib S hS hp)
          refine ⟨⟨bb, oo, cur, rtn, 2 * rtn + 1⟩,
            ⟨rfl, hAc, by rw [hclen]; exact hbnd,
              by show rtn < cur.length; omega,
              by show 2 * rtn + 1 < cur.length; omega,
              by show cur.length ≤ 2147483647; omega⟩, ?_⟩
          rintro t₂ v₂ msw ⟨rfl, rfl, hAsw, hmodsw, hpksw⟩ -
          rw [hclen] at hmodsw
          have hLsw : Loc (globalenvC p) fn_sift_down e m (ArrFP bb oo l.length) msw
              [some (.Vptr bb oo), some (.Vint (Wrd.repr 32 (rtn : Int))),
                some (.Vint (Wrd.repr 32 (bnd : Int))),
                some (.Vint (Wrd.repr 32 ((2 * rtn + 1 : Nat) : Int)))] :=
            (loc_modifies hLc hmodsw.unchanged (hnotin1 l.length)).mono
              fun b o h => h.elim id id
          have hpksw' : PermsGe (fun _ _ => True) m msw :=
            hLc.pk_call hpkc hmodsw.unchanged (hpksw.mono fun _ _ _ => trivial)
          have hclen1 : (SafeCompCert.Testing.CDSortsSpec.swapList cur rtn
              (2 * rtn + 1)).length = l.length := by rw [length_swapList]; omega
          have hperm1 : (SafeCompCert.Testing.CDSortsSpec.swapList cur rtn
              (2 * rtn + 1)).Perm l :=
            (perm_swapList (by omega : rtn < cur.length)
              (by omega : 2 * rtn + 1 < cur.length)).trans hperm
          have ⟨hExc1, hrest, hagsw, hpermsw, hlensw⟩ :=
            sift_swap_step hExc (Or.inl rfl) hlt' hother1 hle1
              (by omega : rtn < cur.length) (by omega : 2 * rtn + 1 < cur.length)
          have hOff1 : Off (SafeCompCert.Testing.CDSortsSpec.swapList cur rtn
              (2 * rtn + 1)) bnd rt0 (2 * rtn + 1) :=
            sift_off_pres hsub hExc hOff (Or.inl rfl) hother1 hle1 hlt'
              (fun i hi0 hanc hine k hk hb2 => hmaxI i hi0 hanc hine k hk hb2)
              (by omega : rtn < cur.length) (by omega : 2 * rtn + 1 < cur.length)
          have hmax1 : HMax (SafeCompCert.Testing.CDSortsSpec.swapList cur rtn
              (2 * rtn + 1)) bnd rt0 (2 * rtn + 1) :=
            sift_hmax_pres hExc hmaxI hsub (Or.inl rfl) hother1 hle1
              (by omega : rtn < cur.length) (by omega : 2 * rtn + 1 < cur.length)
              (fun x k hk hb2 hx => heapAt_getD_le_root hx hk hb2)
              (fun x hx => heapExc_child_heapAt hExc hx)
          have hsub1 : InSub rt0 (2 * rtn + 1) := inSub_trans hsub (inSub_of_child (Or.inl rfl))
          have hag1 : ∀ k : Nat, ¬ (InSub rt0 k ∧ k < bnd) →
              (SafeCompCert.Testing.CDSortsSpec.swapList cur rtn (2 * rtn + 1)).getD k 0 =
                l.getD k 0 := by
            intro k hk
            exact (agree_off_sub_mono hsub (sift_swap_agree_off_sub (Or.inl rfl) hlt') k hk).trans
              (hag k hk)
          csp_steps
          csp_set'
          intro m₅ hL₅ hs₅
          try simp only [castIntInt_I32, loadResult_int32] at hL₅
          rw [hidx_rt] at hL₅ hs₅
          have hneb1 : bb ≠ m.nextblock + 1 := by bomega
          have hA₅ : ArrayAt m₅ bb (Ptrofs.unsigned oo)
              (SafeCompCert.Testing.CDSortsSpec.swapList cur rtn (2 * rtn + 1)) := by
            apply arrayAt_store_other hAsw hs₅ (by bomega)
            bomega
          have hpk₅ : PermsGe (fun _ _ => True) m m₅ := pk_store hpksw' hs₅
          have hL₅' : Loc (globalenvC p) fn_sift_down e m (ArrFP bb oo l.length) m₅
              [some (.Vptr bb oo), some (.Vint (Wrd.repr 32 ((2 * rtn + 1 : Nat) : Int))),
                some (.Vint (Wrd.repr 32 (bnd : Int))), none] := (hL₅.forget 3).mono (fun _ _ h => h)
          csp_steps
          exact ih E0 m₅ ⟨rfl, _, 2 * rtn + 1, hclen1, hperm1, hA₅, hsub1, hlt', hExc1,
            hOff1, hmax1, hag1, hpk₅, hL₅'⟩
        · intro hge1
          simp only [decide_eq_false_iff_not] at hge1
          have hle1' : cur.getD (2 * rtn + 1) 0 ≤ cur.getD rtn 0 := by
            rw [getD_eq_getElem (by omega : 2 * rtn + 1 < cur.length) 0,
              getD_eq_getElem (by omega : rtn < cur.length) 0]
            omega
          have hHeap : HeapAt cur bnd rtn :=
            sift_finish_le hExc (Or.inl rfl) hother1 hle1'
          have hHeap0 : HeapAt cur bnd rt0 := sift_heapAt_rt0 hHeap hOff hmaxI
          obtain ⟨_, _, hent⟩ := hLc.ent
          obtain ⟨m', hfree, hun⟩ := frame_free hent hLc.frame
          apply wp_det (det_return_none hfree)
          have hk : ∀ (c : Expr) (s : Statement),
              callCont (.Kwhile2 c s .Kstop) = .Kstop := fun c s => rfl
          rw [hk]
          exact wp_kret (sift_post_wrap
            (sift_exit_cell hbv (Nat.lt_of_lt_of_le hbv hLc.fr.nextblock) hAc hun)
            hperm hHeap0 hag (frw_close hLc.fr hun)
            (hLc.pk_ret hpkc hun))
      repeat (first | exact hcv1 m₃ hA₃ hL₃' hpk₃ (2 * rtn + 1) rfl | csp_step)
  · simp only [h2lt, decide_false, ↓reduceIte]
    refine wp_val_if (b := false) rfl (fun h => absurd h (by decide)) ?_
    intro _
    csp_steps
    have hother1 : ∀ d : Nat, (d = 2 * rtn + 1 ∨ d = 2 * rtn + 2) → d < bnd →
        cur.getD d 0 ≤ cur.getD (2 * rtn + 1) 0 := by
      intro d hd hb
      rcases hd with rfl | rfl
      · exact Int.le_refl _
      · omega
    have hload_c1 : Mem.loadv .Mint32 m₃ (.Vptr bb (Ptrofs.add oo
        (Ptrofs.mul (Ptrofs.repr (sizeof (globalenvC p).genvCenv
          SafeCompCert.Testing.CDHeapSortSrc.T7))
          (ptrofsOfInt .Signed (Wrd.repr 32 (((2 * rtn + 1 : Nat) : Int))))))) =
        some (.Vint (Wrd.repr 32 (cur[2 * rtn + 1]'(by omega)))) := by
      have h := arrayAt_loadv_sz hA₃ (by rw [hclen]; exact hbnd)
        (ce := (globalenvC p).genvCenv) (i := (((2 * rtn + 1 : Nat) : Int)))
        (by omega) (by omega) (by simp only [Int.toNat_natCast]; omega)
      simp only [Int.toNat_natCast] at h
      exact h
    have hload_rt : Mem.loadv .Mint32 m₃ (.Vptr bb (Ptrofs.add oo
        (Ptrofs.mul (Ptrofs.repr (sizeof (globalenvC p).genvCenv
          SafeCompCert.Testing.CDHeapSortSrc.T7))
          (ptrofsOfInt .Signed (Wrd.repr 32 (rtn : Int)))))) =
        some (.Vint (Wrd.repr 32 (cur[rtn]'(by omega)))) := by
      have h := arrayAt_loadv_sz hA₃ (by rw [hclen]; exact hbnd)
        (ce := (globalenvC p).genvCenv) (i := (rtn : Int))
        (by omega) (by omega) (by simp only [Int.toNat_natCast]; omega)
      simp only [Int.toNat_natCast] at h
      exact h
    csp_simple
    csp_norm
    have hsr_rt := hA₃.int (by omega : rtn < cur.length)
    have hsr_c1 := hA₃.int (by omega : 2 * rtn + 1 < cur.length)
    refine wp_val_if (b := decide (cur[rtn]'(by omega) < (cur[2 * rtn + 1]'(by omega))))
      (by csp_int; rw [show (SafeCompCert.Testing.CDHeapSortSrc.T7) = CType.Tint Intsize.I32 Signedness.Signed noattr from rfl, boolVal_ofBool]) ?_ ?_
    · intro hgt1
      simp only [decide_eq_true_eq] at hgt1
      have hle1 : cur.getD rtn 0 ≤ cur.getD (2 * rtn + 1) 0 := by
        rw [getD_eq_getElem (by omega : rtn < cur.length) 0,
          getD_eq_getElem (by omega : 2 * rtn + 1 < cur.length) 0]
        exact Int.le_of_lt hgt1
      have hnotin1 : ∀ (nn : Nat) (i : Nat), i < (decls fn_sift_down).length → ∀ o,
          ¬ ArrFP bb oo nn (m.nextblock + i) o := by
        intro nn i _ o hfp
        dsimp only [ArrFP, locRange] at hfp
        obtain ⟨hbx, h1, h2⟩ := hfp
        bomega
      csp_steps
      csp_call (swap_ok_lib S hS hp)
      refine ⟨⟨bb, oo, cur, rtn, 2 * rtn + 1⟩,
        ⟨rfl, hA₃, by rw [hclen]; exact hbnd,
          by show rtn < cur.length; omega,
          by show 2 * rtn + 1 < cur.length; omega,
          by show cur.length ≤ 2147483647; omega⟩, ?_⟩
      rintro t₂ v₂ msw ⟨rfl, rfl, hAsw, hmodsw, hpksw⟩ -
      rw [hclen] at hmodsw
      have hLsw : Loc (globalenvC p) fn_sift_down e m (ArrFP bb oo l.length) msw
          [some (.Vptr bb oo), some (.Vint (Wrd.repr 32 (rtn : Int))),
            some (.Vint (Wrd.repr 32 (bnd : Int))),
            some (.Vint (Wrd.repr 32 ((2 * rtn + 1 : Nat) : Int)))] :=
        (loc_modifies hL₃' hmodsw.unchanged (hnotin1 l.length)).mono
          fun b o h => h.elim id id
      have hpksw' : PermsGe (fun _ _ => True) m msw :=
        hL₃'.pk_call hpk₃ hmodsw.unchanged (hpksw.mono fun _ _ _ => trivial)
      have hclen1 : (SafeCompCert.Testing.CDSortsSpec.swapList cur rtn
          (2 * rtn + 1)).length = l.length := by rw [length_swapList]; omega
      have hperm1 : (SafeCompCert.Testing.CDSortsSpec.swapList cur rtn
          (2 * rtn + 1)).Perm l :=
        (perm_swapList (by omega : rtn < cur.length)
          (by omega : 2 * rtn + 1 < cur.length)).trans hperm
      have ⟨hExc1, hrest, hagsw, hpermsw, hlensw⟩ :=
        sift_swap_step hExc (Or.inl rfl) hlt' hother1 hle1
          (by omega : rtn < cur.length) (by omega : 2 * rtn + 1 < cur.length)
      have hOff1 : Off (SafeCompCert.Testing.CDSortsSpec.swapList cur rtn
          (2 * rtn + 1)) bnd rt0 (2 * rtn + 1) :=
        sift_off_pres hsub hExc hOff (Or.inl rfl) hother1 hle1 hlt'
          (fun i hi0 hanc hine k hk hb2 => hmaxI i hi0 hanc hine k hk hb2)
          (by omega : rtn < cur.length) (by omega : 2 * rtn + 1 < cur.length)
      have hmax1 : HMax (SafeCompCert.Testing.CDSortsSpec.swapList cur rtn
          (2 * rtn + 1)) bnd rt0 (2 * rtn + 1) :=
        sift_hmax_pres hExc hmaxI hsub (Or.inl rfl) hother1 hle1
          (by omega : rtn < cur.length) (by omega : 2 * rtn + 1 < cur.length)
          (fun x k hk hb2 hx => heapAt_getD_le_root hx hk hb2)
          (fun x hx => heapExc_child_heapAt hExc hx)
      have hsub1 : InSub rt0 (2 * rtn + 1) := inSub_trans hsub (inSub_of_child (Or.inl rfl))
      have hag1 : ∀ k : Nat, ¬ (InSub rt0 k ∧ k < bnd) →
          (SafeCompCert.Testing.CDSortsSpec.swapList cur rtn (2 * rtn + 1)).getD k 0 =
            l.getD k 0 := by
        intro k hk
        exact (agree_off_sub_mono hsub (sift_swap_agree_off_sub (Or.inl rfl) hlt') k hk).trans
          (hag k hk)
      csp_steps
      csp_set'
      intro m₅ hL₅ hs₅
      try simp only [castIntInt_I32, loadResult_int32] at hL₅
      rw [hidx_rt] at hL₅ hs₅
      have hneb1 : bb ≠ m.nextblock + 1 := by bomega
      have hA₅ : ArrayAt m₅ bb (Ptrofs.unsigned oo)
          (SafeCompCert.Testing.CDSortsSpec.swapList cur rtn (2 * rtn + 1)) := by
        apply arrayAt_store_other hAsw hs₅ (by bomega)
        bomega
      have hpk₅ : PermsGe (fun _ _ => True) m m₅ := pk_store hpksw' hs₅
      have hL₅' : Loc (globalenvC p) fn_sift_down e m (ArrFP bb oo l.length) m₅
          [some (.Vptr bb oo), some (.Vint (Wrd.repr 32 ((2 * rtn + 1 : Nat) : Int))),
            some (.Vint (Wrd.repr 32 (bnd : Int))), none] := (hL₅.forget 3).mono (fun _ _ h => h)
      csp_steps
      exact ih E0 m₅ ⟨rfl, _, 2 * rtn + 1, hclen1, hperm1, hA₅, hsub1, hlt', hExc1,
        hOff1, hmax1, hag1, hpk₅, hL₅'⟩
    · intro hge1
      simp only [decide_eq_false_iff_not] at hge1
      have hle1' : cur.getD (2 * rtn + 1) 0 ≤ cur.getD rtn 0 := by
        rw [getD_eq_getElem (by omega : 2 * rtn + 1 < cur.length) 0,
          getD_eq_getElem (by omega : rtn < cur.length) 0]
        omega
      have hHeap : HeapAt cur bnd rtn :=
        sift_finish_le hExc (Or.inl rfl) hother1 hle1'
      have hHeap0 : HeapAt cur bnd rt0 := sift_heapAt_rt0 hHeap hOff hmaxI
      obtain ⟨_, _, hent⟩ := hL₃'.ent
      obtain ⟨m', hfree, hun⟩ := frame_free hent hL₃'.frame
      apply wp_det (det_return_none hfree)
      have hk : ∀ (c : Expr) (s : Statement),
          callCont (.Kwhile2 c s .Kstop) = .Kstop := fun c s => rfl
      rw [hk]
      exact wp_kret (sift_post_wrap
        (sift_exit_cell hbv (Nat.lt_of_lt_of_le hbv hL₃'.fr.nextblock) hA₃ hun)
        hperm hHeap0 hag (frw_close hL₃'.fr hun)
        (hL₃'.pk_ret hpk₃ hun))

theorem sift_down_ok_lib (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true)
    (h_swap : AnyClient.LibCallee p "swap" fdC_swap) :
    Transport.SpecOK S p fdC_sift_down (siftSpec.full (globalenvC p) fdC_sift_down) :=
  AnyClient.specOK_client (sift_down_body S hS hp h_swap)

end SafeCompCert.CsemDirect.Pilot.CDHeap
