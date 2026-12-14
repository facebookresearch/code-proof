import SafeCompCert.CsemDirect.FastLZ.CompFrame

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP
open SafeCompCert.FastLZ.RefComp
open SafeCompCert.FastLZRef (byteAt)

set_option maxRecDepth 100000

theorem comp_prologue {c : Ctx} {Q : Trace → Val → Mem → Prop}
    {N : Nat} {f : Function} (hf : CompFun f) {e : CEnv} {m₀ m : Mem}
    {args : List Val} {x : CompX} (P : CompFixed m₀ args x) {rest : Statement}
    (hL : Loc c.ge f e m₀ (fun _ _ => False) m
      (compCastVs (ptrAt x.bi x.oi 0) x.input.length (ptrAt x.bo x.oo 0)))
    (hcont : ∀ m, CInv x.input.length
        { ip := 2, out := [], pending := [byteAt x.input 0, byteAt x.input 1],
          htab := fun _ => 0 } →
      CompMem x m₀ (physical
        { ip := 2, out := [], pending := [byteAt x.input 0, byteAt x.input 1],
          htab := fun _ => 0 }) (fun _ => 0) m →
      Loc c.ge f e m₀ (compFp x 3) m
        (compVsAt x (x.input.length - 2) 2 3 2
          none none none none none none none none none) →
      WpA c Q N E0 (.State f rest .Kstop e m)) :
    WpA c Q N E0 (.State f (compPrologueSeq rest) .Kstop e m) := by
  have hf0 := hf
  rcases hf with rfl | rfl
  all_goals
    intro j hj
    have h13 := P.len13
    have hlen := P.hp.len_le_int
    have hnwo := P.hp.nowrap_out
    have hL := hL.mono (W' := compFp x 0) (fun _ _ h => h.elim)
    comp_stmt
    csp_steps
    csp_set'
    intro m hL hs
    comp_vs at hL
    csp_steps
    csp_set'
    intro m hL hs
    comp_vs at hL
    rw [show x.input.length - 12 - 1 = x.input.length - 13 by omega] at hL
    refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_seq ?_))
    change Wp c Q j E0 (.State _ htabInitStmt _ e m)
    refine triple_run (htabInit_triple (Qb := fun _ _ => False) (Qc := fun _ _ => False) hf0) rfl
      ⟨?_, fun _ _ h => h.elim, fun _ _ h => h.elim⟩ ⟨rfl, hL⟩
    intro t m ⟨ht, hL, hT⟩ i hi
    subst ht
    have hIn : NBytesIn m x.bi (Ptrofs.unsigned x.oi) x.input :=
      P.hp.input_in.loc hL P.bi_lt (fun _ _ _ hh => by
        obtain ⟨-, h3, h4⟩ := hh; omega)
    have hWr : WP.WritableBytes m x.bo (Ptrofs.unsigned x.oo) x.cap :=
      writable_loc P.hp.output_wr hL P.bo_lt (fun _ _ _ hh => by
        obtain ⟨-, h3, h4⟩ := hh; omega)
    have hM : CompMem x m₀ [] (fun _ => 0) m :=
      ⟨hIn, NBytesIn.nil, hWr, hT, pk_of_loc_range_empty hL (by omega)⟩
    have hcap : 3 ≤ x.cap := by have := P.hp.cap_ge; omega
    have hL := comp_loc_enlarge (L' := 3) hL (by omega)
    csp_steps
    csp_set'
    intro m hL hs
    have hM := hM.store_local P (by decide) hs
    comp_vs at hL
    csp_steps
    csp_store
    · rw [unsigned_ptrAt (by omega)]
      exact writableBytes_access hM.wr (by omega)
    intro m' hs
    rw [unsigned_ptrAt (by omega), byteVal_zeroExt (by omega) (by omega)] at hs
    simp only [show ((32 : Int) - 1).toNat = 31 from rfl] at hs
    have hM := hM.store_output P (i := 0) (by omega) hs
      (hM.out_in.store_snoc (by omega) P.bo_pos hs)
    have hL := comp_loc_store_inside P hL (by omega) hs
    csp_steps
    csp_incr'
    intro m hL hs
    have hM := hM.store_local P (by decide) hs
    comp_vs at hL
    csp_steps
    have hl := hM.load_input P (i := 0) (by omega)
    csp_store
    · rw [unsigned_ptrAt (by omega)]
      exact writableBytes_access hM.wr (by omega)
    intro m' hs
    rw [unsigned_ptrAt (by omega), byteVal_zeroExt (by omega)
      (by have := hM.input_in.byteAt_lt 0; omega)] at hs
    simp only [Int.toNat_natCast] at hs
    have hM := hM.store_output P (i := 1) (by omega) hs
      (hM.out_in.store_snoc (hM.input_in.byteAt_lt 0) P.bo_pos hs)
    have hL := comp_loc_store_inside P hL (by omega) hs
    csp_steps
    csp_incr'
    intro m hL hs
    have hM := hM.store_local P (by decide) hs
    comp_vs at hL
    csp_steps
    csp_incr'
    intro m hL hs
    have hM := hM.store_local P (by decide) hs
    comp_vs at hL
    csp_steps
    have hl := hM.load_input P (i := 1) (by omega)
    csp_store
    · rw [unsigned_ptrAt (by omega)]
      exact writableBytes_access hM.wr (by omega)
    intro m' hs
    rw [unsigned_ptrAt (by omega), byteVal_zeroExt (by omega)
      (by have := hM.input_in.byteAt_lt 1; omega)] at hs
    simp only [Int.toNat_natCast] at hs
    have hM := hM.store_output P (i := 2) (by omega) hs
      (hM.out_in.store_snoc (hM.input_in.byteAt_lt 1) P.bo_pos hs)
    have hL := comp_loc_store_inside P hL (by omega) hs
    csp_steps
    csp_incr'
    intro m hL hs
    have hM := hM.store_local P (by decide) hs
    comp_vs at hL
    csp_steps
    csp_incr'
    intro m hL hs
    have hM := hM.store_local P (by decide) hs
    comp_vs at hL
    have hL := hL.forget 8
    comp_vs at hL
    refine wp_det det_val_do (wp_det det_skip_seq ?_)
    exact hcont m (cInv_initial (by omega) hM.input_in.bytes) hM hL i (by omega)

end SafeCompCert.CsemDirect.FastLZ
