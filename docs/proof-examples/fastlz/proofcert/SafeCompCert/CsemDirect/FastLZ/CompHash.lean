import SafeCompCert.CsemDirect.FastLZ.CompFrame

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP
open SafeCompCert.FastLZRef (byteAt hashAt htabUpdate Htab)

set_option maxRecDepth 100000

theorem comp_hash {c : Ctx} {Q : Trace → Val → Mem → Prop} {k : Cont}
    {N : Nat} {f : Function} (hf : CompFun f) {e : CEnv} {m₀ m : Mem}
    {args : List Val} {x : CompX} (P : CompFixed m₀ args x)
    {bound i op copy L : Nat} {bs : List Nat} {t : Htab}
    {hval ref dist steps refByte ipByte len anchor xv : Option Val}
    (hi : i + 2 < x.input.length) (hM : CompMem x m₀ bs t m)
    (hL : Loc c.ge f e m₀ (compFp x L) m
      (compVsAt x bound i op copy hval ref dist steps refByte ipByte len anchor xv))
    (hcont : ∀ m, CompMem x m₀ bs t m →
      Loc c.ge f e m₀ (compFp x L) m
        (compVsAt x bound i op copy (compU (hashAt x.input i))
          ref dist steps refByte ipByte len anchor xv) →
      WpA c Q N E0 (.State f .Sskip k e m)) :
    WpA c Q N E0 (.State f compHashStmt k e m) := by
  rcases hf with rfl | rfl
  all_goals
    intro j hj
    comp_stmt
    csp_steps
    have hl0 := hM.load_input P (i := i) (by omega)
    have hl1 := hM.load_input P (i := i + 1) (by omega)
    have ha := hM.input_in.byteAt_lt i
    have hb := hM.input_in.byteAt_lt (i + 1)
    have hc := hM.input_in.byteAt_lt (i + 2)
    csp_set'
    intro m hL hs
    have hM := hM.store_local P (by decide) hs
    comp_vs at hL
    csp_steps
    have hl1 := hM.load_input P (i := i + 1) (by omega)
    have hl2 := hM.load_input P (i := i + 2) (by omega)
    csp_assignop'
    intro m hL hs
    have hM := hM.store_local P (by decide) hs
    comp_vs at hL
    csp_steps
    csp_assignop'
    intro m hL hs
    have hM := hM.store_local P (by decide) hs
    comp_vs at hL
    csp_steps
    exact hcont m hM hL j hj

theorem comp_match_boundary {c : Ctx} {Q : Trace → Val → Mem → Prop}
    {k : Cont} {N : Nat} {f : Function} (hf : CompFun f) {e : CEnv}
    {m₀ m : Mem} {args : List Val} {x : CompX}
    (P : CompFixed m₀ args x) {p L : Nat} {bs : List Nat} {t : Htab}
    {hval anchor : Option Val}
    (hp : p + 3 < x.input.length) (hLcap : L ≤ x.cap)
    (hfit : bs.length < L)
    (hM : CompMem x m₀ bs t m)
    (hL : Loc c.ge f e m₀ (compFp x L) m
      (compVsAt x (x.input.length - 2) p bs.length 0 hval
        none none none none none none anchor none))
    (hcont : ∀ m,
      CompMem x m₀ (bs ++ [31])
        (htabUpdate (htabUpdate t (hashAt x.input p) p)
          (hashAt x.input (p + 1)) (p + 1)) m →
      Loc c.ge f e m₀ (compFp x L) m
        (compVsAt x (x.input.length - 2) (p + 2) (bs.length + 1) 0
          none none none none none none none none none) →
      WpA c Q N E0 (.State f .Scontinue (.Kseq compLitSeq k) e m)) :
    WpA c Q N E0 (.State f compBoundarySeq k e m) := by
  have hf0 := hf
  rcases hf with rfl | rfl
  all_goals
    intro j hj
    have hnwo := P.hp.nowrap_out
    comp_stmt
    refine wp_det det_seq ?_
    change Wp c Q j E0 (.State _ compHashStmt _ e m)
    refine comp_hash hf0 P (by omega) hM hL ?_ j (Nat.le_refl j)
    intro m hM hL i hi
    csp_steps
    have hk := hashAt_lt_8192 x.input p
    csp_store
    · exact hM.tab.writable_at hk
    intro m' hs
    have hT := hM.tab.store hk (hL.local_pos 7) hs
    have hM := hM.store_table P hs hT
    have hL := hL.store_mem' hs rfl
    csp_steps
    csp_incr'
    intro m hL hs
    have hM := hM.store_local P (by decide) hs
    comp_vs at hL
    refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_seq ?_))
    change Wp c Q i E0 (.State _ compHashStmt _ e m)
    refine comp_hash hf0 P (by omega) hM hL ?_ i (Nat.le_refl i)
    intro m hM hL i hi
    csp_steps
    have hk := hashAt_lt_8192 x.input (p + 1)
    csp_store
    · exact hM.tab.writable_at hk
    intro m' hs
    have hT := hM.tab.store hk (hL.local_pos 7) hs
    have hM := hM.store_table P hs hT
    have hL := hL.store_mem' hs rfl
    csp_steps
    csp_incr'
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
    have hM := hM.store_output P (i := bs.length) (by omega) hs
      (hM.out_in.store_snoc (by omega) P.bo_pos hs)
    have hL := comp_loc_store_inside P hL hfit hs
    csp_steps
    csp_incr'
    intro m hL hs
    have hM := hM.store_local P (by decide) hs
    comp_vs at hL
    have hL := (hL.forget 8).forget 16
    comp_vs at hL
    refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_seq ?_))
    exact hcont m hM hL i (by omega)

end SafeCompCert.CsemDirect.FastLZ
