import SafeCompCert.CsemDirect.FastLZ.CompFrame

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP
open SafeCompCert.FastLZ.RefComp
open SafeCompCert.FastLZRef (Htab finalBytes finalWritten)

set_option maxRecDepth 100000

theorem comp_patch {c : Ctx} {Q : Trace → Val → Mem → Prop} {k : Cont}
    {N : Nat} {f : Function} (hf : CompFun f) {e : CEnv} {m₀ m : Mem}
    {args : List Val} {x : CompX} (P : CompFixed m₀ args x)
    {s : CompS} {bound ip L : Nat} {t : Htab}
    {hval ref dist steps refByte ipByte len anchor xv : Option Val}
    (hpend : s.pending.length < 32) (hLcap : L ≤ x.cap) (hfit : physLen s ≤ L)
    (hM : CompMem x m₀ (physical s) t m)
    (hL : Loc c.ge f e m₀ (compFp x L) m
      (compVsAt x bound ip (physLen s) s.pending.length hval ref dist steps
        refByte ipByte len anchor xv))
    (hcont : ∀ m, CompMem x m₀ (finalBytes s) t m →
      NBytesIn m x.bo (Ptrofs.unsigned x.oo) (finalWritten s) →
      Loc c.ge f e m₀ (compFp x L) m
        (compVsAt x bound ip (finalBytes s).length s.pending.length hval ref
          dist steps refByte ipByte len anchor xv) →
      WpA c Q N E0 (.State f .Sskip k e m)) :
    WpA c Q N E0 (.State f compPatchStmt k e m) := by
  rcases hf with rfl | rfl
  all_goals
    intro j hj
    have hnwo := P.hp.nowrap_out
    have hphysEq : physLen s = s.out.length + 1 + s.pending.length := rfl
    comp_stmt
    csp_steps
    csp_simple
    refine wp_val_if (comp_boolVal_nat (by omega)) ?_ ?_
    · intro hne
      simp only [decide_eq_true_eq] at hne
      have hpendne : s.pending ≠ [] := by
        intro hh; apply hne; simp [hh]
      have hsem := semSub_ptrAt_u32_nat (ce := c.ge.genvCenv) (m := m)
        (b := x.bo) (o := x.oo) (i := physLen s) (n := s.pending.length)
        (a := noattr) (a' := noattr) (ai := noattr) (by omega) (by omega)
      csp_steps
      csp_store
      · rw [unsigned_ptrAt (by omega)]
        exact writableBytes_access hM.wr (by omega)
      intro m' hsx
      rw [unsigned_ptrAt (by omega), byteVal_zeroExt (by omega) (by omega),
        show physLen s - s.pending.length - 1 = s.out.length by omega] at hsx
      have hout : NBytesIn m' x.bo (Ptrofs.unsigned x.oo) (finalBytes s) := by
        have := hM.out_in.store_patch (x := ((s.pending.length : Int) - 1).toNat)
          (by omega) P.bo_pos hsx
        unfold finalBytes
        rw [ite_eq_right hpendne]
        simpa [show ((s.pending.length : Int) - 1).toNat = s.pending.length - 1
          by omega] using this
      have hM := hM.store_output P (i := s.out.length) (by omega) hsx hout
      have hL := comp_loc_store_inside P hL (by omega) hsx
      refine wp_det det_val_do ?_
      refine hcont m' hM ?_ ?_ j hj
      · have : finalWritten s = finalBytes s := by
          unfold finalWritten finalBytes; rw [ite_eq_right hpendne, ite_eq_right hpendne]
        rwa [this]
      · have : (finalBytes s).length = physLen s := by
          rw [finalBytes_length]; simp [hpendne]
        rwa [this]
    intro heq
    simp only [decide_eq_false_iff_not, ne_eq] at heq
    have hpendeq : s.pending = [] := List.length_eq_zero_iff.1 (by omega)
    csp_steps
    csp_incr'
    intro m hL hsx
    have hM := hM.store_local P (by decide) hsx
    comp_vs at hL
    refine wp_det det_val_do ?_
    refine hcont m ⟨hM.input_in, by
      have := hM.out_in.take s.out.length
      unfold physical at this
      unfold finalBytes
      rw [ite_eq_left hpendeq]
      simpa [hpendeq] using this, hM.wr, hM.tab, hM.pk⟩ ?_ ?_ j hj
    · have : finalWritten s = physical s := by
        unfold finalWritten physical
        rw [ite_eq_left hpendeq, hpendeq]
      rw [this]; exact hM.out_in
    · have : (finalBytes s).length = physLen s - 1 := by
        rw [finalBytes_length]; simp [hpendeq]
      rwa [this]

theorem comp_len {c : Ctx} {Q : Trace → Val → Mem → Prop} {k : Cont}
    {N : Nat} {f : Function} (hf : CompFun f) {e : CEnv} {m₀ m : Mem}
    {args : List Val} {x : CompX} (P : CompFixed m₀ args x)
    {a ep op copy L : Nat} {bs : List Nat} {t : Htab} {rest : Statement}
    {hval ref dist steps refByte ipByte lenV xv : Option Val}
    (hep : a + 4 ≤ ep)
    (hM : CompMem x m₀ bs t m)
    (hL : Loc c.ge f e m₀ (compFp x L) m
      (compVsAt x (x.input.length - 2) ep op copy hval ref dist steps
        refByte ipByte lenV (some (ptrAt x.bi x.oi a)) xv))
    (hcont : ∀ m, CompMem x m₀ bs t m →
      Loc c.ge f e m₀ (compFp x L) m
        (compVsAt x (x.input.length - 2) (ep - 3) op 0 hval ref dist steps
          refByte ipByte (compU (ep - 3 - a)) (some (ptrAt x.bi x.oi a)) xv) →
      WpA c Q N E0 (.State f rest k e m)) :
    WpA c Q N E0 (.State f (compLenSeq rest) k e m) := by
  rcases hf with rfl | rfl
  all_goals
    intro j hj
    comp_stmt
    csp_steps
    csp_set'
    intro m hL hs
    have hM := hM.store_local P (by decide) hs
    comp_vs at hL
    csp_steps
    csp_assignop'
    intro m hL hs
    have hM := hM.store_local P (by decide) hs
    comp_vs at hL
    csp_steps
    csp_set'
    csp_int
    intro m hL hs
    have hM := hM.store_local P (by decide) hs
    comp_vs at hL
    rw [show ((ep - 3 : Nat) : Int) - (a : Int) = ((ep - 3 - a : Nat) : Int) by omega]
      at hL
    exact wp_det det_val_do (wp_det det_skip_seq (hcont m hM hL j hj))

end SafeCompCert.CsemDirect.FastLZ
