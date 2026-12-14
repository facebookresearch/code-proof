import SafeCompCert.CsemDirect.FastLZ.CompFrame
import SafeCompCert.CsemDirect.FastLZ.RefState

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP
open SafeCompCert.FastLZ.RefComp SafeCompCert.FastLZ.RefEncode
open SafeCompCert.FastLZRef (byteAt pushLiteral leftoverAux)

set_option maxRecDepth 100000

theorem comp_literal {c : Ctx} {Q : Trace → Val → Mem → Prop} {k : Cont}
    {N : Nat} {f : Function} (hf : CompFun f) {e : CEnv} {m₀ m : Mem}
    {args : List Val} {x : CompX} (P : CompFixed m₀ args x) {s : CompS}
    {hval ref dist steps refByte ipByte len xv : Option Val}
    (hip : s.ip < x.input.length) (hpend : s.pending.length < 32)
    (hcap : physLen (pushLiteral s (byteAt x.input s.ip)) ≤ x.cap)
    (hM : CompMem x m₀ (physical s) s.htab m)
    (hL : Loc c.ge f e m₀ (compFp x (physLen s)) m
      (compVsAt x (x.input.length - 2) s.ip (physLen s) s.pending.length
        hval ref dist steps refByte ipByte len (some (ptrAt x.bi x.oi s.ip)) xv))
    (hcont : ∀ m,
      CompMem x m₀ (physical { pushLiteral s (byteAt x.input s.ip) with
          ip := s.ip + 1 }) ({ pushLiteral s (byteAt x.input s.ip) with
          ip := s.ip + 1 }).htab m →
      Loc c.ge f e m₀
        (compFp x (physLen { pushLiteral s (byteAt x.input s.ip) with
          ip := s.ip + 1 })) m
        (compVsAt x (x.input.length - 2) (s.ip + 1)
          (physLen { pushLiteral s (byteAt x.input s.ip) with ip := s.ip + 1 })
          ({ pushLiteral s (byteAt x.input s.ip) with
            ip := s.ip + 1 }).pending.length
          none none none none none none none none none) →
      WpA c Q N E0 (.State f .Sskip k e m)) :
    WpA c Q N E0 (.State f compLitDo (.Kseq compLitRest k) e m) := by
  rcases hf with rfl | rfl
  all_goals
    intro j hj
    have hnwo := P.hp.nowrap_out
    have hphys := physLen_pushLiteral s (byteAt x.input s.ip)
    have hge1 : physLen s + 1 ≤ physLen (pushLiteral s (byteAt x.input s.ip)) := by
      rw [hphys]; split <;> omega
    have hL := comp_loc_enlarge hL (by
      show physLen s ≤ physLen (pushLiteral s (byteAt x.input s.ip))
      rw [hphys]; split <;> omega)
    comp_stmt
    csp_steps
    have hl := hM.load_input P hip
    csp_store
    · rw [unsigned_ptrAt (by omega)]
      exact writableBytes_access hM.wr (by omega)
    intro m' hs
    rw [unsigned_ptrAt (by omega), byteVal_zeroExt (by omega)
      (by have := hM.input_in.byteAt_lt s.ip; omega)] at hs
    simp only [Int.toNat_natCast] at hs
    have hs' : Mem.store .Mint8unsigned m x.bo
        (Ptrofs.unsigned x.oo + (physical s).length)
        (u8v (byteAt x.input s.ip)) = some m' := by
      rwa [physical_length]
    have hM := hM.store_output P (i := physLen s) (by omega) hs
      (hM.out_in.store_snoc (hM.input_in.byteAt_lt s.ip) P.bo_pos hs')
    have hL := comp_loc_store_inside P hL (by
      show physLen s < physLen (pushLiteral s (byteAt x.input s.ip))
      rw [hphys]; split <;> omega) hs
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
    csp_set'
    intro m hL hs
    have hM := hM.store_local P (by decide) hs
    comp_vs at hL
    csp_steps
    csp_incr'
    csp_int
    intro m hL hs
    have hM := hM.store_local P (by decide) hs
    comp_vs at hL
    rw [show ((s.pending.length : Int) + 1) = ((s.pending.length + 1 : Nat) : Int)
      from by omega] at hL
    csp_steps
    csp_simple
    csp_int
    csp_steps
    · intro h31
      simp at h31
      have hp31 : s.pending.length = 31 := by omega
      have hphys2 : physLen (pushLiteral s (byteAt x.input s.ip)) = physLen s + 2 := by
        rw [hphys]; simp [hp31]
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
      have hs' : Mem.store .Mint8unsigned m x.bo
          (Ptrofs.unsigned x.oo + (physical s ++ [byteAt x.input s.ip]).length)
          (u8v 31) = some m' := by
        simp only [List.length_append, List.length_cons, List.length_nil,
          physical_length]
        exact hs
      have hM := hM.store_output P (i := physLen s + 1) (by omega) hs
        (hM.out_in.store_snoc (by omega) P.bo_pos hs')
      have hL := comp_loc_store_inside P hL (by rw [hphys]; simp [hp31]) hs
      csp_steps
      csp_incr'
      intro m hL hs
      have hM := hM.store_local P (by decide) hs
      comp_vs at hL
      have hL := ((((((((hL.forget 8).forget 10).forget 11).forget 12).forget 13).forget 14).forget 15).forget 16).forget 17
      comp_vs at hL
      csp_steps
      refine hcont m ?_ ?_ j hj
      · show CompMem x m₀ (physical (pushLiteral s (byteAt x.input s.ip)))
          (pushLiteral s (byteAt x.input s.ip)).htab m
        rw [physical_pushLiteral, pushLiteral_htab]
        simpa [hp31, List.append_assoc] using hM
      · show Loc c.ge _ e m₀
          (compFp x (physLen (pushLiteral s (byteAt x.input s.ip)))) m
          (compVsAt x (x.input.length - 2) (s.ip + 1)
            (physLen (pushLiteral s (byteAt x.input s.ip)))
            (pushLiteral s (byteAt x.input s.ip)).pending.length
            none none none none none none none none none)
        rw [hphys, pushLiteral_pending_length]
        simp only [hp31, ↓reduceIte]
        rw [hphys] at hL
        simp only [hp31, ↓reduceIte] at hL
        exact hL
    intro h31
    simp at h31
    have hp31 : s.pending.length ≠ 31 := by omega
    have hL := ((((((((hL.forget 8).forget 10).forget 11).forget 12).forget 13).forget 14).forget 15).forget 16).forget 17
    comp_vs at hL
    csp_steps
    refine hcont m ?_ ?_ j hj
    · show CompMem x m₀ (physical (pushLiteral s (byteAt x.input s.ip)))
        (pushLiteral s (byteAt x.input s.ip)).htab m
      rw [physical_pushLiteral, pushLiteral_htab]
      simpa [hp31] using hM
    · show Loc c.ge _ e m₀
        (compFp x (physLen (pushLiteral s (byteAt x.input s.ip)))) m
        (compVsAt x (x.input.length - 2) (s.ip + 1)
          (physLen (pushLiteral s (byteAt x.input s.ip)))
          (pushLiteral s (byteAt x.input s.ip)).pending.length
          none none none none none none none none none)
      rw [hphys, pushLiteral_pending_length]
      simp only [hp31, ↓reduceIte]
      rw [hphys] at hL
      simp only [hp31, ↓reduceIte] at hL
      exact hL

theorem comp_leftover {c : Ctx} {Q : Trace → Val → Mem → Prop} {k : Cont}
    {N : Nat} {f : Function} (hf : CompFun f) {e : CEnv} {m₀ m : Mem}
    {args : List Val} {x : CompX} (P : CompFixed m₀ args x)
    {R : CompS → Prop}
    (hR : ∀ s, R s → R { pushLiteral s (byteAt x.input s.ip) with
      ip := s.ip + 1 })
    {fin s : CompS} {fu : Nat}
    (hinv : CInv x.input.length s) (hr : R s)
    (hM : CompMem x m₀ (physical s) s.htab m)
    (hL : Loc c.ge f e m₀ (compFp x (physLen s)) m
      (compVsAt x (x.input.length - 1) s.ip (physLen s) s.pending.length
        none none none none none none none none none))
    (hres : fin = leftoverAux x.input x.input.length fu s)
    (hfuel : x.input.length ≤ s.ip + fu)
    (hcont : ∀ m, CInv x.input.length fin → R fin →
      CompMem x m₀ (physical fin) fin.htab m →
      Loc c.ge f e m₀ (compFp x (physLen fin)) m
        (compVsAt x (x.input.length - 1) fin.ip (physLen fin)
          fin.pending.length none none none none none none none none none) →
      fin.ip = x.input.length →
      WpA c Q N E0 (.State f .Sskip k e m)) :
    WpA c Q N E0 (.State f compLeftoverWhile k e m) := by
  rcases hf with rfl | rfl
  all_goals
    refine wpA_loop (mkS := fun m => .State _ compLeftoverWhile k e m)
      (Inv := fun t m => t = E0 ∧ ∃ fu s, CInv x.input.length s ∧ R s ∧
        CompMem x m₀ (physical s) s.htab m ∧
        Loc c.ge _ e m₀ (compFp x (physLen s)) m
          (compVsAt x (x.input.length - 1) s.ip (physLen s) s.pending.length
            none none none none none none none none none) ∧
        fin = leftoverAux x.input x.input.length fu s ∧
        x.input.length ≤ s.ip + fu) ?_ E0 m ⟨rfl, fu, s, hinv, hr, hM, hL, hres, hfuel⟩
    rintro n hn ih t m ⟨rfl, fu, s, hinv, hr, hM, hL, hres, hfuel⟩
    comp_stmt
    refine wpA_det_later det_while ?_
    intro j hj
    have hnwo := P.hp.nowrap_out
    have hnwi := P.hp.nowrap_in
    have h13 := P.len13
    have hip_le := hinv.ip_le
    have hpend := hinv.pending_lt
    have hw1 := hM.weak_input P hinv.ip_le
    have hw2 := hM.weak_input P (i := x.input.length - 1) (by omega)
    csp_simple
    refine wp_val_while (boolVal_ofBool _ _ _ _) ?_ ?_
    · intro hlt
      simp only [decide_eq_true_eq] at hlt
      have hip : s.ip < x.input.length := by omega
      obtain ⟨fu, rfl⟩ : ∃ f', fu = f' + 1 := ⟨fu - 1, by omega⟩
      rw [leftoverAux_lt hip] at hres
      have hinv' := cInv_literal hinv hip (byteAt_lt hM.input_in.bytes s.ip)
      have hr' := hR s hr
      have hcap := comp_physLen_le_cap P hinv'
      have hcap : physLen (pushLiteral s (byteAt x.input s.ip)) ≤ x.cap := hcap
      have hphys := physLen_pushLiteral s (byteAt x.input s.ip)
      have hge1 : physLen s + 1 ≤ physLen (pushLiteral s (byteAt x.input s.ip)) := by
        rw [hphys]; split <;> omega
      have hL := comp_loc_enlarge (L' := physLen (pushLiteral s (byteAt x.input s.ip))) hL (by omega)
      csp_steps
      have hl := hM.load_input P hip
      csp_store
      · rw [unsigned_ptrAt (by omega)]
        exact writableBytes_access hM.wr (by omega)
      intro m' hs
      rw [unsigned_ptrAt (by omega), byteVal_zeroExt (by omega)
        (by have := hM.input_in.byteAt_lt s.ip; omega)] at hs
      simp only [Int.toNat_natCast] at hs
      have hs' : Mem.store .Mint8unsigned m x.bo
          (Ptrofs.unsigned x.oo + (physical s).length)
          (u8v (byteAt x.input s.ip)) = some m' := by rwa [physical_length]
      have hM := hM.store_output P (i := physLen s) (by omega) hs
        (hM.out_in.store_snoc (hM.input_in.byteAt_lt s.ip) P.bo_pos hs')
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
      csp_incr'
      csp_int
      intro m hL hs
      have hM := hM.store_local P (by decide) hs
      comp_vs at hL
      rw [show ((s.pending.length : Int) + 1) = ((s.pending.length + 1 : Nat) : Int)
        from by omega] at hL
      csp_steps
      csp_simple
      csp_int
      csp_steps
      · intro h31
        simp at h31
        have hp31 : s.pending.length = 31 := by omega
        have hphys2 : physLen (pushLiteral s (byteAt x.input s.ip))
            = physLen s + 2 := by rw [hphys]; simp [hp31]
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
        have hs' : Mem.store .Mint8unsigned m x.bo
            (Ptrofs.unsigned x.oo + (physical s ++ [byteAt x.input s.ip]).length)
            (u8v 31) = some m' := by
          simp only [List.length_append, List.length_cons, List.length_nil,
            physical_length]
          exact hs
        have hM := hM.store_output P (i := physLen s + 1) (by omega) hs
          (hM.out_in.store_snoc (by omega) P.bo_pos hs')
        have hL := comp_loc_store_inside P hL (by omega) hs
        csp_steps
        csp_incr'
        intro m hL hs
        have hM := hM.store_local P (by decide) hs
        comp_vs at hL
        csp_steps
        refine ih E0 m ⟨rfl, fu, _, hinv', hr', ?_, ?_, hres, by
          show x.input.length ≤ s.ip + 1 + fu; omega⟩ j hj
        · show CompMem x m₀ (physical (pushLiteral s (byteAt x.input s.ip)))
            (pushLiteral s (byteAt x.input s.ip)).htab m
          rw [physical_pushLiteral, pushLiteral_htab]
          simpa [hp31, List.append_assoc] using hM
        · show Loc c.ge _ e m₀
            (compFp x (physLen (pushLiteral s (byteAt x.input s.ip)))) m
            (compVsAt x (x.input.length - 1) (s.ip + 1)
              (physLen (pushLiteral s (byteAt x.input s.ip)))
              (pushLiteral s (byteAt x.input s.ip)).pending.length
              none none none none none none none none none)
          rw [hphys, pushLiteral_pending_length]
          simp only [hp31, ↓reduceIte]
          rw [hphys] at hL
          simp only [hp31, ↓reduceIte] at hL
          exact hL
      intro h31
      simp at h31
      have hp31 : s.pending.length ≠ 31 := by omega
      csp_steps
      refine ih E0 m ⟨rfl, fu, _, hinv', hr', ?_, ?_, hres, by
        show x.input.length ≤ s.ip + 1 + fu; omega⟩ j hj
      · show CompMem x m₀ (physical (pushLiteral s (byteAt x.input s.ip)))
          (pushLiteral s (byteAt x.input s.ip)).htab m
        rw [physical_pushLiteral, pushLiteral_htab]
        simpa [hp31] using hM
      · show Loc c.ge _ e m₀
          (compFp x (physLen (pushLiteral s (byteAt x.input s.ip)))) m
          (compVsAt x (x.input.length - 1) (s.ip + 1)
            (physLen (pushLiteral s (byteAt x.input s.ip)))
            (pushLiteral s (byteAt x.input s.ip)).pending.length
            none none none none none none none none none)
        rw [hphys, pushLiteral_pending_length]
        simp only [hp31, ↓reduceIte]
        rw [hphys] at hL
        simp only [hp31, ↓reduceIte] at hL
        exact hL
    intro hge
    simp only [decide_eq_false_iff_not] at hge
    have hip : s.ip = x.input.length := by have := hinv.ip_le; omega
    have hs : s = fin := by
      rw [hres, leftoverAux_of_le fu (by omega)]
    subst hs
    exact (hcont m hinv hr hM hL hip).mono (by omega) j hj

end SafeCompCert.CsemDirect.FastLZ
