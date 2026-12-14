import SafeCompCert.CsemDirect.FastLZ.Comp2EncSem

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP
open SafeCompCert.FastLZ.RefEncode
open SafeCompCert.FastLZRef (Htab encode2 lengthExt)
open SafeCompCert.Testing.FastLZSrc (fn_fastlz2_compress)

set_option maxRecDepth 100000

variable {c : WP.Ctx} {Q : Trace → Val → Mem → Prop} {e : CEnv} {m₀ : Mem}
  {args : List Val} {x : CompX} {tb : Htab} {L : Nat}

structure Comp2EncFrame where
  bound : Nat
  ip : Nat
  copy : Nat
  hval : Option Val
  ref : Option Val
  steps : Option Val
  refByte : Option Val
  ipByte : Option Val
  anchor : Option Val
  xv : Option Val

variable {F : Comp2EncFrame}

abbrev comp2EncVs (x : CompX) (F : Comp2EncFrame) (op : Nat)
    (disto leno : Option Val) : List (Option Val) :=
  compVsAt x F.bound F.ip op F.copy F.hval F.ref disto F.steps F.refByte
    F.ipByte leno F.anchor F.xv

theorem comp2EncStore {bs : List Nat} {m m' : Mem} {vs : List (Option Val)}
    {i b : Nat} (P : CompFixed m₀ args x) (hLcap : L ≤ x.cap)
    (hM : CompMem x m₀ bs tb m)
    (hL : Loc c.ge fn_fastlz2_compress e m₀ (compFp x L) m vs)
    (hiL : i < L) (hi : i = bs.length) (hb : b < 256)
    (hs : Mem.store .Mint8unsigned m x.bo (Ptrofs.unsigned x.oo + i) (u8v b)
      = some m') :
    CompMem x m₀ (bs ++ [b]) tb m' ∧
      Loc c.ge fn_fastlz2_compress e m₀ (compFp x L) m' vs := by
  subst hi
  exact ⟨hM.store_output P (by omega) hs (hM.out_in.store_snoc hb P.bo_pos hs),
    comp_loc_store_inside P hL hiL hs⟩

macro "comp2_snoc_raw" P:ident hLcap:ident hM:ident hL:ident : tactic => `(tactic| (
  csp_store
  rw [unsigned_ptrAt (by omega)]
  exact writableBytes_access ($hM).wr (by omega)
  intro m hs
  rw [unsigned_ptrAt (by omega), byteVal_zeroExt (by omega) (by omega)] at hs
  simp only [Int.toNat_natCast, Int.reduceToNat] at hs
  obtain ⟨hM', hL'⟩ :=
    comp2EncStore $P $hLcap $hM $hL (by omega)
      (by simp only [List.length_append, List.length_singleton,
        List.length_replicate] <;> omega) (by omega) hs
  clear hs $hM $hL
  have $hM := hM'
  have $hL := hL'
  clear hM' hL'
  csp_steps
  csp_incr'
  intro m hL' hs
  have hM' := ($hM).store_local $P (by decide) hs
  clear hs $hM $hL
  have $hM := hM'
  have $hL := hL'
  clear hM' hL'
  comp2_vs at $hL))

macro "comp2_snoc" P:ident hLcap:ident hM:ident hL:ident : tactic => `(tactic| (
  comp2_snoc_raw $P $hLcap $hM $hL
  csp_steps))

macro "comp2_sub_local" P:ident hM:ident hL:ident : tactic => `(tactic| (
  csp_assignop'
  intro m hL' hs
  have hM' := ($hM).store_local $P (by decide) hs
  clear hs $hM $hL
  have $hM := hM'
  have $hL := hL'
  clear hM' hL'
  comp2_vs at $hL
  csp_steps))

theorem comp2_chain {N : Nat} {k : Cont} {bs : List Nat} {o len : Nat}
    {disto : Option Val} {m : Mem}
    (P : CompFixed m₀ args x) (hLcap : L ≤ x.cap)
    (hl7 : 7 ≤ len) (hl : len ≤ 2147483647)
    (hfit : bs.length + (len - 7) / 255 ≤ L) (ho : o = bs.length)
    (hM : CompMem x m₀ bs tb m)
    (hL : Loc c.ge fn_fastlz2_compress e m₀ (compFp x L) m
      (comp2EncVs x F o disto (some (.Vint (Wrd.repr 32 len)))))
    (hexit : ∀ m : Mem,
      CompMem x m₀ (bs ++ List.replicate ((len - 7) / 255) 255) tb m →
      Loc c.ge fn_fastlz2_compress e m₀ (compFp x L) m
        (comp2EncVs x F (o + (len - 7) / 255) disto
          (some (.Vint (Wrd.repr 32 (((len - 7) % 255 : Nat) : Int))))) →
      WpA c Q N E0 (.State fn_fastlz2_compress .Sskip k e m)) :
    WpA c Q N E0 (.State fn_fastlz2_compress comp2ChainFor k e m) := by
  have hnw := P.hp.nowrap_out
  intro i hi
  comp_stmt
  csp_steps
  comp2_sub_local P hM hL
  refine (wpA_loop (N := i)
    (Inv := fun t mi => t = E0 ∧ ∃ j : Nat, 255 * j ≤ len - 7 ∧
      CompMem x m₀ (bs ++ List.replicate j 255) tb mi ∧
      Loc c.ge fn_fastlz2_compress e m₀ (compFp x L) mi
        (comp2EncVs x F (o + j) disto
          (some (.Vint (Wrd.repr 32 (((len - 7 - 255 * j : Nat) : Int)))))))
    (mkS := fun mi => .State fn_fastlz2_compress _ k e mi) ?_ E0 _ ?_).wp
  · rintro n hn ih t mi ⟨rfl, j, hj, hM, hL⟩
    refine wpA_det_later det_for ?_
    intro u hu
    csp_simple
    csp_steps
    · intro h
      simp at h
      csp_steps
      comp2_snoc P hLcap hM hL
      comp2_sub_local P hM hL
      rw [show bs ++ List.replicate j 255 ++ [255]
          = bs ++ List.replicate (j + 1) 255 by
        rw [List.replicate_succ', List.append_assoc]] at hM
      rw [show len - 7 - 255 * j - 255 = len - 7 - 255 * (j + 1) by omega] at hL
      exact ih E0 _ ⟨rfl, j + 1, by omega, hM, hL⟩ u hu
    · intro h
      simp at h
      have hjj : j = (len - 7) / 255 := by omega
      have hrem : len - 7 - 255 * j = (len - 7) % 255 := by omega
      subst hjj
      rw [hrem] at hL
      exact hexit _ hM hL u (by omega)
  · exact ⟨rfl, 0, by omega, by simpa using hM, hL⟩

theorem comp2_encode_frame {N : Nat} {k : Cont} {bs : List Nat} {d len : Nat}
    {m : Mem} (P : CompFixed m₀ args x) (hLcap : L ≤ x.cap)
    (hd : d < 73727) (hl : len ≤ 2147483647)
    (hfit : bs.length + (encode2 d len).length ≤ L)
    (hM : CompMem x m₀ bs tb m)
    (hL : Loc c.ge fn_fastlz2_compress e m₀ (compFp x L) m
      (comp2EncVs x F bs.length (some (.Vint (Wrd.repr 32 d)))
        (some (.Vint (Wrd.repr 32 len)))))
    (hexit : ∀ m : Mem, CompMem x m₀ (bs ++ encode2 d len) tb m →
      Loc c.ge fn_fastlz2_compress e m₀ (compFp x L) m
        (comp2EncVs x F (bs.length + (encode2 d len).length) none none) →
      WpA c Q N E0 (.State fn_fastlz2_compress .Sskip k e m)) :
    WpA c Q N E0 (.State fn_fastlz2_compress comp2EncodeIf k e m) := by
  have hnw := P.hp.nowrap_out
  intro i hi
  comp_stmt
  csp_steps
  csp_simple
  csp_steps
  · intro h
    simp at h
    csp_steps
    csp_simple
    csp_steps
    · intro h2
      simp at h2
      rw [encode2_length_near_short h h2] at hfit
      csp_steps
      comp2_snoc P hLcap hM hL
      comp2_snoc P hLcap hM hL
      have hL := (hL.forget 11).forget 15
      comp2_vs at hL
      refine hexit _ ?_ ?_ i hi
      · rw [encode2_near_short h h2]
        simpa [List.append_assoc] using hM
      · rw [encode2_length_near_short h h2]
        exact hL
    · intro h2
      simp at h2
      rw [encode2_length_near_long h h2] at hfit
      csp_steps
      comp2_snoc_raw P hLcap hM hL
      csp_step
      csp_step
      csp_step
      refine (comp2_chain P hLcap h2 hl ?_ ?_ hM hL ?_).wp
      · simp only [List.length_append, List.length_singleton]
        omega
      · simp
      · intro m hM hL
        intro u hu
        csp_steps
        comp2_snoc P hLcap hM hL
        comp2_snoc P hLcap hM hL
        have hL := (hL.forget 11).forget 15
        comp2_vs at hL
        refine hexit _ ?_ ?_ u (by omega)
        · rw [encode2_near_long h h2, lengthExt_eq]
          simpa [List.append_assoc] using hM
        · rw [encode2_length_near_long h h2]
          rw [show bs.length + 1 + (len - 7) / 255 + 1 + 1
              = bs.length + ((len - 7) / 255 + 3) by omega] at hL
          exact hL
  · intro h
    simp at h
    csp_steps
    csp_simple
    csp_steps
    · intro h2
      simp at h2
      rw [encode2_length_far_short h h2] at hfit
      csp_steps
      comp2_sub_local P hM hL
      comp2_snoc P hLcap hM hL
      comp2_snoc P hLcap hM hL
      comp2_snoc P hLcap hM hL
      comp2_snoc P hLcap hM hL
      have hL := (hL.forget 11).forget 15
      comp2_vs at hL
      refine hexit _ ?_ ?_ i hi
      · rw [encode2_far_short h h2]
        simpa [List.append_assoc] using hM
      · rw [encode2_length_far_short h h2]
        exact hL
    · intro h2
      simp at h2
      rw [encode2_length_far_long h h2] at hfit
      csp_steps
      comp2_sub_local P hM hL
      comp2_snoc_raw P hLcap hM hL
      csp_step
      csp_step
      csp_step
      refine (comp2_chain P hLcap h2 hl ?_ ?_ hM hL ?_).wp
      · simp only [List.length_append, List.length_singleton]
        omega
      · simp
      · intro m hM hL
        intro u hu
        csp_steps
        comp2_snoc P hLcap hM hL
        comp2_snoc P hLcap hM hL
        comp2_snoc P hLcap hM hL
        comp2_snoc P hLcap hM hL
        have hL := (hL.forget 11).forget 15
        comp2_vs at hL
        refine hexit _ ?_ ?_ u (by omega)
        · rw [encode2_far_long h h2, lengthExt_eq]
          simpa [List.append_assoc] using hM
        · rw [encode2_length_far_long h h2]
          rw [show bs.length + 1 + (len - 7) / 255 + 1 + 1 + 1 + 1
              = bs.length + ((len - 7) / 255 + 5) by omega] at hL
          exact hL

theorem comp2_encode {N : Nat} {k : Cont} {bs : List Nat}
    {bound ip copy d len : Nat}
    {hval ref steps refByte ipByte anchor xv : Option Val} {m : Mem}
    (P : CompFixed m₀ args x) (hLcap : L ≤ x.cap)
    (hd : d < 73727) (hl : len ≤ 2147483647)
    (hfit : bs.length + (encode2 d len).length ≤ L)
    (hM : CompMem x m₀ bs tb m)
    (hL : Loc c.ge fn_fastlz2_compress e m₀ (compFp x L) m
      (compVsAt x bound ip bs.length copy hval ref
        (some (.Vint (Wrd.repr 32 d))) steps refByte ipByte
        (some (.Vint (Wrd.repr 32 len))) anchor xv))
    (hexit : ∀ m : Mem, CompMem x m₀ (bs ++ encode2 d len) tb m →
      Loc c.ge fn_fastlz2_compress e m₀ (compFp x L) m
        (compVsAt x bound ip (bs.length + (encode2 d len).length) copy hval ref
          none steps refByte ipByte none anchor xv) →
      WpA c Q N E0 (.State fn_fastlz2_compress .Sskip k e m)) :
    WpA c Q N E0 (.State fn_fastlz2_compress comp2EncodeIf k e m) :=
  comp2_encode_frame
    (F := ⟨bound, ip, copy, hval, ref, steps, refByte, ipByte, anchor, xv⟩)
    P hLcap hd hl hfit hM hL hexit

end SafeCompCert.CsemDirect.FastLZ
