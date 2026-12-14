import SafeCompCert.CsemDirect.Pilot.CDKaraSpec
import SafeCompCert.CsemDirect.WP.ArrayExtra

namespace SafeCompCert
namespace CsemDirect
namespace Pilot
namespace CDKara

open CompCert SafeCompCert.Testing.CDKaratsubaSrc
open WP

open SafeCompCert.Testing.CDBigNumSpec (val Digits)

theorem main_ptrofs_max : Ptrofs.maxUnsigned = 18446744073709551615 := by decide

theorem main_offset {ce : CompositeEnv} (hsz : sizeof ce T7 = 4) {k : Int}
    (h0 : 0 ≤ k) (h7 : k ≤ 7) :
    Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr (sizeof ce T7))
      (ptrofsOfInt .Signed (Wrd.repr 32 k)))) = 4 * k := by
  rw [index_offset_sz Ptrofs.zero hsz h0 (by omega) (len := 8) (by omega)
    (by rw [unsigned_zero, main_ptrofs_max]; omega),
    Int.toNat_of_nonneg h0, unsigned_zero, Int.zero_add]

theorem main_entryVals_none (i : Nat) (hi : i < (decls fn_main).length) :
    (entryVals fn_main [])[i]? = some none := by
  have hi4 : i < 4 := hi
  rcases i with _ | _ | _ | _ | i
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

theorem main_digits_a : Digits 10 [9, 9, 9, 9] := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> omega
theorem main_digits_b : Digits 10 [8, 7, 6, 5] := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> omega

theorem main_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hka : Transport.SpecOK S p fdC_karatsuba (karatsubaSpecI.full ge fdC_karatsuba)) :
    ∀ m args x, mainSpec.Pre m args x → WP.Flat ge fdC_main m args → ∀ n,
      WP.Wp (ctx S hS) (mainSpec.Post x args m) n E0 (.Callstate fdC_main args .Kstop m) := by
  rintro m args ⟨⟩ rfl hflat n
  unfold fdC_main
  refine wp_entry_locA (f := fn_main) entry_main rfl hflat.1 fun e m₂ hL _ => ?_
  have hne01 : m.nextblock + idx fn_main 74 ≠ m.nextblock + idx fn_main 75 := by
    have : idx fn_main 74 ≠ idx fn_main 75 := by decide
    bomega
  have hne02 : m.nextblock + idx fn_main 74 ≠ m.nextblock + idx fn_main 76 := by
    have : idx fn_main 74 ≠ idx fn_main 76 := by decide
    bomega
  have hne03 : m.nextblock + idx fn_main 74 ≠ m.nextblock + idx fn_main 22132256 := by
    have : idx fn_main 74 ≠ idx fn_main 22132256 := by decide
    bomega
  have hne12 : m.nextblock + idx fn_main 75 ≠ m.nextblock + idx fn_main 76 := by
    have : idx fn_main 75 ≠ idx fn_main 76 := by decide
    bomega
  have hne13 : m.nextblock + idx fn_main 75 ≠ m.nextblock + idx fn_main 22132256 := by
    have : idx fn_main 75 ≠ idx fn_main 22132256 := by decide
    bomega
  have hne23 : m.nextblock + idx fn_main 76 ≠ m.nextblock + idx fn_main 22132256 := by
    have : idx fn_main 76 ≠ idx fn_main 22132256 := by decide
    bomega

  csp_steps
  csp_store
  case hva =>
    rw [main_offset rfl (by decide) (by decide)]
    exact Loc.validAccess_local hL (by decide) (by decide) (by
      rw [show sizeof (ctx S hS).ge.genvCenv (decls fn_main)[idx fn_main 74].2 = 16 from rfl]
      decide) (by decide) _
  intro s₁ hs₁
  have hL₁ := hL.store_mem' hs₁ (main_entryVals_none _ (by decide))
  have hA₁ : ArrayAt s₁ (m.nextblock + idx fn_main 74) 0 [9] :=
    arrayAt_snoc ArrayAt.nil (by decide) (hL.local_pos _) hs₁
      (by rw [main_offset rfl (by decide) (by decide)]; decide)

  csp_steps
  csp_store
  case hva =>
    rw [main_offset rfl (by decide) (by decide)]
    exact Loc.validAccess_local hL₁ (by decide) (by decide) (by
      rw [show sizeof (ctx S hS).ge.genvCenv (decls fn_main)[idx fn_main 74].2 = 16 from rfl]
      decide) (by decide) _
  intro s₂ hs₂
  have hL₂ := hL₁.store_mem' hs₂ (main_entryVals_none _ (by decide))
  have hA₂ : ArrayAt s₂ (m.nextblock + idx fn_main 74) 0 [9, 9] :=
    arrayAt_snoc hA₁ (by decide) (hL.local_pos _) hs₂
      (by rw [main_offset rfl (by decide) (by decide)]; decide)

  csp_steps
  csp_store
  case hva =>
    rw [main_offset rfl (by decide) (by decide)]
    exact Loc.validAccess_local hL₂ (by decide) (by decide) (by
      rw [show sizeof (ctx S hS).ge.genvCenv (decls fn_main)[idx fn_main 74].2 = 16 from rfl]
      decide) (by decide) _
  intro s₃ hs₃
  have hL₃ := hL₂.store_mem' hs₃ (main_entryVals_none _ (by decide))
  have hA₃ : ArrayAt s₃ (m.nextblock + idx fn_main 74) 0 [9, 9, 9] :=
    arrayAt_snoc hA₂ (by decide) (hL.local_pos _) hs₃
      (by rw [main_offset rfl (by decide) (by decide)]; decide)

  csp_steps
  csp_store
  case hva =>
    rw [main_offset rfl (by decide) (by decide)]
    exact Loc.validAccess_local hL₃ (by decide) (by decide) (by
      rw [show sizeof (ctx S hS).ge.genvCenv (decls fn_main)[idx fn_main 74].2 = 16 from rfl]
      decide) (by decide) _
  intro s₄ hs₄
  have hL₄ := hL₃.store_mem' hs₄ (main_entryVals_none _ (by decide))
  have hA₄ : ArrayAt s₄ (m.nextblock + idx fn_main 74) 0 [9, 9, 9, 9] :=
    arrayAt_snoc hA₃ (by decide) (hL.local_pos _) hs₄
      (by rw [main_offset rfl (by decide) (by decide)]; decide)

  csp_steps
  csp_store
  case hva =>
    rw [main_offset rfl (by decide) (by decide)]
    exact Loc.validAccess_local hL₄ (by decide) (by decide) (by
      rw [show sizeof (ctx S hS).ge.genvCenv (decls fn_main)[idx fn_main 75].2 = 16 from rfl]
      decide) (by decide) _
  intro s₅ hs₅
  have hL₅ := hL₄.store_mem' hs₅ (main_entryVals_none _ (by decide))
  have hA₅ : ArrayAt s₅ (m.nextblock + idx fn_main 74) 0 [9, 9, 9, 9] :=
    arrayAt_store_other hA₄ hs₅ (hL.local_pos _) hne01
  have hB₁ : ArrayAt s₅ (m.nextblock + idx fn_main 75) 0 [8] :=
    arrayAt_snoc ArrayAt.nil (by decide) (hL.local_pos _) hs₅
      (by rw [main_offset rfl (by decide) (by decide)]; decide)

  csp_steps
  csp_store
  case hva =>
    rw [main_offset rfl (by decide) (by decide)]
    exact Loc.validAccess_local hL₅ (by decide) (by decide) (by
      rw [show sizeof (ctx S hS).ge.genvCenv (decls fn_main)[idx fn_main 75].2 = 16 from rfl]
      decide) (by decide) _
  intro s₆ hs₆
  have hL₆ := hL₅.store_mem' hs₆ (main_entryVals_none _ (by decide))
  have hA₆ : ArrayAt s₆ (m.nextblock + idx fn_main 74) 0 [9, 9, 9, 9] :=
    arrayAt_store_other hA₅ hs₆ (hL.local_pos _) hne01
  have hB₂ : ArrayAt s₆ (m.nextblock + idx fn_main 75) 0 [8, 7] :=
    arrayAt_snoc hB₁ (by decide) (hL.local_pos _) hs₆
      (by rw [main_offset rfl (by decide) (by decide)]; decide)

  csp_steps
  csp_store
  case hva =>
    rw [main_offset rfl (by decide) (by decide)]
    exact Loc.validAccess_local hL₆ (by decide) (by decide) (by
      rw [show sizeof (ctx S hS).ge.genvCenv (decls fn_main)[idx fn_main 75].2 = 16 from rfl]
      decide) (by decide) _
  intro s₇ hs₇
  have hL₇ := hL₆.store_mem' hs₇ (main_entryVals_none _ (by decide))
  have hA₇ : ArrayAt s₇ (m.nextblock + idx fn_main 74) 0 [9, 9, 9, 9] :=
    arrayAt_store_other hA₆ hs₇ (hL.local_pos _) hne01
  have hB₃ : ArrayAt s₇ (m.nextblock + idx fn_main 75) 0 [8, 7, 6] :=
    arrayAt_snoc hB₂ (by decide) (hL.local_pos _) hs₇
      (by rw [main_offset rfl (by decide) (by decide)]; decide)

  csp_steps
  csp_store
  case hva =>
    rw [main_offset rfl (by decide) (by decide)]
    exact Loc.validAccess_local hL₇ (by decide) (by decide) (by
      rw [show sizeof (ctx S hS).ge.genvCenv (decls fn_main)[idx fn_main 75].2 = 16 from rfl]
      decide) (by decide) _
  intro s₈ hs₈
  have hL₈ := hL₇.store_mem' hs₈ (main_entryVals_none _ (by decide))
  have hA₈ : ArrayAt s₈ (m.nextblock + idx fn_main 74) 0 [9, 9, 9, 9] :=
    arrayAt_store_other hA₇ hs₈ (hL.local_pos _) hne01
  have hB₄ : ArrayAt s₈ (m.nextblock + idx fn_main 75) 0 [8, 7, 6, 5] :=
    arrayAt_snoc hB₃ (by decide) (hL.local_pos _) hs₈
      (by rw [main_offset rfl (by decide) (by decide)]; decide)

  have hwrC : WritableAt s₈ (m.nextblock + idx fn_main 76) 0 (2 * 4) :=
    hL₈.writableAt_local (by decide) (by
      rw [show sizeof (ctx S hS).ge.genvCenv (decls fn_main)[idx fn_main 76].2 = 32 from rfl]
      decide)
  have hwrW : WritableAt s₈ (m.nextblock + idx fn_main 22132256) 0 (8 * 4) :=
    hL₈.writableAt_local (by decide) (by
      rw [show sizeof (ctx S hS).ge.genvCenv (decls fn_main)[idx fn_main 22132256].2 = 128 from rfl]
      decide)
  csp_steps
  csp_call hka
  refine ⟨⟨m.nextblock + idx fn_main 74, Ptrofs.zero, [9, 9, 9, 9],
      m.nextblock + idx fn_main 75, Ptrofs.zero, [8, 7, 6, 5],
      m.nextblock + idx fn_main 76, Ptrofs.zero,
      m.nextblock + idx fn_main 22132256, Ptrofs.zero, 10⟩,
    ⟨rfl, rfl, ArrayAt.toRO hA₈, ArrayAt.toRO hB₄, hwrC, hwrW,
      by show Ptrofs.unsigned Ptrofs.zero + 4 * (4 : Int) ≤ Ptrofs.maxUnsigned + 1
         rw [unsigned_zero, main_ptrofs_max]; omega,
      by show Ptrofs.unsigned Ptrofs.zero + 4 * (4 : Int) ≤ Ptrofs.maxUnsigned + 1
         rw [unsigned_zero, main_ptrofs_max]; omega,
      by show Ptrofs.unsigned Ptrofs.zero + 4 * (2 * 4 : Int) ≤ Ptrofs.maxUnsigned + 1
         rw [unsigned_zero, main_ptrofs_max]; omega,
      by show Ptrofs.unsigned Ptrofs.zero + 4 * (8 * 4 : Int) ≤ Ptrofs.maxUnsigned + 1
         rw [unsigned_zero, main_ptrofs_max]; omega,
      .inl hne02, .inl hne12, .inl hne03, .inl hne13,
      .inl hne23,
      by show 2 * 4 + 6 ≤ 2147483647; omega,
      by show (2 : Int) ≤ 10; omega,
      by show (10 : Int) ≤ 46340; omega,
      main_digits_a, main_digits_b⟩, ?_⟩
  rintro t₁ v s₉ ⟨⟨rfl, rfl, ⟨lc, hlc, hlen, -, -⟩, ⟨hmod⟩⟩, hpk⟩ -
  have hL₉ := loc_modifies_mem hL₈ hmod hpk
    (fun i hi _ _ => main_entryVals_none i hi)
  have hlen8 : lc.length = 8 := by
    have h := hlen
    show lc.length = 8
    omega
  have hb8 : Ptrofs.unsigned Ptrofs.zero + 4 * lc.length ≤ Ptrofs.maxUnsigned + 1 := by
    rw [hlen8, unsigned_zero, main_ptrofs_max]; omega

  csp_steps
  have hl0 := arrayRO_loadv hlc hb8 (i := (0 : Int)) (by decide) (by decide) (by omega)
  csp_simple
  csp_int
  csp_steps
  case h1 =>
    intro _
    csp_steps
    csp_ret
    intro _ _ _
    exact ⟨rfl, _, rfl⟩
  intro _

  csp_steps
  have hl1 := arrayRO_loadv hlc hb8 (i := (1 : Int)) (by decide) (by decide) (by omega)
  csp_simple
  csp_int
  csp_steps
  case h1 =>
    intro _
    csp_steps
    csp_ret
    intro _ _ _
    exact ⟨rfl, _, rfl⟩
  intro _

  csp_steps
  have hl2 := arrayRO_loadv hlc hb8 (i := (2 : Int)) (by decide) (by decide) (by omega)
  csp_simple
  csp_int
  csp_steps
  case h1 =>
    intro _
    csp_steps
    csp_ret
    intro _ _ _
    exact ⟨rfl, _, rfl⟩
  intro _

  csp_steps
  have hl3 := arrayRO_loadv hlc hb8 (i := (3 : Int)) (by decide) (by decide) (by omega)
  csp_simple
  csp_int
  csp_steps
  case h1 =>
    intro _
    csp_steps
    csp_ret
    intro _ _ _
    exact ⟨rfl, _, rfl⟩
  intro _

  csp_steps
  have hl4 := arrayRO_loadv hlc hb8 (i := (4 : Int)) (by decide) (by decide) (by omega)
  csp_simple
  csp_int
  csp_steps
  case h1 =>
    intro _
    csp_steps
    csp_ret
    intro _ _ _
    exact ⟨rfl, _, rfl⟩
  intro _

  csp_steps
  have hl5 := arrayRO_loadv hlc hb8 (i := (5 : Int)) (by decide) (by decide) (by omega)
  csp_simple
  csp_int
  csp_steps
  case h1 =>
    intro _
    csp_steps
    csp_ret
    intro _ _ _
    exact ⟨rfl, _, rfl⟩
  intro _

  csp_steps
  have hl6 := arrayRO_loadv hlc hb8 (i := (6 : Int)) (by decide) (by decide) (by omega)
  csp_simple
  csp_int
  csp_steps
  case h1 =>
    intro _
    csp_steps
    csp_ret
    intro _ _ _
    exact ⟨rfl, _, rfl⟩
  intro _

  csp_steps
  have hl7 := arrayRO_loadv hlc hb8 (i := (7 : Int)) (by decide) (by decide) (by omega)
  csp_simple
  csp_int
  csp_steps
  case h1 =>
    intro _
    csp_steps
    csp_ret
    intro _ _ _
    exact ⟨rfl, _, rfl⟩
  intro _

  csp_steps
  csp_ret
  intro _ _ _
  exact ⟨rfl, _, rfl⟩

theorem main_ok_of (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hka : Transport.SpecOK S p fdC_karatsuba (karatsubaSpecI.full ge fdC_karatsuba)) :
    Transport.SpecOK S p fdC_main (mainSpec.full ge fdC_main) :=
  specOK_of_wp (c := ctx S hS) (fun _ => trivial) (main_body S hS hka)

theorem mainPre_init {m0 : Mem} (hm : Genv.initMem p.toProgram = some m0) :
    mainSpec.Pre m0 [] () :=
  rfl

end CDKara
end Pilot
end CsemDirect
end SafeCompCert
