import SafeCompCert.CsemDirect.FastLZ.HelpCommon

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP SafeCompCert.Testing.FastLZSrc

set_option maxRecDepth 100000

theorem fastlz_memcpy_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hHas : Libc.LibcMayHas S) {q : CsyntaxProgram}
    (hq : LocalStore.checkProgram q = true)
    (h_mcpy : AnyClient.LibCallee q "memcpy" fdC_memcpy) :
    ∀ m args x, memcpySpec.Pre m args x →
      WP.Flat (globalenvC q) fdC_fastlz_memcpy m args → ∀ n,
      WP.Wp (AnyClient.Ctx.ofClient S hS q hq) (memcpySpec.Post x args m) n E0
        (.Callstate fdC_fastlz_memcpy args .Kstop m) := by
  obtain ⟨b_cp, hsym_cp, hptr_cp⟩ := h_mcpy
  rw [name_memcpy] at hsym_cp
  have hfun_cp := AnyClient.findFunct_of_ptr hptr_cp
  rintro m args ⟨bi, oi, bo, oo, src, pre, i, count, cap⟩
    ⟨rfl, hsrc, hlen, hpre, hwr, hdisj, hpos, hlt, hfit, hnw_src, hnw_out⟩ hflat n
  dsimp only [] at hsrc hlen hpre hwr hdisj hpos hlt hfit hnw_src hnw_out hflat ⊢
  have hbi : bi < m.nextblock := hsrc.lt_next hflat.1 (by omega)
  have hbo : bo < m.nextblock := writable_lt_next hwr hflat.1 (by omega)
  unfold fdC_fastlz_memcpy
  refine AnyClient.wp_entry_loc_client (f := fn_fastlz_memcpy) entry0_fastlz_memcpy
    frame0_fastlz_memcpy (ceAgree_of_declTags_nil declTags_fastlz_memcpy) rfl hflat.1
    fun e m₂ hL => ?_
  have hsrc₂ := hsrc.loc hL hbi (fun _ _ _ h => h)
  have hpre₂ := hpre.loc hL hbo (fun _ _ _ h => h)
  have hwr₂ := writable_loc hwr hL hbo (fun _ _ _ h => h)
  csp_steps
  csp_call_ext (Libc.memcpy_callOK hHas.memcpy)
  csp_int
  have hdo : (oo.add (Ptrofs.repr (pre.length : Int))).unsigned =
      oo.unsigned + pre.length := unsigned_ptrAt (by omega)
  have hso : (oi.add (Ptrofs.repr (i : Int))).unsigned = oi.unsigned + i :=
    unsigned_ptrAt (by omega)
  have hn : Wrd.unsigned (Wrd.repr 64 (count : Int)) = src.length := by
    rw [unsigned_repr64_of_lt hlt, hlen]
  have hsrc' : NBytesIn m₂ bi (oi.add (Ptrofs.repr (i : Int))).unsigned src := by
    rw [hso]; exact hsrc₂
  refine ⟨⟨bo, oo.add (Ptrofs.repr (pre.length : Int)), bi,
    oi.add (Ptrofs.repr (i : Int)), Wrd.repr 64 (count : Int)⟩, ?_, ?_⟩
  · refine memcpyPre_bytes (x := ⟨bo, oo.add (Ptrofs.repr (pre.length : Int)), bi,
      oi.add (Ptrofs.repr (i : Int)), Wrd.repr 64 (count : Int)⟩) (bs := src) ?_ ?_ ?_ ?_ ?_ ?_
    · exact hn
    · exact hsrc'
    · rw [hdo]; exact writable_sub hwr₂ (by omega)
    · rw [hdo, hso, hlen]; exact disjoint_symm hdisj
    · rw [hdo]; exact writable_weakValid hwr₂ (by omega) (by omega)
    · rw [hso]
      have h := hsrc₂.weakValid (i := 0) (by omega) (by omega)
      simpa using h
  · intro t₁ v m₃ hpost _
    have ht : t₁ = E0 := hpost.1
    subst ht
    obtain ⟨hout, hmod⟩ := memcpyPost_append hpost hn hsrc' hpre₂ hdo
      (writable_pos hwr hflat.1 (by omega))
    rw [hlen] at hmod
    have hwr₃ := writable_memcpyPost hpost hwr₂
    have hL₃ := loc_of_false_or (loc_modifies_locRange hL hmod hbo)
    csp_steps
    refine wp_skip_ret_loc hL₃ fun m' hu hu' => ?_
    exact ⟨rfl, rfl, hout.unchanged_entry hu' (validBlock_of_loc hL₃ hbo) hbo,
      writable_unchanged_entry hwr₃ hu' (validBlock_of_loc hL₃ hbo) hbo, ⟨hu⟩,
      pk_trans_ret (pk_of_loc_false hL) (pk_memcpyPost hpost) hu'⟩

theorem fastlz_memcpy_ok_lib (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hHas : Libc.LibcMayHas S) {q : CsyntaxProgram}
    (hq : LocalStore.checkProgram q = true)
    (h_mcpy : AnyClient.LibCallee q "memcpy" fdC_memcpy) :
    Transport.SpecOK S q fdC_fastlz_memcpy
      (memcpySpec.full (globalenvC q) fdC_fastlz_memcpy) :=
  AnyClient.specOK_client (fastlz_memcpy_body S hS hHas hq h_mcpy)

theorem fastlz_memcpy_ok (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hHas : Libc.LibcMayHas S) :
    Transport.SpecOK S p fdC_fastlz_memcpy (memcpySpec.full ge fdC_fastlz_memcpy) :=
  fastlz_memcpy_ok_lib S hS hHas check_p callee_p_memcpy

end SafeCompCert.CsemDirect.FastLZ
