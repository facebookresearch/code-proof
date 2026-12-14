import SafeCompCert.CsemDirect.FastLZ.CompEntry
import SafeCompCert.CsemDirect.FastLZ.FrameOps

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP

set_option maxRecDepth 100000

theorem compFn_zero {c : WP.Ctx} {n : Nat} {rest : Statement} {m₀ : Mem}
    {x : Testing.FastLZSpec.ZeroVarsC} {args : List Val}
    (hwf : Mem.Wf m₀) (h : CompZeroPre m₀ args x) :
    Wp c (fun t v m' => ZeroPost m₀ t v m') n E0
      (.Callstate (.Internal (compFn rest)) args .Kstop m₀) := by
  obtain ⟨hz1, hz2⟩ := h.length_int
  have h0 := h.length_zero
  have hle : x.length ≤ 0 := by omega
  rw [h.args_eq]
  refine compFn_casts hwf h.input_ptr h.output_ptr fun e m hL => ?_
  comp_idx_facts rest
  csp_steps
  csp_simple
  csp_int
  apply wp_val_if (boolVal_ofBool _ _ _ _)
  · intro _
    csp_steps
    csp_simple
    apply wp_val_if (comp_boolVal_intC h.length_int)
    · intro hbad
      simp only [decide_eq_true_eq] at hbad
      omega
    · intro _
      csp_steps
      csp_ret
      intro m' hu _
      exact ⟨rfl, rfl, ⟨hu⟩⟩
  · intro hbad
    simp only [decide_eq_false_iff_not] at hbad
    omega

theorem compFn_negative {c : WP.Ctx} {n : Nat} {rest : Statement} {m₀ : Mem}
    {x : Testing.FastLZSpec.CompressNegativeVarsC} {args : List Val}
    (hwf : Mem.Wf m₀) (h : CompNegativePre m₀ args x) :
    Wp c (fun t v m' => CompNegativePost x m₀ t v m') n E0
      (.Callstate (.Internal (compFn rest)) args .Kstop m₀) := by
  obtain ⟨hz1, hz2⟩ := h.length_int
  have hneg := h.length_neg
  have hle : x.length ≤ 0 := by omega
  have hbo : x.bo < m₀.nextblock := writable_lt_next h.output_wr hwf (by omega)
  have hbopos : 1 ≤ x.bo := writable_pos h.output_wr hwf (by omega)
  rw [h.args_eq]
  refine compFn_casts hwf h.input_ptr (.inl ⟨x.bo, x.oo, rfl⟩) fun e m hL => ?_
  have hWr := writable_loc h.output_wr hL hbo (fun _ _ _ hF => hF)
  comp_idx_facts rest
  csp_steps
  csp_simple
  csp_int
  apply wp_val_if (boolVal_ofBool _ _ _ _)
  · intro _
    csp_steps
    csp_simple
    apply wp_val_if (comp_boolVal_intC h.length_int)
    · intro _
      csp_steps
      csp_store
      · simpa using writableBytes_access hWr (i := 0) (by omega)
      intro m₁ hs
      rw [byteVal_negativeHeader] at hs
      have hpk : PermsKeptAll m₀ m₁ := pk_store (pk_of_loc_false hL) hs
      have hWr₁ := writableBytes_store hWr hs
      have hs' : Mem.store .Mint8unsigned m x.bo
          (Ptrofs.unsigned x.oo + ((0 : Nat) : Int))
          (u8v (Testing.FastLZSpec.negativeHeader x.length)) = some m₁ := by
        simpa using hs
      have hOut : NBytesIn m₁ x.bo (Ptrofs.unsigned x.oo)
          [Testing.FastLZSpec.negativeHeader x.length] :=
        NBytesIn.nil.store_snoc (by
          unfold Testing.FastLZSpec.negativeHeader
          have h1 : (x.length - 1) % 256 < 256 := Int.emod_lt _ (by omega)
          have h2 : 0 ≤ (x.length - 1) % 256 := Int.emod_nonneg _ (by omega)
          omega) hbopos hs'
      have hL₀ := hL.mono (W' := locRange x.bo (Ptrofs.unsigned x.oo)
        (Ptrofs.unsigned x.oo + ((0 : Nat) : Int))) (fun _ _ hF => hF.elim)
      have hL₁ := loc_store_byte_snoc hL₀ hs' hbopos hbo
      clear hL hL₀ hWr hs hs'
      csp_steps
      csp_ret
      intro m' hu hu'
      exact ⟨rfl, rfl, nBytesIn_unchanged_lt hOut hu' hbo (validBlock_of_loc hL₁ hbo),
        ⟨hu⟩, pk_ret hpk hu',
        writable_unchanged_entry hWr₁ hu' (validBlock_of_loc hL₁ hbo) hbo⟩
    · intro hbad
      simp only [decide_eq_false_iff_not, ne_eq, Decidable.not_not] at hbad
      omega
  · intro hbad
    simp only [decide_eq_false_iff_not] at hbad
    omega

theorem compress1_zero (S : ExtSpec) (hS : LocalStore.ExtHides S) {q : CsyntaxProgram}
    (hq : LocalStore.checkProgram q = true) {m₀ : Mem} {args : List Val}
    {x : Testing.FastLZSpec.ZeroVarsC}
    (h : CompZeroPre m₀ args x) (hflat : Flat (globalenvC q) fdC_fastlz1_compress m₀ args)
    (n : Nat) :
    Wp (AnyClient.Ctx.ofClient S hS q hq)
      (compress1Spec.Post (.inr (.inl x)) args m₀) n E0
      (.Callstate fdC_fastlz1_compress args .Kstop m₀) :=
  compFn_zero hflat.1 h

theorem compress2_zero (S : ExtSpec) (hS : LocalStore.ExtHides S) {q : CsyntaxProgram}
    (hq : LocalStore.checkProgram q = true) {m₀ : Mem} {args : List Val}
    {x : Testing.FastLZSpec.ZeroVarsC}
    (h : CompZeroPre m₀ args x) (hflat : Flat (globalenvC q) fdC_fastlz2_compress m₀ args)
    (n : Nat) :
    Wp (AnyClient.Ctx.ofClient S hS q hq)
      (compress2Spec.Post (.inr (.inl x)) args m₀) n E0
      (.Callstate fdC_fastlz2_compress args .Kstop m₀) :=
  compFn_zero hflat.1 h

theorem compress1_negative (S : ExtSpec) (hS : LocalStore.ExtHides S)
    {q : CsyntaxProgram} (hq : LocalStore.checkProgram q = true) {m₀ : Mem}
    {args : List Val} {x : Testing.FastLZSpec.CompressNegativeVarsC}
    (h : CompNegativePre m₀ args x)
    (hflat : Flat (globalenvC q) fdC_fastlz1_compress m₀ args) (n : Nat) :
    Wp (AnyClient.Ctx.ofClient S hS q hq)
      (compress1Spec.Post (.inr (.inr x)) args m₀) n E0
      (.Callstate fdC_fastlz1_compress args .Kstop m₀) :=
  compFn_negative hflat.1 h

theorem compress2_negative (S : ExtSpec) (hS : LocalStore.ExtHides S)
    {q : CsyntaxProgram} (hq : LocalStore.checkProgram q = true) {m₀ : Mem}
    {args : List Val} {x : Testing.FastLZSpec.CompressNegativeVarsC}
    (h : CompNegativePre m₀ args x)
    (hflat : Flat (globalenvC q) fdC_fastlz2_compress m₀ args) (n : Nat) :
    Wp (AnyClient.Ctx.ofClient S hS q hq)
      (compress2Spec.Post (.inr (.inr x)) args m₀) n E0
      (.Callstate fdC_fastlz2_compress args .Kstop m₀) :=
  compFn_negative hflat.1 h

end SafeCompCert.CsemDirect.FastLZ
