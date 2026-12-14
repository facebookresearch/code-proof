import SafeCompCert.CsemDirect.FastLZ.Prog
import SafeCompCert.CsemDirect.AnyClient.Wrappers
import SafeCompCert.CsemDirect.Transport.Theorems

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert

universe u

def lib : CsemTCB.CLib where
  funs :=
    [⟨"memcpy", fdC_memcpy⟩,
     ⟨"memmove", fdC_memmove⟩,
     ⟨"fastlz1_compress", fdC_fastlz1_compress⟩,
     ⟨"fastlz_memmove", fdC_fastlz_memmove⟩,
     ⟨"fastlz_memcpy", fdC_fastlz_memcpy⟩,
     ⟨"fastlz1_decompress", fdC_fastlz1_decompress⟩,
     ⟨"fastlz2_compress", fdC_fastlz2_compress⟩,
     ⟨"fastlz2_decompress", fdC_fastlz2_decompress⟩,
     ⟨"fastlz_compress", fdC_fastlz_compress⟩,
     ⟨"fastlz_decompress", fdC_fastlz_decompress⟩,
     ⟨"fastlz_compress_level", fdC_fastlz_compress_level⟩]

theorem mem_memcpy : (⟨"memcpy", fdC_memcpy⟩ : CsemTCB.CFunDef) ∈ lib.funs := by
  simp [lib]
theorem mem_memmove : (⟨"memmove", fdC_memmove⟩ : CsemTCB.CFunDef) ∈ lib.funs := by
  simp [lib]
theorem mem_fastlz1_compress :
    (⟨"fastlz1_compress", fdC_fastlz1_compress⟩ : CsemTCB.CFunDef) ∈ lib.funs := by
  simp [lib]
theorem mem_fastlz_memmove :
    (⟨"fastlz_memmove", fdC_fastlz_memmove⟩ : CsemTCB.CFunDef) ∈ lib.funs := by
  simp [lib]
theorem mem_fastlz_memcpy :
    (⟨"fastlz_memcpy", fdC_fastlz_memcpy⟩ : CsemTCB.CFunDef) ∈ lib.funs := by
  simp [lib]
theorem mem_fastlz1_decompress :
    (⟨"fastlz1_decompress", fdC_fastlz1_decompress⟩ : CsemTCB.CFunDef) ∈ lib.funs := by
  simp [lib]
theorem mem_fastlz2_compress :
    (⟨"fastlz2_compress", fdC_fastlz2_compress⟩ : CsemTCB.CFunDef) ∈ lib.funs := by
  simp [lib]
theorem mem_fastlz2_decompress :
    (⟨"fastlz2_decompress", fdC_fastlz2_decompress⟩ : CsemTCB.CFunDef) ∈ lib.funs := by
  simp [lib]
theorem mem_fastlz_compress :
    (⟨"fastlz_compress", fdC_fastlz_compress⟩ : CsemTCB.CFunDef) ∈ lib.funs := by
  simp [lib]
theorem mem_fastlz_decompress :
    (⟨"fastlz_decompress", fdC_fastlz_decompress⟩ : CsemTCB.CFunDef) ∈ lib.funs := by
  simp [lib]
theorem mem_fastlz_compress_level :
    (⟨"fastlz_compress_level", fdC_fastlz_compress_level⟩ : CsemTCB.CFunDef) ∈
      lib.funs := by
  simp [lib]

variable {q : CsyntaxProgram}

theorem callee_memcpy (hc : CsemTCB.ContainsC q lib) : AnyClient.LibCallee q "memcpy" fdC_memcpy :=
  AnyClient.containsC_fun hc mem_memcpy
theorem callee_memmove (hc : CsemTCB.ContainsC q lib) : AnyClient.LibCallee q "memmove" fdC_memmove :=
  AnyClient.containsC_fun hc mem_memmove
theorem callee_fastlz1_compress (hc : CsemTCB.ContainsC q lib) :
    AnyClient.LibCallee q "fastlz1_compress" fdC_fastlz1_compress :=
  AnyClient.containsC_fun hc mem_fastlz1_compress
theorem callee_fastlz_memmove (hc : CsemTCB.ContainsC q lib) :
    AnyClient.LibCallee q "fastlz_memmove" fdC_fastlz_memmove :=
  AnyClient.containsC_fun hc mem_fastlz_memmove
theorem callee_fastlz_memcpy (hc : CsemTCB.ContainsC q lib) :
    AnyClient.LibCallee q "fastlz_memcpy" fdC_fastlz_memcpy :=
  AnyClient.containsC_fun hc mem_fastlz_memcpy
theorem callee_fastlz1_decompress (hc : CsemTCB.ContainsC q lib) :
    AnyClient.LibCallee q "fastlz1_decompress" fdC_fastlz1_decompress :=
  AnyClient.containsC_fun hc mem_fastlz1_decompress
theorem callee_fastlz2_compress (hc : CsemTCB.ContainsC q lib) :
    AnyClient.LibCallee q "fastlz2_compress" fdC_fastlz2_compress :=
  AnyClient.containsC_fun hc mem_fastlz2_compress
theorem callee_fastlz2_decompress (hc : CsemTCB.ContainsC q lib) :
    AnyClient.LibCallee q "fastlz2_decompress" fdC_fastlz2_decompress :=
  AnyClient.containsC_fun hc mem_fastlz2_decompress
theorem callee_fastlz_compress (hc : CsemTCB.ContainsC q lib) :
    AnyClient.LibCallee q "fastlz_compress" fdC_fastlz_compress :=
  AnyClient.containsC_fun hc mem_fastlz_compress
theorem callee_fastlz_decompress (hc : CsemTCB.ContainsC q lib) :
    AnyClient.LibCallee q "fastlz_decompress" fdC_fastlz_decompress :=
  AnyClient.containsC_fun hc mem_fastlz_decompress
theorem callee_fastlz_compress_level (hc : CsemTCB.ContainsC q lib) :
    AnyClient.LibCallee q "fastlz_compress_level" fdC_fastlz_compress_level :=
  AnyClient.containsC_fun hc mem_fastlz_compress_level

theorem contains_p : CsemTCB.ContainsC p lib := by
  refine AnyClient.containsC_of_funs rfl rfl rfl fun e he => ?_
  simp only [lib, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact callee_p_memcpy
  · exact callee_p_memmove
  · exact callee_p_fastlz1_compress
  · exact callee_p_fastlz_memmove
  · exact callee_p_fastlz_memcpy
  · exact callee_p_fastlz1_decompress
  · exact callee_p_fastlz2_compress
  · exact callee_p_fastlz2_decompress
  · exact callee_p_fastlz_compress
  · exact callee_p_fastlz_decompress
  · exact callee_p_fastlz_compress_level

theorem covered_p :
    CsemTCBAnyWF.SafeCAcceptedWF p ∧ CsemTCB.ContainsC p lib :=
  ⟨accepted_p, contains_p⟩

abbrev OkClients (S : ExtSpec) (fd : CFundefC) (sp : WP.Spec.{u}) : Prop :=
  ∀ q, CsemTCBAnyWF.SafeCAcceptedWF q → CsemTCB.ContainsC q lib →
    Transport.SpecOK S q fd (sp.full (globalenvC q) fd)

variable {S : ExtSpec} {name : String} {fd : CFundefC} {sp : WP.Spec.{u}}

theorem spec_any_of_specOK (hS : LocalStore.ExtHides S)
    (hmem : (⟨name, fd⟩ : CsemTCB.CFunDef) ∈ lib.funs)
    (hok : OkClients S fd sp) :
    CsemTCBAnyWF.CSem_fun_spec_holds_any S lib name sp.Pre sp.Post :=
  AnyClient.fun_spec_holds_any_of_specOK hS hmem rfl hok

theorem safe_any_of_specOK (hS : LocalStore.ExtHides S)
    (hmem : (⟨name, fd⟩ : CsemTCB.CFunDef) ∈ lib.funs)
    (hok : OkClients S fd sp) :
    CsemTCBAnyWF.CSem_fun_safe_any S lib name sp.Pre :=
  AnyClient.fun_safe_any_of_specOK hS hmem rfl hok

theorem spec_fixed_of_client_specOK (hS : LocalStore.ExtHides S)
    (hmem : (⟨name, fd⟩ : CsemTCB.CFunDef) ∈ lib.funs)
    (hok : OkClients S fd sp) :
    CsemTCB.CSem_fun_spec_holds S p name sp.Pre sp.Post :=
  AnyClient.fun_spec_holds_of_any (spec_any_of_specOK hS hmem hok)
    covered_p.1 covered_p.2

theorem safe_fixed_of_client_specOK (hS : LocalStore.ExtHides S)
    (hmem : (⟨name, fd⟩ : CsemTCB.CFunDef) ∈ lib.funs)
    (hok : OkClients S fd sp) :
    CsemTCB.CSem_fun_safe S p name sp.Pre :=
  AnyClient.fun_safe_of_any (safe_any_of_specOK hS hmem hok)
    covered_p.1 covered_p.2

theorem spec_fixed_of_specOK (hS : LocalStore.ExtHides S)
    (hmem : (⟨name, fd⟩ : CsemTCB.CFunDef) ∈ lib.funs)
    (hok : Transport.SpecOK S p fd (sp.full ge fd)) :
    CsemTCB.CSem_fun_spec_holds S p name sp.Pre sp.Post :=
  AnyClient.fun_spec_holds_of_specOK wf_p check_p hS
    (fun _ _ hb hf => AnyClient.containsC_fd contains_p hmem hb hf) hok

theorem safe_fixed_of_specOK (hS : LocalStore.ExtHides S)
    (hmem : (⟨name, fd⟩ : CsemTCB.CFunDef) ∈ lib.funs)
    (hok : Transport.SpecOK S p fd (sp.full ge fd)) :
    CsemTCB.CSem_fun_safe S p name sp.Pre :=
  AnyClient.fun_safe_of_specOK wf_p check_p hS
    (fun _ _ hb hf => AnyClient.containsC_fd contains_p hmem hb hf) hok

theorem flat_main_initial {m0 : Mem} (hm : Genv.initMem p.toProgram = some m0) :
    WP.Flat ge fdC_main m0 [] :=
  WP.flat_initial check_p (.initial_state_intro _ _ m0 hm
    (by rw [main_id]; exact symb_main) fptr_main rfl)

theorem safe_of_main_specOK {S : ExtSpec} {sp : WP.Spec.{u}}
    (hok : Transport.SpecOK S p fdC_main (sp.full ge fdC_main))
    (hinit : ∀ m0, Genv.initMem p.toProgram = some m0 → ∃ x, sp.Pre m0 [] x)
    (hint : ∀ x args m t v m', sp.Post x args m t v m' →
      ∃ r : I32, v = .Vint r) :
    CsemTCB.CSem_safe S p := by
  refine Transport.safe_of_main (Pre := (sp.full ge fdC_main).Pre)
    (Post := sp.Post) wf_p (fun b fd m0 hm hb hf => ?_) hint
  rw [main_id, symb_main] at hb
  obtain rfl := Option.some.inj hb
  rw [fptr_main] at hf
  obtain rfl := Option.some.inj hf
  obtain ⟨x, hx⟩ := hinit m0 hm
  exact ⟨⟨x, hx, flat_main_initial hm⟩, hok.1, hok.2⟩

end SafeCompCert.CsemDirect.FastLZ
