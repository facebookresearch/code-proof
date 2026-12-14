import SafeCompCert.CsemDirect.FastLZ.Lib
import SafeCompCert.CsemDirect.Libc
import SafeCompCert.Testing.FastLZAnyClientSpec

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert

universe u

theorem lib_eq_trusted : lib = Testing.FastLZAnyClient.FastLZLib :=
  rfl

theorem covered_FastLZLib :
    CsemTCBAnyWF.SafeCAcceptedWF SafeCompCert.Testing.FastLZ.p ∧
      CsemTCB.ContainsC SafeCompCert.Testing.FastLZ.p
        Testing.FastLZAnyClient.FastLZLib :=
  covered_p

variable {name : String} {fd : CFundefC} {sp : WP.Spec.{u}}

theorem spec_any_libcMay
    (hmem : (⟨name, fd⟩ : CsemTCB.CFunDef) ∈ lib.funs)
    (hok : OkClients LibcSpecMay.libcMay fd sp) :
    CsemTCBAnyWF.CSem_fun_spec_holds_any LibcSpecMay.libcMay
      Testing.FastLZAnyClient.FastLZLib name sp.Pre sp.Post :=
  spec_any_of_specOK Libc.libcMay_hides hmem hok

theorem safe_any_libcMay
    (hmem : (⟨name, fd⟩ : CsemTCB.CFunDef) ∈ lib.funs)
    (hok : OkClients LibcSpecMay.libcMay fd sp) :
    CsemTCBAnyWF.CSem_fun_safe_any LibcSpecMay.libcMay
      Testing.FastLZAnyClient.FastLZLib name sp.Pre :=
  safe_any_of_specOK Libc.libcMay_hides hmem hok

theorem spec_fixed_libcMay
    (hmem : (⟨name, fd⟩ : CsemTCB.CFunDef) ∈ lib.funs)
    (hok : OkClients LibcSpecMay.libcMay fd sp) :
    CsemTCB.CSem_fun_spec_holds LibcSpecMay.libcMay p name sp.Pre sp.Post :=
  spec_fixed_of_client_specOK Libc.libcMay_hides hmem hok

theorem safe_fixed_libcMay
    (hmem : (⟨name, fd⟩ : CsemTCB.CFunDef) ∈ lib.funs)
    (hok : OkClients LibcSpecMay.libcMay fd sp) :
    CsemTCB.CSem_fun_safe LibcSpecMay.libcMay p name sp.Pre :=
  safe_fixed_of_client_specOK Libc.libcMay_hides hmem hok

end SafeCompCert.CsemDirect.FastLZ
