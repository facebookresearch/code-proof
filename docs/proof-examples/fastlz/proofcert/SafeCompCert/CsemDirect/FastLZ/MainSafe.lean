import SafeCompCert.CsemDirect.FastLZ.Init
import SafeCompCert.CsemDirect.FastLZ.Lib
import SafeCompCert.CsemDirect.FastLZ.Main
import SafeCompCert.Testing.FastLZSpec

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert

theorem main_safe (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hw : MainCalls S) : CsemTCB.CSem_safe S p :=
  safe_of_main_specOK (main_ok S hS hw)
    (fun m₀ hm => by
      obtain ⟨x, hx⟩ := mainInit_initMem hm
      exact ⟨x, rfl, hx⟩)
    (fun _ _ _ _ _ _ h => h.2)

theorem fastlz_safe_of_calls
    (hS : LocalStore.ExtHides LibcSpecMay.libcMay)
    (hw : MainCalls LibcSpecMay.libcMay) :
    Testing.FastLZSpec.Stmt.fastlz_safe p :=
  main_safe _ hS hw

end SafeCompCert.CsemDirect.FastLZ
