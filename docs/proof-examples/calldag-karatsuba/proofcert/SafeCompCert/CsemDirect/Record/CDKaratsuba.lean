import SafeCompCert.Testing.CDKaratsubaCsemSpec
import SafeCompCert.CsemDirect.Record.CDCommon
import SafeCompCert.CsemDirect.Pilot.CDKaraTop

namespace SafeCompCert.CsemDirect.Record.CDKaratsuba

open CompCert SafeCompCert
open SafeCompCert.CsemDirect.Record.CDCommon

set_option maxRecDepth 100000

theorem p_eq : CsemDirect.Pilot.CDKara.p = Testing.CDKaratsuba.p := by with_unfolding_all rfl

open Testing.CDKaratsubaCsem in
theorem karatsuba_spec : Testing.CDKaratsubaCsem.Stmt.karatsuba_spec :=
  spec_conv (fun x : KaratsubaVarsC => ⟨x.ab, x.ao, x.al, x.bb, x.bo, x.bl, x.cb, x.co, x.wb, x.wo, x.base⟩)
    (fun _ _ _ h => ⟨by csd_cv h.args_eq, by csd_cv h.len_eq, by csd_cv h.arrA, by csd_cv h.arrB,
      by csd_cv h.writC, by csd_cv h.writW, by csd_cv h.nowrapA, by csd_cv h.nowrapB,
      by csd_cv h.nowrapC, by csd_cv h.nowrapW, by csd_cv h.disjAC, by csd_cv h.disjBC,
      by csd_cv h.disjAW, by csd_cv h.disjBW, by csd_cv h.disjCW, by csd_cv h.len_int,
      by csd_cv h.base_ge, by csd_cv h.base_le, by csd_cv h.digitsA, by csd_cv h.digitsB⟩)
    (fun _ _ _ _ _ _ h => by csd_post h [CsemDirect.Pilot.CDKara.karatsubaSpec, KaratsubaPostC])
    (p_eq ▸ CsemDirect.Pilot.CDKara.karatsuba_spec _ libcMay_hides)

open Testing.CDKaratsubaCsem in
theorem karatsuba_fun_safe : Testing.CDKaratsubaCsem.Stmt.karatsuba_fun_safe :=
  safe_conv (fun x : KaratsubaVarsC => ⟨x.ab, x.ao, x.al, x.bb, x.bo, x.bl, x.cb, x.co, x.wb, x.wo, x.base⟩)
    (fun _ _ _ h => ⟨by csd_cv h.args_eq, by csd_cv h.len_eq, by csd_cv h.arrA, by csd_cv h.arrB,
      by csd_cv h.writC, by csd_cv h.writW, by csd_cv h.nowrapA, by csd_cv h.nowrapB,
      by csd_cv h.nowrapC, by csd_cv h.nowrapW, by csd_cv h.disjAC, by csd_cv h.disjBC,
      by csd_cv h.disjAW, by csd_cv h.disjBW, by csd_cv h.disjCW, by csd_cv h.len_int,
      by csd_cv h.base_ge, by csd_cv h.base_le, by csd_cv h.digitsA, by csd_cv h.digitsB⟩)
    (p_eq ▸ CsemDirect.Pilot.CDKara.karatsuba_fun_safe _ libcMay_hides)

theorem karatsuba_safe : Testing.CDKaratsubaCsem.Stmt.karatsuba_safe := by
  have h := CsemDirect.Pilot.CDKara.karatsuba_safe _ libcMay_hides
  rw [p_eq] at h
  exact h

#print axioms karatsuba_spec
#print axioms karatsuba_fun_safe
#print axioms karatsuba_safe

end SafeCompCert.CsemDirect.Record.CDKaratsuba
