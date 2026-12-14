import SafeCompCert.Testing.CDKaratsubaAnyClientSpec
import SafeCompCert.Testing.CDKaratsubaCsemSpec
import SafeCompCert.CsemDirect.CDStmt.AnyConv
import SafeCompCert.CsemDirect.CDStmt.AnyLib
import SafeCompCert.CsemDirect.Record.CDKaratsuba
import SafeCompCert.CsemDirect.Pilot.CDKaraFns

namespace SafeCompCert.CsemDirect.Record.CDKaratsubaAny

open CompCert SafeCompCert SafeCompCert.CsemTCB
open SafeCompCert.CsemDirect.Record.CDCommon
open SafeCompCert.Testing.CDKaratsubaAnyClient (KaratsubaLib)
open SafeCompCert.CsemDirect.Pilot.CDKara (karatsuba_ok_lib)

set_option maxRecDepth 100000

theorem mem_KaratsubaLib_add_num : (⟨"add_num", .Internal Testing.CDKaratsubaSrc.fn_add_num⟩ : CFunDef) ∈ KaratsubaLib.funs := by
  simp [KaratsubaLib]
theorem mem_KaratsubaLib_sub_num : (⟨"sub_num", .Internal Testing.CDKaratsubaSrc.fn_sub_num⟩ : CFunDef) ∈ KaratsubaLib.funs := by
  simp [KaratsubaLib]
theorem mem_KaratsubaLib_add_shifted : (⟨"add_shifted", .Internal Testing.CDKaratsubaSrc.fn_add_shifted⟩ : CFunDef) ∈ KaratsubaLib.funs := by
  simp [KaratsubaLib]
theorem mem_KaratsubaLib_schoolbook : (⟨"schoolbook", .Internal Testing.CDKaratsubaSrc.fn_schoolbook⟩ : CFunDef) ∈ KaratsubaLib.funs := by
  simp [KaratsubaLib]
theorem mem_KaratsubaLib_kara : (⟨"kara", .Internal Testing.CDKaratsubaSrc.fn_kara⟩ : CFunDef) ∈ KaratsubaLib.funs := by
  simp [KaratsubaLib]
theorem mem_KaratsubaLib_karatsuba : (⟨"karatsuba", .Internal Testing.CDKaratsubaSrc.fn_karatsuba⟩ : CFunDef) ∈ KaratsubaLib.funs := by
  simp [KaratsubaLib]

theorem covered_KaratsubaLib : CsemTCBAnyWF.SafeCAcceptedWF Testing.CDKaratsuba.p ∧ ContainsC Testing.CDKaratsuba.p KaratsubaLib := by
  refine ⟨Record.CDKaratsuba.p_eq ▸ ⟨Pilot.CDKara.wf_p, Pilot.CDKara.check_p⟩,
    CDStmt.containsC_own (tags := []) (names := []) rfl rfl rfl
      (fun e he => ?_) (fun n hn => ?_)⟩
  · simp only [KaratsubaLib, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · have h : AnyClient.LibCallee Pilot.CDKara.p "add_num" _ :=
        ⟨_, by rw [show NameIdent.ofString "add_num" = 5942489437002 by decide]; exact Pilot.CDKara.symb_add_num,
          Pilot.CDKara.fptr_add_num⟩
      exact Record.CDKaratsuba.p_eq ▸ h
    · have h : AnyClient.LibCallee Pilot.CDKara.p "sub_num" _ :=
        ⟨_, by rw [show NameIdent.ofString "sub_num" = 5942489429916 by decide]; exact Pilot.CDKara.symb_sub_num,
          Pilot.CDKara.fptr_sub_num⟩
      exact Record.CDKaratsuba.p_eq ▸ h
    · have h : AnyClient.LibCallee Pilot.CDKara.p "add_shifted" _ :=
        ⟨_, by rw [show NameIdent.ofString "add_shifted" = 89035387434572501834 by decide]; exact Pilot.CDKara.symb_add_shifted,
          Pilot.CDKara.fptr_add_shifted⟩
      exact Record.CDKaratsuba.p_eq ▸ h
    · have h : AnyClient.LibCallee Pilot.CDKara.p "schoolbook" _ :=
        ⟨_, by rw [show NameIdent.ofString "schoolbook" = 1520071206225646364 by decide]; exact Pilot.CDKara.symb_schoolbook,
          Pilot.CDKara.fptr_schoolbook⟩
      exact Record.CDKaratsuba.p_eq ▸ h
    · have h : AnyClient.LibCallee Pilot.CDKara.p "kara" _ :=
        ⟨_, by rw [show NameIdent.ofString "kara" = 19509908 by decide]; exact Pilot.CDKara.symb_kara,
          Pilot.CDKara.fptr_kara⟩
      exact Record.CDKaratsuba.p_eq ▸ h
    · have h : AnyClient.LibCallee Pilot.CDKara.p "karatsuba" _ :=
        ⟨_, by rw [show NameIdent.ofString "karatsuba" = 20879618926555796 by decide]; exact Pilot.CDKara.symb_karatsuba,
          Pilot.CDKara.fptr_karatsuba⟩
      exact Record.CDKaratsuba.p_eq ▸ h
  · cases hn

open Testing.CDKaratsubaCsem in
theorem karatsuba_spec_any : Testing.CDKaratsubaAnyClient.Stmt.karatsuba_spec_any :=
  CDStmt.spec_any_conv (fun x : KaratsubaVarsC => ⟨x.ab, x.ao, x.al, x.bb, x.bo, x.bl, x.cb, x.co, x.wb, x.wo, x.base⟩)
    (fun _ _ _ h => ⟨by csd_cv h.args_eq, by csd_cv h.len_eq, by csd_cv h.arrA, by csd_cv h.arrB,
      by csd_cv h.writC, by csd_cv h.writW, by csd_cv h.nowrapA, by csd_cv h.nowrapB,
      by csd_cv h.nowrapC, by csd_cv h.nowrapW, by csd_cv h.disjAC, by csd_cv h.disjBC,
      by csd_cv h.disjAW, by csd_cv h.disjBW, by csd_cv h.disjCW, by csd_cv h.len_int,
      by csd_cv h.base_ge, by csd_cv h.base_le, by csd_cv h.digitsA, by csd_cv h.digitsB⟩)
    (fun _ _ _ _ _ _ h => by csd_post h [CsemDirect.Pilot.CDKara.karatsubaSpec, KaratsubaPostC])
    (AnyClient.fun_spec_holds_any_of_specOK (sp := CsemDirect.Pilot.CDKara.karatsubaSpec) libcMay_hides mem_KaratsubaLib_karatsuba rfl
      (fun p hacc hc => karatsuba_ok_lib _ libcMay_hides hacc.check (AnyClient.containsC_fun hc mem_KaratsubaLib_add_num) (AnyClient.containsC_fun hc mem_KaratsubaLib_sub_num) (AnyClient.containsC_fun hc mem_KaratsubaLib_add_shifted) (AnyClient.containsC_fun hc mem_KaratsubaLib_schoolbook) (AnyClient.containsC_fun hc mem_KaratsubaLib_kara) (AnyClient.containsC_fun hc mem_KaratsubaLib_karatsuba)))

open Testing.CDKaratsubaCsem in
theorem karatsuba_fun_safe_any : Testing.CDKaratsubaAnyClient.Stmt.karatsuba_fun_safe_any :=
  CDStmt.safe_any_conv (fun x : KaratsubaVarsC => ⟨x.ab, x.ao, x.al, x.bb, x.bo, x.bl, x.cb, x.co, x.wb, x.wo, x.base⟩)
    (fun _ _ _ h => ⟨by csd_cv h.args_eq, by csd_cv h.len_eq, by csd_cv h.arrA, by csd_cv h.arrB,
      by csd_cv h.writC, by csd_cv h.writW, by csd_cv h.nowrapA, by csd_cv h.nowrapB,
      by csd_cv h.nowrapC, by csd_cv h.nowrapW, by csd_cv h.disjAC, by csd_cv h.disjBC,
      by csd_cv h.disjAW, by csd_cv h.disjBW, by csd_cv h.disjCW, by csd_cv h.len_int,
      by csd_cv h.base_ge, by csd_cv h.base_le, by csd_cv h.digitsA, by csd_cv h.digitsB⟩)
    (AnyClient.fun_safe_any_of_specOK (sp := CsemDirect.Pilot.CDKara.karatsubaSpec) libcMay_hides mem_KaratsubaLib_karatsuba rfl
      (fun p hacc hc => karatsuba_ok_lib _ libcMay_hides hacc.check (AnyClient.containsC_fun hc mem_KaratsubaLib_add_num) (AnyClient.containsC_fun hc mem_KaratsubaLib_sub_num) (AnyClient.containsC_fun hc mem_KaratsubaLib_add_shifted) (AnyClient.containsC_fun hc mem_KaratsubaLib_schoolbook) (AnyClient.containsC_fun hc mem_KaratsubaLib_kara) (AnyClient.containsC_fun hc mem_KaratsubaLib_karatsuba)))

#print axioms karatsuba_spec_any
#print axioms karatsuba_fun_safe_any
#print axioms covered_KaratsubaLib

end SafeCompCert.CsemDirect.Record.CDKaratsubaAny
