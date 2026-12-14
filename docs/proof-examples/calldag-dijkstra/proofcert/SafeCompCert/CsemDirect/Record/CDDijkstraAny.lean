import SafeCompCert.Testing.CDDijkstraAnyClientSpec
import SafeCompCert.Testing.CDDijkstraCsemSpec
import SafeCompCert.CsemDirect.CDStmt.AnyConv
import SafeCompCert.CsemDirect.CDStmt.AnyLib
import SafeCompCert.CsemDirect.Record.CDDijkstra
import SafeCompCert.CsemDirect.Pilot.CDDijkLib

namespace SafeCompCert.CsemDirect.Record.CDDijkstraAny

open CompCert SafeCompCert SafeCompCert.CsemTCB
open SafeCompCert.CsemDirect.Record.CDCommon
open SafeCompCert.Testing.CDDijkstraAnyClient (DijkstraLib)
open SafeCompCert.CsemDirect.Pilot.CDDijk

set_option maxRecDepth 100000

theorem mem_DijkstraLib_swap : (⟨"swap", .Internal Testing.CDDijkstraSrc.fn_swap⟩ : CFunDef) ∈ DijkstraLib.funs := by
  simp [DijkstraLib]
theorem mem_DijkstraLib_sift_up : (⟨"sift_up", .Internal Testing.CDDijkstraSrc.fn_sift_up⟩ : CFunDef) ∈ DijkstraLib.funs := by
  simp [DijkstraLib]
theorem mem_DijkstraLib_sift_down : (⟨"sift_down", .Internal Testing.CDDijkstraSrc.fn_sift_down⟩ : CFunDef) ∈ DijkstraLib.funs := by
  simp [DijkstraLib]
theorem mem_DijkstraLib_push : (⟨"push", .Internal Testing.CDDijkstraSrc.fn_push⟩ : CFunDef) ∈ DijkstraLib.funs := by
  simp [DijkstraLib]
theorem mem_DijkstraLib_pop : (⟨"pop", .Internal Testing.CDDijkstraSrc.fn_pop⟩ : CFunDef) ∈ DijkstraLib.funs := by
  simp [DijkstraLib]
theorem mem_DijkstraLib_relax : (⟨"relax", .Internal Testing.CDDijkstraSrc.fn_relax⟩ : CFunDef) ∈ DijkstraLib.funs := by
  simp [DijkstraLib]
theorem mem_DijkstraLib_dijkstra : (⟨"dijkstra", .Internal Testing.CDDijkstraSrc.fn_dijkstra⟩ : CFunDef) ∈ DijkstraLib.funs := by
  simp [DijkstraLib]

theorem covered_DijkstraLib : CsemTCBAnyWF.SafeCAcceptedWF Testing.CDDijkstra.p ∧ ContainsC Testing.CDDijkstra.p DijkstraLib := by
  refine ⟨Record.CDDijkstra.p_eq ▸ ⟨Pilot.CDDijk.wf_p, Pilot.CDDijk.check_p⟩,
    CDStmt.containsC_own (tags := ["graph", "heap"]) (names := []) rfl rfl rfl
      (fun e he => ?_) (fun n hn => ?_)⟩
  · simp only [DijkstraLib, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h : AnyClient.LibCallee Pilot.CDDijk.p "swap" _ :=
        ⟨_, by rw [show NameIdent.ofString "swap" = 23373852 by decide]; exact Pilot.CDDijk.symb_swap,
          Pilot.CDDijk.fptr_swap⟩
      exact Record.CDDijkstra.p_eq ▸ h
    · have h : AnyClient.LibCallee Pilot.CDDijk.p "sift_up" _ :=
        ⟨_, by rw [show NameIdent.ofString "sift_up" = 6149293536412 by decide]; exact Pilot.CDDijk.symb_sift_up,
          Pilot.CDDijk.fptr_sift_up⟩
      exact Record.CDDijkstra.p_eq ▸ h
    · have h : AnyClient.LibCallee Pilot.CDDijk.p "sift_down" _ :=
        ⟨_, by rw [show NameIdent.ofString "sift_down" = 24630724736119964 by decide]; exact Pilot.CDDijk.symb_sift_down,
          Pilot.CDDijk.fptr_sift_down⟩
      exact Record.CDDijkstra.p_eq ▸ h
    · have h : AnyClient.LibCallee Pilot.CDDijk.p "push" _ :=
        ⟨_, by rw [show NameIdent.ofString "push" = 21350297 by decide]; exact Pilot.CDDijk.symb_push,
          Pilot.CDDijk.fptr_push⟩
      exact Record.CDDijkstra.p_eq ▸ h
    · have h : AnyClient.LibCallee Pilot.CDDijk.p "pop" _ :=
        ⟨_, by rw [show NameIdent.ofString "pop" = 366105 by decide]; exact Pilot.CDDijk.symb_pop,
          Pilot.CDDijk.fptr_pop⟩
      exact Record.CDDijkstra.p_eq ▸ h
    · have h : AnyClient.LibCallee Pilot.CDDijk.p "relax" _ :=
        ⟨_, by rw [show NameIdent.ofString "relax" = 1630098331 by decide]; exact Pilot.CDDijk.symb_relax,
          Pilot.CDDijk.fptr_relax⟩
      exact Record.CDDijkstra.p_eq ▸ h
    · have h : AnyClient.LibCallee Pilot.CDDijk.p "dijkstra" _ :=
        ⟨_, by rw [show NameIdent.ofString "dijkstra" = 327342481290381 by decide]; exact Pilot.CDDijk.symb_dijkstra,
          Pilot.CDDijk.fptr_dijkstra⟩
      exact Record.CDDijkstra.p_eq ▸ h
  · cases hn

open Testing.CDDijkstraCsem in
theorem dijkstra_spec_any : Testing.CDDijkstraAnyClient.Stmt.dijkstra_spec_any :=
  CDStmt.spec_any_conv (fun x : DijkVarsC => ⟨x.bg, x.og, x.G, x.src, x.bo, x.oo, x.bd, x.od, x.bw, x.ow, x.bdi, x.odi, x.bdn, x.odn, x.bk, x.ok, x.bv, x.ov⟩)
    (fun _ _ _ h => ⟨by csd_cv h.args_eq, by csd_cv h.graph, by csd_cv h.graph_ok,
      by csd_cv h.no_overflow, by csd_cv h.heap_cap, by csd_cv h.dist_buf, by csd_cv h.done_buf,
      by csd_cv h.hkey_buf, by csd_cv h.hvert_buf, by csd_cv h.blocks⟩)
    (fun _ _ _ _ _ _ h => by csd_post h [CsemDirect.Pilot.CDDijk.dijkstraSpec, DijkPostC])
    (AnyClient.fun_spec_holds_any_of_specOK (sp := CsemDirect.Pilot.CDDijk.dijkstraSpec) libcMay_hides mem_DijkstraLib_dijkstra rfl
      (fun p hacc hc => dijkstra_ok_lib _ libcMay_hides hacc.check (AnyClient.containsC_fun hc mem_DijkstraLib_swap) (AnyClient.containsC_fun hc mem_DijkstraLib_sift_up) (AnyClient.containsC_fun hc mem_DijkstraLib_sift_down) (AnyClient.containsC_fun hc mem_DijkstraLib_push) (AnyClient.containsC_fun hc mem_DijkstraLib_pop) (AnyClient.containsC_fun hc mem_DijkstraLib_relax) (CDStmt.ceAgree_of_compsOf hc rfl)))

open Testing.CDDijkstraCsem in
theorem dijkstra_fun_safe_any : Testing.CDDijkstraAnyClient.Stmt.dijkstra_fun_safe_any :=
  CDStmt.safe_any_conv (fun x : DijkVarsC => ⟨x.bg, x.og, x.G, x.src, x.bo, x.oo, x.bd, x.od, x.bw, x.ow, x.bdi, x.odi, x.bdn, x.odn, x.bk, x.ok, x.bv, x.ov⟩)
    (fun _ _ _ h => ⟨by csd_cv h.args_eq, by csd_cv h.graph, by csd_cv h.graph_ok,
      by csd_cv h.no_overflow, by csd_cv h.heap_cap, by csd_cv h.dist_buf, by csd_cv h.done_buf,
      by csd_cv h.hkey_buf, by csd_cv h.hvert_buf, by csd_cv h.blocks⟩)
    (AnyClient.fun_safe_any_of_specOK (sp := CsemDirect.Pilot.CDDijk.dijkstraSpec) libcMay_hides mem_DijkstraLib_dijkstra rfl
      (fun p hacc hc => dijkstra_ok_lib _ libcMay_hides hacc.check (AnyClient.containsC_fun hc mem_DijkstraLib_swap) (AnyClient.containsC_fun hc mem_DijkstraLib_sift_up) (AnyClient.containsC_fun hc mem_DijkstraLib_sift_down) (AnyClient.containsC_fun hc mem_DijkstraLib_push) (AnyClient.containsC_fun hc mem_DijkstraLib_pop) (AnyClient.containsC_fun hc mem_DijkstraLib_relax) (CDStmt.ceAgree_of_compsOf hc rfl)))

#print axioms dijkstra_spec_any
#print axioms dijkstra_fun_safe_any
#print axioms covered_DijkstraLib

end SafeCompCert.CsemDirect.Record.CDDijkstraAny
