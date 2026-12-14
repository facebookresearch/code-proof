import SafeCompCert.Testing.CDDijkstraCsemSpec
import SafeCompCert.CsemDirect.Record.CDCommon
import SafeCompCert.CsemDirect.Pilot.CDDijkTop

namespace SafeCompCert.CsemDirect.Record.CDDijkstra

open CompCert SafeCompCert
open SafeCompCert.CsemDirect.Record.CDCommon

set_option maxRecDepth 100000

theorem p_eq : CsemDirect.Pilot.CDDijk.p = Testing.CDDijkstra.p := by with_unfolding_all rfl

open Testing.CDDijkstraCsem in
theorem dijkstra_spec : Testing.CDDijkstraCsem.Stmt.dijkstra_spec :=
  spec_conv (fun x : DijkVarsC => ⟨x.bg, x.og, x.G, x.src, x.bo, x.oo, x.bd, x.od, x.bw, x.ow, x.bdi, x.odi, x.bdn, x.odn, x.bk, x.ok, x.bv, x.ov⟩)
    (fun _ _ _ h => ⟨by csd_cv h.args_eq, by csd_cv h.graph, by csd_cv h.graph_ok,
      by csd_cv h.no_overflow, by csd_cv h.heap_cap, by csd_cv h.dist_buf, by csd_cv h.done_buf,
      by csd_cv h.hkey_buf, by csd_cv h.hvert_buf, by csd_cv h.blocks⟩)
    (fun _ _ _ _ _ _ h => by csd_post h [CsemDirect.Pilot.CDDijk.dijkstraSpec, DijkPostC])
    (p_eq ▸ CsemDirect.Pilot.CDDijk.dijkstra_spec _ libcMay_hides)

open Testing.CDDijkstraCsem in
theorem dijkstra_fun_safe : Testing.CDDijkstraCsem.Stmt.dijkstra_fun_safe :=
  safe_conv (fun x : DijkVarsC => ⟨x.bg, x.og, x.G, x.src, x.bo, x.oo, x.bd, x.od, x.bw, x.ow, x.bdi, x.odi, x.bdn, x.odn, x.bk, x.ok, x.bv, x.ov⟩)
    (fun _ _ _ h => ⟨by csd_cv h.args_eq, by csd_cv h.graph, by csd_cv h.graph_ok,
      by csd_cv h.no_overflow, by csd_cv h.heap_cap, by csd_cv h.dist_buf, by csd_cv h.done_buf,
      by csd_cv h.hkey_buf, by csd_cv h.hvert_buf, by csd_cv h.blocks⟩)
    (p_eq ▸ CsemDirect.Pilot.CDDijk.dijkstra_fun_safe _ libcMay_hides)

theorem dijkstra_safe : Testing.CDDijkstraCsem.Stmt.dijkstra_safe := by
  have h := CsemDirect.Pilot.CDDijk.dijkstra_safe _ libcMay_hides
  rw [p_eq] at h
  exact h

#print axioms dijkstra_spec
#print axioms dijkstra_fun_safe
#print axioms dijkstra_safe

end SafeCompCert.CsemDirect.Record.CDDijkstra
