import SafeCompCert.CsemDirect.Pilot.CDDijkBody
import SafeCompCert.CsemDirect.Pilot.CDDijkDijk
import SafeCompCert.CsemDirect.Pilot.CDDijkRelax
import SafeCompCert.CsemDirect.Pilot.CDDijkSwap

namespace SafeCompCert
namespace CsemDirect
namespace Pilot
namespace CDDijk

open CompCert SafeCompCert.Testing.CDDijkstraSrc
open SafeCompCert.Testing.CDGraph SafeCompCert.Testing.CDGraph2
open SafeCompCert.Testing.CDSupport (fldPtr ValidBlk RangesDisjoint StructDisjoint)
open SafeCompCert.Testing.CDDijkstraInv (Walk DGraphOk NoOverflow DijkPost)
open SafeCompCert.Testing.CDDijkstraCsem

theorem dijkstra_ok_libI (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true)
    (h_swap : AnyClient.LibCallee p "swap" fdC_swap)
    (h_sift_up : AnyClient.LibCallee p "sift_up" fdC_sift_up)
    (h_sift_down : AnyClient.LibCallee p "sift_down" fdC_sift_down)
    (h_push : AnyClient.LibCallee p "push" fdC_push)
    (h_pop : AnyClient.LibCallee p "pop" fdC_pop)
    (h_relax : AnyClient.LibCallee p "relax" fdC_relax)
    (hag : AnyClient.CeAgree (globalenvC p).genvCenv ceDijk tagsDijk) :
    Transport.SpecOK S p fdC_dijkstra (dijkstraSpecI.full (globalenvC p) fdC_dijkstra) :=
  dijkstra_body_dbC S hS hp
    (push_core_dj2 S hS hp h_swap h_sift_up hag)
    (pop_core_dj2 S hS hp h_swap h_sift_down hag)
    (relax_core_rl S hS hp h_swap h_sift_up h_push hag)
    h_push h_pop h_relax hag

theorem dijkstra_ok_lib (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true)
    (h_swap : AnyClient.LibCallee p "swap" fdC_swap)
    (h_sift_up : AnyClient.LibCallee p "sift_up" fdC_sift_up)
    (h_sift_down : AnyClient.LibCallee p "sift_down" fdC_sift_down)
    (h_push : AnyClient.LibCallee p "push" fdC_push)
    (h_pop : AnyClient.LibCallee p "pop" fdC_pop)
    (h_relax : AnyClient.LibCallee p "relax" fdC_relax)
    (hag : AnyClient.CeAgree (globalenvC p).genvCenv ceDijk tagsDijk) :
    Transport.SpecOK S p fdC_dijkstra (dijkstraSpec.full (globalenvC p) fdC_dijkstra) :=
  WP.specOK_imp
    (dijkstra_ok_libI S hS hp h_swap h_sift_up h_sift_down h_push h_pop h_relax hag)
    (fun _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h.1)

end CDDijk
end Pilot
end CsemDirect
end SafeCompCert
