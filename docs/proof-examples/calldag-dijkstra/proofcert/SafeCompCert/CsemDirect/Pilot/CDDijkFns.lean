import SafeCompCert.CsemDirect.Pilot.CDDijkSwap
import SafeCompCert.CsemDirect.Pilot.CDDijkPushPop
import SafeCompCert.CsemDirect.Pilot.CDDijkRelax
import SafeCompCert.CsemDirect.Pilot.CDDijkLib
import SafeCompCert.CsemDirect.Pilot.CDDijkMain

namespace SafeCompCert
namespace CsemDirect
namespace Pilot
namespace CDDijk

open CompCert WP AnyClient

set_option maxRecDepth 100000

theorem callee_swap_fn : AnyClient.LibCallee p "swap" fdC_swap := by
  refine ⟨swap_blk, ?_, fptr_swap⟩
  rw [show NameIdent.ofString "swap" = 23373852 by decide]
  exact symb_swap

theorem callee_sift_up_fn : AnyClient.LibCallee p "sift_up" fdC_sift_up := by
  refine ⟨sift_up_blk, ?_, fptr_sift_up⟩
  rw [show NameIdent.ofString "sift_up" = 6149293536412 by decide]
  exact symb_sift_up

theorem callee_sift_down_fn : AnyClient.LibCallee p "sift_down" fdC_sift_down := by
  refine ⟨sift_down_blk, ?_, fptr_sift_down⟩
  rw [show NameIdent.ofString "sift_down" = 24630724736119964 by decide]
  exact symb_sift_down

theorem callee_push_fn : AnyClient.LibCallee p "push" fdC_push := by
  refine ⟨push_blk, ?_, fptr_push⟩
  rw [show NameIdent.ofString "push" = 21350297 by decide]
  exact symb_push

theorem callee_pop_fn : AnyClient.LibCallee p "pop" fdC_pop := by
  refine ⟨pop_blk, ?_, fptr_pop⟩
  rw [show NameIdent.ofString "pop" = 366105 by decide]
  exact symb_pop

theorem callee_relax_fn : AnyClient.LibCallee p "relax" fdC_relax := by
  refine ⟨relax_blk, ?_, fptr_relax⟩
  rw [show NameIdent.ofString "relax" = 1630098331 by decide]
  exact symb_relax

theorem callee_dijkstra_fn : AnyClient.LibCallee p "dijkstra" fdC_dijkstra := by
  refine ⟨dijkstra_blk, ?_, fptr_dijkstra⟩
  rw [show NameIdent.ofString "dijkstra" = 327342481290381 by decide]
  exact symb_dijkstra

theorem tagsDijk_eq_fn : tagsDijk =
    [NameIdent.ofString "graph", NameIdent.ofString "heap"] := by
  simp only [tagsDijk, List.map_cons, List.map_nil]

theorem hag_own_fn : AnyClient.CeAgree ge.genvCenv ceDijk tagsDijk := by
  intro id hid
  rw [tagsDijk_eq_fn] at hid
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hid
  rcases hid with rfl | rfl <;> with_unfolding_all rfl

theorem dijkstra_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_dijkstra (dijkstraSpec.full ge fdC_dijkstra) :=
  dijkstra_ok_lib S hS check_p callee_swap_fn callee_sift_up_fn
    callee_sift_down_fn callee_push_fn callee_pop_fn callee_relax_fn hag_own_fn

theorem dijkstra_okI (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_dijkstra (dijkstraSpecI.full ge fdC_dijkstra) :=
  dijkstra_ok_libI S hS check_p callee_swap_fn callee_sift_up_fn
    callee_sift_down_fn callee_push_fn callee_pop_fn callee_relax_fn hag_own_fn

theorem swap_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_swap (swapSpec.full ge fdC_swap) :=
  swap_ok_lib S hS check_p callee_sift_up_fn callee_sift_down_fn
    callee_push_fn callee_pop_fn callee_relax_fn callee_dijkstra_fn hag_own_fn

theorem sift_up_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_sift_up (siftUpSpec.full ge fdC_sift_up) :=
  sift_up_ok_lib S hS check_p callee_swap_fn callee_sift_down_fn
    callee_push_fn callee_pop_fn callee_relax_fn callee_dijkstra_fn hag_own_fn

theorem sift_down_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_sift_down (siftDownSpec.full ge fdC_sift_down) :=
  sift_down_ok_lib S hS check_p callee_swap_fn callee_sift_up_fn
    callee_push_fn callee_pop_fn callee_relax_fn callee_dijkstra_fn hag_own_fn

theorem push_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_push (pushSpec.full ge fdC_push) :=
  push_ok_lib S hS check_p callee_swap_fn callee_sift_up_fn
    callee_sift_down_fn callee_pop_fn callee_relax_fn callee_dijkstra_fn hag_own_fn

theorem pop_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_pop (popSpec.full ge fdC_pop) :=
  pop_ok_lib S hS check_p callee_swap_fn callee_sift_up_fn
    callee_sift_down_fn callee_push_fn callee_relax_fn callee_dijkstra_fn hag_own_fn

theorem relax_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_relax (relaxSpec.full ge fdC_relax) :=
  relax_ok_lib S hS check_p callee_swap_fn callee_sift_up_fn
    callee_sift_down_fn callee_push_fn callee_pop_fn callee_dijkstra_fn hag_own_fn

theorem main_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_main (mainSpec.full ge fdC_main) :=
  main_core_mn S hS (dijkstra_okI S hS)

end CDDijk
end Pilot
end CsemDirect
end SafeCompCert
