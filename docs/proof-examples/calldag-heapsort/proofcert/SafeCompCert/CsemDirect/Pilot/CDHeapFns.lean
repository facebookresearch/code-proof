import SafeCompCert.CsemDirect.Pilot.CDHeapSwap
import SafeCompCert.CsemDirect.Pilot.CDHeapSift
import SafeCompCert.CsemDirect.Pilot.CDHeapHeapify
import SafeCompCert.CsemDirect.Pilot.CDHeapSort
import SafeCompCert.CsemDirect.Pilot.CDHeapMain

namespace SafeCompCert
namespace CsemDirect
namespace Pilot
namespace CDHeap

open CompCert WP AnyClient

set_option maxRecDepth 100000

theorem swap_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_swap (swapSpec.full ge fdC_swap) :=
  swap_ok_lib S hS check_p

theorem sift_down_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_sift_down (siftSpec.full ge fdC_sift_down) :=
  sift_down_ok_lib S hS check_p callee_swap

theorem heapify_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_heapify (heapifySpec.full ge fdC_heapify) :=
  heapify_ok_lib S hS check_p callee_swap callee_sift_down

end CDHeap
end Pilot
end CsemDirect
end SafeCompCert
