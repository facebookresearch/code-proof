import SafeCompCert.Testing.CDHeapSortCsemSpec
import SafeCompCert.CsemDirect.Record.CDCommon
import SafeCompCert.CsemDirect.Pilot.CDHeapTop

namespace SafeCompCert.CsemDirect.Record.CDHeapSort

open CompCert SafeCompCert
open SafeCompCert.CsemDirect.Record.CDCommon

set_option maxRecDepth 100000

theorem p_eq : CsemDirect.Pilot.CDHeap.p = Testing.CDHeapSort.p := by with_unfolding_all rfl

open Testing.CDHeapSortCsem in
theorem heapSort_spec : Testing.CDHeapSortCsem.Stmt.heapSort_spec :=
  spec_conv (fun x : HeapSortVarsC => ⟨x.b, x.ofs, x.l⟩)
    (fun _ _ _ h => ⟨by csd_cv h.args_eq, by csd_cv h.arr, by csd_cv h.nowrap,
      by csd_cv h.len_bound⟩)
    (fun _ _ _ _ _ _ h => by csd_post h [CsemDirect.Pilot.CDHeap.heapSortSpec, HeapSortPostC])
    (p_eq ▸ CsemDirect.Pilot.CDHeap.heapSort_spec _ libcMay_hides)

open Testing.CDHeapSortCsem in
theorem heapSort_fun_safe : Testing.CDHeapSortCsem.Stmt.heapSort_fun_safe :=
  safe_conv (fun x : HeapSortVarsC => ⟨x.b, x.ofs, x.l⟩)
    (fun _ _ _ h => ⟨by csd_cv h.args_eq, by csd_cv h.arr, by csd_cv h.nowrap,
      by csd_cv h.len_bound⟩)
    (p_eq ▸ CsemDirect.Pilot.CDHeap.heapSort_fun_safe _ libcMay_hides)

theorem heapSort_safe : Testing.CDHeapSortCsem.Stmt.heapSort_safe := by
  have h := CsemDirect.Pilot.CDHeap.heapSort_safe _ libcMay_hides
  rw [p_eq] at h
  exact h

#print axioms heapSort_spec
#print axioms heapSort_fun_safe
#print axioms heapSort_safe

end SafeCompCert.CsemDirect.Record.CDHeapSort
