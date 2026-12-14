import SafeCompCert.Testing.CDHeapSortAnyClientSpec
import SafeCompCert.Testing.CDHeapSortCsemSpec
import SafeCompCert.CsemDirect.CDStmt.AnyConv
import SafeCompCert.CsemDirect.CDStmt.AnyLib
import SafeCompCert.CsemDirect.Record.CDHeapSort
import SafeCompCert.CsemDirect.Pilot.CDHeapSort

namespace SafeCompCert.CsemDirect.Record.CDHeapSortAny

open CompCert SafeCompCert SafeCompCert.CsemTCB
open SafeCompCert.CsemDirect.Record.CDCommon
open SafeCompCert.Testing.CDHeapSortAnyClient (HeapSortLib)
open SafeCompCert.CsemDirect.Pilot.CDHeap

set_option maxRecDepth 100000

theorem mem_HeapSortLib_swap : (⟨"swap", .Internal Testing.CDHeapSortSrc.fn_swap⟩ : CFunDef) ∈ HeapSortLib.funs := by
  simp [HeapSortLib]
theorem mem_HeapSortLib_sift_down : (⟨"sift_down", .Internal Testing.CDHeapSortSrc.fn_sift_down⟩ : CFunDef) ∈ HeapSortLib.funs := by
  simp [HeapSortLib]
theorem mem_HeapSortLib_heapify : (⟨"heapify", .Internal Testing.CDHeapSortSrc.fn_heapify⟩ : CFunDef) ∈ HeapSortLib.funs := by
  simp [HeapSortLib]
theorem mem_HeapSortLib_heap_sort : (⟨"heap_sort", .Internal Testing.CDHeapSortSrc.fn_heap_sort⟩ : CFunDef) ∈ HeapSortLib.funs := by
  simp [HeapSortLib]

theorem covered_HeapSortLib : CsemTCBAnyWF.SafeCAcceptedWF Testing.CDHeapSort.p ∧ ContainsC Testing.CDHeapSort.p HeapSortLib := by
  refine ⟨Record.CDHeapSort.p_eq ▸ ⟨Pilot.CDHeap.wf_p, Pilot.CDHeap.check_p⟩,
    CDStmt.containsC_own (tags := []) (names := []) rfl rfl rfl
      (fun e he => ?_) (fun n hn => ?_)⟩
  · simp only [HeapSortLib, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · have h : AnyClient.LibCallee Pilot.CDHeap.p "swap" _ :=
        ⟨_, by rw [show NameIdent.ofString "swap" = 23373852 by decide]; exact Pilot.CDHeap.symb_swap,
          Pilot.CDHeap.fptr_swap⟩
      exact Record.CDHeapSort.p_eq ▸ h
    · have h : AnyClient.LibCallee Pilot.CDHeap.p "sift_down" _ :=
        ⟨_, by rw [show NameIdent.ofString "sift_down" = 24630724736119964 by decide]; exact Pilot.CDHeap.symb_sift_down,
          Pilot.CDHeap.fptr_sift_down⟩
      exact Record.CDHeapSort.p_eq ▸ h
    · have h : AnyClient.LibCallee Pilot.CDHeap.p "heapify" _ :=
        ⟨_, by rw [show NameIdent.ofString "heapify" = 6750923432849 by decide]; exact Pilot.CDHeap.symb_heapify,
          Pilot.CDHeap.fptr_heapify⟩
      exact Record.CDHeapSort.p_eq ▸ h
    · have h : AnyClient.LibCallee Pilot.CDHeap.p "heap_sort" _ :=
        ⟨_, by rw [show NameIdent.ofString "heap_sort" = 26297600468886417 by decide]; exact Pilot.CDHeap.symb_heap_sort,
          Pilot.CDHeap.fptr_heap_sort⟩
      exact Record.CDHeapSort.p_eq ▸ h
  · cases hn

open Testing.CDHeapSortCsem in
theorem heapSort_spec_any : Testing.CDHeapSortAnyClient.Stmt.heapSort_spec_any :=
  CDStmt.spec_any_conv (fun x : HeapSortVarsC => ⟨x.b, x.ofs, x.l⟩)
    (fun _ _ _ h => ⟨by csd_cv h.args_eq, by csd_cv h.arr, by csd_cv h.nowrap,
      by csd_cv h.len_bound⟩)
    (fun _ _ _ _ _ _ h => by csd_post h [CsemDirect.Pilot.CDHeap.heapSortSpec, HeapSortPostC])
    (AnyClient.fun_spec_holds_any_of_specOK (sp := CsemDirect.Pilot.CDHeap.heapSortSpec) libcMay_hides mem_HeapSortLib_heap_sort rfl
      (fun p hacc hc => heap_sort_ok_lib _ libcMay_hides hacc.check (AnyClient.containsC_fun hc mem_HeapSortLib_swap) (AnyClient.containsC_fun hc mem_HeapSortLib_sift_down) (AnyClient.containsC_fun hc mem_HeapSortLib_heapify)))

open Testing.CDHeapSortCsem in
theorem heapSort_fun_safe_any : Testing.CDHeapSortAnyClient.Stmt.heapSort_fun_safe_any :=
  CDStmt.safe_any_conv (fun x : HeapSortVarsC => ⟨x.b, x.ofs, x.l⟩)
    (fun _ _ _ h => ⟨by csd_cv h.args_eq, by csd_cv h.arr, by csd_cv h.nowrap,
      by csd_cv h.len_bound⟩)
    (AnyClient.fun_safe_any_of_specOK (sp := CsemDirect.Pilot.CDHeap.heapSortSpec) libcMay_hides mem_HeapSortLib_heap_sort rfl
      (fun p hacc hc => heap_sort_ok_lib _ libcMay_hides hacc.check (AnyClient.containsC_fun hc mem_HeapSortLib_swap) (AnyClient.containsC_fun hc mem_HeapSortLib_sift_down) (AnyClient.containsC_fun hc mem_HeapSortLib_heapify)))

#print axioms heapSort_spec_any
#print axioms heapSort_fun_safe_any
#print axioms covered_HeapSortLib

end SafeCompCert.CsemDirect.Record.CDHeapSortAny
