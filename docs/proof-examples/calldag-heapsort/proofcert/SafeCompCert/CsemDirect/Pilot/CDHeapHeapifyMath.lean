import SafeCompCert.CsemDirect.Pilot.CDHeapSpec
import SafeCompCert.CsemDirect.Pilot.CDHeapMath
import SafeCompCert.CsemDirect.WP.Div

namespace SafeCompCert
namespace CsemDirect
namespace Pilot
namespace CDHeap

open CompCert SafeCompCert.Testing.CDHeapSortSrc
open SafeCompCert.Testing.CDHeapSortCsem
open WP

theorem hfy_heapAt_of_leaf {l : List Int} {bnd rt : Nat} (h : bnd ≤ 2 * rt + 1) :
    HeapAt l bnd rt := by
  intro i hi c hc hcb
  have hle := inSub_le hi
  rcases hc with rfl | rfl <;> exact (by omega : False).elim

theorem hfy_heapAt_sub {l : List Int} {bnd rt j : Nat} (hj : InSub rt j)
    (h : HeapAt l bnd rt) : HeapAt l bnd j :=
  fun i hi => h i (inSub_trans hj hi)

theorem hfy_div2_sem (ce : CompositeEnv) (m : Mem) {n : Nat} (hn : n ≤ 1073741824) :
    semBinaryOperation ce .Odiv (.Vint (Wrd.repr 32 (n : Int))) (.Tint .I32 .Signed noattr)
        (.Vint (Wrd.repr 32 2)) (.Tint .I32 .Signed noattr) m =
      some (.Vint (Wrd.repr 32 ((n / 2 : Nat) : Int))) := by
  rw [semDiv_int_pos _ (by decide) (by decide),
    divs_repr (by decide) ⟨Int.natCast_nonneg _, by omega⟩ (by decide),
    Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _),
    show ((n : Int) / 2) = ((n / 2 : Nat) : Int) from (Int.natCast_ediv n 2).symm]

end CDHeap
end Pilot
end CsemDirect
end SafeCompCert
