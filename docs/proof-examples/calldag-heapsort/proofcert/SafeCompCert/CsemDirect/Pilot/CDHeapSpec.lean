import SafeCompCert.CsemDirect.Pilot.CDHeapProg
import SafeCompCert.Testing.CDHeapSortCsemSpec
import SafeCompCert.Testing.CDSortsSpec

namespace SafeCompCert
namespace CsemDirect
namespace Pilot
namespace CDHeap

open CompCert SafeCompCert.Testing.CDHeapSortSrc
open SafeCompCert.Testing.CDHeapSortCsem
open WP

def ArrFP (b : Block) (ofs : Ptrofs) (n : Nat) : Mem.LocPred :=
  locRange b (Ptrofs.unsigned ofs) (Ptrofs.unsigned ofs + 4 * n)

inductive InSub (rt : Nat) : Nat → Prop
  | root : InSub rt rt
  | left {i : Nat} : InSub rt i → InSub rt (2 * i + 1)
  | right {i : Nat} : InSub rt i → InSub rt (2 * i + 2)

def HeapAt (l : List Int) (bnd rt : Nat) : Prop :=
  ∀ i : Nat, InSub rt i → ∀ c : Nat, (c = 2 * i + 1 ∨ c = 2 * i + 2) → c < bnd →
    l.getD c 0 ≤ l.getD i 0

def HeapExc (l : List Int) (bnd rt : Nat) : Prop :=
  ∀ i : Nat, InSub rt i → i ≠ rt → ∀ c : Nat, (c = 2 * i + 1 ∨ c = 2 * i + 2) →
    c < bnd → l.getD c 0 ≤ l.getD i 0

def Heap (l : List Int) (bnd : Nat) : Prop :=
  ∀ i c : Nat, (c = 2 * i + 1 ∨ c = 2 * i + 2) → c < bnd → l.getD c 0 ≤ l.getD i 0

structure SwapV where
  b : Block
  ofs : Ptrofs
  l : List Int
  i : Nat
  j : Nat

def swapSpec : Spec where
  X := SwapV
  Pre := fun m args x =>
    args = [.Vptr x.b x.ofs, .Vint (Wrd.repr 32 x.i), .Vint (Wrd.repr 32 x.j)] ∧
      ArrayAt m x.b (Ptrofs.unsigned x.ofs) x.l ∧
      Ptrofs.unsigned x.ofs + 4 * x.l.length ≤ Ptrofs.maxUnsigned + 1 ∧
      x.i < x.l.length ∧ x.j < x.l.length ∧ x.l.length ≤ 2147483647
  Post := fun x _ m t v m' =>
    t = E0 ∧ v = .Vundef ∧
      ArrayAt m' x.b (Ptrofs.unsigned x.ofs)
        (SafeCompCert.Testing.CDSortsSpec.swapList x.l x.i x.j) ∧
      Modifies (ArrFP x.b x.ofs x.l.length) m m' ∧
      PermsGe (fun _ _ => True) m m'

structure SiftV where
  b : Block
  ofs : Ptrofs
  l : List Int
  rt : Nat
  bnd : Nat

def siftSpec : Spec where
  X := SiftV
  Pre := fun m args x =>
    args = [.Vptr x.b x.ofs, .Vint (Wrd.repr 32 x.rt), .Vint (Wrd.repr 32 x.bnd)] ∧
      ArrayAt m x.b (Ptrofs.unsigned x.ofs) x.l ∧
      Ptrofs.unsigned x.ofs + 4 * x.l.length ≤ Ptrofs.maxUnsigned + 1 ∧
      x.l.length ≤ 1073741824 ∧ x.bnd ≤ x.l.length ∧ x.rt < x.bnd ∧
      HeapExc x.l x.bnd x.rt
  Post := fun x _ m t v m' =>
    t = E0 ∧ v = .Vundef ∧ ∃ l', ArrayAt m' x.b (Ptrofs.unsigned x.ofs) l' ∧
      l'.Perm x.l ∧ HeapAt l' x.bnd x.rt ∧
      (∀ k : Nat, ¬ (InSub x.rt k ∧ k < x.bnd) → l'.getD k 0 = x.l.getD k 0) ∧
      Modifies (ArrFP x.b x.ofs x.l.length) m m' ∧
      PermsGe (fun _ _ => True) m m'

def heapifySpec : Spec where
  X := HeapSortVarsC
  Pre := fun m args x =>
    args = [.Vptr x.b x.ofs, .Vint (Wrd.repr 32 x.l.length)] ∧
      ArrayAt m x.b (Ptrofs.unsigned x.ofs) x.l ∧
      Ptrofs.unsigned x.ofs + 4 * x.l.length ≤ Ptrofs.maxUnsigned + 1 ∧
      x.l.length ≤ 1073741824
  Post := fun x _ m t v m' =>
    t = E0 ∧ v = .Vundef ∧ ∃ l', ArrayAt m' x.b (Ptrofs.unsigned x.ofs) l' ∧
      l'.Perm x.l ∧ Heap l' x.l.length ∧
      Modifies (ArrFP x.b x.ofs x.l.length) m m' ∧
      PermsGe (fun _ _ => True) m m'

def heapSortSpec : Spec where
  X := HeapSortVarsC
  Pre := HeapSortPreC
  Post := HeapSortPostC

def heapSortSpecI : Spec where
  X := HeapSortVarsC
  Pre := HeapSortPreC
  Post := fun x args m t v m' =>
    HeapSortPostC x args m t v m' ∧ PermsGe (fun _ _ => True) m m'

def mainSpec0 : Spec where
  X := Unit
  Pre := fun m args _ =>
    args = [] ∧ ArrayAt m data_blk 0 data0 ∧ ArrayRO m expected_blk 0 expected0
  Post := fun _ _ _ t v _ => t = E0 ∧ v = .Vint (Wrd.repr 32 0)

def mainSpec : Spec where
  X := Unit
  Pre := fun m args _ =>
    args = [] ∧ ArrayAt m data_blk 0 data0 ∧ ArrayRO m expected_blk 0 expected0
  Post := fun _ _ _ t v _ => t = E0 ∧ ∃ r, v = .Vint r

end CDHeap
end Pilot
end CsemDirect
end SafeCompCert
