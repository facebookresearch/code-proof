import SafeCompCert.CsemDirect.Pilot.CDHeapSpec
import SafeCompCert.CsemDirect.AnyClient.Ctx
import SafeCompCert.CsemDirect.AnyClient.Contains
import SafeCompCert.CsemDirect.WP.Array
import SafeCompCert.CsemDirect.WP.Loc
import SafeCompCert.CsemDirect.WP.LocalMem
import SafeCompCert.CsemDirect.LibMem.Frame

namespace SafeCompCert
namespace CsemDirect
namespace Pilot
namespace CDHeap

open CompCert SafeCompCert.Testing.CDHeapSortSrc
open WP

set_option maxRecDepth 100000

theorem entry0_swap : WP.entryCheck PTree.empty fn_swap = true := by decide
theorem entry0_sift_down : WP.entryCheck PTree.empty fn_sift_down = true := by decide
theorem entry0_heapify : WP.entryCheck PTree.empty fn_heapify = true := by decide
theorem entry0_heap_sort : WP.entryCheck PTree.empty fn_heap_sort = true := by decide
theorem entry0_main : WP.entryCheck PTree.empty fn_main = true := by decide

theorem frame0_swap : WP.frameCheck PTree.empty fn_swap = true := by decide
theorem frame0_sift_down : WP.frameCheck PTree.empty fn_sift_down = true := by decide
theorem frame0_heapify : WP.frameCheck PTree.empty fn_heapify = true := by decide
theorem frame0_heap_sort : WP.frameCheck PTree.empty fn_heap_sort = true := by decide
theorem frame0_main : WP.frameCheck PTree.empty fn_main = true := by decide

theorem tags_swap : AnyClient.declTags fn_swap = [] := by decide
theorem tags_sift_down : AnyClient.declTags fn_sift_down = [] := by decide
theorem tags_heapify : AnyClient.declTags fn_heapify = [] := by decide
theorem tags_heap_sort : AnyClient.declTags fn_heap_sort = [] := by decide
theorem tags_main : AnyClient.declTags fn_main = [] := by decide

theorem nm_swap : NameIdent.ofString "swap" = 23373852 := by decide
theorem nm_sift_down : NameIdent.ofString "sift_down" = 24630724736119964 := by decide
theorem nm_heapify : NameIdent.ofString "heapify" = 6750923432849 := by decide
theorem nm_heap_sort : NameIdent.ofString "heap_sort" = 26297600468886417 := by decide
theorem nm_main : NameIdent.ofString "main" = 22880918 := by decide

theorem callee_unpack {p : CsyntaxProgram} {name : String} {fd : CFundefC} {id : Ident}
    (h : AnyClient.LibCallee p name fd) (hid : NameIdent.ofString name = id) :
    ∃ b, Genv.findSymbol (globalenvC p).genvGenv id = some b ∧
      Genv.findFunct (globalenvC p).genvGenv (.Vptr b Ptrofs.zero) = some fd := by
  obtain ⟨b, hs, hp⟩ := h
  exact ⟨b, hid ▸ hs, AnyClient.findFunct_of_ptr hp⟩

theorem unpack_swap {p : CsyntaxProgram} (h : AnyClient.LibCallee p "swap" fdC_swap) :
    ∃ b, Genv.findSymbol (globalenvC p).genvGenv 23373852 = some b ∧
      Genv.findFunct (globalenvC p).genvGenv (.Vptr b Ptrofs.zero) = some fdC_swap :=
  callee_unpack h nm_swap

theorem unpack_sift_down {p : CsyntaxProgram} (h : AnyClient.LibCallee p "sift_down" fdC_sift_down) :
    ∃ b, Genv.findSymbol (globalenvC p).genvGenv 24630724736119964 = some b ∧
      Genv.findFunct (globalenvC p).genvGenv (.Vptr b Ptrofs.zero) = some fdC_sift_down :=
  callee_unpack h nm_sift_down

theorem unpack_heapify {p : CsyntaxProgram} (h : AnyClient.LibCallee p "heapify" fdC_heapify) :
    ∃ b, Genv.findSymbol (globalenvC p).genvGenv 6750923432849 = some b ∧
      Genv.findFunct (globalenvC p).genvGenv (.Vptr b Ptrofs.zero) = some fdC_heapify :=
  callee_unpack h nm_heapify

theorem unpack_heap_sort {p : CsyntaxProgram} (h : AnyClient.LibCallee p "heap_sort" fdC_heap_sort) :
    ∃ b, Genv.findSymbol (globalenvC p).genvGenv 26297600468886417 = some b ∧
      Genv.findFunct (globalenvC p).genvGenv (.Vptr b Ptrofs.zero) = some fdC_heap_sort :=
  callee_unpack h nm_heap_sort

theorem unpack_main {p : CsyntaxProgram} (h : AnyClient.LibCallee p "main" fdC_main) :
    ∃ b, Genv.findSymbol (globalenvC p).genvGenv 22880918 = some b ∧
      Genv.findFunct (globalenvC p).genvGenv (.Vptr b Ptrofs.zero) = some fdC_main :=
  callee_unpack h nm_main

theorem callee_swap : AnyClient.LibCallee p "swap" fdC_swap := by
  refine ⟨swap_blk, ?_, fptr_swap⟩
  rw [nm_swap]; exact symb_swap

theorem callee_sift_down : AnyClient.LibCallee p "sift_down" fdC_sift_down := by
  refine ⟨sift_down_blk, ?_, fptr_sift_down⟩
  rw [nm_sift_down]; exact symb_sift_down

theorem callee_heapify : AnyClient.LibCallee p "heapify" fdC_heapify := by
  refine ⟨heapify_blk, ?_, fptr_heapify⟩
  rw [nm_heapify]; exact symb_heapify

theorem callee_heap_sort : AnyClient.LibCallee p "heap_sort" fdC_heap_sort := by
  refine ⟨heap_sort_blk, ?_, fptr_heap_sort⟩
  rw [nm_heap_sort]; exact symb_heap_sort

theorem callee_main : AnyClient.LibCallee p "main" fdC_main := by
  refine ⟨main_blk, ?_, fptr_main⟩
  rw [nm_main]; exact symb_main

theorem validAccess_of_permsGe {P : Mem.LocPred} {m m' : Mem} (h : WP.PermsGe P m m')
    {chunk : MemoryChunk} {b : Block} {o : Int} {perm : Permission}
    (hP : ∀ o', o ≤ o' → o' < o + chunk.size → P b o')
    (hva : Mem.validAccess m chunk b o perm = true) :
    Mem.validAccess m' chunk b o perm = true :=
  WP.validAccess_pk h hP hva

theorem validAccess_of_permsGe_all {m m' : Mem} (h : WP.PermsGe (fun _ _ => True) m m')
    {chunk : MemoryChunk} {b : Block} {o : Int} {perm : Permission}
    (hva : Mem.validAccess m chunk b o perm = true) :
    Mem.validAccess m' chunk b o perm = true :=
  validAccess_of_permsGe h (fun _ _ _ => trivial) hva

theorem validBlock_modifies {fp : Mem.LocPred} {m m' : Mem} {b : Block}
    (h : WP.Modifies fp m m') (hv : Mem.validBlock m b = true) :
    Mem.validBlock m' b = true := by
  simp only [Mem.validBlock, decide_eq_true_eq] at hv ⊢
  exact Nat.lt_of_lt_of_le hv h.unchanged.nextblock

theorem validBlock_unchangedOn {P : Mem.LocPred} {m m' : Mem} {b : Block}
    (h : Mem.UnchangedOn P m m') (hv : Mem.validBlock m b = true) :
    Mem.validBlock m' b = true := by
  simp only [Mem.validBlock, decide_eq_true_eq] at hv ⊢
  exact Nat.lt_of_lt_of_le hv h.nextblock

theorem nextblock_modifies {fp : Mem.LocPred} {m m' : Mem}
    (h : WP.Modifies fp m m') : m.nextblock ≤ m'.nextblock :=
  h.unchanged.nextblock

theorem arrayAt_validBlock {m : Mem} {b : Block} {o : Int} {l : List Int}
    (hwf : Mem.Wf m) (h : WP.ArrayAt m b o l) (hl : 0 < l.length) :
    Mem.validBlock m b = true := by
  simp only [Mem.validBlock, decide_eq_true_eq]
  exact h.lt_next hwf hl

theorem arrayAt_pos {m : Mem} {b : Block} {o : Int} {l : List Int}
    (hwf : Mem.Wf m) (h : WP.ArrayAt m b o l) (hl : 0 < l.length) : 1 ≤ b :=
  h.pos hwf hl

theorem modifies_trans' {fp : Mem.LocPred} {m m'' m' : Mem}
    (h₁ : WP.Modifies fp m m'') (h₂ : WP.Modifies fp m'' m') :
    WP.Modifies fp m m' :=
  LibMem.modifies_mono (LibMem.modifies_trans h₁ h₂) fun _ _ h => h.elim id id

theorem modifies_trans_arr {b : Block} {ofs : Ptrofs} {n : Nat} {m m'' m' : Mem}
    (h₁ : WP.Modifies (ArrFP b ofs n) m m'') (h₂ : WP.Modifies (ArrFP b ofs n) m'' m') :
    WP.Modifies (ArrFP b ofs n) m m' :=
  modifies_trans' h₁ h₂

theorem modifies_refl (fp : Mem.LocPred) (m : Mem) : WP.Modifies fp m m :=
  ⟨Mem.unchangedOn_refl _ _⟩

theorem arrayAt_mk {m m' : Mem} {b : Block} {o : Int} {l l' : List Int}
    (hold : WP.ArrayAt m b o l) (hlen : l'.length = l.length)
    (hpk : WP.PermsGe (fun _ _ => True) m m') (hro : WP.ArrayRO m' b o l') :
    WP.ArrayAt m' b o l' :=
  ⟨hro.ints, hro.load, fun i hi =>
    validAccess_of_permsGe_all hpk (hold.writable i (by omega))⟩

theorem arrayAt_after_call {m m' : Mem} {b : Block} {ofs : Ptrofs} {l l' : List Int}
    (hentry : WP.ArrayAt m b (Ptrofs.unsigned ofs) l) (hlen : l'.length = l.length)
    (_hmod : WP.Modifies (ArrFP b ofs l.length) m m')
    (hpk : WP.PermsGe (fun _ _ => True) m m')
    (hro : WP.ArrayRO m' b (Ptrofs.unsigned ofs) l') :
    WP.ArrayAt m' b (Ptrofs.unsigned ofs) l' :=
  arrayAt_mk hentry hlen hpk hro

theorem arrayAt_unchanged_modifies {m m' : Mem} {b : Block} {o : Int} {l : List Int}
    {fp : Mem.LocPred} (hwf : Mem.Wf m) (h : WP.ArrayAt m b o l)
    (hmod : WP.Modifies fp m m')
    (hfp : ∀ x, o ≤ x → x < o + 4 * l.length → ¬ fp b x) : WP.ArrayAt m' b o l := by
  by_cases hl : 0 < l.length
  · exact WP.arrayAt_unchanged h hmod.unchanged (arrayAt_validBlock hwf h hl) hfp
  · have hlen : l.length = 0 := by omega
    refine ⟨h.ints, fun i hi => by omega, fun i hi => by omega⟩

theorem sizeof_int (ce : CompositeEnv) : sizeof ce SafeCompCert.Testing.CDHeapSortSrc.T7 = 4 := rfl

theorem arrayRO_loadv_sz {m : Mem} {b : Block} {ofs : Ptrofs} {l : List Int} {ce : CompositeEnv}
    (h : WP.ArrayRO m b (Ptrofs.unsigned ofs) l)
    (hb : Ptrofs.unsigned ofs + 4 * l.length ≤ Ptrofs.maxUnsigned + 1) {i : Int}
    (h0 : 0 ≤ i) (h1 : i ≤ 2147483647) (hi : i.toNat < l.length) :
    Mem.loadv .Mint32 m (.Vptr b (Ptrofs.add ofs
      (Ptrofs.mul (Ptrofs.repr (sizeof ce SafeCompCert.Testing.CDHeapSortSrc.T7))
        (ptrofsOfInt .Signed (Wrd.repr 32 i))))) =
      some (.Vint (Wrd.repr 32 l[i.toNat])) := by
  simp only [Mem.loadv]
  rw [WP.index_offset_sz ofs (sizeof_int ce) h0 h1 hi hb]
  exact h.load _ hi

theorem arrayAt_loadv_sz {m : Mem} {b : Block} {ofs : Ptrofs} {l : List Int} {ce : CompositeEnv}
    (h : WP.ArrayAt m b (Ptrofs.unsigned ofs) l)
    (hb : Ptrofs.unsigned ofs + 4 * l.length ≤ Ptrofs.maxUnsigned + 1) {i : Int}
    (h0 : 0 ≤ i) (h1 : i ≤ 2147483647) (hi : i.toNat < l.length) :
    Mem.loadv .Mint32 m (.Vptr b (Ptrofs.add ofs
      (Ptrofs.mul (Ptrofs.repr (sizeof ce SafeCompCert.Testing.CDHeapSortSrc.T7))
        (ptrofsOfInt .Signed (Wrd.repr 32 i))))) =
      some (.Vint (Wrd.repr 32 l[i.toNat])) :=
  arrayRO_loadv_sz h.toRO hb h0 h1 hi

theorem arrayAt_writable_sz {m : Mem} {b : Block} {ofs : Ptrofs} {l : List Int} {ce : CompositeEnv}
    (h : WP.ArrayAt m b (Ptrofs.unsigned ofs) l)
    (hb : Ptrofs.unsigned ofs + 4 * l.length ≤ Ptrofs.maxUnsigned + 1) {i : Int}
    (h0 : 0 ≤ i) (h1 : i ≤ 2147483647) (hi : i.toNat < l.length) :
    Mem.validAccess m .Mint32 b (Ptrofs.unsigned (Ptrofs.add ofs
      (Ptrofs.mul (Ptrofs.repr (sizeof ce SafeCompCert.Testing.CDHeapSortSrc.T7))
        (ptrofsOfInt .Signed (Wrd.repr 32 i))))) .Writable = true := by
  rw [WP.index_offset_sz ofs (sizeof_int ce) h0 h1 hi hb]
  exact h.writable _ hi

theorem arrayAt_storeC {m m' : Mem} {b : Block} {ofs : Ptrofs} {l : List Int} {ce : CompositeEnv}
    (h : WP.ArrayAt m b (Ptrofs.unsigned ofs) l) {i : Int} (h0 : 0 ≤ i) (h1 : i ≤ 2147483647)
    (hi : i.toNat < l.length)
    (hb : Ptrofs.unsigned ofs + 4 * l.length ≤ Ptrofs.maxUnsigned + 1)
    {v : Int} (hv : WP.IsInt v) (hpos : 1 ≤ b)
    (hs : Mem.store .Mint32 m b (Ptrofs.unsigned (Ptrofs.add ofs
      (Ptrofs.mul (Ptrofs.repr (sizeof ce SafeCompCert.Testing.CDHeapSortSrc.T7))
        (ptrofsOfInt .Signed (Wrd.repr 32 i))))) (.Vint (Wrd.repr 32 v)) = some m') :
    WP.ArrayAt m' b (Ptrofs.unsigned ofs) (l.set i.toNat v) := by
  rw [WP.index_offset_sz ofs (sizeof_int ce) h0 h1 hi hb] at hs
  exact WP.arrayAt_store h hi hv hpos hs

theorem arrayAt_storeC_exists {m : Mem} {b : Block} {ofs : Ptrofs} {l : List Int} {ce : CompositeEnv}
    (h : WP.ArrayAt m b (Ptrofs.unsigned ofs) l)
    (hb : Ptrofs.unsigned ofs + 4 * l.length ≤ Ptrofs.maxUnsigned + 1) {i : Int}
    (h0 : 0 ≤ i) (h1 : i ≤ 2147483647) (hi : i.toNat < l.length)
    {v : Int} (hv : WP.IsInt v) (hpos : 1 ≤ b) :
    ∃ m', Mem.store .Mint32 m b (Ptrofs.unsigned (Ptrofs.add ofs
      (Ptrofs.mul (Ptrofs.repr (sizeof ce SafeCompCert.Testing.CDHeapSortSrc.T7))
        (ptrofsOfInt .Signed (Wrd.repr 32 i))))) (.Vint (Wrd.repr 32 v)) = some m' ∧
      WP.ArrayAt m' b (Ptrofs.unsigned ofs) (l.set i.toNat v) ∧ m'.nextblock = m.nextblock := by
  obtain ⟨m', hs⟩ := WP.store_exists (arrayAt_writable_sz h hb h0 h1 hi) (.Vint (Wrd.repr 32 v))
  exact ⟨m', hs, arrayAt_storeC h h0 h1 hi hb hv hpos hs, Mem.nextblock_store hs⟩

theorem getD_of_lt {l : List Int} {k : Nat} (hk : k < l.length) : l.getD k 0 = l[k] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

theorem swapList_set {l : List Int} {i j : Nat} (hi : i < l.length) (hj : j < l.length) :
    SafeCompCert.Testing.CDSortsSpec.swapList l i j = (l.set i l[j]).set j l[i] := by
  simp only [SafeCompCert.Testing.CDSortsSpec.swapList, getD_of_lt hj, getD_of_lt hi]

theorem arrayAt_swapC {m m₁ m' : Mem} {b : Block} {ofs : Ptrofs} {l : List Int} {ce : CompositeEnv}
    (h : WP.ArrayAt m b (Ptrofs.unsigned ofs) l)
    (hb : Ptrofs.unsigned ofs + 4 * l.length ≤ Ptrofs.maxUnsigned + 1) {i j : Int}
    (hi0 : 0 ≤ i) (hi1 : i ≤ 2147483647) (hi : i.toNat < l.length)
    (hj0 : 0 ≤ j) (hj1 : j ≤ 2147483647) (hj : j.toNat < l.length) (hpos : 1 ≤ b)
    {vi vj : Int} (hvii : WP.InInt vi) (hvji : WP.InInt vj)
    (hvi : Mem.loadv .Mint32 m (.Vptr b (Ptrofs.add ofs
      (Ptrofs.mul (Ptrofs.repr (sizeof ce SafeCompCert.Testing.CDHeapSortSrc.T7))
        (ptrofsOfInt .Signed (Wrd.repr 32 i))))) = some (.Vint (Wrd.repr 32 vi)))
    (hvj : Mem.loadv .Mint32 m (.Vptr b (Ptrofs.add ofs
      (Ptrofs.mul (Ptrofs.repr (sizeof ce SafeCompCert.Testing.CDHeapSortSrc.T7))
        (ptrofsOfInt .Signed (Wrd.repr 32 j))))) = some (.Vint (Wrd.repr 32 vj)))
    (hs₁ : Mem.store .Mint32 m b (Ptrofs.unsigned (Ptrofs.add ofs
      (Ptrofs.mul (Ptrofs.repr (sizeof ce SafeCompCert.Testing.CDHeapSortSrc.T7))
        (ptrofsOfInt .Signed (Wrd.repr 32 i))))) (.Vint (Wrd.repr 32 vj)) = some m₁)
    (hs₂ : Mem.store .Mint32 m₁ b (Ptrofs.unsigned (Ptrofs.add ofs
      (Ptrofs.mul (Ptrofs.repr (sizeof ce SafeCompCert.Testing.CDHeapSortSrc.T7))
        (ptrofsOfInt .Signed (Wrd.repr 32 j))))) (.Vint (Wrd.repr 32 vi)) = some m') :
    WP.ArrayAt m' b (Ptrofs.unsigned ofs)
      (SafeCompCert.Testing.CDSortsSpec.swapList l i.toNat j.toNat) := by
  have hvi' : vi = l[i.toNat] := by
    have h2 := arrayAt_loadv_sz (ce := ce) h hb hi0 hi1 hi
    rw [hvi] at h2
    exact WP.repr32_inj hvii (h.int hi) (Val.Vint.inj (Option.some.inj h2))
  have hvj' : vj = l[j.toNat] := by
    have h2 := arrayAt_loadv_sz (ce := ce) h hb hj0 hj1 hj
    rw [hvj] at h2
    exact WP.repr32_inj hvji (h.int hj) (Val.Vint.inj (Option.some.inj h2))
  have h₁ := arrayAt_storeC (ce := ce) h hi0 hi1 hi hb hvji hpos hs₁
  have hlen₁ : (l.set i.toNat vj).length = l.length := List.length_set ..
  have h₂ := arrayAt_storeC (ce := ce) h₁ hj0 hj1 (by rwa [hlen₁]) (by rwa [hlen₁]) hvii hpos hs₂
  rw [swapList_set hi hj]
  rw [hvi', hvj'] at h₂
  exact h₂

theorem nextblock_unchangedOn {P : Mem.LocPred} {m m' : Mem}
    (h : Mem.UnchangedOn P m m') : m.nextblock ≤ m'.nextblock :=
  h.nextblock

theorem validBlock_store {chunk : MemoryChunk} {m m' : Mem} {b' : Block} {o : Int} {v : Val}
    {b : Block} (hs : Mem.store chunk m b' o v = some m') (hv : Mem.validBlock m b = true) :
    Mem.validBlock m' b = true := by
  simp only [Mem.validBlock, decide_eq_true_eq, Mem.nextblock_store hs] at hv ⊢
  exact hv

theorem arrayAt_validBlock_after_call {m m' : Mem} {b : Block} {ofs : Ptrofs} {l : List Int}
    (hwf : Mem.Wf m) (h : WP.ArrayAt m b (Ptrofs.unsigned ofs) l) (hl : 0 < l.length)
    (hmod : WP.Modifies (ArrFP b ofs l.length) m m') : Mem.validBlock m' b = true :=
  validBlock_modifies hmod (arrayAt_validBlock hwf h hl)

theorem arrayAt_lt_next_after {m m' : Mem} {b : Block} {o : Int} {l : List Int}
    {P : Mem.LocPred} (hwf : Mem.Wf m) (h : WP.ArrayAt m b o l) (hl : 0 < l.length)
    (hu : Mem.UnchangedOn P m m') : b < m'.nextblock :=
  Nat.lt_of_lt_of_le (h.lt_next hwf hl) hu.nextblock

end CDHeap
end Pilot
end CsemDirect
end SafeCompCert
