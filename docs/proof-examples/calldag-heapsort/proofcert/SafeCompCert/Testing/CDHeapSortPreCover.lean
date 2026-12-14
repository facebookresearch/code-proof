import SafeCompCert.CsemTCBPreCover
import SafeCompCert.CsemDirect.CDStmt.PreCoverTypes
import SafeCompCert.CsemDirect.WP.Ints
import SafeCompCert.CsemDirect.WP.LocalMem
import SafeCompCert.CsemDirect.Exec.CkEq
import SafeCompCert.Testing.CDHeapSortDom

namespace SafeCompCert.Testing.CDHeapSortPreCover

open CompCert SafeCompCert SafeCompCert.CsemTCB
open SafeCompCert.CsemDirect.PreCover SafeCompCert.CsemDirect.LibMem
open SafeCompCert.PreCoverMem
open SafeCompCert.SafeCsharpminorBigstep (IsInt)
open SafeCompCert.Testing.CDHeapSortCsem SafeCompCert.Testing.CDHeapSortDom
open SafeCompCert.Testing.CDHeapSort (p)

theorem type_heap_sort :
    funType? p "heap_sort" = some (.Tfunction [tIntPtr, tInt] .Tvoid ccDefault) := by
  decide +kernel

theorem maxU : Ptrofs.maxUnsigned = 18446744073709551615 := rfl

theorem repr32_inj {a b : Int} (ha : -2147483648 ≤ a ∧ a ≤ 2147483647)
    (hb : -2147483648 ≤ b ∧ b ≤ 2147483647) (h : Wrd.repr 32 a = Wrd.repr 32 b) : a = b :=
  SafeCompCert.CsemDirect.WP.repr_inj_s (by decide) ⟨by simp; omega, by simp; omega⟩
    ⟨by simp; omega, by simp; omega⟩ h

theorem arrayAt_pins {m : Mem} {b : Block} {o : Int} {l l' : List Int}
    (h : ArrayAt m b o l) (h' : ArrayAt m b o l') (hlen : l.length = l'.length) : l = l' := by
  apply List.ext_getElem hlen
  intro i hi hi'
  have e := h.load i hi
  rw [h'.load i hi', Option.some.injEq, Val.Vint.injEq] at e
  exact repr32_inj (h.ints _ (List.getElem_mem hi)) (h'.ints _ (List.getElem_mem hi')) e.symm

theorem validAccess32_of_writable {m : Mem} {b : Block} {n : Nat}
    (hw : SafeCompCert.Compress.MemSpec.WritableBytes m b 0 n) {i : Nat}
    (hi : 4 * i + 4 ≤ n) :
    Mem.validAccess m .Mint32 b (0 + 4 * (i : Int)) .Writable = true := by
  obtain ⟨m1, hs⟩ := store32_w hw (p := (0 + 4 * (i : Int))) (by omega) (by simp; omega)
    (by omega) (.Vint (Wrd.repr 32 0))
  exact SafeCompCert.CsemDirect.WP.store_validAccess hs

theorem fill_ints {m0 : Mem} {l : List Int} (hl : ∀ x ∈ l, IsInt x) :
    ∀ r : Nat, ∀ (m : Mem) (b : Block), m0.nextblock ≤ b → 1 ≤ b → b < m.nextblock →
      AllocStore m0 m → SafeCompCert.Compress.MemSpec.WritableBytes m b 0 (4 * l.length) →
      ∀ k, k + r = l.length →
      (∀ i : Nat, ∀ hlt : i < l.length, i < k → Mem.load .Mint32 m b (0 + 4 * (i : Int)) =
        some (.Vint (Wrd.repr 32 l[i]))) →
      ∃ m', AllocStore m0 m' ∧ b < m'.nextblock ∧ ArrayAt m' b 0 l := by
  intro r
  induction r with
  | zero =>
    intro m b _ _ hb hm hw k hk hload
    refine ⟨m, hm, hb, hl, fun i hi => hload i hi (by omega), fun i hi => ?_⟩
    exact validAccess32_of_writable hw (by omega)
  | succ r ih =>
    intro m b hb0 hb1 hb hm hw k hk hload
    have hkl : k < l.length := by omega
    obtain ⟨m1, hs⟩ := store32_w hw (p := (0 + 4 * (k : Int))) (by omega) (by simp; omega)
      (by omega) (.Vint (Wrd.repr 32 l[k]))
    exact ih m1 b hb0 hb1 (by rw [Mem.nextblock_store hs]; exact hb)
      (.store .Mint32 b _ _ hm hb0 (by omega) (valIn_int m _) hs)
      (writableBytes_store hs hw) (k + 1) (by omega) (fun i hlt hi => by
        by_cases hik : i = k
        · subst hik
          have h := Mem.load_store_same hb1 hs
          simpa [Val.loadResult] using h
        · exact Mem.load_store_other hb1 hs (hload i hlt (by omega))
            (.inr (.inl (by simp only [MemoryChunk.size]; omega))))

theorem covers (m0 : Mem) (hwf : Mem.Wf m0) (d : List Int) (hD : HeapSortDom d) :
    ∃ m args x, AllocStore m0 m ∧ (∀ v ∈ args, v ≠ .Vundef ∧ ValIn m v) ∧
      ArgsTyped p "heap_sort" args ∧ HeapSortPreC m args x ∧ heapSortAbs x = d := by
  obtain ⟨hints, hlen⟩ := hD
  have hpos0 := hwf.nextblockPos
  obtain ⟨m1, a1, -, n1, hW⟩ := exists_wbytes hpos0 .refl (4 * d.length)
    (by rw [maxU]; push_cast; omega)
  obtain ⟨m, a, hb, hA⟩ := fill_ints (fun x hx => hints x hx) d.length m1 m0.nextblock
    (Nat.le_refl _) hpos0 n1 a1 hW 0 (Nat.zero_add _) (fun i _ hi => (Nat.not_lt_zero i hi).elim)
  refine ⟨m, [.Vptr m0.nextblock Ptrofs.zero, .Vint (Wrd.repr 32 d.length)],
    ⟨m0.nextblock, Ptrofs.zero, d⟩, a, ?_, ?_, ⟨rfl, ?_, ?_, hlen⟩, rfl⟩
  · exact argsOK_ptr hb (argsOK_int (argsOK_nil _))
  · exact argsTyped_of type_heap_sort (.cons (vc_ptr ..) (.cons (vc_int32 ..) .nil))
  · show ArrayAt m m0.nextblock (Ptrofs.unsigned Ptrofs.zero) d
    have hz : Ptrofs.unsigned Ptrofs.zero = 0 := rfl
    rw [hz]; exact hA
  · show Ptrofs.unsigned Ptrofs.zero + 4 * (d.length : Int) ≤ Ptrofs.maxUnsigned + 1
    have hz : Ptrofs.unsigned Ptrofs.zero = 0 := rfl
    rw [hz, maxU]; omega

theorem exact (m : Mem) (args : List Val) (x : HeapSortVarsC) (h : HeapSortPreC m args x) :
    HeapSortDom (heapSortAbs x) :=
  ⟨fun z hz => h.arr.ints z hz, h.len_bound⟩

theorem determined (m : Mem) (args : List Val) (x x' : HeapSortVarsC)
    (h : HeapSortPreC m args x) (h' : HeapSortPreC m args x') :
    heapSortAbs x = heapSortAbs x' := by
  have e := h.args_eq.symm.trans h'.args_eq
  simp only [List.cons.injEq, Val.Vptr.injEq, Val.Vint.injEq, and_true] at e
  obtain ⟨⟨hbs, hos⟩, hlenw⟩ := e
  have hxb := h.len_bound
  have hxb' := h'.len_bound
  have hlen : x.l.length = x'.l.length := by
    have h1 : ((x.l.length : Int)) = (x'.l.length : Int) :=
      repr32_inj ⟨by simp, by omega⟩ ⟨by simp, by omega⟩ hlenw
    omega
  show x.l = x'.l
  have hA := h.arr
  rw [hbs, hos] at hA
  exact arrayAt_pins hA h'.arr hlen

theorem heapSort_pre_covers : PreCovers p "heap_sort" HeapSortPreC HeapSortDom heapSortAbs :=
  ⟨covers, exact, determined⟩

end SafeCompCert.Testing.CDHeapSortPreCover
