import SafeCompCert.CsemDirect.Pilot.CDDijkSpec
import SafeCompCert.CsemDirect.WP.ArrayExtra

namespace SafeCompCert
namespace CsemDirect
namespace Pilot
namespace CDDijk

open CompCert SafeCompCert.Testing.CDDijkstraSrc
open SafeCompCert.Testing.CDGraph SafeCompCert.Testing.CDGraph2
open SafeCompCert.Testing.CDSupport (fldPtr ValidBlk RangesDisjoint StructDisjoint)
open SafeCompCert.Testing.CDDijkstraInv (Walk DGraphOk NoOverflow DijkPost)
open SafeCompCert.Testing.CDDijkstraCsem

variable {m m' : Mem}

theorem unsigned_nonneg (o : Ptrofs) : 0 ≤ Ptrofs.unsigned o := by
  simp only [Ptrofs.unsigned, Wrd.unsigned]
  omega

theorem fldPtr_unsigned {o : Ptrofs} {c : Int} (hc : 0 ≤ c)
    (h : Ptrofs.unsigned o + c ≤ Ptrofs.maxUnsigned) :
    Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr c)) = Ptrofs.unsigned o + c :=
  Mem.unsigned_add_repr_of_inBounds o c hc (by have := unsigned_nonneg o; omega) h

theorem loadv_fldPtr (chunk : MemoryChunk) (b : Block) (o : Ptrofs) (c : Int) :
    Mem.loadv chunk m (fldPtr b o c) =
      Mem.load chunk m b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr c))) := rfl

theorem load_fldPtr (chunk : MemoryChunk) (b : Block) (o : Ptrofs) (c : Int)
    (hc : 0 ≤ c) (h : Ptrofs.unsigned o + c ≤ Ptrofs.maxUnsigned) :
    Mem.loadv chunk m (fldPtr b o c) = Mem.load chunk m b (Ptrofs.unsigned o + c) := by
  rw [loadv_fldPtr, fldPtr_unsigned hc h]

theorem rangesDisjoint_symm {b₁ : Block} {o₁ : Int} {n₁ : Nat} {b₂ : Block} {o₂ : Int}
    {n₂ : Nat} (h : RangesDisjoint b₁ o₁ n₁ b₂ o₂ n₂) :
    RangesDisjoint b₂ o₂ n₂ b₁ o₁ n₁ := by
  unfold RangesDisjoint at h ⊢
  rcases h with h | h | h
  · exact .inl (Ne.symm h)
  · exact .inr (.inr h)
  · exact .inr (.inl h)

theorem rangesDisjoint_of_ne {b₁ : Block} {o₁ : Int} {n₁ : Nat} {b₂ : Block} {o₂ : Int}
    {n₂ : Nat} (h : b₁ ≠ b₂) : RangesDisjoint b₁ o₁ n₁ b₂ o₂ n₂ := .inl h

theorem structDisjoint_ranges {b : Block} {o : Ptrofs} {n : Nat} {b₂ : Block} {o₂ : Int}
    {n₂ : Nat} (h : StructDisjoint b o n b₂ o₂ n₂) :
    RangesDisjoint b (Ptrofs.unsigned o) n b₂ o₂ n₂ := h.1

theorem structDisjoint_ranges_symm {b : Block} {o : Ptrofs} {n : Nat} {b₂ : Block}
    {o₂ : Int} {n₂ : Nat} (h : StructDisjoint b o n b₂ o₂ n₂) :
    RangesDisjoint b₂ o₂ n₂ b (Ptrofs.unsigned o) n := rangesDisjoint_symm h.1

theorem rangesDisjoint_locRange {b₁ : Block} {o₁ : Int} {n₁ : Nat} {b₂ : Block}
    {o₂ : Int} {n₂ : Nat} (h : RangesDisjoint b₁ o₁ n₁ b₂ o₂ n₂) {b : Block} {o : Int}
    (h₁ : WP.locRange b₁ o₁ (o₁ + n₁) b o) : ¬ WP.locRange b₂ o₂ (o₂ + n₂) b o := by
  intro h₂
  obtain ⟨rfl, hlo₁, hhi₁⟩ := h₁
  obtain ⟨hb, hlo₂, hhi₂⟩ := h₂
  unfold RangesDisjoint at h
  rcases h with h | h | h
  · exact h hb
  · omega
  · omega

theorem structDisjoint_locRange {b : Block} {o : Ptrofs} {n : Nat} {b₂ : Block}
    {o₂ : Int} {n₂ : Nat} (h : StructDisjoint b o n b₂ o₂ n₂) {bb : Block} {z : Int}
    (h₁ : WP.locRange b (Ptrofs.unsigned o) (Ptrofs.unsigned o + n) bb z) :
    ¬ WP.locRange b₂ o₂ (o₂ + n₂) bb z :=
  rangesDisjoint_locRange h.1 h₁

theorem locRange_cell {b : Block} {o : Int} {n i : Nat} (hi : i < n) {k : Int}
    (hk : 0 ≤ k) (hk4 : k < 4) :
    WP.locRange b o (o + 4 * n) b (o + 4 * (i : Int) + k) := ⟨rfl, by omega, by omega⟩

theorem locRange_not_of_rangesDisjoint {b₁ : Block} {o₁ : Int} {n₁ : Nat} {b₂ : Block}
    {o₂ : Int} {n₂ : Nat} (h : RangesDisjoint b₁ o₁ n₁ b₂ o₂ n₂) {b : Block} {o : Int}
    (h₂ : WP.locRange b₂ o₂ (o₂ + n₂) b o) : ¬ WP.locRange b₁ o₁ (o₁ + n₁) b o :=
  rangesDisjoint_locRange (rangesDisjoint_symm h) h₂

variable {bh bk bv : Block} {oh ok ov : Ptrofs} {ks vs : List Int} {sz : Nat}

theorem heapFP_struct (b : Block) (z : Int)
    (h : WP.locRange bh (Ptrofs.unsigned oh) (Ptrofs.unsigned oh + 24) b z) :
    heapFP bh oh bk ok bv ov (ks.length) b z := .inl h

theorem heapFP_key (b : Block) (z : Int)
    (h : WP.locRange bk (Ptrofs.unsigned ok) (Ptrofs.unsigned ok + 4 * ks.length) b z) :
    heapFP bh oh bk ok bv ov (ks.length) b z := .inr (.inl h)

theorem heapFP_vert (b : Block) (z : Int)
    (h : WP.locRange bv (Ptrofs.unsigned ov) (Ptrofs.unsigned ov + 4 * ks.length) b z) :
    heapFP bh oh bk ok bv ov (ks.length) b z := .inr (.inr h)

theorem heapFP_key_cell {i : Nat} (hi : i < ks.length) {k : Int} (hk : 0 ≤ k) (hk4 : k < 4) :
    heapFP bh oh bk ok bv ov (ks.length) bk (Ptrofs.unsigned ok + 4 * (i : Int) + k) :=
  heapFP_key _ _ (locRange_cell hi hk hk4)

theorem heapFP_vert_cell (hlen : vs.length = ks.length) {i : Nat} (hi : i < vs.length)
    {k : Int} (hk : 0 ≤ k) (hk4 : k < 4) :
    heapFP bh oh bk ok bv ov (ks.length) bv (Ptrofs.unsigned ov + 4 * (i : Int) + k) := by
  have : WP.locRange bv (Ptrofs.unsigned ov) (Ptrofs.unsigned ov + 4 * (vs.length : Int)) bv
      (Ptrofs.unsigned ov + 4 * (i : Int) + k) := locRange_cell hi hk hk4
  apply heapFP_vert
  rw [← hlen]
  exact this

theorem key_not_struct_of_heapAt (h : HeapAt m bh oh bk ok bv ov ks vs sz) {b : Block}
    {z : Int} (hk : WP.locRange bk (Ptrofs.unsigned ok) (Ptrofs.unsigned ok + 4 * ks.length) b z) :
    ¬ WP.locRange bh (Ptrofs.unsigned oh) (Ptrofs.unsigned oh + 24) b z :=
  rangesDisjoint_locRange (rangesDisjoint_symm h.disj_hk.1) hk

theorem vert_not_struct_of_heapAt (h : HeapAt m bh oh bk ok bv ov ks vs sz) {b : Block}
    {z : Int} (hv : WP.locRange bv (Ptrofs.unsigned ov) (Ptrofs.unsigned ov + 4 * vs.length) b z) :
    ¬ WP.locRange bh (Ptrofs.unsigned oh) (Ptrofs.unsigned oh + 24) b z :=
  rangesDisjoint_locRange (rangesDisjoint_symm h.disj_hv.1) hv

theorem key_not_vert_of_heapAt (h : HeapAt m bh oh bk ok bv ov ks vs sz) {b : Block}
    {z : Int} (hk : WP.locRange bk (Ptrofs.unsigned ok) (Ptrofs.unsigned ok + 4 * ks.length) b z) :
    ¬ WP.locRange bv (Ptrofs.unsigned ov) (Ptrofs.unsigned ov + 4 * vs.length) b z :=
  rangesDisjoint_locRange h.disj_kv hk

theorem vert_not_key_of_heapAt (h : HeapAt m bh oh bk ok bv ov ks vs sz) {b : Block}
    {z : Int} (hv : WP.locRange bv (Ptrofs.unsigned ov) (Ptrofs.unsigned ov + 4 * vs.length) b z) :
    ¬ WP.locRange bk (Ptrofs.unsigned ok) (Ptrofs.unsigned ok + 4 * ks.length) b z :=
  rangesDisjoint_locRange (rangesDisjoint_symm h.disj_kv) hv

variable {b : Block} {o : Int} {l : List Int}

theorem arrCap_load_cell (h : ArrCap m b o l sz) {i : Nat} (hi : i < sz) :
    Mem.load .Mint32 m b (o + 4 * (i : Int)) = some (.Vint (Wrd.repr 32 (l.getD i 0))) :=
  h.load i hi

theorem arrCap_store_exists (h : ArrCap m b o l sz) {i : Nat} (hi : i < l.length) (v : Val) :
    ∃ m', Mem.store .Mint32 m b (o + 4 * (i : Int)) v = some m' :=
  WP.store_exists (h.writable i hi) v

private theorem getD_eq_getElem {l : List Int} {i : Nat} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem arrCap_store (h : ArrCap m b o l sz) {i : Nat} (hi : i < l.length) {v : Int}
    (hv : WP.IsInt v) (hpos : 1 ≤ b)
    (hs : Mem.store .Mint32 m b (o + 4 * (i : Int)) (.Vint (Wrd.repr 32 v)) = some m') :
    ArrCap m' b o (l.set i v) sz := by
  refine ⟨fun j hj => WP.validAccess_store hs (h.writable j (by simpa using hj)),
    fun j hj => ?_, fun j hj => ?_⟩
  · by_cases hji : j = i
    · subst hji
      rw [getD_set_eq hi, Mem.load_store_same hpos hs]
      rfl
    · rw [getD_set_ne (Ne.symm hji)]
      by_cases hlt : j < i
      · exact Mem.load_store_other hpos hs (h.load j hj)
          (.inr (.inl (by simp only [MemoryChunk.size]; omega)))
      · exact Mem.load_store_other hpos hs (h.load j hj)
          (.inr (.inr (by simp only [MemoryChunk.size]; omega)))
  · by_cases hji : j = i
    · subst hji; rw [getD_set_eq hi]; exact hv
    · rw [getD_set_ne (Ne.symm hji)]; exact h.ints j hj

theorem arrCap_store_extend (h : ArrCap m b o l sz) (hi : sz < l.length) {v : Int}
    (hv : WP.IsInt v) (hpos : 1 ≤ b)
    (hs : Mem.store .Mint32 m b (o + 4 * (sz : Int)) (.Vint (Wrd.repr 32 v)) = some m') :
    ArrCap m' b o (l.set sz v) (sz + 1) := by
  refine ⟨fun j hj => WP.validAccess_store hs (h.writable j (by simpa using hj)),
    fun j hj => ?_, fun j hj => ?_⟩
  · by_cases hji : j = sz
    · subst hji
      rw [getD_set_eq hi, Mem.load_store_same hpos hs]
      rfl
    · rw [getD_set_ne (Ne.symm hji)]
      exact Mem.load_store_other hpos hs (h.load j (by omega))
        (.inr (.inl (by simp only [MemoryChunk.size]; omega)))
  · by_cases hji : j = sz
    · subst hji; rw [getD_set_eq hi]; exact hv
    · rw [getD_set_ne (Ne.symm hji)]; exact h.ints j (by omega)

theorem arrCap_of_writable {cap : Nat}
    (hw : ∀ i : Nat, i < cap →
      Mem.validAccess m .Mint32 b (o + 4 * (i : Int)) .Writable = true) :
    ArrCap m b o (List.replicate cap 0) 0 := by
  refine ⟨fun i hi => hw i (by simpa using hi), fun i hi => by omega, fun i hi => by omega⟩

theorem wbuf_arrCap {bo : Block} {oo : Ptrofs} {n : Nat} (h : WBuf m bo oo n) :
    ArrCap m bo (Ptrofs.unsigned oo) (List.replicate n 0) 0 :=
  arrCap_of_writable fun i hi => h.wr i hi

theorem arrCap_of_arrayAt (h : WP.ArrayAt m b o l) : ArrCap m b o l l.length := by
  refine ⟨fun i hi => h.writable i hi, fun i hi => ?_, fun i hi => ?_⟩
  · rw [getD_eq_getElem hi]; exact h.load i hi
  · rw [getD_eq_getElem hi]; exact h.ints _ (List.getElem_mem hi)

theorem arrayAt_of_arrCap_full (h : ArrCap m b o l l.length) : WP.ArrayAt m b o l := by
  refine ⟨fun x hx => ?_, fun i hi => ?_, fun i hi => h.writable i hi⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [← getD_eq_getElem hi]; exact h.ints i hi
  · rw [← getD_eq_getElem hi]; exact h.load i hi

theorem arrCap_unchanged {P : Mem.LocPred} (h : ArrCap m b o l sz) (hsz : sz ≤ l.length)
    (hu : Mem.UnchangedOn P m m') (hv : Mem.validBlock m b = true)
    (hP : ∀ x, o ≤ x → x < o + 4 * l.length → P b x) : ArrCap m' b o l sz := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, h.ints⟩
  · have hw := h.writable i hi
    simp only [Mem.validAccess, Bool.and_eq_true] at hw ⊢
    refine ⟨(WP.rangePerm_iff m' b .Cur _ _ _).2 fun x h1 h2 => ?_, hw.2⟩
    rw [← hu.perm b x .Cur _ (hP x (by omega) (by simp only [MemoryChunk.size] at h2; omega)) hv]
    exact (WP.rangePerm_iff m b .Cur _ _ _).1 hw.1 x h1 h2
  · exact Mem.load_unchangedOn hu hv
      (fun x h1 h2 => hP x (by omega) (by simp only [MemoryChunk.size] at h2; omega))
      (h.load i hi)

theorem arrCap_store_other {chunk : MemoryChunk} {b' : Block} {o' : Int} {v : Val}
    (h : ArrCap m b o l sz) (hs : Mem.store chunk m b' o' v = some m') (hpos : 1 ≤ b')
    (hsep : ∀ i : Nat, i < sz → b ≠ b' ∨ o + 4 * (i : Int) + 4 ≤ o' ∨
      o' + chunk.size ≤ o + 4 * (i : Int)) : ArrCap m' b o l sz := by
  refine ⟨fun i hi => WP.validAccess_store hs (h.writable i hi), fun i hi => ?_, h.ints⟩
  exact Mem.load_store_other hpos hs (h.load i hi) (hsep i hi)

theorem arrCap_store_other_range {chunk : MemoryChunk} {b' : Block} {o₂ : Int} {n₂ : Nat}
    {o' : Int} {v : Val}
    (h : ArrCap m b o l sz) (hsz : sz ≤ l.length)
    (hs : Mem.store chunk m b' o' v = some m') (hpos : 1 ≤ b')
    (hdisj : RangesDisjoint b o (4 * l.length) b' o₂ n₂)
    (hin1 : o₂ ≤ o') (hin2 : o' + chunk.size ≤ o₂ + n₂) :
    ArrCap m' b o l sz := by
  apply arrCap_store_other h hs hpos
  intro i hi
  have hil : i < l.length := by omega
  rcases hdisj with hb | h1 | h1
  · exact .inl hb
  · exact .inr (.inl (by omega))
  · exact .inr (.inr (by omega))

private theorem struct_load_store_arr {chunk chunk' : MemoryChunk} {b' : Block} {o₂ : Int}
    {n : Nat} {o' : Int} {v w : Val} (h : HeapAt m bh oh bk ok bv ov ks vs sz)
    (hdisj : RangesDisjoint bh (Ptrofs.unsigned oh) 24 b' o₂ n)
    (hin1 : o₂ ≤ o') (hin2 : o' + chunk'.size ≤ o₂ + n)
    (hpos : 1 ≤ b') (hs : Mem.store chunk' m b' o' v = some m') {c : Int}
    (hc0 : 0 ≤ c) (hcb : c + chunk.size ≤ 24)
    (hl : Mem.loadv chunk m (fldPtr bh oh c) = some w) :
    Mem.loadv chunk m' (fldPtr bh oh c) = some w := by
  have hpos' : 0 < chunk.size := by cases chunk <;> decide
  have hbnd := h.bndh
  rw [load_fldPtr _ _ _ _ hc0 (by omega)] at hl ⊢
  apply Mem.load_store_other hpos hs hl
  rcases hdisj with hb | h1 | h1
  · exact .inl hb
  · exact .inr (.inl (by omega))
  · exact .inr (.inr (by omega))

private theorem rangeW_store {chunk : MemoryChunk} {b' : Block} {o' : Int} {v : Val}
    (h : HeapAt m bh oh bk ok bv ov ks vs sz) (hs : Mem.store chunk m b' o' v = some m') :
    Mem.rangePerm m' bh (Ptrofs.unsigned oh) (Ptrofs.unsigned oh + 24) .Cur .Writable = true := by
  rw [Mem.rangePerm_store hs]; exact h.rangeW

theorem heapAt_store_key (h : HeapAt m bh oh bk ok bv ov ks vs sz) {i : Nat}
    (hi : i < ks.length) {v : Int} (hv : WP.IsInt v)
    (hs : Mem.store .Mint32 m bk (Ptrofs.unsigned ok + 4 * (i : Int)) (.Vint (Wrd.repr 32 v)) =
      some m') :
    HeapAt m' bh oh bk ok bv ov (ks.set i v) vs sz := by
  refine ⟨?_, ?_, ?_, rangeW_store h hs, arrCap_store h.keyA hi hv h.posk hs, ?_,
    by simp [h.lenv], by simpa using h.szle, by simpa using h.capB, h.bndh,
    by simpa using h.bndk, h.bndv, by simpa using h.disj_hk, h.disj_hv,
    by simpa using h.disj_kv, h.posh, h.posk, h.posv,
    by rw [Mem.validBlock_store hs]; exact h.validh,
    by rw [Mem.validBlock_store hs]; exact h.validk,
    by rw [Mem.validBlock_store hs]; exact h.validv⟩
  · exact struct_load_store_arr h h.disj_hk.1 (by omega) (by simp only [MemoryChunk.size]; omega)
      h.posk hs (by omega) (by simp only [MemoryChunk.size]; omega) h.ldkey
  · exact struct_load_store_arr h h.disj_hk.1 (by omega) (by simp only [MemoryChunk.size]; omega)
      h.posk hs (by omega) (by simp only [MemoryChunk.size]; omega) h.ldvert
  · exact struct_load_store_arr h h.disj_hk.1 (by omega) (by simp only [MemoryChunk.size]; omega)
      h.posk hs (by omega) (by simp only [MemoryChunk.size]; omega) h.ldsize
  · exact arrCap_store_other_range h.vertA (by rw [h.lenv]; exact h.szle) hs h.posk
      (rangesDisjoint_symm h.disj_kv) (by omega) (by simp only [MemoryChunk.size]; omega)

theorem heapAt_store_vert (h : HeapAt m bh oh bk ok bv ov ks vs sz) {i : Nat}
    (hi : i < vs.length) {v : Int} (hv : WP.IsInt v)
    (hs : Mem.store .Mint32 m bv (Ptrofs.unsigned ov + 4 * (i : Int)) (.Vint (Wrd.repr 32 v)) =
      some m') :
    HeapAt m' bh oh bk ok bv ov ks (vs.set i v) sz := by
  refine ⟨?_, ?_, ?_, rangeW_store h hs, ?_, arrCap_store h.vertA hi hv h.posv hs,
    by simp [h.lenv], h.szle, h.capB, h.bndh, h.bndk, by simpa using h.bndv, h.disj_hk,
    by simpa using h.disj_hv, by simpa using h.disj_kv, h.posh, h.posk, h.posv,
    by rw [Mem.validBlock_store hs]; exact h.validh,
    by rw [Mem.validBlock_store hs]; exact h.validk,
    by rw [Mem.validBlock_store hs]; exact h.validv⟩
  · exact struct_load_store_arr h h.disj_hv.1 (by omega) (by simp only [MemoryChunk.size]; omega)
      h.posv hs (by omega) (by simp only [MemoryChunk.size]; omega) h.ldkey
  · exact struct_load_store_arr h h.disj_hv.1 (by omega) (by simp only [MemoryChunk.size]; omega)
      h.posv hs (by omega) (by simp only [MemoryChunk.size]; omega) h.ldvert
  · exact struct_load_store_arr h h.disj_hv.1 (by omega) (by simp only [MemoryChunk.size]; omega)
      h.posv hs (by omega) (by simp only [MemoryChunk.size]; omega) h.ldsize
  · exact arrCap_store_other_range h.keyA h.szle hs h.posv h.disj_kv (by omega)
      (by simp only [MemoryChunk.size]; omega)

theorem heapAt_key_store_extend (h : HeapAt m bh oh bk ok bv ov ks vs sz)
    (hi : sz < ks.length) {v : Int} (hv : WP.IsInt v)
    (hs : Mem.store .Mint32 m bk (Ptrofs.unsigned ok + 4 * (sz : Int)) (.Vint (Wrd.repr 32 v)) =
      some m') :
    ArrCap m' bk (Ptrofs.unsigned ok) (ks.set sz v) (sz + 1) ∧
      ArrCap m' bv (Ptrofs.unsigned ov) vs sz ∧
      Mem.loadv .Mint64 m' (fldPtr bh oh 0) = some (.Vptr bk ok) ∧
      Mem.loadv .Mint64 m' (fldPtr bh oh 8) = some (.Vptr bv ov) ∧
      Mem.loadv .Mint32 m' (fldPtr bh oh 16) = some (.Vint (Wrd.repr 32 (sz : Int))) ∧
      Mem.rangePerm m' bh (Ptrofs.unsigned oh) (Ptrofs.unsigned oh + 24) .Cur .Writable = true ∧
      Mem.validBlock m' bh = true ∧ Mem.validBlock m' bk = true ∧
      Mem.validBlock m' bv = true := by
  refine ⟨arrCap_store_extend h.keyA hi hv h.posk hs,
    arrCap_store_other_range h.vertA (by rw [h.lenv]; exact h.szle) hs h.posk
      (rangesDisjoint_symm h.disj_kv) (by omega) (by simp only [MemoryChunk.size]; omega),
    struct_load_store_arr h h.disj_hk.1 (by omega) (by simp only [MemoryChunk.size]; omega)
      h.posk hs (by omega) (by simp only [MemoryChunk.size]; omega) h.ldkey,
    struct_load_store_arr h h.disj_hk.1 (by omega) (by simp only [MemoryChunk.size]; omega)
      h.posk hs (by omega) (by simp only [MemoryChunk.size]; omega) h.ldvert,
    struct_load_store_arr h h.disj_hk.1 (by omega) (by simp only [MemoryChunk.size]; omega)
      h.posk hs (by omega) (by simp only [MemoryChunk.size]; omega) h.ldsize,
    rangeW_store h hs,
    by rw [Mem.validBlock_store hs]; exact h.validh,
    by rw [Mem.validBlock_store hs]; exact h.validk,
    by rw [Mem.validBlock_store hs]; exact h.validv⟩

theorem heapAt_store_size_of (h : HeapAt m bh oh bk ok bv ov ks vs sz) {sz' : Nat}
    (hs : Mem.store .Mint32 m bh (Ptrofs.unsigned oh + 16) (.Vint (Wrd.repr 32 (sz' : Int))) =
      some m')
    (hks : ArrCap m' bk (Ptrofs.unsigned ok) ks sz')
    (hvs : ArrCap m' bv (Ptrofs.unsigned ov) vs sz')
    (hsz' : sz' ≤ ks.length) :
    HeapAt m' bh oh bk ok bv ov ks vs sz' := by
  have hbnd := h.bndh
  have hldsize : Mem.loadv .Mint32 m' (fldPtr bh oh 16) =
      some (.Vint (Wrd.repr 32 (sz' : Int))) := by
    rw [load_fldPtr _ _ _ _ (by omega) (by omega), Mem.load_store_same h.posh hs]
    rfl
  have hsep : ∀ {chunk : MemoryChunk} {c : Int} {w : Val},
      0 ≤ c → c + chunk.size ≤ 16 → Mem.loadv chunk m (fldPtr bh oh c) = some w →
      Mem.loadv chunk m' (fldPtr bh oh c) = some w := by
    intro chunk c w hc0 hc hl
    have hpos' : 0 < chunk.size := by cases chunk <;> decide
    rw [load_fldPtr _ _ _ _ hc0 (by omega)] at hl ⊢
    apply Mem.load_store_other h.posh hs hl
    exact .inr (.inl (by omega))
  refine ⟨hsep (by omega) (by simp only [MemoryChunk.size]; omega) h.ldkey,
    hsep (by omega) (by simp only [MemoryChunk.size]; omega) h.ldvert, hldsize,
    rangeW_store h hs, hks, hvs, h.lenv, hsz', h.capB, h.bndh, h.bndk, h.bndv,
    h.disj_hk, h.disj_hv, h.disj_kv, h.posh, h.posk, h.posv,
    by rw [Mem.validBlock_store hs]; exact h.validh,
    by rw [Mem.validBlock_store hs]; exact h.validk,
    by rw [Mem.validBlock_store hs]; exact h.validv⟩

theorem heapAt_store_size_shrink (h : HeapAt m bh oh bk ok bv ov ks vs sz) {sz' : Nat}
    (hsz' : sz' ≤ sz)
    (hs : Mem.store .Mint32 m bh (Ptrofs.unsigned oh + 16) (.Vint (Wrd.repr 32 (sz' : Int))) =
      some m') :
    HeapAt m' bh oh bk ok bv ov ks vs sz' := by
  have hks : ArrCap m' bk (Ptrofs.unsigned ok) ks sz' := by
    have hdisj : RangesDisjoint bk (Ptrofs.unsigned ok) (4 * ks.length) bh
        (Ptrofs.unsigned oh + 16) 4 := by
      have h1 := h.disj_hk.1
      rcases h1 with hb | hb | hb
      · exact .inl (Ne.symm hb)
      · exact .inr (.inr (by omega))
      · exact .inr (.inl (by omega))
    have hfull := arrCap_store_other_range h.keyA h.szle hs h.posh hdisj (by omega)
      (by simp only [MemoryChunk.size]; omega)
    exact ⟨hfull.writable, fun i hi => hfull.load i (by omega),
      fun i hi => hfull.ints i (by omega)⟩
  have hvs : ArrCap m' bv (Ptrofs.unsigned ov) vs sz' := by
    have hdisj : RangesDisjoint bv (Ptrofs.unsigned ov) (4 * vs.length) bh
        (Ptrofs.unsigned oh + 16) 4 := by
      have h1 := h.disj_hv.1
      rcases h1 with hb | hb | hb
      · exact .inl (Ne.symm hb)
      · exact .inr (.inr (by omega))
      · exact .inr (.inl (by omega))
    have hfull := arrCap_store_other_range h.vertA (by rw [h.lenv]; exact h.szle) hs h.posh
      hdisj (by omega) (by simp only [MemoryChunk.size]; omega)
    exact ⟨hfull.writable, fun i hi => hfull.load i (by omega),
      fun i hi => hfull.ints i (by omega)⟩
  exact heapAt_store_size_of h hs hks hvs (by have := h.szle; omega)

theorem heapAt_unchanged {P : Mem.LocPred} (h : HeapAt m bh oh bk ok bv ov ks vs sz)
    (hu : Mem.UnchangedOn P m m')
    (hP : ∀ b z, heapFP bh oh bk ok bv ov ks.length b z → P b z) :
    HeapAt m' bh oh bk ok bv ov ks vs sz := by
  have hP_h : ∀ x, Ptrofs.unsigned oh ≤ x → x < Ptrofs.unsigned oh + 24 → P bh x :=
    fun x h1 h2 => hP bh x (Or.inl ⟨rfl, h1, h2⟩)
  have hload : ∀ {chunk : MemoryChunk} {c : Int} {w : Val},
      0 ≤ c → c + chunk.size ≤ 24 → Mem.loadv chunk m (fldPtr bh oh c) = some w →
      Mem.loadv chunk m' (fldPtr bh oh c) = some w := by
    intro chunk c w hc hsz hl
    have hbnd := h.bndh
    have hpos' : 0 < chunk.size := by cases chunk <;> decide
    rw [load_fldPtr _ _ _ _ hc (by omega)] at hl ⊢
    exact Mem.load_unchangedOn hu h.validh
      (fun x h1 h2 => hP_h x (by omega) (by omega)) hl
  refine ⟨hload (by omega) (by simp only [MemoryChunk.size]; omega) h.ldkey,
    hload (by omega) (by simp only [MemoryChunk.size]; omega) h.ldvert,
    hload (by omega) (by simp only [MemoryChunk.size]; omega) h.ldsize, ?_,
    arrCap_unchanged h.keyA h.szle hu h.validk fun x h1 h2 =>
      hP bk x (Or.inr (Or.inl ⟨rfl, h1, h2⟩)),
    arrCap_unchanged h.vertA (by rw [h.lenv]; exact h.szle) hu h.validv fun x h1 h2 =>
      hP bv x (Or.inr (Or.inr ⟨rfl, h1, by have := h.lenv; omega⟩)),
    h.lenv, h.szle, h.capB, h.bndh, h.bndk, h.bndv, h.disj_hk, h.disj_hv, h.disj_kv,
    h.posh, h.posk, h.posv,
    Mem.validBlock_unchangedOn hu h.validh, Mem.validBlock_unchangedOn hu h.validk,
    Mem.validBlock_unchangedOn hu h.validv⟩
  · have := Mem.rangePerm_unchangedOn hu h.validh _ _ .Cur .Writable
      (fun x h1 h2 => hP_h x h1 h2)
    rw [← this]; exact h.rangeW

theorem heapAt_of_wbufs {cap : Nat} (hcap : 2 * cap ≤ 2147483648)
    (hldkey : Mem.loadv .Mint64 m (fldPtr bh oh 0) = some (.Vptr bk ok))
    (hldvert : Mem.loadv .Mint64 m (fldPtr bh oh 8) = some (.Vptr bv ov))
    (hldsize : Mem.loadv .Mint32 m (fldPtr bh oh 16) = some (.Vint (Wrd.repr 32 (0 : Int))))
    (hrangeW : Mem.rangePerm m bh (Ptrofs.unsigned oh) (Ptrofs.unsigned oh + 24)
      .Cur .Writable = true)
    (hk : WBuf m bk ok cap) (hv : WBuf m bv ov cap)
    (hbndh : Ptrofs.unsigned oh + 24 ≤ Ptrofs.maxUnsigned + 1)
    (hdisj_hk : StructDisjoint bh oh 24 bk (Ptrofs.unsigned ok) (4 * cap))
    (hdisj_hv : StructDisjoint bh oh 24 bv (Ptrofs.unsigned ov) (4 * cap))
    (hdisj_kv : RangesDisjoint bk (Ptrofs.unsigned ok) (4 * cap) bv
      (Ptrofs.unsigned ov) (4 * cap))
    (hposh : 1 ≤ bh) (hposk : 1 ≤ bk) (hposv : 1 ≤ bv)
    (hvalidh : Mem.validBlock m bh = true) :
    HeapAt m bh oh bk ok bv ov (List.replicate cap 0) (List.replicate cap 0) 0 := by
  have hvk : Mem.validBlock m bk = true := by
    simp only [Mem.validBlock, decide_eq_true_eq]; exact hk.vb.2
  have hvv : Mem.validBlock m bv = true := by
    simp only [Mem.validBlock, decide_eq_true_eq]; exact hv.vb.2
  refine ⟨hldkey, hldvert, by simpa using hldsize, hrangeW, wbuf_arrCap hk, wbuf_arrCap hv,
    by simp, by simp, by simpa using hcap, hbndh, by simpa using hk.bnd,
    by simpa using hv.bnd, by simpa using hdisj_hk, by simpa using hdisj_hv,
    by simpa using hdisj_kv, hposh, hposk, hposv, hvalidh, hvk, hvv⟩

theorem modifies_unchangedOn {P : Mem.LocPred} (h : WP.Modifies P m m') :
    Mem.UnchangedOn (fun b o => ¬ P b o) m m' := h.unchanged

theorem validBlock_modifies {P : Mem.LocPred} (h : WP.Modifies P m m') {b : Block}
    (hb : Mem.validBlock m b = true) : Mem.validBlock m' b = true :=
  Mem.validBlock_unchangedOn h.unchanged hb

theorem validBlk_modifies {P : Mem.LocPred} (h : WP.Modifies P m m') {b : Block}
    (hb : ValidBlk m b) : ValidBlk m' b := by
  refine ⟨hb.1, ?_⟩
  have hv : Mem.validBlock m b = true := by
    simp only [Mem.validBlock, decide_eq_true_eq]; exact hb.2
  have := validBlock_modifies h hv
  simpa only [Mem.validBlock, decide_eq_true_eq] using this

theorem arrayAt_modifies {P : Mem.LocPred} (h : WP.ArrayAt m b o l)
    (hm : WP.Modifies P m m') (hv : Mem.validBlock m b = true)
    (hdisj : ∀ x, o ≤ x → x < o + 4 * l.length → ¬ P b x) : WP.ArrayAt m' b o l :=
  WP.arrayAt_unchanged h hm.unchanged hv hdisj

theorem arrayRO_modifies {P : Mem.LocPred} (h : WP.ArrayRO m b o l)
    (hm : WP.Modifies P m m') (hv : Mem.validBlock m b = true)
    (hdisj : ∀ x, o ≤ x → x < o + 4 * l.length → ¬ P b x) : WP.ArrayRO m' b o l :=
  WP.arrayRO_unchanged h hm.unchanged hv hdisj

theorem arrCap_modifies {P : Mem.LocPred} (h : ArrCap m b o l sz) (hsz : sz ≤ l.length)
    (hm : WP.Modifies P m m') (hv : Mem.validBlock m b = true)
    (hdisj : ∀ x, o ≤ x → x < o + 4 * l.length → ¬ P b x) : ArrCap m' b o l sz :=
  arrCap_unchanged h hsz hm.unchanged hv hdisj

theorem wbuf_modifies {P : Mem.LocPred} {bo : Block} {oo : Ptrofs} {n : Nat}
    (h : WBuf m bo oo n) (hm : WP.Modifies P m m')
    (hdisj : ∀ x, Ptrofs.unsigned oo ≤ x → x < Ptrofs.unsigned oo + 4 * n → ¬ P bo x) :
    WBuf m' bo oo n := by
  have hv : Mem.validBlock m bo = true := by
    simp only [Mem.validBlock, decide_eq_true_eq]; exact h.vb.2
  exact ⟨WP.writableAt_unchanged h.wr hm.unchanged hv hdisj, h.bnd,
    validBlk_modifies hm h.vb⟩

theorem wbuf_unchanged {P : Mem.LocPred} {bo : Block} {oo : Ptrofs} {n : Nat}
    (h : WBuf m bo oo n) (hu : Mem.UnchangedOn P m m')
    (hP : ∀ x, Ptrofs.unsigned oo ≤ x → x < Ptrofs.unsigned oo + 4 * n → P bo x) :
    WBuf m' bo oo n := by
  have hv : Mem.validBlock m bo = true := by
    simp only [Mem.validBlock, decide_eq_true_eq]; exact h.vb.2
  refine ⟨WP.writableAt_unchanged h.wr hu hv hP, h.bnd, ⟨h.vb.1, ?_⟩⟩
  have := Mem.validBlock_unchangedOn hu hv
  simpa only [Mem.validBlock, decide_eq_true_eq] using this

theorem heapAt_modifies {P : Mem.LocPred} (h : HeapAt m bh oh bk ok bv ov ks vs sz)
    (hm : WP.Modifies P m m')
    (hdisj : ∀ b z, heapFP bh oh bk ok bv ov ks.length b z → ¬ P b z) :
    HeapAt m' bh oh bk ok bv ov ks vs sz :=
  heapAt_unchanged h (Mem.unchangedOn_mono hm.unchanged fun b z hz _ => hdisj b z hz)
    (fun b z hz => hz)

private theorem fldAddr_cases (o : Ptrofs) {c : Int} (hc : 0 ≤ c) (hc32 : c ≤ 32) :
    Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr c)) = Ptrofs.unsigned o + c ∨
      Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr c)) =
        Ptrofs.unsigned o - (Ptrofs.maxUnsigned + 1) + c := by
  by_cases hb : Ptrofs.unsigned o + c ≤ Ptrofs.maxUnsigned
  · exact .inl (fldPtr_unsigned hc hb)
  · refine .inr ?_
    have hb2 : Ptrofs.maxUnsigned < Ptrofs.unsigned o + c := by omega
    have hlt : o.toNat < 2 ^ 64 := BitVec.isLt o
    have hct : (c.toNat : Int) = c := Int.toNat_of_nonneg hc
    have hsum : 2 ^ 64 ≤ o.toNat + c.toNat := by
      simp only [Ptrofs.unsigned, Wrd.unsigned, Ptrofs.maxUnsigned, Wrd.maxUnsigned,
        Wrd.modulus, twoPowerNat] at hb2
      omega
    have hsum2 : o.toNat + c.toNat < 2 * 2 ^ 64 := by omega
    simp only [Ptrofs.unsigned, Wrd.unsigned, Ptrofs.add, Wrd.add, Ptrofs.repr, Wrd.repr,
      BitVec.toNat_add, BitVec.toNat_ofInt, Ptrofs.maxUnsigned, Wrd.maxUnsigned,
      Wrd.modulus, twoPowerNat]
    have hcm : c % ((2 ^ 64 : Nat) : Int) = c := Int.emod_eq_of_lt hc (by omega)
    rw [hcm, show o.toNat + c.toNat = (o.toNat + c.toNat - 2 ^ 64) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem fldLoad_unchanged {P : Mem.LocPred} {bg : Block} {og : Ptrofs}
    (hu : Mem.UnchangedOn P m m') (hv : Mem.validBlock m bg = true)
    (hP : ∀ x, Ptrofs.unsigned og ≤ x → x < Ptrofs.unsigned og + 32 → P bg x)
    (hPw : ∀ x, Ptrofs.unsigned og - (Ptrofs.maxUnsigned + 1) ≤ x →
      x < Ptrofs.unsigned og - (Ptrofs.maxUnsigned + 1) + 32 → P bg x)
    {chunk : MemoryChunk} {c : Int} {w : Val} (hc : 0 ≤ c) (hsz : c + chunk.size ≤ 32)
    (hl : Mem.loadv chunk m (fldPtr bg og c) = some w) :
    Mem.loadv chunk m' (fldPtr bg og c) = some w := by
  have hpos' : 0 < chunk.size := by cases chunk <;> decide
  rw [loadv_fldPtr] at hl ⊢
  rcases fldAddr_cases og hc (by omega) with he | he
  · rw [he] at hl ⊢
    exact Mem.load_unchangedOn hu hv (fun x h1 h2 => hP x (by omega) (by omega)) hl
  · rw [he] at hl ⊢
    exact Mem.load_unchangedOn hu hv (fun x h1 h2 => hPw x (by omega) (by omega)) hl

theorem wgraphAt_modifies {P : Mem.LocPred} {bg : Block} {og : Ptrofs} {G : WCSR}
    {bo : Block} {oo : Ptrofs} {bd : Block} {od : Ptrofs} {bw : Block} {ow : Ptrofs}
    (h : WGraphAt m bg og G bo oo bd od bw ow) (hm : WP.Modifies P m m')
    (hg : ∀ x, Ptrofs.unsigned og ≤ x → x < Ptrofs.unsigned og + 32 → ¬ P bg x)
    (hgw : ∀ x, Ptrofs.unsigned og - (Ptrofs.maxUnsigned + 1) ≤ x →
      x < Ptrofs.unsigned og - (Ptrofs.maxUnsigned + 1) + 32 → ¬ P bg x)
    (ho : ∀ x, Ptrofs.unsigned oo ≤ x → x < Ptrofs.unsigned oo + 4 * G.off.length → ¬ P bo x)
    (hd : ∀ x, Ptrofs.unsigned od ≤ x → x < Ptrofs.unsigned od + 4 * G.dst.length → ¬ P bd x)
    (hw : ∀ x, Ptrofs.unsigned ow ≤ x → x < Ptrofs.unsigned ow + 4 * G.wt.length → ¬ P bw x) :
    WGraphAt m' bg og G bo oo bd od bw ow := by
  have hu := hm.unchanged
  have hv : ∀ {bb : Block}, ValidBlk m bb → Mem.validBlock m bb = true :=
    fun hb => by simp only [Mem.validBlock, decide_eq_true_eq]; exact hb.2
  have hload := fun {chunk : MemoryChunk} {c : Int} {w : Val} (hc : 0 ≤ c)
    (hsz : c + chunk.size ≤ 32) (hl : Mem.loadv chunk m (fldPtr bg og c) = some w) =>
      fldLoad_unchanged hu (hv h.g.vg) hg hgw hc hsz hl
  obtain ⟨hldn, hldm, hldoff, hlddst, hoffA, hdstA, hoffLen, hdstLen, hoffB, hdstB, hnI,
    hmI, hvg, hvo, hvd⟩ := h.g
  refine ⟨⟨hload (by omega) (by simp only [MemoryChunk.size]; omega) hldn,
      hload (by omega) (by simp only [MemoryChunk.size]; omega) hldm,
      hload (by omega) (by simp only [MemoryChunk.size]; omega) hldoff,
      hload (by omega) (by simp only [MemoryChunk.size]; omega) hlddst,
      WP.arrayRO_unchanged hoffA hu (hv hvo) ho,
      WP.arrayRO_unchanged hdstA hu (hv hvd) hd, hoffLen, hdstLen, hoffB, hdstB, hnI, hmI,
      validBlk_modifies hm hvg, validBlk_modifies hm hvo, validBlk_modifies hm hvd⟩,
    hload (by omega) (by simp only [MemoryChunk.size]; omega) h.ldwt,
    WP.arrayRO_unchanged h.wtA hu (hv h.vw) hw, h.wtLen, h.wtB, validBlk_modifies hm h.vw⟩

theorem rangePerm_of_permsGe {P : Mem.LocPred} (h : WP.PermsGe P m m')
    {b : Block} {lo hi : Int} {k : PermKind} {p : Permission}
    (hP : ∀ x, lo ≤ x → x < hi → P b x)
    (hr : Mem.rangePerm m b lo hi k p = true) : Mem.rangePerm m' b lo hi k p = true :=
  (WP.rangePerm_iff m' b k p lo hi).2 fun x h1 h2 =>
    h b x k p (hP x h1 h2) ((WP.rangePerm_iff m b k p lo hi).1 hr x h1 h2)

theorem permsGe_store {P : Mem.LocPred} {chunk : MemoryChunk} {b : Block} {o : Int}
    {v : Val} (hs : Mem.store chunk m b o v = some m') : WP.PermsGe P m m' :=
  WP.pk_store (WP.PermsGe.refl P m) hs

theorem validAccess_of_permsGe {P : Mem.LocPred} (h : WP.PermsGe P m m')
    {chunk : MemoryChunk} {b : Block} {o : Int} {p : Permission}
    (hP : ∀ x, o ≤ x → x < o + chunk.size → P b x)
    (hva : Mem.validAccess m chunk b o p = true) :
    Mem.validAccess m' chunk b o p = true :=
  WP.validAccess_pk h hP hva

def dgOf (x : DijkVarsC) : DgVars :=
  ⟨x.bg, x.og, x.G, x.bo, x.oo, x.bd, x.od, x.bw, x.ow⟩

theorem dgOf_at (x : DijkVarsC) {args : List Val} (h : DijkPreC m args x) :
    (dgOf x).at m := h.graph

theorem djRanges_disjArr_di (x : DijkVarsC) {args : List Val} (h : DijkPreC m args x) :
    (dgOf x).disjArr x.bdi x.odi x.G.n :=
  ⟨h.blocks.g_di, h.blocks.o_di, h.blocks.d_di, h.blocks.w_di⟩

theorem djRanges_disjArr_dn (x : DijkVarsC) {args : List Val} (h : DijkPreC m args x) :
    (dgOf x).disjArr x.bdn x.odn x.G.n :=
  ⟨h.blocks.g_dn, h.blocks.o_dn, h.blocks.d_dn, h.blocks.w_dn⟩

theorem djRanges_disjArr_k (x : DijkVarsC) {args : List Val} (h : DijkPreC m args x) :
    (dgOf x).disjArr x.bk x.ok (x.G.m + 1) :=
  ⟨h.blocks.g_k, h.blocks.o_k, h.blocks.d_k, h.blocks.w_k⟩

theorem djRanges_disjArr_v (x : DijkVarsC) {args : List Val} (h : DijkPreC m args x) :
    (dgOf x).disjArr x.bv x.ov (x.G.m + 1) :=
  ⟨h.blocks.g_v, h.blocks.o_v, h.blocks.d_v, h.blocks.w_v⟩

theorem djRanges_dist_heap (x : DijkVarsC) {args : List Val} (h : DijkPreC m args x) :
    RangesDisjoint x.bdi (Ptrofs.unsigned x.odi) (4 * x.G.n) x.bk
        (Ptrofs.unsigned x.ok) (4 * (x.G.m + 1)) ∧
      RangesDisjoint x.bdi (Ptrofs.unsigned x.odi) (4 * x.G.n) x.bv
        (Ptrofs.unsigned x.ov) (4 * (x.G.m + 1)) :=
  ⟨h.blocks.di_k, h.blocks.di_v⟩

theorem djRanges_graph_avoids_di (x : DijkVarsC) {args : List Val} (h : DijkPreC m args x)
    {P : Mem.LocPred}
    (hP : ∀ b z, P b z →
      WP.locRange x.bdi (Ptrofs.unsigned x.odi) (Ptrofs.unsigned x.odi + 4 * x.G.n) b z) :
    (∀ z, Ptrofs.unsigned x.og ≤ z → z < Ptrofs.unsigned x.og + 32 → ¬ P x.bg z) ∧
      (∀ z, Ptrofs.unsigned x.og - (Ptrofs.maxUnsigned + 1) ≤ z →
        z < Ptrofs.unsigned x.og - (Ptrofs.maxUnsigned + 1) + 32 → ¬ P x.bg z) ∧
      (∀ z, Ptrofs.unsigned x.oo ≤ z → z < Ptrofs.unsigned x.oo + 4 * x.G.off.length →
        ¬ P x.bo z) ∧
      (∀ z, Ptrofs.unsigned x.od ≤ z → z < Ptrofs.unsigned x.od + 4 * x.G.dst.length →
        ¬ P x.bd z) ∧
      (∀ z, Ptrofs.unsigned x.ow ≤ z → z < Ptrofs.unsigned x.ow + 4 * x.G.wt.length →
        ¬ P x.bw z) := by
  have hv : ∀ {bb : Block}, ValidBlk m bb → Mem.validBlock m bb = true :=
    fun hb => by simp only [Mem.validBlock, decide_eq_true_eq]; exact hb.2
  have hlen_o : x.G.off.length = x.G.n + 1 := h.graph.g.offLen
  have hlen_d : x.G.dst.length = x.G.m := h.graph.g.dstLen
  have hlen_w : x.G.wt.length = x.G.m := h.graph.wtLen
  constructor
  · intro z h1 h2 hPz
    exact rangesDisjoint_locRange h.blocks.g_di.1 ⟨rfl, h1, h2⟩ (hP _ _ hPz)
  constructor
  · intro z h1 h2 hPz
    exact rangesDisjoint_locRange h.blocks.g_di.2 ⟨rfl, h1, h2⟩ (hP _ _ hPz)
  constructor
  · intro z h1 h2 hPz
    rw [hlen_o] at h2
    exact rangesDisjoint_locRange h.blocks.o_di ⟨rfl, h1, h2⟩ (hP _ _ hPz)
  constructor
  · intro z h1 h2 hPz
    rw [hlen_d] at h2
    exact rangesDisjoint_locRange h.blocks.d_di ⟨rfl, h1, h2⟩ (hP _ _ hPz)
  · intro z h1 h2 hPz
    rw [hlen_w] at h2
    exact rangesDisjoint_locRange h.blocks.w_di ⟨rfl, h1, h2⟩ (hP _ _ hPz)

theorem wgraphAt_of_djRanges_modifies (x : DijkVarsC) {args : List Val}
    (h : DijkPreC m args x) {P : Mem.LocPred} (hm : WP.Modifies P m m')
    (hP : ∀ b z, P b z →
      WP.locRange x.bdi (Ptrofs.unsigned x.odi) (Ptrofs.unsigned x.odi + 4 * x.G.n) b z ∨
        WP.locRange x.bdn (Ptrofs.unsigned x.odn) (Ptrofs.unsigned x.odn + 4 * x.G.n) b z ∨
        WP.locRange x.bk (Ptrofs.unsigned x.ok) (Ptrofs.unsigned x.ok + 4 * (x.G.m + 1)) b z ∨
        WP.locRange x.bv (Ptrofs.unsigned x.ov) (Ptrofs.unsigned x.ov + 4 * (x.G.m + 1)) b z) :
    WGraphAt m' x.bg x.og x.G x.bo x.oo x.bd x.od x.bw x.ow := by
  have hnot : ∀ {b₁ : Block} {o₁ : Int} {n₁ : Nat},
      RangesDisjoint b₁ o₁ n₁ x.bdi (Ptrofs.unsigned x.odi) (4 * x.G.n) →
      RangesDisjoint b₁ o₁ n₁ x.bdn (Ptrofs.unsigned x.odn) (4 * x.G.n) →
      RangesDisjoint b₁ o₁ n₁ x.bk (Ptrofs.unsigned x.ok) (4 * (x.G.m + 1)) →
      RangesDisjoint b₁ o₁ n₁ x.bv (Ptrofs.unsigned x.ov) (4 * (x.G.m + 1)) →
      ∀ z, o₁ ≤ z → z < o₁ + n₁ → ¬ P b₁ z := by
    intro b₁ o₁ n₁ hd₁ hd₂ hd₃ hd₄ z h1 h2 hPz
    rcases hP _ _ hPz with hc | hc | hc | hc
    · exact rangesDisjoint_locRange hd₁ ⟨rfl, h1, h2⟩ hc
    · exact rangesDisjoint_locRange hd₂ ⟨rfl, h1, h2⟩ hc
    · exact rangesDisjoint_locRange hd₃ ⟨rfl, h1, h2⟩ hc
    · exact rangesDisjoint_locRange hd₄ ⟨rfl, h1, h2⟩ hc
  refine wgraphAt_modifies h.graph hm ?_ ?_ ?_ ?_ ?_
  · exact hnot h.blocks.g_di.1 h.blocks.g_dn.1 h.blocks.g_k.1 h.blocks.g_v.1
  · exact hnot h.blocks.g_di.2 h.blocks.g_dn.2 h.blocks.g_k.2 h.blocks.g_v.2
  · have hlen : x.G.off.length = x.G.n + 1 := h.graph.g.offLen
    rw [hlen]
    exact hnot h.blocks.o_di h.blocks.o_dn h.blocks.o_k h.blocks.o_v
  · have hlen : x.G.dst.length = x.G.m := h.graph.g.dstLen
    rw [hlen]
    exact hnot h.blocks.d_di h.blocks.d_dn h.blocks.d_k h.blocks.d_v
  · have hlen : x.G.wt.length = x.G.m := h.graph.wtLen
    rw [hlen]
    exact hnot h.blocks.w_di h.blocks.w_dn h.blocks.w_k h.blocks.w_v

end CDDijk
end Pilot
end CsemDirect
end SafeCompCert
