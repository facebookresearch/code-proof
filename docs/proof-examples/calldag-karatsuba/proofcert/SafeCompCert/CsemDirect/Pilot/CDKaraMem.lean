import SafeCompCert.CsemDirect.Pilot.CDKaraSpec
import SafeCompCert.CsemDirect.WP.ArrayExtra
import SafeCompCert.CsemDirect.LibMem.Frame

namespace SafeCompCert
namespace CsemDirect
namespace Pilot
namespace CDKara

open CompCert SafeCompCert.Testing.CDKaratsubaSrc
open WP

theorem karaMem_unsigned_add (o : Ptrofs) {k : Nat}
    (h : Ptrofs.unsigned o + 4 * (k : Int) ≤ Ptrofs.maxUnsigned) :
    Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr (4 * (k : Int)))) =
      Ptrofs.unsigned o + 4 * (k : Int) := by
  have hmax : Ptrofs.maxUnsigned = 18446744073709551615 := by decide
  rw [hmax] at h
  have hb : Ptrofs.unsigned o + 4 * (k : Int) < 18446744073709551616 :=
    Int.lt_of_le_of_lt h (by decide)
  exact unsigned_add_small o (by omega) hb

theorem karaMem_unsigned_add_of (o : Ptrofs) {k : Nat}
    (h : Ptrofs.unsigned o + 4 * (k : Int) ≤ Ptrofs.maxUnsigned) :
    Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr (4 * (k : Int)))) =
      Ptrofs.unsigned o + 4 * (k : Int) :=
  karaMem_unsigned_add o h

theorem karaMem_unsigned_prefix {o : Ptrofs} {k n : Nat}
    (h : Ptrofs.unsigned o + 4 * (n : Int) ≤ Ptrofs.maxUnsigned + 1)
    (hk : k ≤ n) :
    Ptrofs.unsigned o + 4 * (k : Int) ≤ Ptrofs.maxUnsigned + 1 := by omega

theorem karaMem_unsigned_tail {o : Ptrofs} {k : Nat} {l : List Int}
    (h : Ptrofs.unsigned o + 4 * (l.length : Int) ≤ Ptrofs.maxUnsigned + 1)
    (hk : k ≤ l.length) :
    Ptrofs.unsigned o + 4 * (k : Int) + 4 * ((l.drop k).length : Int) ≤
      Ptrofs.maxUnsigned + 1 := by
  rw [List.length_drop]
  have hl : ((l.length - k : Nat) : Int) = (l.length : Int) - (k : Int) :=
    Int.ofNat_sub hk
  rw [hl]; omega

theorem karaMem_arrayRO_split {m : Mem} {b : Block} {o : Int} {l : List Int}
    (h : ArrayRO m b o l) {k : Nat} (hk : k ≤ l.length) :
    ArrayRO m b o (l.take k) ∧ ArrayRO m b (o + 4 * (k : Int)) (l.drop k) := by
  refine ⟨?_, ?_⟩
  · refine ⟨fun x hx => h.ints x (List.mem_of_mem_take hx), fun i hi => ?_⟩
    have hi' : i < l.length := by
      have hlen : (l.take k).length = min k l.length := List.length_take
      have : i < k := Nat.lt_of_lt_of_le (hlen ▸ hi)
        (Nat.min_le_left k l.length)
      omega
    rw [List.getElem_take]
    exact h.load i hi'
  · refine ⟨fun x hx => h.ints x (List.mem_of_mem_drop hx), fun i hi => ?_⟩
    have hlen : (l.drop k).length = l.length - k := List.length_drop
    have hi' : k + i < l.length := by omega
    rw [List.getElem_drop]
    have e := h.load (k + i) hi'
    rwa [show o + 4 * ((k + i : Nat) : Int) =
      o + 4 * (k : Int) + 4 * (i : Int) by omega] at e

theorem karaMem_arrayRO_join {m : Mem} {b : Block} {o : Int}
    {l₁ l₂ : List Int} (h₁ : ArrayRO m b o l₁)
    (h₂ : ArrayRO m b (o + 4 * (l₁.length : Int)) l₂) :
    ArrayRO m b o (l₁ ++ l₂) := by
  refine ⟨fun x hx => ?_, fun i hi => ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact h₁.ints x hx
    · exact h₂.ints x hx
  · rw [List.length_append] at hi
    by_cases hil : i < l₁.length
    · rw [List.getElem_append_left hil]; exact h₁.load i hil
    · rw [List.getElem_append_right (by omega : l₁.length ≤ i)]
      have hi₂ : i - l₁.length < l₂.length := by omega
      have e := h₂.load (i - l₁.length) hi₂
      rwa [show o + 4 * (l₁.length : Int) + 4 * ((i - l₁.length : Nat) : Int) =
        o + 4 * (i : Int) by
          have hcast : ((i - l₁.length : Nat) : Int) =
              (i : Int) - (l₁.length : Int) := Int.ofNat_sub (by omega)
          rw [hcast]; omega] at e

theorem karaMem_arrayAt_split {m : Mem} {b : Block} {o : Int} {l : List Int}
    (h : ArrayAt m b o l) {k : Nat} (hk : k ≤ l.length) :
    ArrayAt m b o (l.take k) ∧ ArrayAt m b (o + 4 * (k : Int)) (l.drop k) := by
  obtain ⟨h₁, h₂⟩ := karaMem_arrayRO_split h.toRO hk
  refine ⟨?_, ?_⟩
  · refine ⟨h₁.ints, h₁.load, fun i hi => ?_⟩
    have hi' : i < l.length := by
      have hlen : (l.take k).length = min k l.length := List.length_take
      have : i < k := Nat.lt_of_lt_of_le (hlen ▸ hi)
        (Nat.min_le_left k l.length)
      omega
    exact h.writable i hi'
  · refine ⟨h₂.ints, h₂.load, fun i hi => ?_⟩
    have hlen : (l.drop k).length = l.length - k := List.length_drop
    have hi' : k + i < l.length := by omega
    have e := h.writable (k + i) hi'
    rwa [show o + 4 * ((k + i : Nat) : Int) =
      o + 4 * (k : Int) + 4 * (i : Int) by omega] at e

theorem karaMem_arrayAt_join {m : Mem} {b : Block} {o : Int}
    {l₁ l₂ : List Int} (h₁ : ArrayAt m b o l₁)
    (h₂ : ArrayAt m b (o + 4 * (l₁.length : Int)) l₂) :
    ArrayAt m b o (l₁ ++ l₂) := by
  have hRO := karaMem_arrayRO_join h₁.toRO h₂.toRO
  refine ⟨hRO.ints, hRO.load, fun i hi => ?_⟩
  rw [List.length_append] at hi
  by_cases hil : i < l₁.length
  · exact h₁.writable i hil
  · have hi₂ : i - l₁.length < l₂.length := by omega
    have e := h₂.writable (i - l₁.length) hi₂
    rwa [show o + 4 * (l₁.length : Int) + 4 * ((i - l₁.length : Nat) : Int) =
      o + 4 * (i : Int) by
        have hcast : ((i - l₁.length : Nat) : Int) =
            (i : Int) - (l₁.length : Int) := Int.ofNat_sub (by omega)
        rw [hcast]; omega] at e

theorem karaMem_arrayAt_splitPtr {m : Mem} {b : Block} {o : Ptrofs} {l : List Int}
    (h : ArrayAt m b (Ptrofs.unsigned o) l) {k : Nat} (hk : k ≤ l.length)
    (hb : Ptrofs.unsigned o + 4 * (k : Int) ≤ Ptrofs.maxUnsigned) :
    ArrayAt m b (Ptrofs.unsigned o) (l.take k) ∧
    ArrayAt m b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr (4 * (k : Int)))))
      (l.drop k) := by
  obtain ⟨h₁, h₂⟩ := karaMem_arrayAt_split h hk
  rw [karaMem_unsigned_add o hb]
  exact ⟨h₁, h₂⟩

theorem karaMem_arrayRO_splitPtr {m : Mem} {b : Block} {o : Ptrofs} {l : List Int}
    (h : ArrayRO m b (Ptrofs.unsigned o) l) {k : Nat} (hk : k ≤ l.length)
    (hb : Ptrofs.unsigned o + 4 * (k : Int) ≤ Ptrofs.maxUnsigned) :
    ArrayRO m b (Ptrofs.unsigned o) (l.take k) ∧
    ArrayRO m b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr (4 * (k : Int)))))
      (l.drop k) := by
  obtain ⟨h₁, h₂⟩ := karaMem_arrayRO_split h hk
  rw [karaMem_unsigned_add o hb]
  exact ⟨h₁, h₂⟩

theorem karaMem_writableAt_le {m : Mem} {b : Block} {o : Int} {N : Nat}
    (h : WritableAt m b o N) {n : Nat} (hn : n ≤ N) : WritableAt m b o n :=
  fun i hi => h i (Nat.lt_of_lt_of_le hi hn)

theorem karaMem_writableAt_sub {m : Mem} {b : Block} {o : Int} {N : Nat}
    (h : WritableAt m b o N) {k n : Nat} (hk : k + n ≤ N) :
    WritableAt m b (o + 4 * (k : Int)) n := by
  intro i hi
  have e := h (k + i) (by omega)
  rwa [show o + 4 * ((k + i : Nat) : Int) =
    o + 4 * (k : Int) + 4 * (i : Int) by omega] at e

theorem karaMem_writableAt_split {m : Mem} {b : Block} {o : Int}
    {n₁ n₂ : Nat} (h : WritableAt m b o (n₁ + n₂)) :
    WritableAt m b o n₁ ∧ WritableAt m b (o + 4 * (n₁ : Int)) n₂ :=
  ⟨karaMem_writableAt_le h (by omega), karaMem_writableAt_sub h (by omega)⟩

theorem karaMem_writableAt_join {m : Mem} {b : Block} {o : Int} {n₁ n₂ : Nat}
    (h₁ : WritableAt m b o n₁) (h₂ : WritableAt m b (o + 4 * (n₁ : Int)) n₂) :
    WritableAt m b o (n₁ + n₂) := by
  intro i hi
  by_cases hil : i < n₁
  · exact h₁ i hil
  · have e := h₂ (i - n₁) (by omega)
    rwa [show o + 4 * (n₁ : Int) + 4 * ((i - n₁ : Nat) : Int) =
      o + 4 * (i : Int) by
        have hcast : ((i - n₁ : Nat) : Int) = (i : Int) - (n₁ : Int) :=
          Int.ofNat_sub (by omega)
        rw [hcast]; omega] at e

theorem karaMem_writableAt_splitPtr {m : Mem} {b : Block} {o : Ptrofs}
    {n₁ n₂ : Nat} (h : WritableAt m b (Ptrofs.unsigned o) (n₁ + n₂))
    (hb : Ptrofs.unsigned o + 4 * (n₁ : Int) ≤ Ptrofs.maxUnsigned) :
    WritableAt m b (Ptrofs.unsigned o) n₁ ∧
    WritableAt m b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr (4 * (n₁ : Int))))) n₂ := by
  obtain ⟨h₁, h₂⟩ := karaMem_writableAt_split h
  rw [karaMem_unsigned_add o hb]
  exact ⟨h₁, h₂⟩

theorem karaMem_writableAt_subPtr {m : Mem} {b : Block} {o : Ptrofs} {N : Nat}
    (h : WritableAt m b (Ptrofs.unsigned o) N) {k n : Nat} (hk : k + n ≤ N)
    (hb : Ptrofs.unsigned o + 4 * (k : Int) ≤ Ptrofs.maxUnsigned) :
    WritableAt m b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr (4 * (k : Int))))) n := by
  have e := karaMem_writableAt_sub h hk
  rwa [karaMem_unsigned_add o hb]

theorem karaMem_storeCell {m m' : Mem} {b : Block} {o : Int} {v : Val}
    (hpos : 1 ≤ b) (hs : Mem.store .Mint32 m b o v = some m') :
    Modifies (locRange b o (o + 4)) m m' ∧
    PermsGe (locRange b o (o + 4)) m m' := by
  have hmod : Mem.UnchangedOn (fun b' o' => ¬ locRange b o (o + 4) b' o') m m' :=
    storeUnchangedOn hpos hs (fun i h1 h2 hn => by
      apply hn; refine ⟨rfl, h1, ?_⟩
      simp only [MemoryChunk.size] at h2; omega)
  refine ⟨⟨hmod⟩, fun b' o' k p _ hp => ?_⟩
  rw [Mem.perm_store hs]; exact hp

theorem karaMem_arrayAt_store {m : Mem} {b : Block} {o : Int} {l : List Int}
    (h : ArrayAt m b o l) {i : Nat} (hi : i < l.length) {z : Int} (hz : IsInt z)
    (hpos : 1 ≤ b) {m' : Mem}
    (hs : Mem.store .Mint32 m b (o + 4 * (i : Int)) (.Vint (Wrd.repr 32 z)) = some m') :
    ArrayAt m' b o (l.set i z) ∧
    Mem.load .Mint32 m' b (o + 4 * (i : Int)) =
      some (.Vint (Wrd.repr 32 z)) ∧
    (∀ j (hj : j < l.length), j ≠ i →
      Mem.load .Mint32 m' b (o + 4 * (j : Int)) = some (.Vint (Wrd.repr 32 l[j]))) ∧
    Modifies (locRange b (o + 4 * (i : Int)) (o + 4 * (i : Int) + 4)) m m' ∧
    PermsGe (locRange b (o + 4 * (i : Int)) (o + 4 * (i : Int) + 4)) m m' := by
  have hA : ArrayAt m' b o (l.set i z) := arrayAt_store h hi hz hpos hs
  have hcell := karaMem_storeCell hpos hs
  refine ⟨hA, ?_, ?_, hcell.1, hcell.2⟩
  · have hi' : i < (l.set i z).length := by simpa using hi
    have e := hA.load i hi'
    rw [List.getElem_set_self hi'] at e
    exact e
  · intro j hj hne
    have hj' : j < (l.set i z).length := by simpa using hj
    have e := hA.load j hj'
    rw [List.getElem_set_ne (Ne.symm hne)] at e
    exact e

theorem karaMem_writableAt_store {m m' : Mem} {b : Block} {o : Int} {n : Nat}
    (h : WritableAt m b o n) {chunk : MemoryChunk} {b' : Block} {o' : Int}
    {v : Val} (hs : Mem.store chunk m b' o' v = some m') :
    WritableAt m' b o n :=
  writableAt_store h hs

theorem karaMem_load_index {f : Function} {e : CEnv} {m₀ m : Mem}
    {vs : List (Option Val)} {b : Block} {ofs : Ptrofs} {l : List Int}
    (hL : Loc ge f e m₀ (fun _ _ => False) m vs)
    (hA : ArrayRO m₀ b (Ptrofs.unsigned ofs) l)
    (hb : Ptrofs.unsigned ofs + 4 * (l.length : Int) ≤ Ptrofs.maxUnsigned + 1)
    (hn : l.length ≤ 2147483647) {i : Nat} (hi : i < l.length) :
    Mem.loadv .Mint32 m (.Vptr b (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr 4)
      (Ptrofs.ofInts (Wrd.repr 32 i))))) = some (.Vint (Wrd.repr 32 l[i])) := by
  have hAg := arrayRO_loc hL hA (fun _ _ _ h => h)
  exact arrayRO_loadv hAg hb (by omega) (by omega)
    (by rw [Int.toNat_natCast]; exact hi)

theorem karaMem_load_indexW {f : Function} {e : CEnv} {m₀ m : Mem}
    {W : Mem.LocPred} {vs : List (Option Val)} {b : Block} {ofs : Ptrofs}
    {l : List Int} (hL : Loc ge f e m₀ W m vs)
    (hA : ArrayRO m₀ b (Ptrofs.unsigned ofs) l)
    (hW : ∀ x, Ptrofs.unsigned ofs ≤ x →
      x < Ptrofs.unsigned ofs + 4 * (l.length : Int) → ¬ W b x)
    (hb : Ptrofs.unsigned ofs + 4 * (l.length : Int) ≤ Ptrofs.maxUnsigned + 1)
    (hn : l.length ≤ 2147483647) {i : Nat} (hi : i < l.length) :
    Mem.loadv .Mint32 m (.Vptr b (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr 4)
      (Ptrofs.ofInts (Wrd.repr 32 i))))) = some (.Vint (Wrd.repr 32 l[i])) := by
  have hAg := arrayRO_loc hL hA hW
  exact arrayRO_loadv hAg hb (by omega) (by omega)
    (by rw [Int.toNat_natCast]; exact hi)

theorem karaMem_loadA_index {f : Function} {e : CEnv} {m₀ m : Mem}
    {vs : List (Option Val)} {b : Block} {ofs : Ptrofs} {l : List Int}
    (hL : Loc ge f e m₀ (fun _ _ => False) m vs)
    (hA : ArrayAt m₀ b (Ptrofs.unsigned ofs) l)
    (hb : Ptrofs.unsigned ofs + 4 * (l.length : Int) ≤ Ptrofs.maxUnsigned + 1)
    (hn : l.length ≤ 2147483647) {i : Nat} (hi : i < l.length) :
    Mem.loadv .Mint32 m (.Vptr b (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr 4)
      (Ptrofs.ofInts (Wrd.repr 32 i))))) = some (.Vint (Wrd.repr 32 l[i])) :=
  karaMem_load_index hL hA.toRO hb hn hi

theorem karaMem_loadA_indexW {f : Function} {e : CEnv} {m₀ m : Mem}
    {W : Mem.LocPred} {vs : List (Option Val)} {b : Block} {ofs : Ptrofs}
    {l : List Int} (hL : Loc ge f e m₀ W m vs)
    (hA : ArrayAt m₀ b (Ptrofs.unsigned ofs) l)
    (hW : ∀ x, Ptrofs.unsigned ofs ≤ x →
      x < Ptrofs.unsigned ofs + 4 * (l.length : Int) → ¬ W b x)
    (hb : Ptrofs.unsigned ofs + 4 * (l.length : Int) ≤ Ptrofs.maxUnsigned + 1)
    (hn : l.length ≤ 2147483647) {i : Nat} (hi : i < l.length) :
    Mem.loadv .Mint32 m (.Vptr b (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr 4)
      (Ptrofs.ofInts (Wrd.repr 32 i))))) = some (.Vint (Wrd.repr 32 l[i])) :=
  karaMem_load_indexW hL hA.toRO hW hb hn hi

theorem karaMem_loadv {f : Function} {e : CEnv} {m₀ m : Mem}
    {vs : List (Option Val)} {b : Block} {ofs : Ptrofs} {l : List Int}
    (hL : Loc ge f e m₀ (fun _ _ => False) m vs)
    (hA : ArrayRO m₀ b (Ptrofs.unsigned ofs) l)
    (hb : Ptrofs.unsigned ofs + 4 * (l.length : Int) ≤ Ptrofs.maxUnsigned + 1)
    {i : Int} (h0 : 0 ≤ i) (h1 : i ≤ 2147483647) (hi : i.toNat < l.length) :
    Mem.loadv .Mint32 m (.Vptr b (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr 4)
      (Ptrofs.ofInts (Wrd.repr 32 i))))) = some (.Vint (Wrd.repr 32 l[i.toNat])) :=
  arrayRO_loadv (arrayRO_loc hL hA (fun _ _ _ h => h)) hb h0 h1 hi

theorem karaMem_loadvA {f : Function} {e : CEnv} {m₀ m : Mem}
    {vs : List (Option Val)} {b : Block} {ofs : Ptrofs} {l : List Int}
    (hL : Loc ge f e m₀ (fun _ _ => False) m vs)
    (hA : ArrayAt m₀ b (Ptrofs.unsigned ofs) l)
    (hb : Ptrofs.unsigned ofs + 4 * (l.length : Int) ≤ Ptrofs.maxUnsigned + 1)
    {i : Int} (h0 : 0 ≤ i) (h1 : i ≤ 2147483647) (hi : i.toNat < l.length) :
    Mem.loadv .Mint32 m (.Vptr b (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr 4)
      (Ptrofs.ofInts (Wrd.repr 32 i))))) = some (.Vint (Wrd.repr 32 l[i.toNat])) :=
  karaMem_loadv hL hA.toRO hb h0 h1 hi

theorem karaMem_disj_notIn {b₁ : Block} {o₁ : Int} {n₁ : Nat}
    {b₂ : Block} {o₂ : Int} {n₂ : Nat} (hd : DisjK b₁ o₁ n₁ b₂ o₂ n₂)
    {b : Block} {x : Int} (h₂ : locRange b₂ o₂ (o₂ + 4 * (n₂ : Int)) b x) :
    ¬ locRange b₁ o₁ (o₁ + 4 * (n₁ : Int)) b x := by
  rintro ⟨hb, h1lo, h1hi⟩
  obtain ⟨hb2, h2lo, h2hi⟩ := h₂
  rcases hd with hne | hle | hle
  · exact hne (hb2 ▸ hb.symm)
  · omega
  · omega

theorem karaMem_disj_notIn' {b₁ : Block} {o₁ : Int} {n₁ : Nat}
    {b₂ : Block} {o₂ : Int} {n₂ : Nat} (hd : DisjK b₁ o₁ n₁ b₂ o₂ n₂)
    {b : Block} {x : Int} (h₁ : locRange b₁ o₁ (o₁ + 4 * (n₁ : Int)) b x) :
    ¬ locRange b₂ o₂ (o₂ + 4 * (n₂ : Int)) b x :=
  karaMem_disj_notIn (b₁ := b₂) (b₂ := b₁) (by
    rcases hd with h | h | h
    · exact Or.inl (Ne.symm h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)) h₁

theorem karaMem_disj_notInByte {b₁ : Block} {o₁ : Int} {n₁ : Nat}
    {b₂ : Block} {o₂ : Int} {n₂ : Nat} (hd : DisjK b₁ o₁ n₁ b₂ o₂ n₂)
    {x : Int} (hx1 : o₂ ≤ x) (hx2 : x < o₂ + 4 * (n₂ : Int)) :
    ¬ locRange b₁ o₁ (o₁ + 4 * (n₁ : Int)) b₂ x :=
  karaMem_disj_notIn hd ⟨rfl, hx1, hx2⟩

theorem karaMem_disj_notInByte' {b₁ : Block} {o₁ : Int} {n₁ : Nat}
    {b₂ : Block} {o₂ : Int} {n₂ : Nat} (hd : DisjK b₁ o₁ n₁ b₂ o₂ n₂)
    {x : Int} (hx1 : o₁ ≤ x) (hx2 : x < o₁ + 4 * (n₁ : Int)) :
    ¬ locRange b₂ o₂ (o₂ + 4 * (n₂ : Int)) b₁ x :=
  karaMem_disj_notIn' hd ⟨rfl, hx1, hx2⟩

variable {ge : CGenv}

theorem karaMem_arrayRO_loc {f : Function} {e : CEnv} {m₀ m : Mem}
    {W : Mem.LocPred} {vs : List (Option Val)} {b : Block} {o : Int}
    {l : List Int} (hL : Loc ge f e m₀ W m vs) (hA : ArrayRO m₀ b o l)
    (hW : ∀ x, o ≤ x → x < o + 4 * (l.length : Int) → ¬ W b x) :
    ArrayRO m b o l :=
  arrayRO_loc hL hA hW

theorem karaMem_arrayAt_loc {f : Function} {e : CEnv} {m₀ m : Mem}
    {W : Mem.LocPred} {vs : List (Option Val)} {b : Block} {o : Int}
    {l : List Int} (hL : Loc ge f e m₀ W m vs) (hA : ArrayAt m₀ b o l)
    (hW : ∀ x, o ≤ x → x < o + 4 * (l.length : Int) → ¬ W b x) :
    ArrayAt m b o l :=
  arrayAt_loc hL hA hW

theorem karaMem_writableAt_loc {f : Function} {e : CEnv} {m₀ m : Mem}
    {W : Mem.LocPred} {vs : List (Option Val)} {b : Block} {o : Int}
    {n : Nat} (hL : Loc ge f e m₀ W m vs) (hA : WritableAt m₀ b o n)
    (hW : ∀ x, o ≤ x → x < o + 4 * (n : Int) → ¬ W b x) :
    WritableAt m b o n :=
  writableAt_loc hL hA hW

theorem karaMem_arrayRO_loc0 {f : Function} {e : CEnv} {m₀ m : Mem}
    {vs : List (Option Val)} {b : Block} {o : Int} {l : List Int}
    (hL : Loc ge f e m₀ (fun _ _ => False) m vs) (hA : ArrayRO m₀ b o l) :
    ArrayRO m b o l :=
  arrayRO_loc hL hA (fun _ _ _ h => h)

theorem karaMem_arrayAt_loc0 {f : Function} {e : CEnv} {m₀ m : Mem}
    {vs : List (Option Val)} {b : Block} {o : Int} {l : List Int}
    (hL : Loc ge f e m₀ (fun _ _ => False) m vs) (hA : ArrayAt m₀ b o l) :
    ArrayAt m b o l :=
  arrayAt_loc hL hA (fun _ _ _ h => h)

theorem karaMem_writableAt_loc0 {f : Function} {e : CEnv} {m₀ m : Mem}
    {vs : List (Option Val)} {b : Block} {o : Int} {n : Nat}
    (hL : Loc ge f e m₀ (fun _ _ => False) m vs) (hA : WritableAt m₀ b o n) :
    WritableAt m b o n :=
  writableAt_loc hL hA (fun _ _ _ h => h)

theorem karaMem_arrayRO_unchanged {m m' : Mem} {b : Block} {o : Int}
    {l : List Int} {P : Mem.LocPred} (h : ArrayRO m b o l)
    (hu : Mem.UnchangedOn P m m') (hv : Mem.validBlock m b = true)
    (hP : ∀ x, o ≤ x → x < o + 4 * (l.length : Int) → P b x) :
    ArrayRO m' b o l :=
  arrayRO_unchanged h hu hv hP

theorem karaMem_arrayAt_unchanged {m m' : Mem} {b : Block} {o : Int}
    {l : List Int} {P : Mem.LocPred} (h : ArrayAt m b o l)
    (hu : Mem.UnchangedOn P m m') (hv : Mem.validBlock m b = true)
    (hP : ∀ x, o ≤ x → x < o + 4 * (l.length : Int) → P b x) :
    ArrayAt m' b o l :=
  arrayAt_unchanged h hu hv hP

theorem karaMem_writableAt_unchanged {m m' : Mem} {b : Block} {o : Int}
    {n : Nat} {P : Mem.LocPred} (h : WritableAt m b o n)
    (hu : Mem.UnchangedOn P m m') (hv : Mem.validBlock m b = true)
    (hP : ∀ x, o ≤ x → x < o + 4 * (n : Int) → P b x) :
    WritableAt m' b o n :=
  writableAt_unchanged h hu hv hP

theorem karaMem_arrayAt_preserved {m m' : Mem} {b : Block} {o : Int}
    {l : List Int} {fp : Mem.LocPred} (h : ArrayAt m b o l)
    (hv : Mem.validBlock m b = true)
    (hu : Mem.UnchangedOn (fun b' o' => ¬ fp b' o') m m')
    (hpk : PermsGe fp m m')
    (hfp : ∀ x, o ≤ x → x < o + 4 * (l.length : Int) → fp b x)
    (hl : ∀ i (hi : i < l.length),
      Mem.load .Mint32 m' b (o + 4 * (i : Int)) =
        some (.Vint (Wrd.repr 32 (l[i]'hi)))) :
    ArrayAt m' b o l := by
  refine ⟨h.ints, hl, fun i hi => ?_⟩
  exact WP.validAccess_pk hpk
    (fun o' h1 h2 => hfp o' (by omega)
      (by simp only [MemoryChunk.size] at h2; omega)) (h.writable i hi)

theorem karaMem_arrayAt_disj {m m' : Mem} {b : Block} {o : Int}
    {l : List Int} {fp : Mem.LocPred} (h : ArrayAt m b o l)
    (hv : Mem.validBlock m b = true)
    (hu : Mem.UnchangedOn (fun b' o' => ¬ fp b' o') m m')
    (hdisj : ∀ x, o ≤ x → x < o + 4 * (l.length : Int) → ¬ fp b x) :
    ArrayAt m' b o l :=
  arrayAt_unchanged h hu hv hdisj

theorem karaMem_arrayRO_disj {m m' : Mem} {b : Block} {o : Int}
    {l : List Int} {fp : Mem.LocPred} (h : ArrayRO m b o l)
    (hv : Mem.validBlock m b = true)
    (hu : Mem.UnchangedOn (fun b' o' => ¬ fp b' o') m m')
    (hdisj : ∀ x, o ≤ x → x < o + 4 * (l.length : Int) → ¬ fp b x) :
    ArrayRO m' b o l :=
  arrayRO_unchanged h hu hv hdisj

theorem karaMem_writableAt_preserved {m m' : Mem} {b : Block} {o : Int}
    {n : Nat} {fp : Mem.LocPred} (h : WritableAt m b o n)
    (hpk : PermsGe fp m m')
    (hfp : ∀ x, o ≤ x → x < o + 4 * (n : Int) → fp b x) :
    WritableAt m' b o n :=
  writableAt_pk hpk hfp h

theorem karaMem_arrayRO_disjK {m m' : Mem} {b₁ : Block} {o₁ : Int} {n₁ : Nat}
    {b₂ : Block} {o₂ : Int} {l : List Int}
    (h : ArrayRO m b₂ o₂ l) (hv : Mem.validBlock m b₂ = true)
    (hmod : Modifies (locRange b₁ o₁ (o₁ + 4 * (n₁ : Int))) m m')
    (hd : DisjK b₁ o₁ n₁ b₂ o₂ l.length) :
    ArrayRO m' b₂ o₂ l :=
  karaMem_arrayRO_disj h hv hmod.unchanged
    (fun x hx1 hx2 => karaMem_disj_notInByte hd hx1 hx2)

theorem karaMem_arrayAt_disjK {m m' : Mem} {b₁ : Block} {o₁ : Int} {n₁ : Nat}
    {b₂ : Block} {o₂ : Int} {l : List Int}
    (h : ArrayAt m b₂ o₂ l) (hv : Mem.validBlock m b₂ = true)
    (hmod : Modifies (locRange b₁ o₁ (o₁ + 4 * (n₁ : Int))) m m')
    (hd : DisjK b₁ o₁ n₁ b₂ o₂ l.length) :
    ArrayAt m' b₂ o₂ l :=
  karaMem_arrayAt_disj h hv hmod.unchanged
    (fun x hx1 hx2 => karaMem_disj_notInByte hd hx1 hx2)

theorem karaMem_writableAt_disjK {m m' : Mem} {b₁ : Block} {o₁ : Int} {n₁ : Nat}
    {b₂ : Block} {o₂ : Int} {n : Nat}
    (h : WritableAt m b₂ o₂ n) (hv : Mem.validBlock m b₂ = true)
    (hmod : Modifies (locRange b₁ o₁ (o₁ + 4 * (n₁ : Int))) m m')
    (hd : DisjK b₁ o₁ n₁ b₂ o₂ n) :
    WritableAt m' b₂ o₂ n :=
  karaMem_writableAt_unchanged h hmod.unchanged hv
    (fun x hx1 hx2 => karaMem_disj_notInByte hd hx1 hx2)

theorem karaMem_arrayAt_of {m : Mem} {b : Block} {o : Int} {l : List Int}
    (hw : WritableAt m b o l.length) (hints : ∀ x, x ∈ l → IsInt x)
    (hl : ∀ i (hi : i < l.length),
      Mem.load .Mint32 m b (o + 4 * (i : Int)) = some (.Vint (Wrd.repr 32 (l[i]'hi)))) :
    ArrayAt m b o l :=
  ⟨hints, hl, fun i hi => hw i hi⟩

theorem karaMem_arrayAt_nil {m : Mem} {b : Block} {o : Int} : ArrayAt m b o [] :=
  ArrayAt.nil

theorem karaMem_modifies_refl (fp : Mem.LocPred) (m : Mem) : Modifies fp m m :=
  ⟨Mem.unchangedOn_refl _ m⟩

theorem karaMem_modifies_transUnion {fp₁ fp₂ fp : Mem.LocPred}
    {m₁ m₂ m₃ : Mem} (h₁ : Modifies fp₁ m₁ m₂) (h₂ : Modifies fp₂ m₂ m₃)
    (hfp : ∀ b o, fp₁ b o ∨ fp₂ b o → fp b o) : Modifies fp m₁ m₃ :=
  LibMem.modifies_mono (LibMem.modifies_trans h₁ h₂) hfp

theorem karaMem_modifies_false {m m' : Mem} (h : Modifies (fun _ _ => False) m m') :
    Mem.UnchangedOn (fun _ _ => True) m m' :=
  Mem.unchangedOn_mono h.unchanged (fun _ _ _ _ => id)

theorem karaMem_permsGe_refl (fp : Mem.LocPred) (m : Mem) : PermsGe fp m m :=
  PermsGe.refl fp m

theorem karaMem_permsGe_store {fp : Mem.LocPred} {m₁ m m' : Mem}
    (h : PermsGe fp m₁ m) {chunk : MemoryChunk} {b : Block} {o : Int} {v : Val}
    (hs : Mem.store chunk m b o v = some m') : PermsGe fp m₁ m' :=
  pk_store h hs

theorem karaMem_permsGe_union {m m' : Mem} {b₁ : Block} {lo₁ hi₁ : Int}
    {b₂ : Block} {lo₂ hi₂ : Int}
    (h₁ : PermsGe (locRange b₁ lo₁ hi₁) m m')
    (h₂ : PermsGe (locRange b₂ lo₂ hi₂) m m') :
    PermsGe (fun b z => locRange b₁ lo₁ hi₁ b z ∨ locRange b₂ lo₂ hi₂ b z) m m' :=
  fun b o k p hor hp => hor.elim (fun h => h₁ b o k p h hp) (fun h => h₂ b o k p h hp)

theorem karaMem_modifies_sub {m m' : Mem} {b₁ b : Block} {lo₁ hi₁ lo hi : Int}
    (h : Modifies (locRange b₁ lo₁ hi₁) m m')
    (hb : b₁ = b) (hle : lo ≤ lo₁) (hle2 : hi₁ ≤ hi) :
    Modifies (locRange b lo hi) m m' := by
  subst hb
  exact LibMem.modifies_mono h (fun b' o' hfp => by
    obtain ⟨hr, h1, h2⟩ := hfp
    exact ⟨hr, by omega, by omega⟩)

theorem karaMem_validAccess_pk {fp : Mem.LocPred} {m m' : Mem} (h : PermsGe fp m m')
    {chunk : MemoryChunk} {b : Block} {o : Int} {p : Permission}
    (hP : ∀ o', o ≤ o' → o' < o + chunk.size → fp b o')
    (hva : Mem.validAccess m chunk b o p = true) :
    Mem.validAccess m' chunk b o p = true :=
  WP.validAccess_pk h hP hva

theorem karaMem_writableAt_pk {fp : Mem.LocPred} {m m' : Mem} (h : PermsGe fp m m')
    {b : Block} {o : Int} {n : Nat}
    (hP : ∀ o', o ≤ o' → o' < o + 4 * (n : Int) → fp b o')
    (hw : WritableAt m b o n) : WritableAt m' b o n :=
  writableAt_pk h hP hw

end CDKara
end Pilot
end CsemDirect
end SafeCompCert
