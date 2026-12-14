import SafeCompCert.CsemDirect.WP.Bytes2
import SafeCompCert.CsemDirect.WP.MemOut
import SafeCompCert.Testing.FastLZSpecBytes

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP

def u8s (bs : List Nat) : List UInt8 := bs.map UInt8.ofNat

def byteMvs (bs : List Nat) : List Memval := (u8s bs).map byteMv

@[simp] theorem u8s_length (bs : List Nat) : (u8s bs).length = bs.length := List.length_map ..

@[simp] theorem byteMvs_length (bs : List Nat) : (byteMvs bs).length = bs.length := by
  simp [byteMvs]

theorem toNat_u8 {x : Nat} (h : x < 256) : (UInt8.ofNat x).toNat = x :=
  UInt8.toNat_ofNat_of_lt h

theorem u8s_append (l₁ l₂ : List Nat) : u8s (l₁ ++ l₂) = u8s l₁ ++ u8s l₂ :=
  List.map_append ..

structure NBytesIn (m : Mem) (b : Block) (o : Int) (bs : List Nat) : Prop where

  bytes : ∀ x ∈ bs, x < 256

  wp : BytesIn m b o (u8s bs)

variable {m m' : Mem} {b b' : Block} {o o' : Int} {bs : List Nat}

theorem NBytesIn.byte_lt (h : NBytesIn m b o bs) {i : Nat} (hi : i < bs.length) :
    bs[i] < 256 :=
  h.bytes _ (List.getElem_mem hi)

theorem NBytesIn.loadbytes (h : NBytesIn m b o bs) :
    Mem.loadbytes m b o bs.length = some (byteMvs bs) := by
  have hwp := h.wp
  unfold BytesIn at hwp
  simpa [byteMvs] using hwp

theorem NBytesIn.ofBytesAt (h : Testing.FastLZSpec.BytesAt m b o bs) :
    NBytesIn m b o bs := by
  refine ⟨h.bytes, bytesIn_iff_cells.2 ⟨fun i hi => ?_⟩⟩
  simp only [u8s_length, List.length_map] at hi
  have hload := h.load i hi
  simp only [u8s, List.map_map, List.getElem_map, Function.comp_apply, MemoryChunk.size,
    Int.one_mul, u8v, toNat_u8 (h.bytes _ (List.getElem_mem hi))]
  exact hload

theorem NBytesIn.bytesAt (h : NBytesIn m b o bs) :
    Testing.FastLZSpec.BytesAt m b o bs := by
  refine ⟨h.bytes, fun i hi => ?_⟩
  have := bytesIn_load h.wp (i := i) (by simpa using hi)
  simpa only [u8s, List.getElem_map, toNat_u8 (h.byte_lt hi)] using this

theorem nBytesIn_iff_bytesAt :
    NBytesIn m b o bs ↔ Testing.FastLZSpec.BytesAt m b o bs :=
  ⟨NBytesIn.bytesAt, NBytesIn.ofBytesAt⟩

theorem writableBytes_iff_spec {n : Nat} :
    WP.WritableBytes m b o n ↔ Testing.FastLZSpec.WritableBytes m b o n := by
  constructor
  · intro h i hi
    exact writableBytes_access h hi
  · intro h
    refine (rangePerm_iff m b .Cur .Writable _ _).2 fun x hx1 hx2 => ?_
    have hv := h (x - o).toNat (by omega)
    rw [show o + ((x - o).toNat : Int) = x by omega] at hv
    simp only [Mem.validAccess, Bool.and_eq_true] at hv
    exact (rangePerm_iff m b .Cur .Writable _ _).1 hv.1 x (Int.le_refl x)
      (by simp only [MemoryChunk.size]; omega)

theorem NBytesIn.load (h : NBytesIn m b o bs) {i : Nat} (hi : i < bs.length) :
    Mem.load .Mint8unsigned m b (o + i) = some (u8v bs[i]) := by
  have := bytesIn_load h.wp (i := i) (by simpa using hi)
  simpa only [u8s, List.getElem_map, u8v, toNat_u8 (h.byte_lt hi)] using this

theorem NBytesIn.loadv (h : NBytesIn m b o bs) {p : Ptrofs} {i : Nat}
    (hp : Ptrofs.unsigned p = o + i) (hi : i < bs.length) :
    Mem.loadv .Mint8unsigned m (.Vptr b p) = some (u8v bs[i]) := by
  simp only [Mem.loadv, hp]
  exact h.load hi

theorem NBytesIn.perm (h : NBytesIn m b o bs) {x : Int} (h1 : o ≤ x)
    (h2 : x < o + bs.length) : Mem.perm m b x .Cur .Readable = true :=
  bytesIn_perm h.wp h1 (by simpa using h2)

theorem NBytesIn.rangePerm (h : NBytesIn m b o bs) :
    Mem.rangePerm m b o (o + bs.length) .Cur .Readable = true :=
  (rangePerm_iff m b .Cur .Readable _ _).2 fun _ h1 h2 => h.perm h1 h2

theorem NBytesIn.rangePerm_slice (h : NBytesIn m b o bs) {i n : Nat}
    (hn : i + n ≤ bs.length) :
    Mem.rangePerm m b (o + i) (o + i + n) .Cur .Readable = true :=
  (rangePerm_iff m b .Cur .Readable _ _).2 fun x h1 h2 =>
    h.perm (by omega) (by omega)

theorem writable_sub {N i n : Nat} (h : WP.WritableBytes m b o N) (hn : i + n ≤ N) :
    WP.WritableBytes m b (o + i) n :=
  (rangePerm_iff m b .Cur .Writable _ _).2 fun x h1 h2 =>
    (rangePerm_iff m b .Cur .Writable _ _).1 h x (by omega) (by omega)

private theorem weakValid_range {p : Permission} {n i : Nat}
    (hr : Mem.rangePerm m b o (o + n) .Cur p = true) (hi : i ≤ n) (hn : 0 < n) :
    Mem.weakValidPointer m b (o + i) = true := by
  simp only [Mem.weakValidPointer, Mem.validPointer, Bool.or_eq_true]
  by_cases hlt : i < n
  · exact Or.inl (perm_nonempty'
      ((rangePerm_iff m b .Cur p _ _).1 hr _ (by omega) (by omega)))
  · exact Or.inr (perm_nonempty'
      ((rangePerm_iff m b .Cur p _ _).1 hr _ (by omega) (by omega)))

theorem NBytesIn.weakValid (h : NBytesIn m b o bs) {i : Nat}
    (hi : i ≤ bs.length) (hn : 0 < bs.length) :
    Mem.weakValidPointer m b (o + i) = true :=
  weakValid_range h.rangePerm hi hn

theorem writable_weakValid {n i : Nat} (h : WP.WritableBytes m b o n)
    (hi : i ≤ n) (hn : 0 < n) : Mem.weakValidPointer m b (o + i) = true :=
  weakValid_range h hi hn

theorem NBytesIn.pos (h : NBytesIn m b o bs) (hwf : Mem.Wf m) (hn : 0 < bs.length) :
    1 ≤ b :=
  hwf.block_pos_of_perm (h.perm (Int.le_refl o) (by omega))

theorem NBytesIn.lt_next (h : NBytesIn m b o bs) (hwf : Mem.Wf m) (hn : 0 < bs.length) :
    b < m.nextblock :=
  lt_of_perm hwf (h.perm (Int.le_refl o) (by omega))

theorem NBytesIn.validBlock (h : NBytesIn m b o bs) (hwf : Mem.Wf m)
    (hn : 0 < bs.length) : Mem.validBlock m b = true := by
  simpa [Mem.validBlock] using h.lt_next hwf hn

theorem writable_pos {n : Nat} (h : WP.WritableBytes m b o n) (hwf : Mem.Wf m)
    (hn : 0 < n) : 1 ≤ b :=
  hwf.block_pos_of_perm ((rangePerm_iff m b .Cur .Writable _ _).1 h o (Int.le_refl o)
    (by omega))

theorem writable_lt_next {n : Nat} (h : WP.WritableBytes m b o n) (hwf : Mem.Wf m)
    (hn : 0 < n) : b < m.nextblock :=
  lt_of_perm hwf ((rangePerm_iff m b .Cur .Writable _ _).1 h o (Int.le_refl o) (by omega))

theorem writable_validBlock {n : Nat} (h : WP.WritableBytes m b o n) (hwf : Mem.Wf m)
    (hn : 0 < n) : Mem.validBlock m b = true := by
  simpa [Mem.validBlock] using writable_lt_next h hwf hn

theorem NBytesIn.nil : NBytesIn m b o [] :=
  ⟨fun _ h => absurd h (by simp), bytesIn_nil⟩

theorem NBytesIn.append {l₁ l₂ : List Nat} (h₁ : NBytesIn m b o l₁)
    (h₂ : NBytesIn m b (o + l₁.length) l₂) : NBytesIn m b o (l₁ ++ l₂) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rcases List.mem_append.1 hx with h | h
    · exact h₁.bytes x h
    · exact h₂.bytes x h
  · rw [u8s_append]
    exact bytesIn_append h₁.wp (by simpa using h₂.wp)

theorem NBytesIn.split_append {l₁ l₂ : List Nat} (h : NBytesIn m b o (l₁ ++ l₂)) :
    NBytesIn m b o l₁ ∧ NBytesIn m b (o + l₁.length) l₂ := by
  have hwp := h.wp
  rw [u8s_append] at hwp
  obtain ⟨h₁, h₂⟩ := bytesIn_split hwp
  exact ⟨⟨fun x hx => h.bytes x (List.mem_append.2 (Or.inl hx)), h₁⟩,
    ⟨fun x hx => h.bytes x (List.mem_append.2 (Or.inr hx)), by simpa using h₂⟩⟩

theorem NBytesIn.take (h : NBytesIn m b o bs) (i : Nat) : NBytesIn m b o (bs.take i) := by
  have h' : NBytesIn m b o (bs.take i ++ bs.drop i) := by
    rwa [List.take_append_drop]
  exact h'.split_append.1

theorem NBytesIn.drop (h : NBytesIn m b o bs) (i : Nat) :
    NBytesIn m b (o + i) (bs.drop i) := by
  by_cases hi : i ≤ bs.length
  · have h' : NBytesIn m b o (bs.take i ++ bs.drop i) := by
      rwa [List.take_append_drop]
    have := h'.split_append.2
    rwa [List.length_take, Nat.min_eq_left hi] at this
  · rw [List.drop_eq_nil_of_le (by omega)]
    exact NBytesIn.nil

theorem NBytesIn.slice (h : NBytesIn m b o bs) (i n : Nat) :
    NBytesIn m b (o + i) ((bs.drop i).take n) :=
  (h.drop i).take n

private theorem bytes_set {i x : Nat} (h : ∀ y ∈ bs, y < 256) (hx : x < 256) :
    ∀ y ∈ bs.set i x, y < 256 := by
  intro y hy
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
  simp only [List.length_set] at hj
  by_cases hji : j = i
  · subst hji; rw [List.getElem_set_self]; exact hx
  · rw [List.getElem_set_ne (Ne.symm hji)]; exact h _ (List.getElem_mem hj)

theorem NBytesIn.store_set (h : NBytesIn m b o bs) {i x : Nat} (hi : i < bs.length)
    (hx : x < 256) (hpos : 1 ≤ b)
    (hs : Mem.store .Mint8unsigned m b (o + i) (u8v x) = some m') :
    NBytesIn m' b o (bs.set i x) := by
  refine ⟨bytes_set h.bytes hx, ?_⟩
  have hs' : Mem.store .Mint8unsigned m b (o + i) (u8v (UInt8.ofNat x).toNat) = some m' := by
    rwa [toNat_u8 hx]
  have := bytesIn_store h.wp (by simpa using hi) hpos hs'
  simpa [u8s, List.map_set] using this

theorem NBytesIn.store_patch {out pending : List Nat} {c x : Nat}
    (h : NBytesIn m b o (out ++ c :: pending)) (hx : x < 256) (hpos : 1 ≤ b)
    (hs : Mem.store .Mint8unsigned m b (o + out.length) (u8v x) = some m') :
    NBytesIn m' b o (out ++ x :: pending) := by
  have := h.store_set (i := out.length) (by simp) hx hpos hs
  rwa [show (out ++ c :: pending).set out.length x = out ++ x :: pending by simp] at this

theorem NBytesIn.store_snoc (h : NBytesIn m b o bs) {x : Nat} (hx : x < 256)
    (hpos : 1 ≤ b)
    (hs : Mem.store .Mint8unsigned m b (o + bs.length) (u8v x) = some m') :
    NBytesIn m' b o (bs ++ [x]) := by
  refine ⟨fun y hy => ?_, ?_⟩
  · rcases List.mem_append.1 hy with h' | h'
    · exact h.bytes y h'
    · simp at h'; omega
  · have hs' : Mem.store .Mint8unsigned m b (o + (u8s bs).length)
        (u8v (UInt8.ofNat x).toNat) = some m' := by
      simpa [toNat_u8 hx] using hs
    have := bytesIn_snoc h.wp hpos hs'
    simpa [u8s] using this

theorem u8v_toNat {v : Int} (h : 0 ≤ v) : u8v v.toNat = .Vint (Wrd.repr 32 v) := by
  simp [u8v, Int.toNat_of_nonneg h]

theorem writable_storebytes {bytes : List Memval} {n : Nat}
    (h : WP.WritableBytes m b o n) (hs : Mem.storebytes m b' o' bytes = some m') :
    WP.WritableBytes m' b o n :=
  rangePerm_storebytes hs h

abbrev DisjointRanges := Testing.FastLZSpec.DisjointRanges

theorem disjoint_symm {n₁ n₂ : Nat} (h : DisjointRanges b o n₁ b' o' n₂) :
    DisjointRanges b' o' n₂ b o n₁ := by
  rcases h with h | h | h | h | h
  · exact Or.inl (Ne.symm h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

theorem disjoint_sub_left {N n₂ i n : Nat} (h : DisjointRanges b o N b' o' n₂)
    (hn : i + n ≤ N) : DisjointRanges b (o + i) n b' o' n₂ := by
  rcases h with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))

theorem disjoint_sub_right {n₁ N i n : Nat} (h : DisjointRanges b o n₁ b' o' N)
    (hn : i + n ≤ N) : DisjointRanges b o n₁ b' (o' + i) n :=
  disjoint_symm (disjoint_sub_left (disjoint_symm h) hn)

private theorem not_locRange_of_disjoint {n n' : Nat} {x : Int}
    (hd : DisjointRanges b o n b' o' n') (h1 : o ≤ x) (h2 : x < o + n) :
    ¬ locRange b' o' (o' + n') b x := by
  rintro ⟨rfl, h3, h4⟩
  rcases hd with h | h | h | h | h
  · exact h rfl
  all_goals omega

theorem modifies_mono {fp fp' : Mem.LocPred} (h : Modifies fp m m')
    (hfp : ∀ b o, fp b o → fp' b o) : Modifies fp' m m' :=
  ⟨Mem.unchangedOn_mono h.unchanged fun _ _ h' _ hw => h' (hfp _ _ hw)⟩

theorem modifies_store_byte {v : Val} (hpos : 1 ≤ b)
    (hs : Mem.store .Mint8unsigned m b o v = some m') :
    Modifies (locRange b o (o + 1)) m m' :=
  ⟨storeUnchangedOn hpos hs fun _ h1 h2 hP =>
    hP ⟨rfl, h1, by simpa [MemoryChunk.size] using h2⟩⟩

theorem modifies_storebytes {bytes : List Memval} (hpos : 1 ≤ b)
    (hs : Mem.storebytes m b o bytes = some m') :
    Modifies (locRange b o (o + bytes.length)) m m' :=
  ⟨storebytesUnchangedOn hpos hs fun _ h1 h2 hP => hP ⟨rfl, h1, h2⟩⟩

theorem NBytesIn.modifies_disjoint (h : NBytesIn m b o bs) {n : Nat}
    (hm : Modifies (locRange b' o' (o' + n)) m m') (hv : Mem.validBlock m b = true)
    (hd : DisjointRanges b o bs.length b' o' n) : NBytesIn m' b o bs :=
  ⟨h.bytes, bytesIn_unchanged h.wp hm.unchanged hv fun _ h1 h2 =>
    not_locRange_of_disjoint hd h1 (by simpa using h2)⟩

theorem writable_modifies_disjoint {n n' : Nat} (h : WP.WritableBytes m b o n)
    (hm : Modifies (locRange b' o' (o' + n')) m m') (hv : Mem.validBlock m b = true)
    (hd : DisjointRanges b o n b' o' n') : WP.WritableBytes m' b o n :=
  (rangePerm_iff m' b .Cur .Writable _ _).2 fun x h1 h2 => by
    rw [← hm.unchanged.perm b x .Cur .Writable (not_locRange_of_disjoint hd h1 h2) hv]
    exact (rangePerm_iff m b .Cur .Writable _ _).1 h x h1 h2

theorem NBytesIn.store_other {chunk : MemoryChunk} {v : Val} (h : NBytesIn m b o bs)
    (hs : Mem.store chunk m b' o' v = some m') (hne : b ≠ b') : NBytesIn m' b o bs :=
  ⟨h.bytes, bytesIn_store_other h.wp hs hne⟩

theorem NBytesIn.store_disjoint (h : NBytesIn m b o bs) {v : Val} (hpos : 1 ≤ b')
    (hs : Mem.store .Mint8unsigned m b' o' v = some m')
    (hd : DisjointRanges b o bs.length b' o' 1) : NBytesIn m' b o bs := by
  by_cases hlen : bs.length = 0
  · rw [List.length_eq_zero_iff.1 hlen]; exact NBytesIn.nil
  refine ⟨h.bytes, ?_⟩
  have hwp := h.wp
  unfold BytesIn at hwp ⊢
  refine loadbytes_store_sep hpos hs hwp ?_
  rcases hd with h' | h' | h' | h' | h'
  · exact Or.inl h'
  · omega
  · omega
  · exact Or.inr (Or.inl (by simpa using h'))
  · exact Or.inr (Or.inr (by simp [MemoryChunk.size]; omega))

private theorem bytesIn_storebytes_nil {l : List UInt8} (h : BytesIn m b o l)
    (hs : Mem.storebytes m b' o' [] = some m') : BytesIn m' b o l := by
  unfold BytesIn Mem.loadbytes at h ⊢
  rwa [Mem.rangePerm_storebytes_eq hs, Mem.memContents_storebytes_nil hs]

theorem NBytesIn.storebytes_disjoint (h : NBytesIn m b o bs) {bytes : List Memval}
    (hpos : 1 ≤ b') (hs : Mem.storebytes m b' o' bytes = some m')
    (hd : DisjointRanges b o bs.length b' o' bytes.length) : NBytesIn m' b o bs := by
  by_cases hlen : bs.length = 0
  · rw [List.length_eq_zero_iff.1 hlen]; exact NBytesIn.nil
  by_cases hbytes : bytes.length = 0
  · rw [List.length_eq_zero_iff.1 hbytes] at hs
    exact ⟨h.bytes, bytesIn_storebytes_nil h.wp hs⟩
  refine ⟨h.bytes, ?_⟩
  have hwp := h.wp
  unfold BytesIn at hwp ⊢
  refine loadbytes_storebytes_sep hpos hs hwp ?_
  rcases hd with h' | h' | h' | h' | h'
  · exact Or.inl h'
  · omega
  · omega
  · exact Or.inr (Or.inl (by simpa using h'))
  · exact Or.inr (Or.inr h')

theorem nBytesIn_storebytes (hbytes : ∀ x ∈ bs, x < 256) (hpos : 1 ≤ b)
    (hs : Mem.storebytes m b o (byteMvs bs) = some m') : NBytesIn m' b o bs := by
  refine ⟨hbytes, ?_⟩
  have := Mem.loadbytes_storebytes_same hpos hs
  simpa [BytesIn, byteMvs] using this

theorem NBytesIn.append_storebytes {new : List Nat} (h : NBytesIn m b o bs)
    (hbytes : ∀ x ∈ new, x < 256) (hpos : 1 ≤ b)
    (hs : Mem.storebytes m b (o + bs.length) (byteMvs new) = some m') :
    NBytesIn m' b o (bs ++ new) :=
  (h.storebytes_disjoint hpos hs
    (Or.inr (Or.inr (Or.inr (Or.inl (Int.le_refl _)))))).append
    (nBytesIn_storebytes hbytes hpos hs)

variable {ge : CGenv} {f : Function} {e : CEnv} {m₀ : Mem} {W : Mem.LocPred}
  {vs : List (Option Val)}

theorem NBytesIn.loc (h : NBytesIn m₀ b o bs) (hL : Loc ge f e m₀ W m vs)
    (hb : b < m₀.nextblock) (hW : ∀ x, o ≤ x → x < o + bs.length → ¬ W b x) :
    NBytesIn m b o bs :=
  ⟨h.bytes, bytesIn_loc hL h.wp hb fun x h1 h2 => hW x h1 (by simpa using h2)⟩

theorem writable_loc {n : Nat} (h : WP.WritableBytes m₀ b o n) (hL : Loc ge f e m₀ W m vs)
    (hb : b < m₀.nextblock) (hW : ∀ x, o ≤ x → x < o + n → ¬ W b x) :
    WP.WritableBytes m b o n :=
  (rangePerm_iff m b .Cur .Writable _ _).2 fun x h1 h2 => by
    rw [← hL.perm hb (hW x h1 h2)]
    exact (rangePerm_iff m₀ b .Cur .Writable _ _).1 h x h1 h2

end SafeCompCert.CsemDirect.FastLZ
