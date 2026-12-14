import SafeCompCert.CsemDirect.FastLZ.Bytes
import SafeCompCert.CsemDirect.FastLZ.RefCopy
import SafeCompCert.CsemDirect.Libc.Mem

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP Libc SafeCompCert.FastLZRef SafeCompCert.FastLZDec

variable {m m' : Mem} {b : Block} {o : Int} {bs : List Nat} {x : MemcpyArgs}
  {args : List Val} {t : Trace} {v : Val}

theorem noOverlap_of_disjoint {bd bs' : Block} {od os : Int} {n : Nat}
    (hd : DisjointRanges bd od n bs' os n) :
    SafeCompCert.LibcMemcpy.NoOverlap bd od bs' os n := by
  rcases hd with h | h | h | h | h
  · exact Or.inl (Ne.symm h)
  · subst h
    rcases Int.le_total os od with h' | h'
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  · subst h
    rcases Int.le_total os od with h' | h'
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem memcpyPre_bytes (hn : Wrd.unsigned x.n = bs.length)
    (hsrc : NBytesIn m x.src (Ptrofs.unsigned x.sofs) bs)
    (hdst : WP.WritableBytes m x.dst (Ptrofs.unsigned x.dofs) bs.length)
    (hd : DisjointRanges x.dst (Ptrofs.unsigned x.dofs) bs.length
      x.src (Ptrofs.unsigned x.sofs) bs.length)
    (hvd : Mem.weakValidPointer m x.dst (Ptrofs.unsigned x.dofs) = true)
    (hvs : Mem.weakValidPointer m x.src (Ptrofs.unsigned x.sofs) = true) :
    MemcpyPre m [.Vptr x.dst x.dofs, .Vptr x.src x.sofs, .Vlong x.n] x := by
  refine ⟨rfl, hvd, hvs, ?_, ?_, ?_⟩ <;> rw [hn]
  · exact noOverlap_of_disjoint hd
  · exact hsrc.rangePerm
  · exact hdst

theorem memmovePre_bytes (hn : Wrd.unsigned x.n = bs.length)
    (hsrc : NBytesIn m x.src (Ptrofs.unsigned x.sofs) bs)
    (hdst : WP.WritableBytes m x.dst (Ptrofs.unsigned x.dofs) bs.length)
    (hvd : Mem.weakValidPointer m x.dst (Ptrofs.unsigned x.dofs) = true)
    (hvs : Mem.weakValidPointer m x.src (Ptrofs.unsigned x.sofs) = true) :
    MemmovePre m [.Vptr x.dst x.dofs, .Vptr x.src x.sofs, .Vlong x.n] x := by
  refine ⟨rfl, hvd, hvs, ?_, ?_⟩ <;> rw [hn]
  · exact hsrc.rangePerm
  · exact hdst

theorem memcpyPost_storebytes (h : MemcpyPost x args m t v m')
    (hn : Wrd.unsigned x.n = bs.length)
    (hsrc : NBytesIn m x.src (Ptrofs.unsigned x.sofs) bs) :
    t = E0 ∧ v = .Vptr x.dst x.dofs ∧
      Mem.storebytes m x.dst (Ptrofs.unsigned x.dofs) (byteMvs bs) = some m' := by
  obtain ⟨ht, hv, bytes, hl, hs⟩ := h
  rw [hn] at hl
  have hbytes : bytes = byteMvs bs := by
    have := hsrc.loadbytes
    rw [hl] at this
    exact Option.some.inj this
  exact ⟨ht, hv, hbytes ▸ hs⟩

theorem memcpyPost_bytesIn (h : MemcpyPost x args m t v m')
    (hn : Wrd.unsigned x.n = bs.length)
    (hsrc : NBytesIn m x.src (Ptrofs.unsigned x.sofs) bs) (hpos : 1 ≤ x.dst) :
    t = E0 ∧ v = .Vptr x.dst x.dofs ∧
      NBytesIn m' x.dst (Ptrofs.unsigned x.dofs) bs ∧
      Modifies (locRange x.dst (Ptrofs.unsigned x.dofs)
        (Ptrofs.unsigned x.dofs + bs.length)) m m' := by
  obtain ⟨ht, hv, hs⟩ := memcpyPost_storebytes h hn hsrc
  exact ⟨ht, hv, nBytesIn_storebytes hsrc.bytes hpos hs, by
    simpa using modifies_storebytes hpos hs⟩

theorem memcpyPost_modifies (h : MemcpyPost x args m t v m') (hpos : 1 ≤ x.dst) :
    Modifies (locRange x.dst (Ptrofs.unsigned x.dofs)
      (Ptrofs.unsigned x.dofs + Wrd.unsigned x.n)) m m' := by
  obtain ⟨-, -, bytes, hl, hs⟩ := h
  have := modifies_storebytes hpos hs
  rwa [Mem.loadbytes_length hl, toNat_unsigned64] at this

theorem writable_memcpyPost (h : MemcpyPost x args m t v m') {n : Nat}
    (hw : WP.WritableBytes m b o n) : WP.WritableBytes m' b o n := by
  obtain ⟨-, -, _bytes, -, hs⟩ := h
  exact writable_storebytes hw hs

theorem memcpyPost_append {pre : List Nat} (h : MemcpyPost x args m t v m')
    (hn : Wrd.unsigned x.n = bs.length)
    (hsrc : NBytesIn m x.src (Ptrofs.unsigned x.sofs) bs)
    (hpre : NBytesIn m x.dst o pre)
    (hdo : Ptrofs.unsigned x.dofs = o + pre.length) (hpos : 1 ≤ x.dst) :
    NBytesIn m' x.dst o (pre ++ bs) ∧
      Modifies (locRange x.dst (o + pre.length) (o + pre.length + bs.length)) m m' := by
  obtain ⟨-, -, hs⟩ := memcpyPost_storebytes h hn hsrc
  rw [hdo] at hs
  exact ⟨hpre.append_storebytes hsrc.bytes hpos hs, by
    have := modifies_storebytes hpos hs
    simpa [Int.add_assoc] using this⟩

theorem memmovePost_copyMatch {out : List Nat} {ref k : Nat}
    (h : MemcpyPost x args m t v m') (hn : Wrd.unsigned x.n = k)
    (hout : NBytesIn m x.dst o out) (hblock : x.src = x.dst)
    (hso : Ptrofs.unsigned x.sofs = o + ref)
    (hdo : Ptrofs.unsigned x.dofs = o + out.length)
    (hk : ref + k ≤ out.length) (hpos : 1 ≤ x.dst) :
    NBytesIn m' x.dst o (copyMatch out ref k) ∧
      Modifies (locRange x.dst (o + out.length) (o + out.length + k)) m m' := by
  have hsrc : NBytesIn m x.src (Ptrofs.unsigned x.sofs) ((out.drop ref).take k) := by
    rw [hblock, hso]
    exact hout.slice ref k
  have hn' : Wrd.unsigned x.n = ((out.drop ref).take k).length := by
    rw [hn, slice_length_of_le hk]
  obtain ⟨hbuf, hmod⟩ := memcpyPost_append h hn' hsrc hout hdo hpos
  rw [copyMatch_nonoverlap hk]
  exact ⟨hbuf, by rwa [slice_length_of_le hk] at hmod⟩

theorem NBytesIn.load_byteAt (h : NBytesIn m b o bs) {i : Nat} (hi : i < bs.length) :
    Mem.load .Mint8unsigned m b (o + i) = some (u8v (byteAt bs i)) := by
  rw [byteAt_eq_getElem hi]
  exact h.load hi

theorem NBytesIn.load_copyMatch {out : List Nat} {ref k : Nat}
    (h : NBytesIn m b o (copyMatch out ref k)) (href : ref < out.length) :
    Mem.load .Mint8unsigned m b (o + (ref + k)) =
      some (u8v (byteAt (copyMatch out ref k) (ref + k))) :=
  h.load_byteAt (by rw [copyMatch_length]; omega)

theorem NBytesIn.store_copyMatch_step {out : List Nat} {ref k : Nat}
    (h : NBytesIn m b o (copyMatch out ref k)) (hpos : 1 ≤ b)
    (hs : Mem.store .Mint8unsigned m b (o + (out.length + k))
      (u8v (byteAt (copyMatch out ref k) (ref + k))) = some m') :
    NBytesIn m' b o (copyMatch out ref (k + 1)) := by
  rw [show o + (out.length + k) = o + (copyMatch out ref k).length by
    rw [copyMatch_length]; push_cast; omega] at hs
  rw [copyMatch_succ_right]
  exact h.store_snoc (byteAt_lt_256 h.bytes _) hpos hs

end SafeCompCert.CsemDirect.FastLZ
