import SafeCompCert.CsemTCBPreCover
import SafeCompCert.CsemDirect.CDStmt.PreCoverTypes
import SafeCompCert.CsemDirect.PreCover.Lib
import SafeCompCert.CsemDirect.WP.Ints
import SafeCompCert.Testing.CDDijkstraDom

namespace SafeCompCert.Testing.CDDijkstraPreCover

open CompCert SafeCompCert SafeCompCert.CsemTCB SafeCompCert.PreCoverMem
open SafeCompCert.Testing.CDGraph SafeCompCert.Testing.CDGraph2 SafeCompCert.Testing.CDSupport
open SafeCompCert.Testing.CDDijkstraCsem SafeCompCert.Testing.CDDijkstraDom
open SafeCompCert.Testing.CDDijkstra (p)

local instance dijkCovDecEqCType : DecidableEq CType := fun a b =>
  if h : CType.beq a b = true then isTrue (CType.eq_of_beq a b h)
  else isFalse (fun he => h (he ▸ CType.beq_refl a))

set_option maxHeartbeats 800000 in
theorem type_dijkstra : funType? p "dijkstra" = some (.Tfunction
    [tStructPtr "graph", tInt, tIntPtr, tIntPtr, tIntPtr, tIntPtr] .Tvoid ccDefault) := by
  decide +kernel

theorem unsigned_zero : Ptrofs.unsigned Ptrofs.zero = 0 := rfl
theorem maxU : Ptrofs.maxUnsigned = 18446744073709551615 := rfl
theorem pow64I : (2 : Int) ^ 64 = 18446744073709551616 := rfl

theorem fld_zero (b : Block) (c : Int) : fldPtr b Ptrofs.zero c = .Vptr b (Ptrofs.repr c) := by
  show Val.Vptr b (Ptrofs.add Ptrofs.zero (Ptrofs.repr c)) = _
  congr 1
  cases Ptrofs.repr c with
  | _ => simp [Ptrofs.add, Ptrofs.zero, Wrd.add]

theorem fld_ofs (c : Int) (h0 : 0 ≤ c) (h1 : c ≤ Ptrofs.maxUnsigned) :
    Ptrofs.unsigned (Ptrofs.repr c) = c := by
  rw [maxU] at h1
  simp only [Ptrofs.unsigned, Ptrofs.repr, Wrd.repr, Wrd.unsigned, BitVec.toNat_ofInt]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  exact Int.emod_eq_of_lt h0 (by omega)

theorem loadResult_ptr (b : Block) (o : Ptrofs) :
    Val.loadResult MemoryChunk.Mint64 (.Vptr b o) = .Vptr b o := by
  simp only [Val.loadResult, Archi.ptr64, ↓reduceIte]

theorem loadResult_int (z : Int) :
    Val.loadResult MemoryChunk.Mint32 (.Vint (Wrd.repr 32 z)) = .Vint (Wrd.repr 32 z) := rfl

theorem growsB_store {m m' : Mem} {chunk : MemoryChunk} {b : Block} {o : Int} {v : Val}
    (hpos : 1 ≤ b) (hb : m.nextblock ≤ b) (hs : Mem.store chunk m b o v = some m') :
    SafeCompCert.CsemDirect.LibMem.GrowsB m m' :=
  SafeCompCert.CsemDirect.LibMem.GrowsB.store hpos hb hs

theorem arrayRO_grow {m m' : Mem} {b : Block} {o : Int} {l : List Int}
    (h : SafeCsharpminorBigstep.ArrayRO m b o l) (hb : b < m.nextblock)
    (hg : SafeCompCert.CsemDirect.LibMem.GrowsB m m') :
    SafeCsharpminorBigstep.ArrayRO m' b o l :=
  ⟨h.ints, fun i hi => Mem.load_unchangedOn hg (by simp [Mem.validBlock, hb])
    (fun _ _ _ => hb) (h.load i hi)⟩

theorem load_grow {m m' : Mem} {chunk : MemoryChunk} {b : Block} {o : Int} {v : Val}
    (h : Mem.load chunk m b o = some v) (hb : b < m.nextblock)
    (hg : SafeCompCert.CsemDirect.LibMem.GrowsB m m') :
    Mem.load chunk m' b o = some v :=
  Mem.load_unchangedOn hg (by simp [Mem.validBlock, hb]) (fun _ _ _ => hb) h

theorem repr32_inj {a b : Int}
    (ha : -2147483648 ≤ a ∧ a ≤ 2147483647) (hb : -2147483648 ≤ b ∧ b ≤ 2147483647)
    (h : Wrd.repr 32 a = Wrd.repr 32 b) : a = b :=
  SafeCompCert.CsemDirect.WP.repr_inj_s (by decide) ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ h

theorem arrayRO_pins {m : Mem} {b : Block} {o : Int} {l l2 : List Int}
    (h : SafeCsharpminorBigstep.ArrayRO m b o l)
    (h2 : SafeCsharpminorBigstep.ArrayRO m b o l2) (hlen : l.length = l2.length) :
    l = l2 := by
  apply List.ext_getElem hlen
  intro i hi hi2
  have h1 := h.load i hi
  have h2l := h2.load i hi2
  have he : Wrd.repr 32 l[i] = Wrd.repr 32 l2[i] := by
    rw [h1] at h2l
    exact (Val.Vint.inj (Option.some.inj h2l))
  have hI := h.ints _ (List.getElem_mem hi)
  have hI2 := h2.ints _ (List.getElem_mem hi2)
  exact repr32_inj (show -2147483648 ≤ l[i] ∧ l[i] ≤ 2147483647 from hI)
    (show -2147483648 ≤ l2[i] ∧ l2[i] ≤ 2147483647 from hI2) he

theorem validBlk_grow {m m' : Mem} {b : Block} (h : ValidBlk m b)
    (hg : SafeCompCert.CsemDirect.LibMem.GrowsB m m') :
    ValidBlk m' b :=
  ⟨h.1, Nat.lt_of_lt_of_le h.2 hg.nextblock⟩

theorem wGraphAt_grow {m m' : Mem} {bg : Block} {og : Ptrofs} {G : WCSR} {bo bd bw : Block}
    {oo od ow : Ptrofs} (h : WGraphAt m bg og G bo oo bd od bw ow)
    (hg : SafeCompCert.CsemDirect.LibMem.GrowsB m m') :
    WGraphAt m' bg og G bo oo bd od bw ow := by
  have hld : ∀ {chunk : MemoryChunk} {c : Int} {v : Val},
      Mem.loadv chunk m (fldPtr bg og c) = some v → Mem.loadv chunk m' (fldPtr bg og c) = some v :=
    fun hv => load_grow hv h.g.vg.2 hg
  refine ⟨⟨hld h.g.ldn, hld h.g.ldm, hld h.g.ldoff, hld h.g.lddst,
    arrayRO_grow h.g.offA h.g.vo.2 hg, arrayRO_grow h.g.dstA h.g.vd.2 hg,
    h.g.offLen, h.g.dstLen, h.g.offB, h.g.dstB, h.g.nI, h.g.mI,
    validBlk_grow h.g.vg hg, validBlk_grow h.g.vo hg, validBlk_grow h.g.vd hg⟩,
    hld h.ldwt, arrayRO_grow h.wtA h.vw.2 hg, h.wtLen, h.wtB, validBlk_grow h.vw hg⟩

theorem writableAt_grow {m m' : Mem} {b : Block} {o : Int} {n : Nat}
    (h : CsemTCB.WritableAt m b o n) (hb : b < m.nextblock)
    (hg : SafeCompCert.CsemDirect.LibMem.GrowsB m m') :
    CsemTCB.WritableAt m' b o n := by
  intro i hi
  have hw := h i hi
  simp only [Mem.validAccess, Bool.and_eq_true] at hw ⊢
  refine ⟨?_, hw.2⟩
  rw [← Mem.rangePerm_unchangedOn hg (by simp [Mem.validBlock, hb]) _ _ _ _
    (fun _ _ _ => hb)]
  exact hw.1

theorem wBuf_grow {m m' : Mem} {b : Block} {o : Ptrofs} {n : Nat}
    (h : WBuf m b o n) (hg : SafeCompCert.CsemDirect.LibMem.GrowsB m m') : WBuf m' b o n :=
  ⟨writableAt_grow h.wr h.vb.2 hg, h.bnd, validBlk_grow h.vb hg⟩

theorem lt_of_perm {m : Mem} {b : Block} {o : Int} {k : PermKind} {p : Permission}
    (hwf : Mem.Wf m) (hp : Mem.perm m b o k p = true) : b < m.nextblock := by
  by_cases hlt : b < m.nextblock
  · exact hlt
  · have hcon : m.nextblock ≤ b := Nat.le_of_not_lt hlt
    have hvb : Mem.validBlock m b = false := by
      simp only [Mem.validBlock, decide_eq_false_iff_not]
      exact hlt
    have hna := hwf.nextblockNoAccess b o k hvb
    unfold Mem.perm permOrder' at hp
    rw [hna] at hp
    simp only [] at hp
    exact Bool.noConfusion hp

theorem zd4_mul (k : Int) : zdivides 4 (4 * k) = true := by
  unfold zdivides zmod
  rw [Int.fmod_eq_emod]
  have hdvd : (4 : Int) ∣ 4 * k := ⟨k, by rw [Int.mul_comm]⟩
  simp [Int.emod_eq_zero_of_dvd hdvd, Bool.and_eq_true, beq_iff_eq]

theorem zd4_add {o : Int} (ho : zdivides 4 o = true) (k : Nat) :
    zdivides 4 (o + 4 * (k : Int)) = true := by
  have hmod : (o + 4 * (k : Int)) % 4 = o % 4 := by
    rw [Int.add_mul_emod_self_left]
  show ((4 : Int) != 0 && Int.fmod (o + 4 * (k : Int)) 4 == 0) = true
  rw [Int.fmod_eq_emod, hmod, Bool.and_eq_true]
  have ho2 : ((4 : Int) != 0 && Int.fmod o 4 == 0) = true := ho
  rw [Int.fmod_eq_emod, Bool.and_eq_true] at ho2
  exact ho2

theorem fill_ints (m0 : Mem) :
    ∀ (rest : List Int) (m : Mem) (b : Block) (k : Nat) (cap : Nat),
      Mem.Wf m → 1 ≤ b → m0.nextblock ≤ b → AllocStore m0 m →
      Mem.rangePerm m b 0 (4 * cap) .Cur .Writable = true →
      k + rest.length ≤ cap →
      ∃ m', AllocStore m0 m' ∧ Mem.Wf m' ∧
        Mem.rangePerm m' b 0 (4 * cap) .Cur .Writable = true ∧
        m'.nextblock = m.nextblock ∧
        Mem.UnchangedOn (fun c z => c ≠ b ∨ z < 4 * (k : Int)) m m' ∧
        ∀ j : Nat, ∀ hj : j < rest.length,
          Mem.load .Mint32 m' b (0 + 4 * ((k + j : Nat) : Int)) =
            some (.Vint (Wrd.repr 32 rest[j])) := by
  intro rest
  induction rest with
  | nil =>
    intro m b k cap hwf _ _ hm hr _
    exact ⟨m, hm, hwf, hr, rfl, Mem.unchangedOn_refl _ m,
      fun j hj => by simp at hj⟩
  | cons z rest ih =>
    intro m b k cap hwf hb hb0 hm hr hlen
    simp only [List.length_cons] at hlen
    have hva : Mem.validAccess m .Mint32 b (4 * (k : Int)) .Writable = true := by
      simp only [Mem.validAccess, Bool.and_eq_true]
      refine ⟨(SafeCompCert.CsemDirect.LibMem.rangePerm_iff m b .Cur .Writable _ _).2
        fun x h1 h2 =>
        (SafeCompCert.CsemDirect.LibMem.rangePerm_iff m b .Cur .Writable _ _).1 hr x (by omega)
        (by
          have hsz : MemoryChunk.Mint32.size = 4 := rfl
          rw [hsz] at h2; omega), ?_⟩
      have hal : MemoryChunk.Mint32.align = 4 := by decide
      rw [hal]
      exact zd4_mul (k : Int)
    obtain ⟨m1, hs⟩ :=
      SafeCompCert.CsemDirect.LibMem.store_exists_of_validAccess hva (.Vint (Wrd.repr 32 z))
    have hwf1 : Mem.Wf m1 := Mem.wf_store hwf hb hs
    have hr1 : Mem.rangePerm m1 b 0 (4 * cap) .Cur .Writable = true := by
      rw [Mem.rangePerm_store hs]; exact hr
    have hcell : Mem.load .Mint32 m1 b (4 * (k : Int)) = some (.Vint (Wrd.repr 32 z)) := by
      have h := Mem.load_store_same hb hs
      rwa [loadResult_int] at h
    have hb1 : b < m1.nextblock :=
      lt_of_perm hwf1 ((SafeCompCert.CsemDirect.LibMem.rangePerm_iff m1 b .Cur .Writable _ _).1
        hr1 (4 * (k : Int)) (by omega) (by omega))
    have hu1 : Mem.UnchangedOn (fun c z2 => c ≠ b ∨ z2 < 4 * (k : Int)) m m1 :=
      CompCert.storebytesUnchangedOn hb (Mem.store_to_storebytes hs) (fun i h1 _ hP => by
        rcases hP with hne | hlt
        · exact hne rfl
        · have hsz : ((encodeVal MemoryChunk.Mint32
              (Val.Vint (Wrd.repr 32 z))).length : Int) = 4 := by
            rw [Mem.encodeVal_length]; rfl
          omega)
    obtain ⟨m', hm', hwf', hr', hnb', hu', hrest⟩ := ih m1 b (k + 1) cap hwf1 hb hb0
      (.store _ _ _ _ hm hb0 (by omega)
        (SafeCompCert.CsemDirect.PreCover.valIn_int m _) hs) hr1 (by omega)
    have huAll : Mem.UnchangedOn (fun c z2 => c ≠ b ∨ z2 < 4 * (k : Int)) m m' :=
      Mem.unchangedOn_trans hu1 (Mem.unchangedOn_mono hu' (fun c z2 hP _ => by
        rcases hP with hne | hlt
        · exact .inl hne
        · have hc : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by simp
          exact .inr (by rw [hc] at *; omega)))
    have hcell' : Mem.load .Mint32 m' b (4 * (k : Int)) = some (.Vint (Wrd.repr 32 z)) := by
      refine Mem.load_unchangedOn hu' (by simp [Mem.validBlock, hb1]) ?_ hcell
      intro i h1 h2
      have hc : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by simp
      have hsz : MemoryChunk.Mint32.size = 4 := rfl
      rw [hsz] at h2
      exact .inr (by rw [hc]; omega)
    refine ⟨m', hm', hwf', hr', by rw [hnb', Mem.nextblock_store hs], huAll,
      fun j hj => ?_⟩
    cases j with
    | zero =>
      have h := hcell'
      simpa using h
    | succ j =>
      have hj2 : j < rest.length := by simpa using hj
      have h := hrest j hj2
      have e1 : (z :: rest)[j + 1]'(by simpa using hj) = rest[j]'hj2 := by simp
      rw [e1]
      have e2 : (0 : Int) + 4 * (((k + 1) + j : Nat) : Int) =
          0 + 4 * ((k + (j + 1) : Nat) : Int) := by
        have h3 : (((k + 1) + j : Nat) : Int) = ((k + (j + 1) : Nat) : Int) := by
          congr 1
          omega
        rw [h3]
      rw [e2] at h
      exact h

theorem exists_ints {m0 m : Mem} (hwf0 : Mem.Wf m0) (hwf : Mem.Wf m) (hm : AllocStore m0 m)
    (l : List Int) (hl : (4 * l.length : Int) ≤ Ptrofs.maxUnsigned)
    (hints : ∀ z ∈ l, -2147483648 ≤ z ∧ z ≤ 2147483647) :
    ∃ m', AllocStore m0 m' ∧ SafeCompCert.CsemDirect.LibMem.GrowsB m m' ∧ Mem.Wf m' ∧
      m.nextblock < m'.nextblock ∧
      SafeCsharpminorBigstep.ArrayRO m' m.nextblock 0 l ∧
      (0 : Int) + 4 * l.length ≤ Ptrofs.maxUnsigned + 1 ∧ ValidBlk m' m.nextblock := by
  have hle := SafeCompCert.CsemTCB.AllocStore.nextblock_leC hm
  have hpos : 1 ≤ m.nextblock := hwf.nextblockPos
  have ha : AllocStore m0 (Mem.alloc m 0 (4 * l.length)).1 :=
    .alloc _ hm (by omega) (by rw [maxU] at hl; rw [pow64I]; omega) rfl
  have hwfa : Mem.Wf (Mem.alloc m 0 (4 * l.length)).1 := Mem.wf_alloc m hwf _ _
  have hrA : Mem.rangePerm (Mem.alloc m 0 (4 * l.length)).1 m.nextblock 0
      (4 * l.length) .Cur .Writable = true :=
    SafeCompCert.CsemDirect.LibMem.rangePerm_alloc_fresh hpos 0 _ .Cur .Writable
  obtain ⟨m', hm', hwf', _hr', hnbEq, hu', hload⟩ := fill_ints m0 l
    (Mem.alloc m 0 (4 * l.length)).1 m.nextblock 0 l.length hwfa hpos hle ha hrA (by simp)
  have hg : SafeCompCert.CsemDirect.LibMem.GrowsB m m' :=
    Mem.unchangedOn_trans (SafeCompCert.CsemDirect.LibMem.GrowsB.alloc m 0 (4 * l.length))
      (Mem.unchangedOn_mono hu' (fun c _ hb _ => .inl (Nat.ne_of_lt hb)))
  have hnb : m.nextblock < m'.nextblock := by
    have h1 : (Mem.alloc m 0 (4 * l.length)).1.nextblock = m.nextblock + 1 := rfl
    rw [hnbEq, h1]
    exact Nat.lt_succ_self _
  refine ⟨m', hm', hg, hwf', hnb, ⟨hints, fun i hi => by simpa using hload i hi⟩,
    by rw [maxU] at hl ⊢; omega, ⟨hpos, hnb⟩⟩

theorem exists_wbuf {m0 m : Mem} (hwf : Mem.Wf m) (hm : AllocStore m0 m) (n : Nat)
    (hn : (4 * n : Int) ≤ Ptrofs.maxUnsigned) :
    ∃ m', AllocStore m0 m' ∧ SafeCompCert.CsemDirect.LibMem.GrowsB m m' ∧ Mem.Wf m' ∧
      m.nextblock < m'.nextblock ∧
      WBuf m' m.nextblock Ptrofs.zero n := by
  have hpos : 1 ≤ m.nextblock := hwf.nextblockPos
  refine ⟨(Mem.alloc m 0 (4 * n)).1,
    .alloc _ hm (by omega) (by rw [maxU] at hn; rw [pow64I]; omega) rfl,
    SafeCompCert.CsemDirect.LibMem.GrowsB.alloc m 0 (4 * n), Mem.wf_alloc m hwf _ _,
    Nat.lt_succ_self _, ?_⟩
  have hr : Mem.rangePerm (Mem.alloc m 0 (4 * n)).1 m.nextblock 0 (4 * n) .Cur
      .Writable = true :=
    SafeCompCert.CsemDirect.LibMem.rangePerm_alloc_fresh hpos 0 _ .Cur .Writable
  refine ⟨fun i hi => ?_, by rw [unsigned_zero, maxU]; rw [maxU] at hn; omega,
    ⟨hpos, Nat.lt_succ_self _⟩⟩
  rw [unsigned_zero]
  simp only [Mem.validAccess, Bool.and_eq_true]
  refine ⟨(SafeCompCert.CsemDirect.LibMem.rangePerm_iff _ _ .Cur .Writable _ _).2
    fun x h1 h2 =>
    (SafeCompCert.CsemDirect.LibMem.rangePerm_iff _ _ .Cur .Writable _ _).1 hr x (by omega) (by
      have hsz : MemoryChunk.Mint32.size = 4 := rfl
      rw [hsz] at h2; omega), ?_⟩
  have hal : MemoryChunk.Mint32.align = 4 := by decide
  rw [hal]
  have he : (0 : Int) + 4 * (i : Int) = 4 * (i : Int) := by omega
  rw [he]
  exact zd4_mul (i : Int)

theorem store_field {m0 m : Mem} {b : Block} {chunk : MemoryChunk} {c : Int} {v : Val}
    (hwf : Mem.Wf m) (hb : 1 ≤ b) (hb0 : m0.nextblock ≤ b) (hm : AllocStore m0 m)
    (hr : Mem.rangePerm m b 0 32 .Cur .Writable = true) (hc0 : 0 ≤ c)
    (hce : c + chunk.size ≤ 32) (hal : zdivides chunk.align c = true) (hv : ValIn m v) :
    ∃ m', AllocStore m0 m' ∧ Mem.Wf m' ∧
      Mem.rangePerm m' b 0 32 .Cur .Writable = true ∧
      Mem.load chunk m' b c = some (Val.loadResult chunk v) ∧ m'.nextblock = m.nextblock ∧
      Mem.store chunk m b c v = some m' ∧
      Mem.UnchangedOn (fun c2 _ => c2 ≠ b) m m' := by
  have hva : Mem.validAccess m chunk b c .Writable = true := by
    simp only [Mem.validAccess, Bool.and_eq_true]
    exact ⟨(SafeCompCert.CsemDirect.LibMem.rangePerm_iff m b .Cur .Writable _ _).2
      fun x h1 h2 =>
      (SafeCompCert.CsemDirect.LibMem.rangePerm_iff m b .Cur .Writable _ _).1 hr x
      (by omega) (by omega), hal⟩
  obtain ⟨m', hs⟩ :=
    SafeCompCert.CsemDirect.LibMem.store_exists_of_validAccess hva v
  refine ⟨m', .store _ _ _ _ hm hb0 hc0 hv hs,
    Mem.wf_store hwf hb hs, by rw [Mem.rangePerm_store hs]; exact hr,
    Mem.load_store_same hb hs, Mem.nextblock_store hs, hs,
    CompCert.storebytesUnchangedOn hb (Mem.store_to_storebytes hs) (fun _ _ _ h => h rfl)⟩

theorem load_store_field_other {m m' : Mem} {b : Block} {chunk lchunk : MemoryChunk}
    {c lo : Int} {v lv : Val} (hb : 1 ≤ b) (hs : Mem.store chunk m b c v = some m')
    (hl : Mem.load lchunk m b lo = some lv)
    (hsep : lo + lchunk.size ≤ c ∨ c + chunk.size ≤ lo) :
    Mem.load lchunk m' b lo = some lv :=
  Mem.load_store_other hb hs hl (.inr hsep)

theorem valin_ptr {m : Mem} {b : Block} {o : Ptrofs} (h : b < m.nextblock) :
    ValIn m (.Vptr b o) := by
  show Mem.validBlock m b = true
  simp [Mem.validBlock, h]

theorem fsep_0_4 : (0 : Int) + MemoryChunk.Mint32.size ≤ 4 ∨
    (4 : Int) + MemoryChunk.Mint32.size ≤ 0 := by decide
theorem fsep_0_8 : (0 : Int) + MemoryChunk.Mint32.size ≤ 8 ∨
    (8 : Int) + MemoryChunk.Mint64.size ≤ 0 := by decide
theorem fsep_0_16 : (0 : Int) + MemoryChunk.Mint32.size ≤ 16 ∨
    (16 : Int) + MemoryChunk.Mint64.size ≤ 0 := by decide
theorem fsep_0_24 : (0 : Int) + MemoryChunk.Mint32.size ≤ 24 ∨
    (24 : Int) + MemoryChunk.Mint64.size ≤ 0 := by decide
theorem fsep_4_8 : (4 : Int) + MemoryChunk.Mint32.size ≤ 8 ∨
    (8 : Int) + MemoryChunk.Mint64.size ≤ 4 := by decide
theorem fsep_4_16 : (4 : Int) + MemoryChunk.Mint32.size ≤ 16 ∨
    (16 : Int) + MemoryChunk.Mint64.size ≤ 4 := by decide
theorem fsep_4_24 : (4 : Int) + MemoryChunk.Mint32.size ≤ 24 ∨
    (24 : Int) + MemoryChunk.Mint64.size ≤ 4 := by decide
theorem fsep_8_16 : (8 : Int) + MemoryChunk.Mint64.size ≤ 16 ∨
    (16 : Int) + MemoryChunk.Mint64.size ≤ 8 := by decide
theorem fsep_8_24 : (8 : Int) + MemoryChunk.Mint64.size ≤ 24 ∨
    (24 : Int) + MemoryChunk.Mint64.size ≤ 8 := by decide
theorem fsep_16_24 : (16 : Int) + MemoryChunk.Mint64.size ≤ 24 ∨
    (24 : Int) + MemoryChunk.Mint64.size ≤ 16 := by decide

theorem fal_32_0 : zdivides MemoryChunk.Mint32.align (0 : Int) = true := by decide
theorem fal_32_4 : zdivides MemoryChunk.Mint32.align (4 : Int) = true := by decide
theorem fal_64_8 : zdivides MemoryChunk.Mint64.align (8 : Int) = true := by decide
theorem fal_64_16 : zdivides MemoryChunk.Mint64.align (16 : Int) = true := by decide
theorem fal_64_24 : zdivides MemoryChunk.Mint64.align (24 : Int) = true := by decide

theorem exists_struct {m0 m : Mem} (hwf : Mem.Wf m) (hm : AllocStore m0 m)
    (G : WCSR) (bo bd bw : Block)
    (hbo1 : 1 ≤ bo) (hbd1 : 1 ≤ bd) (hbw1 : 1 ≤ bw)
    (hvo : bo < m.nextblock) (hvd : bd < m.nextblock) (hvw : bw < m.nextblock)
    (hoff : SafeCsharpminorBigstep.ArrayRO m bo 0 G.off)
    (hdst : SafeCsharpminorBigstep.ArrayRO m bd 0 G.dst)
    (hwt : SafeCsharpminorBigstep.ArrayRO m bw 0 G.wt)
    (hoffLen : G.off.length = G.n + 1) (hdstLen : G.dst.length = G.m)
    (hwtLen : G.wt.length = G.m)
    (hoffB : (0 : Int) + 4 * G.off.length ≤ Ptrofs.maxUnsigned + 1)
    (hdstB : (0 : Int) + 4 * G.dst.length ≤ Ptrofs.maxUnsigned + 1)
    (hwtB : (0 : Int) + 4 * G.wt.length ≤ Ptrofs.maxUnsigned + 1)
    (hnI : G.n ≤ 2147483647) (hmI : G.m ≤ 2147483647) :
    ∃ m', AllocStore m0 m' ∧ SafeCompCert.CsemDirect.LibMem.GrowsB m m' ∧ Mem.Wf m' ∧
      m.nextblock < m'.nextblock ∧
      WGraphAt m' m.nextblock Ptrofs.zero G bo Ptrofs.zero bd Ptrofs.zero bw Ptrofs.zero := by
  have hpos : 1 ≤ m.nextblock := hwf.nextblockPos
  have hle := SafeCompCert.CsemTCB.AllocStore.nextblock_leC hm
  have ha : AllocStore m0 (Mem.alloc m 0 32).1 :=
    .alloc 32 hm (by decide) (by rw [pow64I]; decide) rfl
  have hgA : SafeCompCert.CsemDirect.LibMem.GrowsB m (Mem.alloc m 0 32).1 :=
    SafeCompCert.CsemDirect.LibMem.GrowsB.alloc m 0 32
  have hwfA : Mem.Wf (Mem.alloc m 0 32).1 := Mem.wf_alloc m hwf _ _
  have hnbA : (Mem.alloc m 0 32).1.nextblock = m.nextblock + 1 := rfl
  have hrA : Mem.rangePerm (Mem.alloc m 0 32).1 m.nextblock 0 32 .Cur .Writable = true :=
    SafeCompCert.CsemDirect.LibMem.rangePerm_alloc_fresh hpos 0 32 .Cur .Writable

  obtain ⟨m1, h1a, h1wf, h1r, h1l, h1nb, h1s, h1u⟩ := store_field hwfA hpos hle ha hrA
    (chunk := .Mint32) (c := 0) (v := .Vint (Wrd.repr 32 G.n)) (by decide) (by decide)
    fal_32_0 (SafeCompCert.CsemDirect.PreCover.valIn_int _ _)

  obtain ⟨m2, h2a, h2wf, h2r, h2l, h2nb, h2s, h2u⟩ := store_field h1wf hpos
    hle h1a h1r (chunk := .Mint32) (c := 4)
    (v := .Vint (Wrd.repr 32 G.m)) (by decide) (by decide) fal_32_4
    (SafeCompCert.CsemDirect.PreCover.valIn_int _ _)
  have hnb2 : m2.nextblock = m.nextblock + 1 := by rw [h2nb, h1nb, hnbA]

  obtain ⟨m3, h3a, h3wf, h3r, h3l, h3nb, h3s, h3u⟩ := store_field h2wf hpos
    hle h2a h2r (chunk := .Mint64) (c := 8)
    (v := .Vptr bo Ptrofs.zero) (by decide) (by decide) fal_64_8
    (valin_ptr (by rw [hnb2]; exact Nat.lt_trans hvo (Nat.lt_succ_self _)))
  have hnb3 : m3.nextblock = m.nextblock + 1 := by rw [h3nb, hnb2]

  obtain ⟨m4, h4a, h4wf, h4r, h4l, h4nb, h4s, h4u⟩ := store_field h3wf hpos
    hle h3a h3r (chunk := .Mint64) (c := 16)
    (v := .Vptr bd Ptrofs.zero) (by decide) (by decide) fal_64_16
    (valin_ptr (by rw [hnb3]; exact Nat.lt_trans hvd (Nat.lt_succ_self _)))
  have hnb4 : m4.nextblock = m.nextblock + 1 := by rw [h4nb, hnb3]

  obtain ⟨m5, h5a, h5wf, _h5r, h5l, h5nb, h5s, h5u⟩ := store_field h4wf hpos
    hle h4a h4r (chunk := .Mint64) (c := 24)
    (v := .Vptr bw Ptrofs.zero) (by decide) (by decide) fal_64_24
    (valin_ptr (by rw [hnb4]; exact Nat.lt_trans hvw (Nat.lt_succ_self _)))
  have huAll : Mem.UnchangedOn (fun c _ => c ≠ m.nextblock) (Mem.alloc m 0 32).1 m5 :=
    Mem.unchangedOn_trans h1u (Mem.unchangedOn_trans h2u (Mem.unchangedOn_trans h3u
      (Mem.unchangedOn_trans h4u h5u)))
  have hgAll : SafeCompCert.CsemDirect.LibMem.GrowsB m m5 :=
    Mem.unchangedOn_trans hgA (Mem.unchangedOn_mono huAll (fun c _ hb _ =>
      Nat.ne_of_lt hb))
  have hnb5 : m.nextblock < m5.nextblock := h5nb.symm ▸ hnb4.symm ▸ Nat.lt_succ_self _

  have l_n1 : Mem.load .Mint32 m2 m.nextblock 0 = some (.Vint (Wrd.repr 32 G.n)) := by
    have h := load_store_field_other hpos h2s h1l fsep_0_4
    rw [loadResult_int] at h
    exact h
  have l_n2 : Mem.load .Mint32 m3 m.nextblock 0 = some (.Vint (Wrd.repr 32 G.n)) :=
    load_store_field_other hpos h3s l_n1 fsep_0_8
  have l_n3 : Mem.load .Mint32 m4 m.nextblock 0 = some (.Vint (Wrd.repr 32 G.n)) :=
    load_store_field_other hpos h4s l_n2 fsep_0_16
  have l_n : Mem.load .Mint32 m5 m.nextblock 0 = some (.Vint (Wrd.repr 32 G.n)) :=
    load_store_field_other hpos h5s l_n3 fsep_0_24
  have l_m2 : Mem.load .Mint32 m3 m.nextblock 4 = some (.Vint (Wrd.repr 32 G.m)) := by
    have h0 : Mem.load .Mint32 m2 m.nextblock 4 = some (.Vint (Wrd.repr 32 G.m)) := by
      rwa [loadResult_int] at h2l
    exact load_store_field_other hpos h3s h0 fsep_4_8
  have l_m3 : Mem.load .Mint32 m4 m.nextblock 4 = some (.Vint (Wrd.repr 32 G.m)) :=
    load_store_field_other hpos h4s l_m2 fsep_4_16
  have l_m : Mem.load .Mint32 m5 m.nextblock 4 = some (.Vint (Wrd.repr 32 G.m)) :=
    load_store_field_other hpos h5s l_m3 fsep_4_24
  have l_o3 : Mem.load .Mint64 m4 m.nextblock 8 = some (.Vptr bo Ptrofs.zero) := by
    have h0 : Mem.load .Mint64 m3 m.nextblock 8 = some (.Vptr bo Ptrofs.zero) := by
      rwa [loadResult_ptr] at h3l
    exact load_store_field_other hpos h4s h0 fsep_8_16
  have l_off : Mem.load .Mint64 m5 m.nextblock 8 = some (.Vptr bo Ptrofs.zero) :=
    load_store_field_other hpos h5s l_o3 fsep_8_24
  have l_dst : Mem.load .Mint64 m5 m.nextblock 16 = some (.Vptr bd Ptrofs.zero) := by
    have h0 : Mem.load .Mint64 m4 m.nextblock 16 = some (.Vptr bd Ptrofs.zero) := by
      rwa [loadResult_ptr] at h4l
    exact load_store_field_other hpos h5s h0 fsep_16_24
  have l_wt : Mem.load .Mint64 m5 m.nextblock 24 = some (.Vptr bw Ptrofs.zero) := by
    rwa [loadResult_ptr] at h5l
  refine ⟨m5, h5a, hgAll, h5wf, hnb5, ⟨⟨?_, ?_, ?_, ?_,
    arrayRO_grow hoff hvo hgAll, arrayRO_grow hdst hvd hgAll,
    hoffLen, hdstLen, ?_, ?_, hnI, hmI,
    ⟨hpos, hnb5⟩, ⟨hbo1, Nat.lt_trans hvo hnb5⟩, ⟨hbd1, Nat.lt_trans hvd hnb5⟩⟩,
    ?_, arrayRO_grow hwt hvw hgAll, hwtLen, ?_, ⟨hbw1, Nat.lt_trans hvw hnb5⟩⟩⟩
  · show Mem.loadv .Mint32 m5 (fldPtr m.nextblock Ptrofs.zero 0) = _
    rw [fld_zero]
    show Mem.load .Mint32 m5 m.nextblock (Ptrofs.unsigned (Ptrofs.repr 0)) = _
    rw [fld_ofs 0 (by decide) (by rw [maxU]; decide)]
    exact l_n
  · show Mem.loadv .Mint32 m5 (fldPtr m.nextblock Ptrofs.zero 4) = _
    rw [fld_zero]
    show Mem.load .Mint32 m5 m.nextblock (Ptrofs.unsigned (Ptrofs.repr 4)) = _
    rw [fld_ofs 4 (by decide) (by rw [maxU]; decide)]
    exact l_m
  · show Mem.loadv .Mint64 m5 (fldPtr m.nextblock Ptrofs.zero 8) = _
    rw [fld_zero]
    show Mem.load .Mint64 m5 m.nextblock (Ptrofs.unsigned (Ptrofs.repr 8)) = _
    rw [fld_ofs 8 (by decide) (by rw [maxU]; decide)]
    exact l_off
  · show Mem.loadv .Mint64 m5 (fldPtr m.nextblock Ptrofs.zero 16) = _
    rw [fld_zero]
    show Mem.load .Mint64 m5 m.nextblock (Ptrofs.unsigned (Ptrofs.repr 16)) = _
    rw [fld_ofs 16 (by decide) (by rw [maxU]; decide)]
    exact l_dst
  · rw [unsigned_zero]; exact hoffB
  · rw [unsigned_zero]; exact hdstB
  · show Mem.loadv .Mint64 m5 (fldPtr m.nextblock Ptrofs.zero 24) = _
    rw [fld_zero]
    show Mem.load .Mint64 m5 m.nextblock (Ptrofs.unsigned (Ptrofs.repr 24)) = _
    rw [fld_ofs 24 (by decide) (by rw [maxU]; decide)]
    exact l_wt
  · rw [unsigned_zero]; exact hwtB

theorem covers (m0 : Mem) (hwf : Mem.Wf m0) (d : WCSR × Int) (hD : DijkDom d) :
    ∃ m args x, AllocStore m0 m ∧ (∀ v ∈ args, v ≠ .Vundef ∧ ValIn m v) ∧
      ArgsTyped p "dijkstra" args ∧ DijkPreC m args x ∧ dijkAbs x = d := by
  obtain ⟨hoffLen, hdstLen, hwtLen, hintsAll, hnI, hOk, hNoOv, hHeap⟩ := hD
  have hpos0 : 1 ≤ m0.nextblock := hwf.nextblockPos
  have hmI : d.1.m ≤ 2147483647 := by omega
  have hint : ∀ (l : List Int), l = d.1.off ∨ l = d.1.dst ∨ l = d.1.wt →
      ∀ z ∈ l, -2147483648 ≤ z ∧ z ≤ 2147483647 := by
    intro l hl z hz
    apply hintsAll
    simp only [List.mem_append]
    rcases hl with rfl | rfl | rfl
    · exact .inl (.inl hz)
    · exact .inl (.inr hz)
    · exact .inr hz
  have hlenB : ∀ (l : List Int), l = d.1.off ∨ l = d.1.dst ∨ l = d.1.wt →
      (4 * l.length : Int) ≤ Ptrofs.maxUnsigned := by
    intro l hl
    rw [maxU]
    rcases hl with rfl | rfl | rfl
    · rw [hoffLen]; omega
    · rw [hdstLen]; omega
    · rw [hwtLen]; omega
  have hnB : (4 * d.1.n : Int) ≤ Ptrofs.maxUnsigned := by rw [maxU]; omega
  have hmp1B : (4 * (d.1.m + 1 : Nat) : Int) ≤ Ptrofs.maxUnsigned := by rw [maxU]; omega

  obtain ⟨m1, a1, g1, w1, n1, hOff1, hOffB1, hvOff1⟩ := exists_ints hwf hwf .refl d.1.off
    (hlenB _ (.inl rfl)) (hint _ (.inl rfl))

  obtain ⟨m2, a2, g2, w2, n2, hDst2, hDstB2, hvDst2⟩ := exists_ints hwf w1 a1 d.1.dst
    (hlenB _ (.inr (.inl rfl))) (hint _ (.inr (.inl rfl)))

  obtain ⟨m3, a3, g3, w3, n3, hWt3, hWtB3, hvWt3⟩ := exists_ints hwf w2 a2 d.1.wt
    (hlenB _ (.inr (.inr rfl))) (hint _ (.inr (.inr rfl)))

  obtain ⟨m4, a4, g4, w4, n4, hW4⟩ := exists_struct w3 a3 d.1 m0.nextblock m1.nextblock
    m2.nextblock
    hpos0 w1.nextblockPos w2.nextblockPos
    (Nat.lt_trans n1 (Nat.lt_trans n2 n3)) (Nat.lt_trans n2 n3) n3
    (arrayRO_grow (arrayRO_grow hOff1 n1 g2) (Nat.lt_trans n1 n2) g3)
    (arrayRO_grow hDst2 n2 g3)
    hWt3 hoffLen hdstLen hwtLen hOffB1 hDstB2 hWtB3 hnI hmI

  obtain ⟨m5, a5, g5, w5, n5, hDist5⟩ := exists_wbuf w4 a4 d.1.n hnB
  obtain ⟨m6, a6, g6, w6, n6, hDone6⟩ := exists_wbuf w5 a5 d.1.n hnB
  obtain ⟨m7, a7, g7, w7, n7, hK7⟩ := exists_wbuf w6 a6 (d.1.m + 1) hmp1B
  obtain ⟨m8, a8, g8, _w8, n8, hV8⟩ := exists_wbuf w7 a7 (d.1.m + 1) hmp1B
  have hdisj : ∀ {a b : Block} {k k' : Nat}, a ≠ b →
      RangesDisjoint a (0 : Int) k b (0 : Int) k' := fun h => .inl h
  have hsdisj : ∀ {a b : Block} {k : Nat}, a ≠ b →
      StructDisjoint a Ptrofs.zero 32 b (Ptrofs.unsigned Ptrofs.zero) k := by
    intro a b k h
    rw [unsigned_zero]
    exact ⟨.inl h, .inl h⟩
  refine ⟨m8, [.Vptr m3.nextblock Ptrofs.zero, .Vint (Wrd.repr 32 d.2),
      .Vptr m4.nextblock Ptrofs.zero, .Vptr m5.nextblock Ptrofs.zero,
      .Vptr m6.nextblock Ptrofs.zero, .Vptr m7.nextblock Ptrofs.zero],
    ⟨m3.nextblock, Ptrofs.zero, d.1, d.2, m0.nextblock, Ptrofs.zero, m1.nextblock,
      Ptrofs.zero, m2.nextblock, Ptrofs.zero, m4.nextblock, Ptrofs.zero, m5.nextblock,
      Ptrofs.zero, m6.nextblock, Ptrofs.zero, m7.nextblock, Ptrofs.zero⟩, a8, ?_, ?_, ?_, rfl⟩
  · refine argsOK_ptr (by simp only [Block, Positive] at *; omega)
      (argsOK_int (argsOK_ptr (by simp only [Block, Positive] at *; omega)
      (argsOK_ptr (by simp only [Block, Positive] at *; omega)
      (argsOK_ptr (by simp only [Block, Positive] at *; omega)
      (argsOK_ptr (by simp only [Block, Positive] at *; omega) (argsOK_nil _))))))
  · exact argsTyped_of type_dijkstra (.cons (vc_ptr ..) (.cons (vc_int32 ..) (.cons (vc_ptr ..)
      (.cons (vc_ptr ..) (.cons (vc_ptr ..) (.cons (vc_ptr ..) .nil))))))
  · refine ⟨rfl, ?_, hOk, hNoOv, hHeap, ?_, ?_, ?_, ?_, ?_⟩
    · exact wGraphAt_grow (wGraphAt_grow (wGraphAt_grow (wGraphAt_grow hW4 g5) g6) g7) g8
    · exact wBuf_grow (wBuf_grow (wBuf_grow hDist5 g6) g7) g8
    · exact wBuf_grow (wBuf_grow hDone6 g7) g8
    · exact wBuf_grow hK7 g8
    · exact hV8
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_⟩ <;> simp only [unsigned_zero]
      all_goals first
        | exact hsdisj (by simp only [Block, Positive] at *; omega)
        | exact hdisj (by simp only [Block, Positive] at *; omega)

theorem exact (m : Mem) (args : List Val) (x : DijkVarsC) (h : DijkPreC m args x) :
    DijkDom (dijkAbs x) := by
  have hg := h.graph
  refine ⟨hg.g.offLen, hg.g.dstLen, hg.wtLen, ?_, hg.g.nI, h.graph_ok, h.no_overflow,
    h.heap_cap⟩
  intro z hz
  have hz1 : z ∈ x.G.off ∨ z ∈ x.G.dst ∨ z ∈ x.G.wt := by
    have h1 : z ∈ x.G.off ++ x.G.dst ∨ z ∈ x.G.wt := List.mem_append.1 hz
    rcases h1 with h1 | h1
    · rcases List.mem_append.1 h1 with h2 | h2
      · exact .inl h2
      · exact .inr (.inl h2)
    · exact .inr (.inr h1)
  rcases hz1 with hz | hz | hz
  · exact hg.g.offA.ints z hz
  · exact hg.g.dstA.ints z hz
  · exact hg.wtA.ints z hz

set_option maxRecDepth 100000 in
theorem determined (m : Mem) (args : List Val) (x x' : DijkVarsC) (h : DijkPreC m args x)
    (h' : DijkPreC m args x') : dijkAbs x = dijkAbs x' := by
  have e := h.args_eq.symm.trans h'.args_eq
  simp only [List.cons.injEq, Val.Vptr.injEq, Val.Vint.injEq, and_true] at e
  obtain ⟨⟨hbg, hog⟩, hsrcR, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ := e
  have hsrc : x.src = x'.src := by
    apply repr32_inj _ _ hsrcR
    · exact ⟨by have := h.graph_ok.1; omega, by
        have h1 : x.src < (x.G.n : Int) := h.graph_ok.2.1
        have h2 : (x.G.n : Int) ≤ 2147483647 := by have hI := h.graph.g.nI; omega
        omega⟩
    · exact ⟨by have := h'.graph_ok.1; omega, by
        have h1 : x'.src < (x'.G.n : Int) := h'.graph_ok.2.1
        have h2 : (x'.G.n : Int) ≤ 2147483647 := by have hI := h'.graph.g.nI; omega
        omega⟩
  have hg := h.graph
  have hg' := h'.graph

  have hn : x.G.toCSR.n = x'.G.toCSR.n := by
    have h1 := hg.g.ldn
    rw [hbg, hog] at h1
    have h2 := hg'.g.ldn
    rw [h1] at h2
    simp only [Option.some.injEq, Val.Vint.injEq] at h2
    have h3 := repr32_inj ⟨by omega, by have hI := hg.g.nI; omega⟩
      ⟨by omega, by have hI := hg'.g.nI; omega⟩ h2
    omega
  have hm : x.G.toCSR.m = x'.G.toCSR.m := by
    have h1 := hg.g.ldm
    rw [hbg, hog] at h1
    have h2 := hg'.g.ldm
    rw [h1] at h2
    simp only [Option.some.injEq, Val.Vint.injEq] at h2
    have h3 := repr32_inj ⟨by omega, by have hI := hg.g.mI; omega⟩
      ⟨by omega, by have hI := hg'.g.mI; omega⟩ h2
    omega

  have hbo : x.bo = x'.bo ∧ x.oo = x'.oo := by
    have h1 := hg.g.ldoff
    rw [hbg, hog] at h1
    have h2 := hg'.g.ldoff
    rw [h1] at h2
    simpa only [Option.some.injEq, Val.Vptr.injEq] using h2
  have hbd : x.bd = x'.bd ∧ x.od = x'.od := by
    have h1 := hg.g.lddst
    rw [hbg, hog] at h1
    have h2 := hg'.g.lddst
    rw [h1] at h2
    simpa only [Option.some.injEq, Val.Vptr.injEq] using h2
  have hbw : x.bw = x'.bw ∧ x.ow = x'.ow := by
    have h1 := hg.ldwt
    rw [hbg, hog] at h1
    have h2 := hg'.ldwt
    rw [h1] at h2
    simpa only [Option.some.injEq, Val.Vptr.injEq] using h2

  have hoff : x.G.toCSR.off = x'.G.toCSR.off := by
    have h1 := hg.g.offA
    rw [hbo.1, hbo.2] at h1
    exact arrayRO_pins h1 hg'.g.offA (by rw [hg.g.offLen, hg'.g.offLen, hn])
  have hdst : x.G.toCSR.dst = x'.G.toCSR.dst := by
    have h1 := hg.g.dstA
    rw [hbd.1, hbd.2] at h1
    exact arrayRO_pins h1 hg'.g.dstA (by rw [hg.g.dstLen, hg'.g.dstLen, hm])
  have hwt : x.G.wt = x'.G.wt := by
    have h1 := hg.wtA
    rw [hbw.1, hbw.2] at h1
    exact arrayRO_pins h1 hg'.wtA (by rw [hg.wtLen, hg'.wtLen, hm])
  have e1 : x.G.toCSR = x'.G.toCSR := by
    show CSR.mk x.G.toCSR.n x.G.toCSR.m x.G.toCSR.off x.G.toCSR.dst =
      CSR.mk x'.G.toCSR.n x'.G.toCSR.m x'.G.toCSR.off x'.G.toCSR.dst
    rw [hn, hm, hoff, hdst]
  have hG : x.G = x'.G := by
    show WCSR.mk x.G.toCSR x.G.wt = WCSR.mk x'.G.toCSR x'.G.wt
    rw [e1, hwt]
  show (x.G, x.src) = (x'.G, x'.src)
  rw [hG, hsrc]

theorem dijkstra_pre_covers : PreCovers p "dijkstra" DijkPreC DijkDom dijkAbs :=
  ⟨covers, exact, determined⟩

end SafeCompCert.Testing.CDDijkstraPreCover
