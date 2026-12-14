import SafeCompCert.CsemTCBPreCover
import SafeCompCert.CsemDirect.CDStmt.PreCoverTypes
import SafeCompCert.CsemDirect.PreCover.Lib
import SafeCompCert.CsemDirect.Exec.CkEq
import SafeCompCert.CsemDirect.LibMem.WPVocab
import SafeCompCert.CsemDirect.WP.ArrayExtra
import SafeCompCert.CsemDirect.WP.Ints
import SafeCompCert.Testing.CDKaratsubaDom

namespace SafeCompCert.Testing.CDKaratsubaPreCover

open CompCert SafeCompCert SafeCompCert.CsemTCB SafeCompCert.PreCoverMem
open SafeCompCert.SafeCsharpminorBigstep
open SafeCompCert.Testing.CDBigNumSpec
open SafeCompCert.Testing.CDKaratsubaCsem SafeCompCert.Testing.CDKaratsubaDom
open SafeCompCert.Testing.CDKaratsuba (p)

theorem type_karatsuba : funType? p "karatsuba" = some (.Tfunction
    [tIntPtr, tIntPtr, tInt, tIntPtr, tIntPtr, tInt] .Tvoid ccDefault) := by
  decide +kernel

theorem maxU : Ptrofs.maxUnsigned = 18446744073709551615 := rfl

theorem zero_unsigned : Ptrofs.unsigned Ptrofs.zero = 0 := rfl

theorem writableAt_of_wbytes {m : Mem} {b : Block} {o : Int} {n : Nat}
    (ho : o % 4 = 0) (h : SafeCompCert.Compress.MemSpec.WritableBytes m b o (4 * n)) :
    WritableAt m b o n := by
  intro i hi
  have hz : zdivides 4 (o + 4 * (i : Int)) = true :=
    SafeCompCert.CsemDirect.LibMem.zdiv4 (by omega)
  simp only [Mem.validAccess, MemoryChunk.size, MemoryChunk.align, Bool.and_eq_true]
  refine ⟨?_, hz⟩
  have h2 := SafeCompCert.CsemDirect.LibMem.writableBytes_sub h
    (o' := o + 4 * (i : Int)) (n' := 4) (by omega) (by omega)
  unfold SafeCompCert.Compress.MemSpec.WritableBytes at h2
  have e : (o + 4 * (i : Int)) + (4 : Nat) = (o + 4 * (i : Int)) + 4 := by omega
  rwa [e] at h2

theorem wp_writableAt_of_wbytes {m : Mem} {b : Block} {o : Int} {n : Nat}
    (ho : o % 4 = 0) (h : SafeCompCert.Compress.MemSpec.WritableBytes m b o (4 * n)) :
    SafeCompCert.CsemDirect.WP.WritableAt m b o n :=
  writableAt_of_wbytes ho h

theorem arrayRO_grow {m m' : Mem} {b : Block} {o : Int} {l : List Int}
    (h : SafeCsharpminorBigstep.ArrayRO m b o l) (hb : b < m.nextblock)
    (hg : SafeCompCert.CsemDirect.LibMem.GrowsB m m') :
    SafeCsharpminorBigstep.ArrayRO m' b o l := by
  have hv : Mem.validBlock m b = true := by simp [Mem.validBlock, hb]
  exact SafeCompCert.CsemDirect.LibMem.ArrayRO.ofWP
    (SafeCompCert.CsemDirect.WP.arrayRO_unchanged
      (SafeCompCert.CsemDirect.LibMem.ArrayRO.toWP h) hg hv (fun _ _ _ => hb))

theorem writableAt_grow {m m' : Mem} {b : Block} {o : Int} {n : Nat}
    (h : WritableAt m b o n) (hb : b < m.nextblock)
    (hg : SafeCompCert.CsemDirect.LibMem.GrowsB m m') : WritableAt m' b o n := by
  have hv : Mem.validBlock m b = true := by simp [Mem.validBlock, hb]
  exact SafeCompCert.CsemDirect.WP.writableAt_unchanged h hg hv (fun _ _ _ => hb)

theorem wbytes_grow {m m' : Mem} {b : Block} {o : Int} {n : Nat}
    (h : SafeCompCert.Compress.MemSpec.WritableBytes m b o n) (hb : b < m.nextblock)
    (hg : SafeCompCert.CsemDirect.LibMem.GrowsB m m') :
    SafeCompCert.Compress.MemSpec.WritableBytes m' b o n :=
  SafeCompCert.CsemDirect.LibMem.WritableBytes.grow h hb hg

theorem fill_ints {m0 : Mem} :
    ∀ (rest : List Int) (m : Mem) (b : Block) (pre : List Int),
      1 ≤ b → m0.nextblock ≤ b → AllocStore m0 m →
      (∀ x ∈ pre ++ rest, IsInt x) →
      SafeCompCert.CsemDirect.WP.ArrayAt m b 0 pre →
      SafeCompCert.CsemDirect.WP.WritableAt m b (4 * (pre.length : Int)) rest.length →
      ∃ m', AllocStore m0 m' ∧ SafeCompCert.CsemDirect.WP.ArrayAt m' b 0 (pre ++ rest) ∧
        Mem.UnchangedOn (fun b' _ => b' ≠ b) m m' := by
  intro rest
  induction rest with
  | nil =>
    intro m b pre _ _ hm _ hA _
    exact ⟨m, hm, by simpa using hA, Mem.unchangedOn_refl _ m⟩
  | cons v rest ih =>
    intro m b pre hpos hb0 hm hint hA hW
    have hv : IsInt v := hint v (by simp)
    have hW' : SafeCompCert.CsemDirect.WP.WritableAt m b (0 + 4 * (pre.length : Int))
        (rest.length + 1) := by
      have := hW
      simp only [List.length_cons] at this
      simpa using this
    have hw : Mem.validAccess m .Mint32 b (0 + 4 * (pre.length : Int)) .Writable = true :=
      SafeCompCert.CsemDirect.WP.writableAt_head hW' (by omega)
    obtain ⟨m1, hs⟩ := SafeCompCert.CsemDirect.WP.store_exists hw (.Vint (Wrd.repr 32 v))
    obtain ⟨hA1, hWr⟩ := SafeCompCert.CsemDirect.WP.buf_snoc hA hW' (by omega) hv hpos hs
    have hWr' : SafeCompCert.CsemDirect.WP.WritableAt m1 b (4 * ((pre ++ [v]).length : Int))
        rest.length := by
      have := hWr
      rw [Nat.add_sub_cancel] at this
      have e : (0 : Int) + 4 * (((pre ++ [v]).length : Nat) : Int) =
          4 * (((pre ++ [v]).length : Nat) : Int) := by omega
      rwa [e] at this
    have hu1 : Mem.UnchangedOn (fun b' _ => b' ≠ b) m m1 :=
      CompCert.storebytesUnchangedOn hpos (Mem.store_to_storebytes hs)
        (fun _ _ _ h => h rfl)
    have hint1 : ∀ x ∈ (pre ++ [v]) ++ rest, IsInt x := by
      intro x hx
      apply hint
      have h1 : (pre ++ [v]) ++ rest = pre ++ v :: rest := by simp [List.append_assoc]
      rwa [h1] at hx
    have hofs : (0 : Int) ≤ 0 + 4 * (pre.length : Int) := by omega
    obtain ⟨m', hm', hA', hu'⟩ := ih m1 b (pre ++ [v]) hpos hb0
      (.store _ _ _ _ hm hb0 hofs
        (SafeCompCert.CsemDirect.PreCover.valIn_int m _) hs) hint1 hA1 hWr'
    have e : (pre ++ [v]) ++ rest = pre ++ v :: rest := by simp [List.append_assoc]
    exact ⟨m', hm', by rwa [e] at hA', Mem.unchangedOn_trans hu1 hu'⟩

theorem exists_ints {m0 m : Mem} (hwf : 1 ≤ m0.nextblock) (hm : AllocStore m0 m)
    (l : List Int) (hint : ∀ x ∈ l, IsInt x)
    (hl : (4 * l.length : Int) ≤ Ptrofs.maxUnsigned) :
    ∃ m', AllocStore m0 m' ∧ SafeCompCert.CsemDirect.LibMem.GrowsB m m' ∧
      m.nextblock < m'.nextblock ∧ SafeCsharpminorBigstep.ArrayRO m' m.nextblock 0 l := by
  obtain ⟨m1, a1, g1, n1, hW⟩ :=
    SafeCompCert.CsemDirect.PreCover.exists_wbytes hwf hm (4 * l.length) hl
  have hle : m0.nextblock ≤ m.nextblock := hm.nextblock_leC
  have hpos : 1 ≤ m.nextblock := Nat.le_trans hwf hle
  have hWAt : SafeCompCert.CsemDirect.WP.WritableAt m1 m.nextblock 0 l.length :=
    wp_writableAt_of_wbytes (by omega) hW
  have hWAt' : SafeCompCert.CsemDirect.WP.WritableAt m1 m.nextblock
      (4 * ((([] : List Int).length : Nat) : Int)) l.length := by
    simpa using hWAt
  obtain ⟨m', hm', hA', hu'⟩ := fill_ints l m1 m.nextblock [] hpos hle a1
    (by simpa using hint) SafeCompCert.CsemDirect.WP.ArrayAt.nil hWAt'
  have hg' : SafeCompCert.CsemDirect.LibMem.GrowsB m m' :=
    Mem.unchangedOn_trans g1
      (Mem.unchangedOn_mono hu' (fun b' _ hb _ => (Nat.ne_of_lt hb)))
  have hnb : m.nextblock < m'.nextblock := by
    have e : m1.nextblock ≤ m'.nextblock := hu'.nextblock
    exact Nat.lt_of_lt_of_le n1 e
  refine ⟨m', hm', hg', hnb, ?_⟩
  have hRO : SafeCompCert.CsemDirect.WP.ArrayRO m' m.nextblock 0 l := by
    have := SafeCompCert.CsemDirect.WP.ArrayAt.toRO hA'
    simpa using this
  exact SafeCompCert.CsemDirect.LibMem.ArrayRO.ofWP hRO

theorem exists_wints {m0 m : Mem} (hwf : 1 ≤ m0.nextblock) (hm : AllocStore m0 m) (n : Nat)
    (hn : (4 * n : Int) ≤ Ptrofs.maxUnsigned) :
    ∃ m', AllocStore m0 m' ∧ SafeCompCert.CsemDirect.LibMem.GrowsB m m' ∧
      m.nextblock < m'.nextblock ∧ WritableAt m' m.nextblock 0 n := by
  obtain ⟨m1, a1, g1, n1, hW⟩ :=
    SafeCompCert.CsemDirect.PreCover.exists_wbytes hwf hm (4 * n) hn
  exact ⟨m1, a1, g1, n1, writableAt_of_wbytes (by omega) hW⟩

theorem isInt_of_digits {base : Int} {l : List Int} (hB : base ≤ 46340) (h : Digits base l) :
    ∀ x ∈ l, IsInt x := by
  intro x hx
  obtain ⟨h0, h1⟩ := h x hx
  exact ⟨by omega, by omega⟩

theorem repr32_inj_len {a b : Nat}
    (ha : (a : Int) ≤ 2147483647) (hb : (b : Int) ≤ 2147483647)
    (h : Wrd.repr 32 (a : Int) = Wrd.repr 32 (b : Int)) : a = b := by
  have e : (a : Int) = (b : Int) :=
    SafeCompCert.CsemDirect.WP.repr_inj_s (by decide : (0 : Nat) < 32)
      (by unfold SafeCompCert.CsemDirect.WP.SR; omega)
      (by unfold SafeCompCert.CsemDirect.WP.SR; omega) h
  omega

theorem repr32_inj_base {a b : Int}
    (ha : 2 ≤ a ∧ a ≤ 46340) (hb : 2 ≤ b ∧ b ≤ 46340)
    (h : Wrd.repr 32 a = Wrd.repr 32 b) : a = b :=
  SafeCompCert.CsemDirect.WP.repr_inj_s (by decide : (0 : Nat) < 32)
    (by unfold SafeCompCert.CsemDirect.WP.SR; omega)
    (by unfold SafeCompCert.CsemDirect.WP.SR; omega) h

theorem arrayRO_pins {m : Mem} {b : Block} {o : Int} {l l' : List Int}
    (h : SafeCsharpminorBigstep.ArrayRO m b o l)
    (h' : SafeCsharpminorBigstep.ArrayRO m b o l') (hl : l.length = l'.length) : l = l' := by
  apply List.ext_getElem
  · exact hl
  · intro i hi1 hi2
    have e1 := h.load i hi1
    have e2 := h'.load i hi2
    rw [e2] at e1
    have er : Wrd.repr 32 l[i] = Wrd.repr 32 l'[i] := by
      have hv : (Val.Vint (Wrd.repr 32 l'[i])) = Val.Vint (Wrd.repr 32 l[i]) :=
        Option.some.inj e1
      exact (Val.Vint.inj hv).symm
    have hI1 : IsInt l[i] := h.ints _ (List.getElem_mem hi1)
    have hI2 : IsInt l'[i] := h'.ints _ (List.getElem_mem hi2)
    exact SafeCompCert.CsemDirect.WP.repr_inj_s (by decide : (0 : Nat) < 32)
      (by
        unfold SafeCompCert.CsemDirect.WP.SR IsInt at *
        omega)
      (by
        unfold SafeCompCert.CsemDirect.WP.SR IsInt at *
        omega) er

theorem covers (m0 : Mem) (hwf : Mem.Wf m0) (d : KaratsubaIn) (hD : KaratsubaDom d) :
    ∃ m args x, AllocStore m0 m ∧ (∀ v ∈ args, v ≠ .Vundef ∧ ValIn m v) ∧
      ArgsTyped p "karatsuba" args ∧ KaratsubaPreC m args x ∧ karatsubaAbs x = d := by
  obtain ⟨hlen, hlenint, hbg, hbl, hdigA, hdigB⟩ := hD
  have hpos0 : 1 ≤ m0.nextblock := hwf.nextblockPos
  have hintA := isInt_of_digits hbl hdigA
  have hintB := isInt_of_digits hbl hdigB
  have hLen : (d.al.length : Int) ≤ 1073741820 := by omega
  have hmax := maxU
  have h4a : (4 * d.al.length : Int) ≤ Ptrofs.maxUnsigned := by omega
  have h4b : (4 * d.bl.length : Int) ≤ Ptrofs.maxUnsigned := by rw [hlen]; exact h4a
  have h4c : (4 * (2 * d.al.length) : Int) ≤ Ptrofs.maxUnsigned := by omega
  have h4w : (4 * (8 * d.al.length) : Int) ≤ Ptrofs.maxUnsigned := by omega
  obtain ⟨m1, a1, g1, n1, hA⟩ := exists_ints hpos0 .refl d.al hintA h4a
  obtain ⟨m2, a2, g2, n2, hB⟩ := exists_ints hpos0 a1 d.bl hintB h4b
  obtain ⟨m3, a3, g3, n3, hC⟩ := exists_wints hpos0 a2 (2 * d.al.length) h4c
  obtain ⟨m4, a4, g4, n4, hW⟩ := exists_wints hpos0 a3 (8 * d.al.length) h4w
  have hbA1 : m0.nextblock < m1.nextblock := n1
  have hbB1 : m1.nextblock < m2.nextblock := n2
  have hbC1 : m2.nextblock < m3.nextblock := n3
  have hbW1 : m3.nextblock < m4.nextblock := n4
  have g14 : SafeCompCert.CsemDirect.LibMem.GrowsB m1 m4 :=
    SafeCompCert.CsemDirect.LibMem.GrowsB.trans g2
      (SafeCompCert.CsemDirect.LibMem.GrowsB.trans g3 g4)
  have g24 : SafeCompCert.CsemDirect.LibMem.GrowsB m2 m4 :=
    SafeCompCert.CsemDirect.LibMem.GrowsB.trans g3 g4
  have g34 : SafeCompCert.CsemDirect.LibMem.GrowsB m3 m4 := g4
  have hA4 : SafeCsharpminorBigstep.ArrayRO m4 m0.nextblock 0 d.al :=
    arrayRO_grow hA hbA1 g14
  have hB4 : SafeCsharpminorBigstep.ArrayRO m4 m1.nextblock 0 d.bl :=
    arrayRO_grow hB hbB1 g24
  have hC4 : WritableAt m4 m2.nextblock 0 (2 * d.al.length) :=
    writableAt_grow hC hbC1 g34
  have h04 : m0.nextblock < m4.nextblock := Nat.lt_trans hbA1 (Nat.lt_trans hbB1 (Nat.lt_trans hbC1 hbW1))
  have h14 : m1.nextblock < m4.nextblock := Nat.lt_trans hbB1 (Nat.lt_trans hbC1 hbW1)
  have h24 : m2.nextblock < m4.nextblock := Nat.lt_trans hbC1 hbW1
  have hnowA : (0 : Int) + 4 * d.al.length ≤ Ptrofs.maxUnsigned + 1 := by omega
  have hnowB : (0 : Int) + 4 * d.bl.length ≤ Ptrofs.maxUnsigned + 1 := by rw [hlen]; exact hnowA
  have hnowC : (0 : Int) + 4 * (2 * d.al.length) ≤ Ptrofs.maxUnsigned + 1 := by omega
  have hnowW : (0 : Int) + 4 * (8 * d.al.length) ≤ Ptrofs.maxUnsigned + 1 := by omega
  have hDist01 : m0.nextblock ≠ m1.nextblock := Nat.ne_of_lt hbA1
  have hDist02 : m0.nextblock ≠ m2.nextblock := Nat.ne_of_lt (Nat.lt_trans hbA1 hbB1)
  have hDist03 : m0.nextblock ≠ m3.nextblock :=
    Nat.ne_of_lt (Nat.lt_trans hbA1 (Nat.lt_trans hbB1 hbC1))
  have hDist12 : m1.nextblock ≠ m2.nextblock := Nat.ne_of_lt hbB1
  have hDist13 : m1.nextblock ≠ m3.nextblock := Nat.ne_of_lt (Nat.lt_trans hbB1 hbC1)
  have hDist23 : m2.nextblock ≠ m3.nextblock := Nat.ne_of_lt hbC1
  refine ⟨m4,
    [.Vptr m0.nextblock Ptrofs.zero, .Vptr m1.nextblock Ptrofs.zero,
      .Vint (Wrd.repr 32 d.al.length), .Vptr m2.nextblock Ptrofs.zero,
      .Vptr m3.nextblock Ptrofs.zero, .Vint (Wrd.repr 32 d.base)],
    ⟨m0.nextblock, Ptrofs.zero, d.al, m1.nextblock, Ptrofs.zero, d.bl,
      m2.nextblock, Ptrofs.zero, m3.nextblock, Ptrofs.zero, d.base⟩,
    a4, ?_, ?_, ?_, ?_⟩
  · exact argsOK_ptr h04 (argsOK_ptr h14
      (argsOK_int (argsOK_ptr h24 (argsOK_ptr hbW1 (argsOK_int (argsOK_nil _))))))
  · exact argsTyped_of type_karatsuba (.cons (vc_ptr ..) (.cons (vc_ptr ..)
      (.cons (vc_int32 ..) (.cons (vc_ptr ..) (.cons (vc_ptr ..) (.cons (vc_int32 ..) .nil))))))
  · refine ⟨rfl, hlen, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hlenint, hbg, hbl, hdigA, hdigB⟩
    · rw [zero_unsigned]; exact hA4
    · rw [zero_unsigned]; exact hB4
    · rw [zero_unsigned]; exact hC4
    · rw [zero_unsigned]; exact hW
    · show Ptrofs.unsigned Ptrofs.zero + 4 * d.al.length ≤ Ptrofs.maxUnsigned + 1
      rw [zero_unsigned]; exact hnowA
    · show Ptrofs.unsigned Ptrofs.zero + 4 * d.bl.length ≤ Ptrofs.maxUnsigned + 1
      rw [zero_unsigned]; exact hnowB
    · show Ptrofs.unsigned Ptrofs.zero + 4 * (2 * d.al.length) ≤ Ptrofs.maxUnsigned + 1
      rw [zero_unsigned]; exact hnowC
    · show Ptrofs.unsigned Ptrofs.zero + 4 * (8 * d.al.length) ≤ Ptrofs.maxUnsigned + 1
      rw [zero_unsigned]; exact hnowW
    · exact .inl hDist02
    · exact .inl hDist12
    · exact .inl hDist03
    · exact .inl hDist13
    · exact .inl hDist23
  · rfl

theorem exact (m : Mem) (args : List Val) (x : KaratsubaVarsC)
    (h : KaratsubaPreC m args x) : KaratsubaDom (karatsubaAbs x) :=
  ⟨h.len_eq, h.len_int, h.base_ge, h.base_le, h.digitsA, h.digitsB⟩

theorem determined (m : Mem) (args : List Val) (x x' : KaratsubaVarsC)
    (h : KaratsubaPreC m args x) (h' : KaratsubaPreC m args x') :
    karatsubaAbs x = karatsubaAbs x' := by
  have e := h.args_eq.symm.trans h'.args_eq
  simp only [List.cons.injEq, Val.Vptr.injEq, Val.Vint.injEq, and_true] at e
  obtain ⟨⟨hab, hao⟩, ⟨hbb, hbo⟩, hn, -, -, hbase⟩ := e
  have hlen : x.al.length = x'.al.length :=
    repr32_inj_len (by have := h.len_int; omega) (by have := h'.len_int; omega) hn
  have hb : x.base = x'.base :=
    repr32_inj_base ⟨h.base_ge, h.base_le⟩ ⟨h'.base_ge, h'.base_le⟩ hbase
  have hlA : x.al = x'.al := by
    have h1 := h.arrA
    have h2 := h'.arrA
    rw [hab, hao] at h1
    exact arrayRO_pins h1 h2 hlen
  have hlenB : x.bl.length = x'.bl.length := by rw [h.len_eq, h'.len_eq, hlen]
  have hlB : x.bl = x'.bl := by
    have h1 := h.arrB
    have h2 := h'.arrB
    rw [hbb, hbo] at h1
    exact arrayRO_pins h1 h2 hlenB
  show (⟨x.al, x.bl, x.base⟩ : KaratsubaIn) = ⟨x'.al, x'.bl, x'.base⟩
  rw [hlA, hlB, hb]

theorem karatsuba_pre_covers :
    PreCovers p "karatsuba" KaratsubaPreC KaratsubaDom karatsubaAbs where
  covers := covers
  exact := exact
  determined := determined

end SafeCompCert.Testing.CDKaratsubaPreCover
