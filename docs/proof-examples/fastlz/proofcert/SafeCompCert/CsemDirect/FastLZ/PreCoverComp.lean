import SafeCompCert.CsemDirect.FastLZ.PreCoverCommon

namespace SafeCompCert.CsemDirect.FastLZ.PreCover

open CompCert SafeCompCert SafeCompCert.CsemTCB SafeCompCert.PreCoverMem
open SafeCompCert.Testing.FastLZSpec
open SafeCompCert.Testing.FastLZ (p)

private theorem exists_compress_buffers {m0 : Mem} (hwf : Mem.Wf m0) (s : List Nat)
    (hD : CompressDom s) :
    ∃ (m : Mem) (bi bo : Block), AllocStore m0 m ∧ bi < m.nextblock ∧
      bo < m.nextblock ∧
      CompressBuffersC m ⟨bi, Ptrofs.zero, bo, Ptrofs.zero, s,
        s.length + s.length / 32 + 2⟩ := by
  obtain ⟨hb, hpos, hint⟩ := hD
  obtain ⟨m, bi, bo, hm, hbi, hbo, hne, hin, hout⟩ :=
    exists_buffers hwf s (s.length + s.length / 32 + 2) hb (by omega) hint
  exact ⟨m, bi, bo, hm, hbi, hbo, hin, hout, .inl hne, Nat.le_refl _,
    by rw [unsigned_zero, maxUnsigned_eq]; dsimp only; omega,
    by rw [unsigned_zero, maxUnsigned_eq]; dsimp only; omega, hpos, hint⟩

private theorem compress_input_eq {m : Mem} {x x' : CompressVarsC}
    (h : CompressBuffersC m x) (h' : CompressBuffersC m x')
    (hbi : x.bi = x'.bi) (hoi : x.oi = x'.oi)
    (hlen : Wrd.repr 32 x.input.length = Wrd.repr 32 x'.input.length) :
    x.input = x'.input := by
  have hl := repr_nat_inj (by have := h.len_int; omega)
    (by have := h'.len_int; omega) hlen
  have hin := h.input_at
  rw [hbi, hoi] at hin
  exact bytesAt_pins hin h'.input_at hl

private theorem compressLevel_pre_covers (lvl : Nat) :
    PreCovers p "fastlz_compress_level" (CompressLevelPreC lvl) CompressDom
      compressAbs where
  covers m0 hwf s hD := by
    obtain ⟨m, bi, bo, hm, hbi, hbo, hbuf⟩ := exists_compress_buffers hwf s hD
    exact ⟨m, [.Vint (Wrd.repr 32 lvl), .Vptr bi Ptrofs.zero,
        .Vint (Wrd.repr 32 s.length), .Vptr bo Ptrofs.zero],
      ⟨bi, Ptrofs.zero, bo, Ptrofs.zero, s, s.length + s.length / 32 + 2⟩, hm,
      argsOK_int (argsOK_ptr hbi (argsOK_int (argsOK_ptr hbo (argsOK_nil _)))),
      argsTyped_of type_fastlz_compress_level
        (.cons (vc_int32 ..) (.cons (vc_ptr ..) (.cons (vc_int32 ..)
          (.cons (vc_ptr ..) .nil)))),
      ⟨rfl, hbuf⟩, rfl⟩
  exact _ _ _ h := ⟨h.buffers.input_at.bytes, h.buffers.len_pos, h.buffers.len_int⟩
  determined _ _ _ _ h h' := by
    have e := h.args_eq.symm.trans h'.args_eq
    simp only [List.cons.injEq, Val.Vptr.injEq, Val.Vint.injEq, and_true] at e
    obtain ⟨-, ⟨hbi, hoi⟩, hlen, -⟩ := e
    exact compress_input_eq h.buffers h'.buffers hbi hoi hlen

theorem compressLevel1_pre_covers :
    PreCovers p "fastlz_compress_level" (CompressLevelPreC 1) CompressDom
      compressAbs :=
  compressLevel_pre_covers 1

theorem compressLevel2_pre_covers :
    PreCovers p "fastlz_compress_level" (CompressLevelPreC 2) CompressDom
      compressAbs :=
  compressLevel_pre_covers 2

private theorem compress_pre_covers_of_type {f : String}
    (hf : funType? p f =
      some (.Tfunction [tVoidPtr, tInt, tVoidPtr] tInt ccDefault)) :
    PreCovers p f CompressPreC CompressDom compressAbs where
  covers m0 hwf s hD := by
    obtain ⟨m, bi, bo, hm, hbi, hbo, hbuf⟩ := exists_compress_buffers hwf s hD
    exact ⟨m, [.Vptr bi Ptrofs.zero, .Vint (Wrd.repr 32 s.length),
        .Vptr bo Ptrofs.zero],
      ⟨bi, Ptrofs.zero, bo, Ptrofs.zero, s, s.length + s.length / 32 + 2⟩, hm,
      argsOK_ptr hbi (argsOK_int (argsOK_ptr hbo (argsOK_nil _))),
      argsTyped_of hf
        (.cons (vc_ptr ..) (.cons (vc_int32 ..) (.cons (vc_ptr ..) .nil))),
      ⟨rfl, hbuf⟩, rfl⟩
  exact _ _ _ h := ⟨h.buffers.input_at.bytes, h.buffers.len_pos, h.buffers.len_int⟩
  determined _ _ _ _ h h' := by
    have e := h.args_eq.symm.trans h'.args_eq
    simp only [List.cons.injEq, Val.Vptr.injEq, Val.Vint.injEq, and_true] at e
    obtain ⟨⟨hbi, hoi⟩, hlen, -⟩ := e
    exact compress_input_eq h.buffers h'.buffers hbi hoi hlen

theorem compress_pre_covers :
    PreCovers p "fastlz_compress" CompressPreC CompressDom compressAbs :=
  compress_pre_covers_of_type type_fastlz_compress

theorem fastlz1_compress_pre_covers :
    PreCovers p "fastlz1_compress" CompressPreC CompressDom compressAbs :=
  compress_pre_covers_of_type type_fastlz1_compress

theorem fastlz2_compress_pre_covers :
    PreCovers p "fastlz2_compress" CompressPreC CompressDom compressAbs :=
  compress_pre_covers_of_type type_fastlz2_compress

end SafeCompCert.CsemDirect.FastLZ.PreCover
