import SafeCompCert.CsemDirect.FastLZ.PreCoverCommon

namespace SafeCompCert.CsemDirect.FastLZ.PreCover

open CompCert SafeCompCert SafeCompCert.CsemTCB SafeCompCert.PreCoverMem
open SafeCompCert.Testing.FastLZSpec
open SafeCompCert.Testing.FastLZ (p)

private theorem decompress_pre_covers_of_type {f : String}
    (hf : funType? p f =
      some (.Tfunction [tVoidPtr, tInt, tVoidPtr, tInt] tInt ccDefault)) :
    PreCovers p f DecompressPreC DecompressDom decompressAbs where
  covers m0 hwf d hD := by
    obtain ⟨hb, hge, hlen, hmax⟩ := hD
    obtain ⟨m, bi, bo, hm, hbi, hbo, hne, hin, hout⟩ :=
      exists_buffers hwf d.1 d.2 hb hlen hmax
    exact ⟨m, [.Vptr bi Ptrofs.zero, .Vint (Wrd.repr 32 d.1.length),
        .Vptr bo Ptrofs.zero, .Vint (Wrd.repr 32 d.2)],
      ⟨bi, Ptrofs.zero, bo, Ptrofs.zero, d.1, d.2⟩, hm,
      argsOK_ptr hbi (argsOK_int (argsOK_ptr hbo (argsOK_int (argsOK_nil _)))),
      argsTyped_of hf
        (.cons (vc_ptr ..) (.cons (vc_int32 ..) (.cons (vc_ptr ..)
          (.cons (vc_int32 ..) .nil)))),
      ⟨rfl, hin, hout, .inl hne,
        by rw [unsigned_zero, maxUnsigned_eq]; dsimp only; omega,
        by rw [unsigned_zero, maxUnsigned_eq]; dsimp only; omega,
        hge, hlen, hmax⟩, rfl⟩
  exact _ _ _ h :=
    ⟨h.input_at.bytes, h.len_ge, h.len_int, h.maxout_int⟩
  determined _ _ _ _ h h' := by
    have e := h.args_eq.symm.trans h'.args_eq
    simp only [List.cons.injEq, Val.Vptr.injEq, Val.Vint.injEq, and_true] at e
    obtain ⟨⟨hbi, hoi⟩, hlen, -, hmax⟩ := e
    have hin := h.input_at
    rw [hbi, hoi] at hin
    exact Prod.ext
      (bytesAt_pins hin h'.input_at (repr_nat_inj h.len_int h'.len_int hlen))
      (repr_nat_inj h.maxout_int h'.maxout_int hmax)

theorem decompress_pre_covers :
    PreCovers p "fastlz_decompress" DecompressPreC DecompressDom
      decompressAbs :=
  decompress_pre_covers_of_type type_fastlz_decompress

theorem fastlz1_decompress_pre_covers :
    PreCovers p "fastlz1_decompress" DecompressPreC DecompressDom
      decompressAbs :=
  decompress_pre_covers_of_type type_fastlz1_decompress

theorem fastlz2_decompress_pre_covers :
    PreCovers p "fastlz2_decompress" DecompressPreC DecompressDom
      decompressAbs :=
  decompress_pre_covers_of_type type_fastlz2_decompress

end SafeCompCert.CsemDirect.FastLZ.PreCover
