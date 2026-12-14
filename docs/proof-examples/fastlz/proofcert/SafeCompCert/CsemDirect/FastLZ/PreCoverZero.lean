import SafeCompCert.CsemDirect.FastLZ.PreCoverCommon

namespace SafeCompCert.CsemDirect.FastLZ.PreCover

open CompCert SafeCompCert SafeCompCert.CsemTCB SafeCompCert.PreCoverMem
open SafeCompCert.Testing.FastLZSpec
open SafeCompCert.Testing.FastLZ (p)

theorem invalidLevel_pre_covers :
    PreCovers p "fastlz_compress_level" InvalidLevelPreC InvalidLevelDom
      invalidLevelAbs where
  covers m0 _ z hD := by
    obtain ⟨hint, h1, h2⟩ := hD
    exact ⟨m0, [.Vint (Wrd.repr 32 z), .Vlong 0, .Vint (Wrd.repr 32 (0 : Int)),
        .Vlong 0],
      ⟨z, .Vlong 0, 0, .Vlong 0⟩, .refl,
      argsOK_int (argsOK_null (argsOK_int (argsOK_null (argsOK_nil _)))),
      argsTyped_of type_fastlz_compress_level
        (.cons (vc_int32 ..) (.cons (valCasted_null ..) (.cons (vc_int32 ..)
          (.cons (valCasted_null ..) .nil)))),
      ⟨rfl, hint, ⟨by dsimp only; omega, by dsimp only; omega⟩, ⟨h1, h2⟩,
        pointerArg_null,
        pointerArg_null⟩, rfl⟩
  exact _ _ _ h := ⟨h.level_int, h.level_invalid⟩
  determined _ _ _ _ h h' := by
    have e := h.args_eq.symm.trans h'.args_eq
    simp only [List.cons.injEq, Val.Vint.injEq, and_true] at e
    obtain ⟨hlvl, -, -, -⟩ := e
    exact repr_intC_inj h.level_int h'.level_int hlvl

private theorem compressLevelZero_pre_covers (lvl : Nat) :
    PreCovers p "fastlz_compress_level" (CompressLevelZeroPreC lvl)
      FastlzCompressLevelZeroDom zeroAbs where
  covers m0 _ z hD := by
    obtain ⟨hint, hz⟩ := hD
    exact ⟨m0, [.Vint (Wrd.repr 32 lvl), .Vlong 0, .Vint (Wrd.repr 32 z), .Vlong 0],
      ⟨.Vlong 0, z, .Vlong 0⟩, .refl,
      argsOK_int (argsOK_null (argsOK_int (argsOK_null (argsOK_nil _)))),
      argsTyped_of type_fastlz_compress_level
        (.cons (vc_int32 ..) (.cons (valCasted_null ..) (.cons (vc_int32 ..)
          (.cons (valCasted_null ..) .nil)))),
      ⟨rfl, hint, hz, pointerArg_null, pointerArg_null⟩, rfl⟩
  exact _ _ _ h := ⟨h.length_int, h.length_zero⟩
  determined _ _ _ _ h h' := by
    have e := h.args_eq.symm.trans h'.args_eq
    simp only [List.cons.injEq, Val.Vint.injEq, and_true] at e
    obtain ⟨-, -, hlen, -⟩ := e
    exact repr_intC_inj h.length_int h'.length_int hlen

theorem compressLevel1Zero_pre_covers :
    PreCovers p "fastlz_compress_level" (CompressLevelZeroPreC 1)
      FastlzCompressLevelZeroDom zeroAbs :=
  compressLevelZero_pre_covers 1

theorem compressLevel2Zero_pre_covers :
    PreCovers p "fastlz_compress_level" (CompressLevelZeroPreC 2)
      FastlzCompressLevelZeroDom zeroAbs :=
  compressLevelZero_pre_covers 2

private theorem compressZero_pre_covers_of_type {f : String}
    (hf : funType? p f =
      some (.Tfunction [tVoidPtr, tInt, tVoidPtr] tInt ccDefault)) :
    PreCovers p f CompressZeroPreC (fun z : Int => IsIntC z ∧ z = 0)
      zeroAbs where
  covers m0 _ z hD := by
    obtain ⟨hint, hz⟩ := hD
    exact ⟨m0, [.Vlong 0, .Vint (Wrd.repr 32 z), .Vlong 0],
      ⟨.Vlong 0, z, .Vlong 0⟩, .refl,
      argsOK_null (argsOK_int (argsOK_null (argsOK_nil _))),
      argsTyped_of hf
        (.cons (valCasted_null ..) (.cons (vc_int32 ..) (.cons (valCasted_null ..) .nil))),
      ⟨rfl, hint, hz, pointerArg_null, pointerArg_null⟩, rfl⟩
  exact _ _ _ h := ⟨h.length_int, h.length_zero⟩
  determined _ _ _ _ h h' := by
    have e := h.args_eq.symm.trans h'.args_eq
    simp only [List.cons.injEq, Val.Vint.injEq, and_true] at e
    obtain ⟨-, hlen, -⟩ := e
    exact repr_intC_inj h.length_int h'.length_int hlen

theorem compressZero_pre_covers :
    PreCovers p "fastlz_compress" CompressZeroPreC FastlzCompressZeroDom
      zeroAbs :=
  compressZero_pre_covers_of_type type_fastlz_compress

theorem fastlz1_compress_zero_pre_covers :
    PreCovers p "fastlz1_compress" CompressZeroPreC Fastlz1CompressZeroDom
      zeroAbs :=
  compressZero_pre_covers_of_type type_fastlz1_compress

theorem fastlz2_compress_zero_pre_covers :
    PreCovers p "fastlz2_compress" CompressZeroPreC Fastlz2CompressZeroDom
      zeroAbs :=
  compressZero_pre_covers_of_type type_fastlz2_compress

private theorem decompressRejected_pre_covers_of_type {f : String}
    (hf : funType? p f =
      some (.Tfunction [tVoidPtr, tInt, tVoidPtr, tInt] tInt ccDefault)) :
    PreCovers p f DecompressRejectedPreC
      (fun d : Int × Int => IsIntC d.1 ∧ IsIntC d.2 ∧ (d.1 < 2 ∨ d.2 < 0))
      decompressRejectedAbs where
  covers m0 _ d hD := by
    obtain ⟨hlen, hmax, hrej⟩ := hD
    exact ⟨m0, [.Vlong 0, .Vint (Wrd.repr 32 d.1), .Vlong 0,
        .Vint (Wrd.repr 32 d.2)],
      ⟨.Vlong 0, d.1, .Vlong 0, d.2⟩, .refl,
      argsOK_null (argsOK_int (argsOK_null (argsOK_int (argsOK_nil _)))),
      argsTyped_of hf
        (.cons (valCasted_null ..) (.cons (vc_int32 ..) (.cons (valCasted_null ..)
          (.cons (vc_int32 ..) .nil)))),
      ⟨rfl, hlen, hmax, hrej, pointerArg_null, pointerArg_null⟩, rfl⟩
  exact _ _ _ h := ⟨h.length_int, h.maxout_int, h.rejected⟩
  determined _ _ _ _ h h' := by
    have e := h.args_eq.symm.trans h'.args_eq
    simp only [List.cons.injEq, Val.Vint.injEq, and_true] at e
    obtain ⟨-, hlen, -, hmax⟩ := e
    exact Prod.ext (repr_intC_inj h.length_int h'.length_int hlen)
      (repr_intC_inj h.maxout_int h'.maxout_int hmax)

theorem decompressRejected_pre_covers :
    PreCovers p "fastlz_decompress" DecompressRejectedPreC
      FastlzDecompressRejectedDom decompressRejectedAbs :=
  decompressRejected_pre_covers_of_type type_fastlz_decompress

theorem fastlz1_decompress_rejected_pre_covers :
    PreCovers p "fastlz1_decompress" DecompressRejectedPreC
      Fastlz1DecompressRejectedDom decompressRejectedAbs :=
  decompressRejected_pre_covers_of_type type_fastlz1_decompress

theorem fastlz2_decompress_rejected_pre_covers :
    PreCovers p "fastlz2_decompress" DecompressRejectedPreC
      Fastlz2DecompressRejectedDom decompressRejectedAbs :=
  decompressRejected_pre_covers_of_type type_fastlz2_decompress

end SafeCompCert.CsemDirect.FastLZ.PreCover
