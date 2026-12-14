import SafeCompCert.CsemDirect.FastLZ.PreCoverCommon

namespace SafeCompCert.CsemDirect.FastLZ.PreCover

open CompCert SafeCompCert SafeCompCert.CsemTCB SafeCompCert.PreCoverMem
open SafeCompCert.Testing.FastLZSpec
open SafeCompCert.Testing.FastLZ (p)

private theorem exists_output_byte {m0 : Mem} (hwf : Mem.Wf m0) :
    ∃ (m : Mem) (bo : Block), AllocStore m0 m ∧ bo < m.nextblock ∧
      WritableBytes m bo 0 1 := by
  obtain ⟨m, -, bo, hm, -, hbo, -, -, hout⟩ :=
    exists_buffers hwf [] 1 (by simp) (by simp) (by omega)
  exact ⟨m, bo, hm, hbo, hout⟩

private theorem compressLevelNegative_pre_covers (lvl : Nat) :
    PreCovers p "fastlz_compress_level" (CompressLevelNegativePreC lvl)
      FastlzCompressLevelNegativeDom negativeAbs where
  covers m0 hwf z hD := by
    obtain ⟨hint, hneg⟩ := hD
    obtain ⟨m, bo, hm, hbo, hout⟩ := exists_output_byte hwf
    exact ⟨m, [.Vint (Wrd.repr 32 lvl), .Vlong 0, .Vint (Wrd.repr 32 z),
        .Vptr bo Ptrofs.zero],
      ⟨.Vlong 0, z, bo, Ptrofs.zero⟩, hm,
      argsOK_int (argsOK_null (argsOK_int (argsOK_ptr hbo (argsOK_nil _)))),
      argsTyped_of type_fastlz_compress_level
        (.cons (vc_int32 ..) (.cons (valCasted_null ..) (.cons (vc_int32 ..)
          (.cons (vc_ptr ..) .nil)))),
      ⟨rfl, hint, hneg, pointerArg_null, hout⟩, rfl⟩
  exact _ _ _ h := ⟨h.length_int, h.length_neg⟩
  determined _ _ _ _ h h' := by
    have e := h.args_eq.symm.trans h'.args_eq
    simp only [List.cons.injEq, Val.Vint.injEq, and_true] at e
    obtain ⟨-, -, hlen, -⟩ := e
    exact repr_intC_inj h.length_int h'.length_int hlen

theorem compressLevel1Negative_pre_covers :
    PreCovers p "fastlz_compress_level" (CompressLevelNegativePreC 1)
      FastlzCompressLevelNegativeDom negativeAbs :=
  compressLevelNegative_pre_covers 1

theorem compressLevel2Negative_pre_covers :
    PreCovers p "fastlz_compress_level" (CompressLevelNegativePreC 2)
      FastlzCompressLevelNegativeDom negativeAbs :=
  compressLevelNegative_pre_covers 2

private theorem compressNegative_pre_covers_of_type {f : String}
    (hf : funType? p f =
      some (.Tfunction [tVoidPtr, tInt, tVoidPtr] tInt ccDefault)) :
    PreCovers p f CompressNegativePreC (fun z : Int => IsIntC z ∧ z < 0)
      negativeAbs where
  covers m0 hwf z hD := by
    obtain ⟨hint, hneg⟩ := hD
    obtain ⟨m, bo, hm, hbo, hout⟩ := exists_output_byte hwf
    exact ⟨m, [.Vlong 0, .Vint (Wrd.repr 32 z), .Vptr bo Ptrofs.zero],
      ⟨.Vlong 0, z, bo, Ptrofs.zero⟩, hm,
      argsOK_null (argsOK_int (argsOK_ptr hbo (argsOK_nil _))),
      argsTyped_of hf
        (.cons (valCasted_null ..) (.cons (vc_int32 ..) (.cons (vc_ptr ..) .nil))),
      ⟨rfl, hint, hneg, pointerArg_null, hout⟩, rfl⟩
  exact _ _ _ h := ⟨h.length_int, h.length_neg⟩
  determined _ _ _ _ h h' := by
    have e := h.args_eq.symm.trans h'.args_eq
    simp only [List.cons.injEq, Val.Vint.injEq, and_true] at e
    obtain ⟨-, hlen, -⟩ := e
    exact repr_intC_inj h.length_int h'.length_int hlen

theorem compressNegative_pre_covers :
    PreCovers p "fastlz_compress" CompressNegativePreC
      FastlzCompressNegativeDom negativeAbs :=
  compressNegative_pre_covers_of_type type_fastlz_compress

theorem fastlz1_compress_negative_pre_covers :
    PreCovers p "fastlz1_compress" CompressNegativePreC
      Fastlz1CompressNegativeDom negativeAbs :=
  compressNegative_pre_covers_of_type type_fastlz1_compress

theorem fastlz2_compress_negative_pre_covers :
    PreCovers p "fastlz2_compress" CompressNegativePreC
      Fastlz2CompressNegativeDom negativeAbs :=
  compressNegative_pre_covers_of_type type_fastlz2_compress

end SafeCompCert.CsemDirect.FastLZ.PreCover
