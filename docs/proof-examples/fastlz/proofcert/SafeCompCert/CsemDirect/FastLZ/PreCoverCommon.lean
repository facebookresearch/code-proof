import SafeCompCert.CsemTCBPreCover
import SafeCompCert.CsemDirect.CDStmt.PreCoverMem
import SafeCompCert.CsemDirect.PreCover.Lib
import SafeCompCert.CsemDirect.FastLZ.Bytes
import SafeCompCert.Testing.FastLZDomSpec
import SafeCompCert.Testing.FastLZProg

namespace SafeCompCert.CsemDirect.FastLZ.PreCover

open CompCert SafeCompCert SafeCompCert.CsemTCB SafeCompCert.PreCoverMem
open SafeCompCert.Testing.FastLZSpec
open SafeCompCert.Testing.FastLZ (p)

set_option maxRecDepth 100000

abbrev tVoidPtr : CType := .Tpointer .Tvoid noattr

theorem unsigned_zero : Ptrofs.unsigned Ptrofs.zero = 0 := rfl

theorem maxUnsigned_eq : Ptrofs.maxUnsigned = 18446744073709551615 := rfl

theorem type_fastlz_compress_level :
    funType? p "fastlz_compress_level" =
      some (.Tfunction [tInt, tVoidPtr, tInt, tVoidPtr] tInt ccDefault) := by
  decide +kernel

theorem type_fastlz_compress :
    funType? p "fastlz_compress" =
      some (.Tfunction [tVoidPtr, tInt, tVoidPtr] tInt ccDefault) := by
  decide +kernel

theorem type_fastlz_decompress :
    funType? p "fastlz_decompress" =
      some (.Tfunction [tVoidPtr, tInt, tVoidPtr, tInt] tInt ccDefault) := by
  decide +kernel

theorem type_fastlz1_compress :
    funType? p "fastlz1_compress" =
      some (.Tfunction [tVoidPtr, tInt, tVoidPtr] tInt ccDefault) := by
  decide +kernel

theorem type_fastlz2_compress :
    funType? p "fastlz2_compress" =
      some (.Tfunction [tVoidPtr, tInt, tVoidPtr] tInt ccDefault) := by
  decide +kernel

theorem type_fastlz1_decompress :
    funType? p "fastlz1_decompress" =
      some (.Tfunction [tVoidPtr, tInt, tVoidPtr, tInt] tInt ccDefault) := by
  decide +kernel

theorem type_fastlz2_decompress :
    funType? p "fastlz2_decompress" =
      some (.Tfunction [tVoidPtr, tInt, tVoidPtr, tInt] tInt ccDefault) := by
  decide +kernel

theorem valCasted_null (ty : CType) (a : Attr) : ValCasted (.Vlong 0) (.Tpointer ty a) :=
  .long_ptr _ _ _ rfl

theorem argsOK_null {m : Mem} {vs : List Val}
    (hvs : ∀ v ∈ vs, v ≠ .Vundef ∧ ValIn m v) :
    ∀ v ∈ (Val.Vlong 0 :: vs), v ≠ .Vundef ∧ ValIn m v := by
  intro v hv
  rcases List.mem_cons.1 hv with rfl | hv
  · exact ⟨by simp, trivial⟩
  · exact hvs v hv

theorem pointerArg_null : PointerArg (.Vlong 0) := .inr rfl

theorem exists_buffers {m0 : Mem} (hwf : Mem.Wf m0) (s : List Nat) (cap : Nat)
    (hb : ∀ x ∈ s, x < 256) (hs : s.length ≤ 2147483647) (hcap : cap ≤ 2147483647) :
    ∃ (m : Mem) (bi bo : Block), AllocStore m0 m ∧ bi < m.nextblock ∧
      bo < m.nextblock ∧ bi ≠ bo ∧ BytesAt m bi 0 s ∧ WritableBytes m bo 0 cap := by
  have hpos : 1 ≤ m0.nextblock := hwf.nextblockPos
  have hle : ((u8s s).length : Int) ≤ Ptrofs.maxUnsigned := by
    rw [maxUnsigned_eq]; simp only [u8s_length]; omega
  obtain ⟨m1, hm1, -, hbi1, hin, -⟩ :=
    CsemDirect.PreCover.exists_bytes hpos .refl (u8s s) hle
  obtain ⟨m2, hm2, hg2, hbo2, hout⟩ :=
    CsemDirect.PreCover.exists_wbytes hpos hm1 cap (by rw [maxUnsigned_eq]; omega)
  have hin1 : BytesAt m1 m0.nextblock 0 s := (NBytesIn.mk hb hin).bytesAt
  have hvalid : m1.validBlock m0.nextblock = true := by
    simp [Mem.validBlock, hbi1]

  have hin2 : BytesAt m2 m0.nextblock 0 s :=
    ⟨hb, fun i hi => Mem.load_unchangedOn hg2 hvalid (fun _ _ _ => hbi1) (hin1.load i hi)⟩
  refine ⟨m2, m0.nextblock, m1.nextblock, hm2, ?_, hbo2, Nat.ne_of_lt hbi1, hin2, ?_⟩
  · exact Nat.lt_of_lt_of_le hbi1 hg2.nextblock
  · exact writableBytes_iff_spec.1 hout

theorem repr_intC_inj {a b : Int} (ha : IsIntC a) (hb : IsIntC b)
    (h : Wrd.repr 32 a = Wrd.repr 32 b) : a = b :=
  repr_inj ha hb h

theorem bytesAt_pins {m : Mem} {b : Block} {o : Int} {s s' : List Nat}
    (h : BytesAt m b o s) (h' : BytesAt m b o s') (hl : s.length = s'.length) :
    s = s' :=
  List.ext_getElem hl fun i hi hi' => by
    have hc := h.load i hi
    rw [h'.load i hi'] at hc
    exact repr_nat_inj (by have := h.bytes _ (List.getElem_mem hi); omega)
      (by have := h'.bytes _ (List.getElem_mem hi'); omega)
      (Val.Vint.inj (Option.some.inj hc)).symm

end SafeCompCert.CsemDirect.FastLZ.PreCover
