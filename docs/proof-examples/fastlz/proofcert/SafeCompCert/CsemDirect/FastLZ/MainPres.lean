import SafeCompCert.CsemDirect.FastLZ.MainBuffers
import SafeCompCert.Testing.FastLZSpec

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert SafeCompCert.Testing.FastLZSpec

variable {m : Mem} {bi bo : Block}

private theorem pointerArg_ptr (b : Block) :
    PointerArg (.Vptr b Ptrofs.zero) :=
  .inl ⟨b, Ptrofs.zero, rfl⟩

theorem main_invalidPre : InvalidLevelPreC m
    [.Vint (Wrd.repr 32 3), .Vptr fastlz_in1_blk Ptrofs.zero,
      .Vint (Wrd.repr 32 64), .Vptr fastlz_out1_blk Ptrofs.zero]
    ⟨3, .Vptr fastlz_in1_blk Ptrofs.zero, 64,
      .Vptr fastlz_out1_blk Ptrofs.zero⟩ :=
  ⟨rfl, ⟨by dsimp only; decide, by dsimp only; decide⟩,
    ⟨by dsimp only; decide, by dsimp only; decide⟩,
    ⟨by dsimp only; decide, by dsimp only; decide⟩, pointerArg_ptr _,
    pointerArg_ptr _⟩

theorem main_levelZeroPre (lvl : Nat) : CompressLevelZeroPreC lvl m
    [.Vint (Wrd.repr 32 lvl), .Vptr bi Ptrofs.zero, .Vint (Wrd.repr 32 0),
      .Vptr bo Ptrofs.zero]
    ⟨.Vptr bi Ptrofs.zero, 0, .Vptr bo Ptrofs.zero⟩ :=
  ⟨rfl, ⟨by dsimp only; decide, by dsimp only; decide⟩, rfl, pointerArg_ptr _,
    pointerArg_ptr _⟩

theorem main_compressZeroPre : CompressZeroPreC m
    [.Vptr bi Ptrofs.zero, .Vint (Wrd.repr 32 0), .Vptr bo Ptrofs.zero]
    ⟨.Vptr bi Ptrofs.zero, 0, .Vptr bo Ptrofs.zero⟩ :=
  ⟨rfl, ⟨by dsimp only; decide, by dsimp only; decide⟩, rfl, pointerArg_ptr _,
    pointerArg_ptr _⟩

theorem main_rejectedPre : DecompressRejectedPreC m
    [.Vptr bi Ptrofs.zero, .Vint (Wrd.repr 32 1), .Vptr bo Ptrofs.zero,
      .Vint (Wrd.repr 32 64)]
    ⟨.Vptr bi Ptrofs.zero, 1, .Vptr bo Ptrofs.zero, 64⟩ :=
  ⟨rfl, ⟨by dsimp only; decide, by dsimp only; decide⟩,
    ⟨by dsimp only; decide, by dsimp only; decide⟩, .inl (by dsimp only; decide),
    pointerArg_ptr _, pointerArg_ptr _⟩

theorem main_levelNegativePre (lvl : Nat)
    (hWr : WP.WritableBytes m bo 0 1) : CompressLevelNegativePreC lvl m
    [.Vint (Wrd.repr 32 lvl), .Vptr bi Ptrofs.zero,
      .Vint (Wrd.repr 32 (-1)), .Vptr bo Ptrofs.zero]
    ⟨.Vptr bi Ptrofs.zero, -1, bo, Ptrofs.zero⟩ :=
  ⟨rfl, ⟨by dsimp only; decide, by dsimp only; decide⟩, by dsimp only; decide,
    pointerArg_ptr _, writableBytes_iff_spec.1 hWr⟩

theorem main_compressNegativePre (hWr : WP.WritableBytes m bo 0 1) :
    CompressNegativePreC m
    [.Vptr bi Ptrofs.zero, .Vint (Wrd.repr 32 (-1)), .Vptr bo Ptrofs.zero]
    ⟨.Vptr bi Ptrofs.zero, -1, bo, Ptrofs.zero⟩ :=
  ⟨rfl, ⟨by dsimp only; decide, by dsimp only; decide⟩, by dsimp only; decide,
    pointerArg_ptr _, writableBytes_iff_spec.1 hWr⟩

variable {bs : List Nat} {n cap : Nat}

theorem main_compressBuffers (hlen : bs.length = n) (hne : bi ≠ bo)
    (hcap : n + n / 32 + 2 ≤ cap) (hpos : 1 ≤ n)
    (hint : n + n / 32 + 2 ≤ 2147483647) (hcapInt : cap ≤ 2147483647)
    (hIn : NBytesIn m bi 0 bs) (hWr : WP.WritableBytes m bo 0 cap) :
    CompressBuffersC m ⟨bi, Ptrofs.zero, bo, Ptrofs.zero, bs, cap⟩ := by
  have hmax : (2147483647 : Int) ≤ Ptrofs.maxUnsigned := by decide
  have hz : Ptrofs.unsigned Ptrofs.zero = 0 := rfl
  exact ⟨hIn.bytesAt, writableBytes_iff_spec.1 hWr, .inl hne,
    by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
    by dsimp only; omega, by dsimp only; omega⟩

theorem main_compressLevelPre (lvl : Nat) (hlen : bs.length = n)
    (hne : bi ≠ bo) (hcap : n + n / 32 + 2 ≤ cap) (hpos : 1 ≤ n)
    (hint : n + n / 32 + 2 ≤ 2147483647) (hcapInt : cap ≤ 2147483647)
    (hIn : NBytesIn m bi 0 bs) (hWr : WP.WritableBytes m bo 0 cap) :
    CompressLevelPreC lvl m
      [.Vint (Wrd.repr 32 lvl), .Vptr bi Ptrofs.zero, .Vint (Wrd.repr 32 n),
        .Vptr bo Ptrofs.zero]
      ⟨bi, Ptrofs.zero, bo, Ptrofs.zero, bs, cap⟩ :=
  ⟨by rw [hlen], main_compressBuffers hlen hne hcap hpos hint hcapInt hIn hWr⟩

theorem main_compressPre (hlen : bs.length = n) (hne : bi ≠ bo)
    (hcap : n + n / 32 + 2 ≤ cap) (hpos : 1 ≤ n)
    (hint : n + n / 32 + 2 ≤ 2147483647) (hcapInt : cap ≤ 2147483647)
    (hIn : NBytesIn m bi 0 bs) (hWr : WP.WritableBytes m bo 0 cap) :
    CompressPreC m
      [.Vptr bi Ptrofs.zero, .Vint (Wrd.repr 32 n), .Vptr bo Ptrofs.zero]
      ⟨bi, Ptrofs.zero, bo, Ptrofs.zero, bs, cap⟩ :=
  ⟨by rw [hlen], main_compressBuffers hlen hne hcap hpos hint hcapInt hIn hWr⟩

theorem main_decompressPre (hlen : bs.length = n) (hne : bi ≠ bo)
    (hn : 2 ≤ n) (hint : n ≤ 2147483647) (hcapInt : cap ≤ 2147483647)
    (hIn : NBytesIn m bi 0 bs) (hWr : WP.WritableBytes m bo 0 cap) :
    DecompressPreC m
      [.Vptr bi Ptrofs.zero, .Vint (Wrd.repr 32 n), .Vptr bo Ptrofs.zero,
        .Vint (Wrd.repr 32 cap)]
      ⟨bi, Ptrofs.zero, bo, Ptrofs.zero, bs, cap⟩ := by
  have hmax : (2147483647 : Int) ≤ Ptrofs.maxUnsigned := by decide
  have hz : Ptrofs.unsigned Ptrofs.zero = 0 := rfl
  exact ⟨by rw [hlen], hIn.bytesAt, writableBytes_iff_spec.1 hWr, .inl hne,
    by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
    by dsimp only; omega, by dsimp only; omega⟩

end SafeCompCert.CsemDirect.FastLZ
