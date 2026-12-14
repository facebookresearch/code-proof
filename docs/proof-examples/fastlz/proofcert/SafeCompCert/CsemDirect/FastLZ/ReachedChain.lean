import SafeCompCert.CsemDirect.Exec.ChainMay
import SafeCompCert.CsemDirect.FastLZ.ReachedChk
import SafeCompCert.Testing.FastLZProg

namespace SafeCompCert.CsemDirect.FastLZ.Reached

open SafeCompCert SafeCompCert.CsemDirect.MinizGlue SafeCompCert.CsemDirect.CJson.NV

def reachedChain : List ChainEntry :=
  [(NameIdent.ofString "fastlz_compress_level", invalidLevelB, 200000, 200000),
    (NameIdent.ofString "fastlz_compress_level", compressLevelZeroB 1, 200000, 200000),
    (NameIdent.ofString "fastlz1_compress", compressZeroB, 200000, 200000),
    (NameIdent.ofString "fastlz_compress_level", compressLevelZeroB 2, 200000, 200000),
    (NameIdent.ofString "fastlz2_compress", compressZeroB, 200000, 200000),
    (NameIdent.ofString "fastlz_compress", compressZeroB, 200000, 200000),
    (NameIdent.ofString "fastlz_decompress", decompressRejectedB, 200000, 200000),
    (NameIdent.ofString "fastlz_compress_level", compressLevelB 1 64 68, 200000, 200000),
    (NameIdent.ofString "fastlz1_compress", compressB 64 68, 200000, 200000),
    (NameIdent.ofString "fastlz_compress_level", compressLevelB 2 64 68, 200000, 200000),
    (NameIdent.ofString "fastlz2_compress", compressB 64 68, 200000, 200000),
    (NameIdent.ofString "fastlz_compress", compressB 32 35, 200000, 200000),
    (NameIdent.ofString "fastlz_compress_level", compressLevelNegativeB 1, 200000, 200000),
    (NameIdent.ofString "fastlz1_compress", compressNegativeB, 200000, 200000),
    (NameIdent.ofString "fastlz_compress_level", compressLevelNegativeB 2, 200000, 200000),
    (NameIdent.ofString "fastlz2_compress", compressNegativeB, 200000, 200000),
    (NameIdent.ofString "fastlz_compress", compressNegativeB, 200000, 200000),
    (NameIdent.ofString "fastlz1_decompress", decompressRejectedB, 200000, 200000),
    (NameIdent.ofString "fastlz2_decompress", decompressRejectedB, 200000, 200000),
    (NameIdent.ofString "fastlz_decompress", decompressB 11 64, 200000, 200000),
    (NameIdent.ofString "fastlz1_decompress", decompressB 11 64, 200000, 200000),
    (NameIdent.ofString "fastlz2_decompress", decompressB 11 64, 200000, 200000)]

set_option maxHeartbeats 0 in

theorem reachedChain_ok :
    checkChainMayC 1000 [] [] SafeCompCert.Testing.FastLZ.p reachedChain = true := by
  native_decide

end SafeCompCert.CsemDirect.FastLZ.Reached
