import SafeCompCert.CsemDirect.FastLZ.ReachedChain
import SafeCompCert.CsemDirect.Exec.LibcCovers
import SafeCompCert.CsemTCBNonVacuity

namespace SafeCompCert.CsemDirect.FastLZ.Reached

open SafeCompCert SafeCompCert.CsemTCB SafeCompCert.Testing.FastLZSpec
open SafeCompCert.CsemDirect.MinizGlue SafeCompCert.CsemDirect.CJson.NV
open SafeCompCert.CsemDirect.Record.WitnessMiniz.LibcCovers (libcMayCovers_libcMay)
open SafeCompCert.Testing.FastLZ (p)

theorem invalidLevel_pre_reached :
    CSem_fun_pre_reached LibcSpecMay.libcMay p "fastlz_compress_level" InvalidLevelPreC :=
  reached_of_chk
    (chainMayC_sound libcMayCovers_libcMay reachedChain_ok 0 (by decide))
    (fun m args h => invalidLevelB_sound h)

theorem compressLevel1Zero_pre_reached :
    CSem_fun_pre_reached LibcSpecMay.libcMay p "fastlz_compress_level" (CompressLevelZeroPreC 1) :=
  reached_of_chk
    (chainMayC_sound libcMayCovers_libcMay reachedChain_ok 1 (by decide))
    (fun m args h => compressLevelZeroB_sound h)

theorem fastlz1_compress_zero_pre_reached :
    CSem_fun_pre_reached LibcSpecMay.libcMay p "fastlz1_compress" CompressZeroPreC :=
  reached_of_chk
    (chainMayC_sound libcMayCovers_libcMay reachedChain_ok 2 (by decide))
    (fun m args h => compressZeroB_sound h)

theorem compressLevel2Zero_pre_reached :
    CSem_fun_pre_reached LibcSpecMay.libcMay p "fastlz_compress_level" (CompressLevelZeroPreC 2) :=
  reached_of_chk
    (chainMayC_sound libcMayCovers_libcMay reachedChain_ok 3 (by decide))
    (fun m args h => compressLevelZeroB_sound h)

theorem fastlz2_compress_zero_pre_reached :
    CSem_fun_pre_reached LibcSpecMay.libcMay p "fastlz2_compress" CompressZeroPreC :=
  reached_of_chk
    (chainMayC_sound libcMayCovers_libcMay reachedChain_ok 4 (by decide))
    (fun m args h => compressZeroB_sound h)

theorem compressZero_pre_reached :
    CSem_fun_pre_reached LibcSpecMay.libcMay p "fastlz_compress" CompressZeroPreC :=
  reached_of_chk
    (chainMayC_sound libcMayCovers_libcMay reachedChain_ok 5 (by decide))
    (fun m args h => compressZeroB_sound h)

theorem decompressRejected_pre_reached :
    CSem_fun_pre_reached LibcSpecMay.libcMay p "fastlz_decompress" DecompressRejectedPreC :=
  reached_of_chk
    (chainMayC_sound libcMayCovers_libcMay reachedChain_ok 6 (by decide))
    (fun m args h => decompressRejectedB_sound h)

theorem compressLevel1_pre_reached :
    CSem_fun_pre_reached LibcSpecMay.libcMay p "fastlz_compress_level" (CompressLevelPreC 1) :=
  reached_of_chk
    (chainMayC_sound libcMayCovers_libcMay reachedChain_ok 7 (by decide))
    (fun m args h => compressLevelB_sound h)

theorem fastlz1_compress_pre_reached :
    CSem_fun_pre_reached LibcSpecMay.libcMay p "fastlz1_compress" CompressPreC :=
  reached_of_chk
    (chainMayC_sound libcMayCovers_libcMay reachedChain_ok 8 (by decide))
    (fun m args h => compressB_sound h)

theorem compressLevel2_pre_reached :
    CSem_fun_pre_reached LibcSpecMay.libcMay p "fastlz_compress_level" (CompressLevelPreC 2) :=
  reached_of_chk
    (chainMayC_sound libcMayCovers_libcMay reachedChain_ok 9 (by decide))
    (fun m args h => compressLevelB_sound h)

theorem fastlz2_compress_pre_reached :
    CSem_fun_pre_reached LibcSpecMay.libcMay p "fastlz2_compress" CompressPreC :=
  reached_of_chk
    (chainMayC_sound libcMayCovers_libcMay reachedChain_ok 10 (by decide))
    (fun m args h => compressB_sound h)

theorem compress_pre_reached :
    CSem_fun_pre_reached LibcSpecMay.libcMay p "fastlz_compress" CompressPreC :=
  reached_of_chk
    (chainMayC_sound libcMayCovers_libcMay reachedChain_ok 11 (by decide))
    (fun m args h => compressB_sound h)

theorem compressLevel1Negative_pre_reached :
    CSem_fun_pre_reached LibcSpecMay.libcMay p "fastlz_compress_level" (CompressLevelNegativePreC 1) :=
  reached_of_chk
    (chainMayC_sound libcMayCovers_libcMay reachedChain_ok 12 (by decide))
    (fun m args h => compressLevelNegativeB_sound h)

theorem fastlz1_compress_negative_pre_reached :
    CSem_fun_pre_reached LibcSpecMay.libcMay p "fastlz1_compress" CompressNegativePreC :=
  reached_of_chk
    (chainMayC_sound libcMayCovers_libcMay reachedChain_ok 13 (by decide))
    (fun m args h => compressNegativeB_sound h)

theorem compressLevel2Negative_pre_reached :
    CSem_fun_pre_reached LibcSpecMay.libcMay p "fastlz_compress_level" (CompressLevelNegativePreC 2) :=
  reached_of_chk
    (chainMayC_sound libcMayCovers_libcMay reachedChain_ok 14 (by decide))
    (fun m args h => compressLevelNegativeB_sound h)

theorem fastlz2_compress_negative_pre_reached :
    CSem_fun_pre_reached LibcSpecMay.libcMay p "fastlz2_compress" CompressNegativePreC :=
  reached_of_chk
    (chainMayC_sound libcMayCovers_libcMay reachedChain_ok 15 (by decide))
    (fun m args h => compressNegativeB_sound h)

theorem compressNegative_pre_reached :
    CSem_fun_pre_reached LibcSpecMay.libcMay p "fastlz_compress" CompressNegativePreC :=
  reached_of_chk
    (chainMayC_sound libcMayCovers_libcMay reachedChain_ok 16 (by decide))
    (fun m args h => compressNegativeB_sound h)

theorem fastlz1_decompress_rejected_pre_reached :
    CSem_fun_pre_reached LibcSpecMay.libcMay p "fastlz1_decompress" DecompressRejectedPreC :=
  reached_of_chk
    (chainMayC_sound libcMayCovers_libcMay reachedChain_ok 17 (by decide))
    (fun m args h => decompressRejectedB_sound h)

theorem fastlz2_decompress_rejected_pre_reached :
    CSem_fun_pre_reached LibcSpecMay.libcMay p "fastlz2_decompress" DecompressRejectedPreC :=
  reached_of_chk
    (chainMayC_sound libcMayCovers_libcMay reachedChain_ok 18 (by decide))
    (fun m args h => decompressRejectedB_sound h)

theorem decompress_pre_reached :
    CSem_fun_pre_reached LibcSpecMay.libcMay p "fastlz_decompress" DecompressPreC :=
  reached_of_chk
    (chainMayC_sound libcMayCovers_libcMay reachedChain_ok 19 (by decide))
    (fun m args h => decompressB_sound h)

theorem fastlz1_decompress_pre_reached :
    CSem_fun_pre_reached LibcSpecMay.libcMay p "fastlz1_decompress" DecompressPreC :=
  reached_of_chk
    (chainMayC_sound libcMayCovers_libcMay reachedChain_ok 20 (by decide))
    (fun m args h => decompressB_sound h)

theorem fastlz2_decompress_pre_reached :
    CSem_fun_pre_reached LibcSpecMay.libcMay p "fastlz2_decompress" DecompressPreC :=
  reached_of_chk
    (chainMayC_sound libcMayCovers_libcMay reachedChain_ok 21 (by decide))
    (fun m args h => decompressB_sound h)

end SafeCompCert.CsemDirect.FastLZ.Reached
