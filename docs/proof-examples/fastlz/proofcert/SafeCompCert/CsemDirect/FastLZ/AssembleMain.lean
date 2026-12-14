import SafeCompCert.CsemDirect.FastLZ.AssembleComp
import SafeCompCert.CsemDirect.FastLZ.AssembleDec
import SafeCompCert.CsemDirect.FastLZ.AssembleLib
import SafeCompCert.CsemDirect.FastLZ.InternalDec
import SafeCompCert.CsemDirect.FastLZ.MainSafe

namespace SafeCompCert.CsemDirect.FastLZ

theorem mainCalls_libcMay : MainCalls LibcSpecMay.libcMay where
  compressLevel1 :=
    compressLevel1_ok_clients _ Libc.libcMay_hides p accepted_p contains_p
  compressLevel2 :=
    compressLevel2_ok_clients _ Libc.libcMay_hides p accepted_p contains_p
  compress :=
    compress_ok_clients _ Libc.libcMay_hides p accepted_p contains_p
  decompress := decompress_ok_clients _ Libc.libcMay_hides Libc.libcMay_has p
    accepted_p contains_p
  invalidLevel :=
    invalidLevel_ok_clients _ Libc.libcMay_hides p accepted_p contains_p
  compressLevel1Zero :=
    compressLevel1Zero_ok_clients _ Libc.libcMay_hides p accepted_p contains_p
  compressLevel2Zero :=
    compressLevel2Zero_ok_clients _ Libc.libcMay_hides p accepted_p contains_p
  compressZero :=
    compressZero_ok_clients _ Libc.libcMay_hides p accepted_p contains_p
  compressLevel1Negative :=
    compressLevel1Negative_ok_clients _ Libc.libcMay_hides p accepted_p contains_p
  compressLevel2Negative :=
    compressLevel2Negative_ok_clients _ Libc.libcMay_hides p accepted_p contains_p
  compressNegative :=
    compressNegative_ok_clients _ Libc.libcMay_hides p accepted_p contains_p
  decompressRejected :=
    decompressRejected_ok_clients _ Libc.libcMay_hides p accepted_p contains_p
  fastlz1DecompressRejected :=
    internalDecompress1Rejected_ok_clients _ Libc.libcMay_hides p accepted_p contains_p
  fastlz2DecompressRejected :=
    internalDecompress2Rejected_ok_clients _ Libc.libcMay_hides p accepted_p contains_p

theorem fastlz_safe : Testing.FastLZSpec.Stmt.fastlz_safe p :=
  fastlz_safe_of_calls Libc.libcMay_hides mainCalls_libcMay

end SafeCompCert.CsemDirect.FastLZ
