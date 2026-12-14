import SafeCompCert.CsemDirect.FastLZ.AssembleLib
import SafeCompCert.CsemDirect.FastLZ.InternalDec

namespace SafeCompCert.CsemDirect.FastLZ

theorem fastlz1_decompress_spec :
    Testing.FastLZSpec.Stmt.fastlz1_decompress_spec p :=
  spec_fixed_libcMay mem_fastlz1_decompress
    (internalDecompress1_ok_clients _ Libc.libcMay_hides Libc.libcMay_has)
theorem fastlz1_decompress_fun_safe :
    Testing.FastLZSpec.Stmt.fastlz1_decompress_fun_safe p :=
  safe_fixed_libcMay mem_fastlz1_decompress
    (internalDecompress1_ok_clients _ Libc.libcMay_hides Libc.libcMay_has)
theorem fastlz1_decompress_spec_any :
    Testing.FastLZAnyClient.Stmt.fastlz1_decompress_spec_any :=
  spec_any_libcMay mem_fastlz1_decompress
    (internalDecompress1_ok_clients _ Libc.libcMay_hides Libc.libcMay_has)
theorem fastlz1_decompress_fun_safe_any :
    Testing.FastLZAnyClient.Stmt.fastlz1_decompress_fun_safe_any :=
  safe_any_libcMay mem_fastlz1_decompress
    (internalDecompress1_ok_clients _ Libc.libcMay_hides Libc.libcMay_has)

theorem fastlz2_decompress_spec :
    Testing.FastLZSpec.Stmt.fastlz2_decompress_spec p :=
  spec_fixed_libcMay mem_fastlz2_decompress
    (internalDecompress2_ok_clients _ Libc.libcMay_hides Libc.libcMay_has)
theorem fastlz2_decompress_fun_safe :
    Testing.FastLZSpec.Stmt.fastlz2_decompress_fun_safe p :=
  safe_fixed_libcMay mem_fastlz2_decompress
    (internalDecompress2_ok_clients _ Libc.libcMay_hides Libc.libcMay_has)
theorem fastlz2_decompress_spec_any :
    Testing.FastLZAnyClient.Stmt.fastlz2_decompress_spec_any :=
  spec_any_libcMay mem_fastlz2_decompress
    (internalDecompress2_ok_clients _ Libc.libcMay_hides Libc.libcMay_has)
theorem fastlz2_decompress_fun_safe_any :
    Testing.FastLZAnyClient.Stmt.fastlz2_decompress_fun_safe_any :=
  safe_any_libcMay mem_fastlz2_decompress
    (internalDecompress2_ok_clients _ Libc.libcMay_hides Libc.libcMay_has)

theorem fastlz1_decompress_rejected_spec :
    Testing.FastLZSpec.Stmt.fastlz1_decompress_rejected_spec p :=
  spec_fixed_libcMay mem_fastlz1_decompress
    (internalDecompress1Rejected_ok_clients _ Libc.libcMay_hides)
theorem fastlz1_decompress_rejected_fun_safe :
    Testing.FastLZSpec.Stmt.fastlz1_decompress_rejected_fun_safe p :=
  safe_fixed_libcMay mem_fastlz1_decompress
    (internalDecompress1Rejected_ok_clients _ Libc.libcMay_hides)
theorem fastlz1_decompress_rejected_spec_any :
    Testing.FastLZAnyClient.Stmt.fastlz1_decompress_rejected_spec_any :=
  spec_any_libcMay mem_fastlz1_decompress
    (internalDecompress1Rejected_ok_clients _ Libc.libcMay_hides)
theorem fastlz1_decompress_rejected_fun_safe_any :
    Testing.FastLZAnyClient.Stmt.fastlz1_decompress_rejected_fun_safe_any :=
  safe_any_libcMay mem_fastlz1_decompress
    (internalDecompress1Rejected_ok_clients _ Libc.libcMay_hides)

theorem fastlz2_decompress_rejected_spec :
    Testing.FastLZSpec.Stmt.fastlz2_decompress_rejected_spec p :=
  spec_fixed_libcMay mem_fastlz2_decompress
    (internalDecompress2Rejected_ok_clients _ Libc.libcMay_hides)
theorem fastlz2_decompress_rejected_fun_safe :
    Testing.FastLZSpec.Stmt.fastlz2_decompress_rejected_fun_safe p :=
  safe_fixed_libcMay mem_fastlz2_decompress
    (internalDecompress2Rejected_ok_clients _ Libc.libcMay_hides)
theorem fastlz2_decompress_rejected_spec_any :
    Testing.FastLZAnyClient.Stmt.fastlz2_decompress_rejected_spec_any :=
  spec_any_libcMay mem_fastlz2_decompress
    (internalDecompress2Rejected_ok_clients _ Libc.libcMay_hides)
theorem fastlz2_decompress_rejected_fun_safe_any :
    Testing.FastLZAnyClient.Stmt.fastlz2_decompress_rejected_fun_safe_any :=
  safe_any_libcMay mem_fastlz2_decompress
    (internalDecompress2Rejected_ok_clients _ Libc.libcMay_hides)
end SafeCompCert.CsemDirect.FastLZ
