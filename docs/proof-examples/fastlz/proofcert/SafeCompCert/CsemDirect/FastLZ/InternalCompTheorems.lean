import SafeCompCert.CsemDirect.FastLZ.AssembleLib
import SafeCompCert.CsemDirect.FastLZ.InternalComp

namespace SafeCompCert.CsemDirect.FastLZ

theorem fastlz1_compress_spec : Testing.FastLZSpec.Stmt.fastlz1_compress_spec p :=
  spec_fixed_libcMay mem_fastlz1_compress
    (internalCompress1_ok_clients _ Libc.libcMay_hides)
theorem fastlz1_compress_fun_safe :
    Testing.FastLZSpec.Stmt.fastlz1_compress_fun_safe p :=
  safe_fixed_libcMay mem_fastlz1_compress
    (internalCompress1_ok_clients _ Libc.libcMay_hides)
theorem fastlz1_compress_spec_any :
    Testing.FastLZAnyClient.Stmt.fastlz1_compress_spec_any :=
  spec_any_libcMay mem_fastlz1_compress
    (internalCompress1_ok_clients _ Libc.libcMay_hides)
theorem fastlz1_compress_fun_safe_any :
    Testing.FastLZAnyClient.Stmt.fastlz1_compress_fun_safe_any :=
  safe_any_libcMay mem_fastlz1_compress
    (internalCompress1_ok_clients _ Libc.libcMay_hides)

theorem fastlz2_compress_spec : Testing.FastLZSpec.Stmt.fastlz2_compress_spec p :=
  spec_fixed_libcMay mem_fastlz2_compress
    (internalCompress2_ok_clients _ Libc.libcMay_hides)
theorem fastlz2_compress_fun_safe :
    Testing.FastLZSpec.Stmt.fastlz2_compress_fun_safe p :=
  safe_fixed_libcMay mem_fastlz2_compress
    (internalCompress2_ok_clients _ Libc.libcMay_hides)
theorem fastlz2_compress_spec_any :
    Testing.FastLZAnyClient.Stmt.fastlz2_compress_spec_any :=
  spec_any_libcMay mem_fastlz2_compress
    (internalCompress2_ok_clients _ Libc.libcMay_hides)
theorem fastlz2_compress_fun_safe_any :
    Testing.FastLZAnyClient.Stmt.fastlz2_compress_fun_safe_any :=
  safe_any_libcMay mem_fastlz2_compress
    (internalCompress2_ok_clients _ Libc.libcMay_hides)

theorem fastlz1_compress_zero_spec :
    Testing.FastLZSpec.Stmt.fastlz1_compress_zero_spec p :=
  spec_fixed_libcMay mem_fastlz1_compress
    (internalCompress1Zero_ok_clients _ Libc.libcMay_hides)
theorem fastlz1_compress_zero_fun_safe :
    Testing.FastLZSpec.Stmt.fastlz1_compress_zero_fun_safe p :=
  safe_fixed_libcMay mem_fastlz1_compress
    (internalCompress1Zero_ok_clients _ Libc.libcMay_hides)
theorem fastlz1_compress_zero_spec_any :
    Testing.FastLZAnyClient.Stmt.fastlz1_compress_zero_spec_any :=
  spec_any_libcMay mem_fastlz1_compress
    (internalCompress1Zero_ok_clients _ Libc.libcMay_hides)
theorem fastlz1_compress_zero_fun_safe_any :
    Testing.FastLZAnyClient.Stmt.fastlz1_compress_zero_fun_safe_any :=
  safe_any_libcMay mem_fastlz1_compress
    (internalCompress1Zero_ok_clients _ Libc.libcMay_hides)

theorem fastlz2_compress_zero_spec :
    Testing.FastLZSpec.Stmt.fastlz2_compress_zero_spec p :=
  spec_fixed_libcMay mem_fastlz2_compress
    (internalCompress2Zero_ok_clients _ Libc.libcMay_hides)
theorem fastlz2_compress_zero_fun_safe :
    Testing.FastLZSpec.Stmt.fastlz2_compress_zero_fun_safe p :=
  safe_fixed_libcMay mem_fastlz2_compress
    (internalCompress2Zero_ok_clients _ Libc.libcMay_hides)
theorem fastlz2_compress_zero_spec_any :
    Testing.FastLZAnyClient.Stmt.fastlz2_compress_zero_spec_any :=
  spec_any_libcMay mem_fastlz2_compress
    (internalCompress2Zero_ok_clients _ Libc.libcMay_hides)
theorem fastlz2_compress_zero_fun_safe_any :
    Testing.FastLZAnyClient.Stmt.fastlz2_compress_zero_fun_safe_any :=
  safe_any_libcMay mem_fastlz2_compress
    (internalCompress2Zero_ok_clients _ Libc.libcMay_hides)

theorem fastlz1_compress_negative_spec :
    Testing.FastLZSpec.Stmt.fastlz1_compress_negative_spec p :=
  spec_fixed_libcMay mem_fastlz1_compress
    (internalCompress1Negative_ok_clients _ Libc.libcMay_hides)
theorem fastlz1_compress_negative_fun_safe :
    Testing.FastLZSpec.Stmt.fastlz1_compress_negative_fun_safe p :=
  safe_fixed_libcMay mem_fastlz1_compress
    (internalCompress1Negative_ok_clients _ Libc.libcMay_hides)
theorem fastlz1_compress_negative_spec_any :
    Testing.FastLZAnyClient.Stmt.fastlz1_compress_negative_spec_any :=
  spec_any_libcMay mem_fastlz1_compress
    (internalCompress1Negative_ok_clients _ Libc.libcMay_hides)
theorem fastlz1_compress_negative_fun_safe_any :
    Testing.FastLZAnyClient.Stmt.fastlz1_compress_negative_fun_safe_any :=
  safe_any_libcMay mem_fastlz1_compress
    (internalCompress1Negative_ok_clients _ Libc.libcMay_hides)

theorem fastlz2_compress_negative_spec :
    Testing.FastLZSpec.Stmt.fastlz2_compress_negative_spec p :=
  spec_fixed_libcMay mem_fastlz2_compress
    (internalCompress2Negative_ok_clients _ Libc.libcMay_hides)
theorem fastlz2_compress_negative_fun_safe :
    Testing.FastLZSpec.Stmt.fastlz2_compress_negative_fun_safe p :=
  safe_fixed_libcMay mem_fastlz2_compress
    (internalCompress2Negative_ok_clients _ Libc.libcMay_hides)
theorem fastlz2_compress_negative_spec_any :
    Testing.FastLZAnyClient.Stmt.fastlz2_compress_negative_spec_any :=
  spec_any_libcMay mem_fastlz2_compress
    (internalCompress2Negative_ok_clients _ Libc.libcMay_hides)
theorem fastlz2_compress_negative_fun_safe_any :
    Testing.FastLZAnyClient.Stmt.fastlz2_compress_negative_fun_safe_any :=
  safe_any_libcMay mem_fastlz2_compress
    (internalCompress2Negative_ok_clients _ Libc.libcMay_hides)
end SafeCompCert.CsemDirect.FastLZ
