import SafeCompCert.CsemDirect.FastLZ.AssembleComp
import SafeCompCert.CsemDirect.FastLZ.AssembleLib

namespace SafeCompCert.CsemDirect.FastLZ

theorem compressLevel1_spec : Testing.FastLZSpec.Stmt.compressLevel1_spec p :=
  spec_fixed_libcMay mem_fastlz_compress_level
    (compressLevel1_ok_clients _ Libc.libcMay_hides)
theorem compressLevel1_fun_safe :
    Testing.FastLZSpec.Stmt.compressLevel1_fun_safe p :=
  safe_fixed_libcMay mem_fastlz_compress_level
    (compressLevel1_ok_clients _ Libc.libcMay_hides)
theorem compressLevel1_spec_any :
    Testing.FastLZAnyClient.Stmt.compressLevel1_spec_any :=
  spec_any_libcMay mem_fastlz_compress_level
    (compressLevel1_ok_clients _ Libc.libcMay_hides)
theorem compressLevel1_fun_safe_any :
    Testing.FastLZAnyClient.Stmt.compressLevel1_fun_safe_any :=
  safe_any_libcMay mem_fastlz_compress_level
    (compressLevel1_ok_clients _ Libc.libcMay_hides)

theorem compressLevel2_spec : Testing.FastLZSpec.Stmt.compressLevel2_spec p :=
  spec_fixed_libcMay mem_fastlz_compress_level
    (compressLevel2_ok_clients _ Libc.libcMay_hides)
theorem compressLevel2_fun_safe :
    Testing.FastLZSpec.Stmt.compressLevel2_fun_safe p :=
  safe_fixed_libcMay mem_fastlz_compress_level
    (compressLevel2_ok_clients _ Libc.libcMay_hides)
theorem compressLevel2_spec_any :
    Testing.FastLZAnyClient.Stmt.compressLevel2_spec_any :=
  spec_any_libcMay mem_fastlz_compress_level
    (compressLevel2_ok_clients _ Libc.libcMay_hides)
theorem compressLevel2_fun_safe_any :
    Testing.FastLZAnyClient.Stmt.compressLevel2_fun_safe_any :=
  safe_any_libcMay mem_fastlz_compress_level
    (compressLevel2_ok_clients _ Libc.libcMay_hides)

theorem compress_spec : Testing.FastLZSpec.Stmt.compress_spec p :=
  spec_fixed_libcMay mem_fastlz_compress (compress_ok_clients _ Libc.libcMay_hides)
theorem compress_fun_safe : Testing.FastLZSpec.Stmt.compress_fun_safe p :=
  safe_fixed_libcMay mem_fastlz_compress (compress_ok_clients _ Libc.libcMay_hides)
theorem compress_spec_any : Testing.FastLZAnyClient.Stmt.compress_spec_any :=
  spec_any_libcMay mem_fastlz_compress (compress_ok_clients _ Libc.libcMay_hides)
theorem compress_fun_safe_any :
    Testing.FastLZAnyClient.Stmt.compress_fun_safe_any :=
  safe_any_libcMay mem_fastlz_compress (compress_ok_clients _ Libc.libcMay_hides)

theorem invalidLevel_spec : Testing.FastLZSpec.Stmt.invalidLevel_spec p :=
  spec_fixed_libcMay mem_fastlz_compress_level
    (invalidLevel_ok_clients _ Libc.libcMay_hides)
theorem invalidLevel_fun_safe :
    Testing.FastLZSpec.Stmt.invalidLevel_fun_safe p :=
  safe_fixed_libcMay mem_fastlz_compress_level
    (invalidLevel_ok_clients _ Libc.libcMay_hides)
theorem invalidLevel_spec_any :
    Testing.FastLZAnyClient.Stmt.invalidLevel_spec_any :=
  spec_any_libcMay mem_fastlz_compress_level
    (invalidLevel_ok_clients _ Libc.libcMay_hides)
theorem invalidLevel_fun_safe_any :
    Testing.FastLZAnyClient.Stmt.invalidLevel_fun_safe_any :=
  safe_any_libcMay mem_fastlz_compress_level
    (invalidLevel_ok_clients _ Libc.libcMay_hides)

theorem compressLevel1Zero_spec :
    Testing.FastLZSpec.Stmt.compressLevel1Zero_spec p :=
  spec_fixed_libcMay mem_fastlz_compress_level
    (compressLevel1Zero_ok_clients _ Libc.libcMay_hides)
theorem compressLevel1Zero_fun_safe :
    Testing.FastLZSpec.Stmt.compressLevel1Zero_fun_safe p :=
  safe_fixed_libcMay mem_fastlz_compress_level
    (compressLevel1Zero_ok_clients _ Libc.libcMay_hides)
theorem compressLevel1Zero_spec_any :
    Testing.FastLZAnyClient.Stmt.compressLevel1Zero_spec_any :=
  spec_any_libcMay mem_fastlz_compress_level
    (compressLevel1Zero_ok_clients _ Libc.libcMay_hides)
theorem compressLevel1Zero_fun_safe_any :
    Testing.FastLZAnyClient.Stmt.compressLevel1Zero_fun_safe_any :=
  safe_any_libcMay mem_fastlz_compress_level
    (compressLevel1Zero_ok_clients _ Libc.libcMay_hides)

theorem compressLevel2Zero_spec :
    Testing.FastLZSpec.Stmt.compressLevel2Zero_spec p :=
  spec_fixed_libcMay mem_fastlz_compress_level
    (compressLevel2Zero_ok_clients _ Libc.libcMay_hides)
theorem compressLevel2Zero_fun_safe :
    Testing.FastLZSpec.Stmt.compressLevel2Zero_fun_safe p :=
  safe_fixed_libcMay mem_fastlz_compress_level
    (compressLevel2Zero_ok_clients _ Libc.libcMay_hides)
theorem compressLevel2Zero_spec_any :
    Testing.FastLZAnyClient.Stmt.compressLevel2Zero_spec_any :=
  spec_any_libcMay mem_fastlz_compress_level
    (compressLevel2Zero_ok_clients _ Libc.libcMay_hides)
theorem compressLevel2Zero_fun_safe_any :
    Testing.FastLZAnyClient.Stmt.compressLevel2Zero_fun_safe_any :=
  safe_any_libcMay mem_fastlz_compress_level
    (compressLevel2Zero_ok_clients _ Libc.libcMay_hides)

theorem compressZero_spec : Testing.FastLZSpec.Stmt.compressZero_spec p :=
  spec_fixed_libcMay mem_fastlz_compress
    (compressZero_ok_clients _ Libc.libcMay_hides)
theorem compressZero_fun_safe :
    Testing.FastLZSpec.Stmt.compressZero_fun_safe p :=
  safe_fixed_libcMay mem_fastlz_compress
    (compressZero_ok_clients _ Libc.libcMay_hides)
theorem compressZero_spec_any :
    Testing.FastLZAnyClient.Stmt.compressZero_spec_any :=
  spec_any_libcMay mem_fastlz_compress
    (compressZero_ok_clients _ Libc.libcMay_hides)
theorem compressZero_fun_safe_any :
    Testing.FastLZAnyClient.Stmt.compressZero_fun_safe_any :=
  safe_any_libcMay mem_fastlz_compress
    (compressZero_ok_clients _ Libc.libcMay_hides)

theorem compressLevel1Negative_spec :
    Testing.FastLZSpec.Stmt.compressLevel1Negative_spec p :=
  spec_fixed_libcMay mem_fastlz_compress_level
    (compressLevel1Negative_ok_clients _ Libc.libcMay_hides)
theorem compressLevel1Negative_fun_safe :
    Testing.FastLZSpec.Stmt.compressLevel1Negative_fun_safe p :=
  safe_fixed_libcMay mem_fastlz_compress_level
    (compressLevel1Negative_ok_clients _ Libc.libcMay_hides)
theorem compressLevel1Negative_spec_any :
    Testing.FastLZAnyClient.Stmt.compressLevel1Negative_spec_any :=
  spec_any_libcMay mem_fastlz_compress_level
    (compressLevel1Negative_ok_clients _ Libc.libcMay_hides)
theorem compressLevel1Negative_fun_safe_any :
    Testing.FastLZAnyClient.Stmt.compressLevel1Negative_fun_safe_any :=
  safe_any_libcMay mem_fastlz_compress_level
    (compressLevel1Negative_ok_clients _ Libc.libcMay_hides)

theorem compressLevel2Negative_spec :
    Testing.FastLZSpec.Stmt.compressLevel2Negative_spec p :=
  spec_fixed_libcMay mem_fastlz_compress_level
    (compressLevel2Negative_ok_clients _ Libc.libcMay_hides)
theorem compressLevel2Negative_fun_safe :
    Testing.FastLZSpec.Stmt.compressLevel2Negative_fun_safe p :=
  safe_fixed_libcMay mem_fastlz_compress_level
    (compressLevel2Negative_ok_clients _ Libc.libcMay_hides)
theorem compressLevel2Negative_spec_any :
    Testing.FastLZAnyClient.Stmt.compressLevel2Negative_spec_any :=
  spec_any_libcMay mem_fastlz_compress_level
    (compressLevel2Negative_ok_clients _ Libc.libcMay_hides)
theorem compressLevel2Negative_fun_safe_any :
    Testing.FastLZAnyClient.Stmt.compressLevel2Negative_fun_safe_any :=
  safe_any_libcMay mem_fastlz_compress_level
    (compressLevel2Negative_ok_clients _ Libc.libcMay_hides)

theorem compressNegative_spec :
    Testing.FastLZSpec.Stmt.compressNegative_spec p :=
  spec_fixed_libcMay mem_fastlz_compress
    (compressNegative_ok_clients _ Libc.libcMay_hides)
theorem compressNegative_fun_safe :
    Testing.FastLZSpec.Stmt.compressNegative_fun_safe p :=
  safe_fixed_libcMay mem_fastlz_compress
    (compressNegative_ok_clients _ Libc.libcMay_hides)
theorem compressNegative_spec_any :
    Testing.FastLZAnyClient.Stmt.compressNegative_spec_any :=
  spec_any_libcMay mem_fastlz_compress
    (compressNegative_ok_clients _ Libc.libcMay_hides)
theorem compressNegative_fun_safe_any :
    Testing.FastLZAnyClient.Stmt.compressNegative_fun_safe_any :=
  safe_any_libcMay mem_fastlz_compress
    (compressNegative_ok_clients _ Libc.libcMay_hides)

end SafeCompCert.CsemDirect.FastLZ
