import SafeCompCert.CsemDirect.FastLZ.AssembleDec
import SafeCompCert.CsemDirect.FastLZ.AssembleLib

namespace SafeCompCert.CsemDirect.FastLZ

theorem decompress_spec : Testing.FastLZSpec.Stmt.decompress_spec p :=
  spec_fixed_libcMay mem_fastlz_decompress
    (decompress_ok_clients _ Libc.libcMay_hides Libc.libcMay_has)
theorem decompress_fun_safe : Testing.FastLZSpec.Stmt.decompress_fun_safe p :=
  safe_fixed_libcMay mem_fastlz_decompress
    (decompress_ok_clients _ Libc.libcMay_hides Libc.libcMay_has)
theorem decompress_spec_any :
    Testing.FastLZAnyClient.Stmt.decompress_spec_any :=
  spec_any_libcMay mem_fastlz_decompress
    (decompress_ok_clients _ Libc.libcMay_hides Libc.libcMay_has)
theorem decompress_fun_safe_any :
    Testing.FastLZAnyClient.Stmt.decompress_fun_safe_any :=
  safe_any_libcMay mem_fastlz_decompress
    (decompress_ok_clients _ Libc.libcMay_hides Libc.libcMay_has)

theorem decompressRejected_spec :
    Testing.FastLZSpec.Stmt.decompressRejected_spec p :=
  spec_fixed_libcMay mem_fastlz_decompress
    (decompressRejected_ok_clients _ Libc.libcMay_hides)
theorem decompressRejected_fun_safe :
    Testing.FastLZSpec.Stmt.decompressRejected_fun_safe p :=
  safe_fixed_libcMay mem_fastlz_decompress
    (decompressRejected_ok_clients _ Libc.libcMay_hides)
theorem decompressRejected_spec_any :
    Testing.FastLZAnyClient.Stmt.decompressRejected_spec_any :=
  spec_any_libcMay mem_fastlz_decompress
    (decompressRejected_ok_clients _ Libc.libcMay_hides)
theorem decompressRejected_fun_safe_any :
    Testing.FastLZAnyClient.Stmt.decompressRejected_fun_safe_any :=
  safe_any_libcMay mem_fastlz_decompress
    (decompressRejected_ok_clients _ Libc.libcMay_hides)

end SafeCompCert.CsemDirect.FastLZ
