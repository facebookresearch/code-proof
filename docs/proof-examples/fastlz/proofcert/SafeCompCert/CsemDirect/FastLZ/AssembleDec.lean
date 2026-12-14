import SafeCompCert.CsemDirect.FastLZ.Dec1Body
import SafeCompCert.CsemDirect.FastLZ.Dec2Body
import SafeCompCert.CsemDirect.FastLZ.HelpMemcpy
import SafeCompCert.CsemDirect.FastLZ.HelpMemmove
import SafeCompCert.CsemDirect.FastLZ.Lib
import SafeCompCert.CsemDirect.FastLZ.WrapDecompress

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert

theorem fastlz_memcpy_ok_clients (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hHas : Libc.LibcMayHas S) :
    OkClients S fdC_fastlz_memcpy memcpySpec :=
  fun _ hacc hc => fastlz_memcpy_ok_lib S hS hHas hacc.2 (callee_memcpy hc)

theorem fastlz_memmove_ok_clients (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hHas : Libc.LibcMayHas S) :
    OkClients S fdC_fastlz_memmove memmoveSpec :=
  fun _ hacc hc => fastlz_memmove_ok_lib S hS hHas hacc.2 (callee_memmove hc)

theorem fastlz1_decompress_ok_clients (S : ExtSpec)
    (hS : LocalStore.ExtHides S) (hHas : Libc.LibcMayHas S) :
    OkClients S fdC_fastlz1_decompress decompress1Spec :=
  fun q hacc hc => fastlz1_decompress_ok_lib S hS hacc.2
    (callee_fastlz_memmove hc) (callee_fastlz_memcpy hc)
    (fastlz_memmove_ok_clients S hS hHas q hacc hc)
    (fastlz_memcpy_ok_clients S hS hHas q hacc hc)

theorem fastlz2_decompress_ok_clients (S : ExtSpec)
    (hS : LocalStore.ExtHides S) (hHas : Libc.LibcMayHas S) :
    OkClients S fdC_fastlz2_decompress decompress2Spec :=
  fun q hacc hc => fastlz2_decompress_ok_lib S hS hacc.2
    (callee_fastlz_memmove hc) (callee_fastlz_memcpy hc)
    (fastlz_memmove_ok_clients S hS hHas q hacc hc)
    (fastlz_memcpy_ok_clients S hS hHas q hacc hc)

theorem decompress_ok_clients (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hHas : Libc.LibcMayHas S) :
    OkClients S fdC_fastlz_decompress wrapDecompressSpec :=
  fun q hacc hc => fastlz_decompress_ok_lib S hS hacc.2
    (callee_fastlz1_decompress hc) (callee_fastlz2_decompress hc)
    (fastlz1_decompress_ok_clients S hS hHas q hacc hc)
    (fastlz2_decompress_ok_clients S hS hHas q hacc hc)

theorem decompressRejected_ok_clients (S : ExtSpec)
    (hS : LocalStore.ExtHides S) :
    OkClients S fdC_fastlz_decompress wrapDecompressRejectedSpec :=
  fun _ hacc _ => fastlz_decompress_rejected_ok_lib S hS hacc.2

end SafeCompCert.CsemDirect.FastLZ
