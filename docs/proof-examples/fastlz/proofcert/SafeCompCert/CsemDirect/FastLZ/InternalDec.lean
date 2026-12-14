import SafeCompCert.CsemDirect.FastLZ.Conv
import SafeCompCert.CsemDirect.FastLZ.Dec1Body
import SafeCompCert.CsemDirect.FastLZ.Dec2Body
import SafeCompCert.CsemDirect.FastLZ.HelpMemcpy
import SafeCompCert.CsemDirect.FastLZ.HelpMemmove
import SafeCompCert.CsemDirect.FastLZ.InternalDecGuard
import SafeCompCert.CsemDirect.FastLZ.Lib
import SafeCompCert.CsemDirect.WP.SiteOps

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP

private theorem internalMemcpy_ok_clients (S : ExtSpec)
    (hS : LocalStore.ExtHides S) (hHas : Libc.LibcMayHas S) :
    OkClients S fdC_fastlz_memcpy memcpySpec :=
  fun _ hacc hc => fastlz_memcpy_ok_lib S hS hHas hacc.2 (callee_memcpy hc)

private theorem internalMemmove_ok_clients (S : ExtSpec)
    (hS : LocalStore.ExtHides S) (hHas : Libc.LibcMayHas S) :
    OkClients S fdC_fastlz_memmove memmoveSpec :=
  fun _ hacc hc => fastlz_memmove_ok_lib S hS hHas hacc.2 (callee_memmove hc)

theorem internalDecompress1_ok_clients (S : ExtSpec)
    (hS : LocalStore.ExtHides S) (hHas : Libc.LibcMayHas S) :
    OkClients S fdC_fastlz1_decompress internalDecompress1Spec :=
  fun q hacc hc => AnyClient.specOK_client fun m args x hp hf n =>
    wp_post_mono (fun _ _ _ h => decPost_trusted_of (args := args)
        (SafeCompCert.FastLZDec.decompress1_written_length_le _ _)
        (SafeCompCert.FastLZDec.decompress1_ret_eq_zero_or_length _ _) h)
      (fastlz1_decompress_body S hS hacc.2
        (callee_fastlz_memmove hc) (callee_fastlz_memcpy hc)
        (internalMemmove_ok_clients S hS hHas q hacc hc)
        (internalMemcpy_ok_clients S hS hHas q hacc hc)
        m args x (decPre_of_trusted hp) hf n)

theorem internalDecompress2_ok_clients (S : ExtSpec)
    (hS : LocalStore.ExtHides S) (hHas : Libc.LibcMayHas S) :
    OkClients S fdC_fastlz2_decompress internalDecompress2Spec :=
  fun q hacc hc => AnyClient.specOK_client fun m args x hp hf n =>
    wp_post_mono (fun _ _ _ h => decPost_trusted_of (args := args)
        (SafeCompCert.FastLZDec.decompress2_written_length_le _ _)
        (SafeCompCert.FastLZDec.decompress2_ret_eq_zero_or_length _ _) h)
      (fastlz2_decompress_body S hS hacc.2
        (callee_fastlz_memmove hc) (callee_fastlz_memcpy hc)
        (internalMemmove_ok_clients S hS hHas q hacc hc)
        (internalMemcpy_ok_clients S hS hHas q hacc hc)
        m args x (decPre_of_trusted hp) hf n)

theorem internalDecompress1Rejected_ok_clients (S : ExtSpec)
    (hS : LocalStore.ExtHides S) :
    OkClients S fdC_fastlz1_decompress internalDecompressRejectedSpec :=
  fun _ hacc _ => fastlz1_decompress_rejected_ok_lib S hS hacc.2

theorem internalDecompress2Rejected_ok_clients (S : ExtSpec)
    (hS : LocalStore.ExtHides S) :
    OkClients S fdC_fastlz2_decompress internalDecompressRejectedSpec :=
  fun _ hacc _ => fastlz2_decompress_rejected_ok_lib S hS hacc.2

end SafeCompCert.CsemDirect.FastLZ
