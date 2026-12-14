import SafeCompCert.CsemDirect.FastLZ.Comp1Body
import SafeCompCert.CsemDirect.FastLZ.Comp2Body
import SafeCompCert.CsemDirect.FastLZ.Conv
import SafeCompCert.CsemDirect.FastLZ.InternalWP
import SafeCompCert.CsemDirect.FastLZ.Lib
import SafeCompCert.CsemDirect.FastLZ.RefApi

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP

theorem internalCompress1_ok_clients (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    OkClients S fdC_fastlz1_compress internalCompress1Spec :=
  fun _ hacc _ => AnyClient.specOK_client fun m args x hp hf n =>
    wp_post_mono (fun _ _ _ h => compress1Post_trusted (args := args)
        (SafeCompCert.FastLZ.RefApi.compress1Written_eq_or x.input)
        (SafeCompCert.FastLZ.RefApi.compress1Written_length_le_add_two x.input) h)
      (fastlz1_compress_body S hS hacc.2 m args (.inl x)
        (compBufPre_of_compress hp) hf n)

theorem internalCompress2_ok_clients (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    OkClients S fdC_fastlz2_compress internalCompress2Spec :=
  fun _ hacc _ => AnyClient.specOK_client fun m args x hp hf n =>
    wp_post_mono (fun _ _ _ h => compress2Post_trusted (args := args)
        (SafeCompCert.FastLZ.RefApi.compress2Written_eq_or x.input)
        (SafeCompCert.FastLZ.RefApi.compress2Written_length_le_add_two x.input) h)
      (fastlz2_compress_body S hS hacc.2 m args (.inl x)
        (compBufPre_of_compress hp) hf n)

theorem internalCompress1Zero_ok_clients (S : ExtSpec)
    (hS : LocalStore.ExtHides S) :
    OkClients S fdC_fastlz1_compress internalCompressZeroSpec :=
  fun _ hacc _ => AnyClient.specOK_client fun m args x hp hf n =>
    wp_post_mono (fun _ _ _ h => zeroPost_trusted (args := args) (x := x) h)
      (fastlz1_compress_body S hS hacc.2 m args (.inr (.inl x))
        (compZeroPre_of_compress hp) hf n)

theorem internalCompress2Zero_ok_clients (S : ExtSpec)
    (hS : LocalStore.ExtHides S) :
    OkClients S fdC_fastlz2_compress internalCompressZeroSpec :=
  fun _ hacc _ => AnyClient.specOK_client fun m args x hp hf n =>
    wp_post_mono (fun _ _ _ h => zeroPost_trusted (args := args) (x := x) h)
      (fastlz2_compress_body S hS hacc.2 m args (.inr (.inl x))
        (compZeroPre_of_compress hp) hf n)

theorem internalCompress1Negative_ok_clients (S : ExtSpec)
    (hS : LocalStore.ExtHides S) :
    OkClients S fdC_fastlz1_compress internalCompressNegativeSpec :=
  fun _ hacc _ => AnyClient.specOK_client fun m args x hp hf n =>
    wp_post_mono (fun _ _ _ h => negativePost_trusted (args := args) h)
      (fastlz1_compress_body S hS hacc.2 m args (.inr (.inr x))
        (compNegativePre_of_compress hp) hf n)

theorem internalCompress2Negative_ok_clients (S : ExtSpec)
    (hS : LocalStore.ExtHides S) :
    OkClients S fdC_fastlz2_compress internalCompressNegativeSpec :=
  fun _ hacc _ => AnyClient.specOK_client fun m args x hp hf n =>
    wp_post_mono (fun _ _ _ h => negativePost_trusted (args := args) h)
      (fastlz2_compress_body S hS hacc.2 m args (.inr (.inr x))
        (compNegativePre_of_compress hp) hf n)

end SafeCompCert.CsemDirect.FastLZ
