import SafeCompCert.CsemDirect.FastLZ.Comp1Body
import SafeCompCert.CsemDirect.FastLZ.Comp2Body
import SafeCompCert.CsemDirect.FastLZ.Lib
import SafeCompCert.CsemDirect.FastLZ.WrapCompress
import SafeCompCert.CsemDirect.FastLZ.WrapLevel
import SafeCompCert.CsemDirect.FastLZ.WrapLevelNonPos

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert

theorem fastlz1_compress_ok_clients (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    OkClients S fdC_fastlz1_compress compress1Spec :=
  fun _ hacc _ => fastlz1_compress_ok_lib S hS hacc.2

theorem fastlz2_compress_ok_clients (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    OkClients S fdC_fastlz2_compress compress2Spec :=
  fun _ hacc _ => fastlz2_compress_ok_lib S hS hacc.2

theorem compressLevel1_ok_clients (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    OkClients S fdC_fastlz_compress_level wrapCompressLevel1Spec :=
  fun q hacc hc => fastlz_compress_level1_ok_lib S hS hacc.2
    (callee_fastlz1_compress hc) (fastlz1_compress_ok_clients S hS q hacc hc)

theorem compressLevel2_ok_clients (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    OkClients S fdC_fastlz_compress_level wrapCompressLevel2Spec :=
  fun q hacc hc => fastlz_compress_level2_ok_lib S hS hacc.2
    (callee_fastlz2_compress hc) (fastlz2_compress_ok_clients S hS q hacc hc)

theorem compress_ok_clients (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    OkClients S fdC_fastlz_compress wrapCompressSpec :=
  fun q hacc hc => fastlz_compress_ok_lib S hS hacc.2
    (callee_fastlz1_compress hc) (callee_fastlz2_compress hc)
    (fastlz1_compress_ok_clients S hS q hacc hc)
    (fastlz2_compress_ok_clients S hS q hacc hc)

theorem invalidLevel_ok_clients (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    OkClients S fdC_fastlz_compress_level wrapInvalidLevelSpec :=
  fun _ hacc _ => fastlz_compress_level_invalid_ok_lib S hS hacc.2

theorem compressLevel1Zero_ok_clients (S : ExtSpec)
    (hS : LocalStore.ExtHides S) :
    OkClients S fdC_fastlz_compress_level wrapCompressLevel1ZeroSpec :=
  fun q hacc hc => fastlz_compress_level1_zero_ok_lib S hS hacc.2
    (callee_fastlz1_compress hc) (fastlz1_compress_ok_clients S hS q hacc hc)

theorem compressLevel2Zero_ok_clients (S : ExtSpec)
    (hS : LocalStore.ExtHides S) :
    OkClients S fdC_fastlz_compress_level wrapCompressLevel2ZeroSpec :=
  fun q hacc hc => fastlz_compress_level2_zero_ok_lib S hS hacc.2
    (callee_fastlz2_compress hc) (fastlz2_compress_ok_clients S hS q hacc hc)

theorem compressZero_ok_clients (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    OkClients S fdC_fastlz_compress wrapCompressZeroSpec :=
  fun q hacc hc => fastlz_compress_zero_ok_lib S hS hacc.2
    (callee_fastlz1_compress hc) (fastlz1_compress_ok_clients S hS q hacc hc)

theorem compressLevel1Negative_ok_clients (S : ExtSpec)
    (hS : LocalStore.ExtHides S) :
    OkClients S fdC_fastlz_compress_level wrapCompressLevel1NegativeSpec :=
  fun q hacc hc => fastlz_compress_level1_negative_ok_lib S hS hacc.2
    (callee_fastlz1_compress hc) (fastlz1_compress_ok_clients S hS q hacc hc)

theorem compressLevel2Negative_ok_clients (S : ExtSpec)
    (hS : LocalStore.ExtHides S) :
    OkClients S fdC_fastlz_compress_level wrapCompressLevel2NegativeSpec :=
  fun q hacc hc => fastlz_compress_level2_negative_ok_lib S hS hacc.2
    (callee_fastlz2_compress hc) (fastlz2_compress_ok_clients S hS q hacc hc)

theorem compressNegative_ok_clients (S : ExtSpec)
    (hS : LocalStore.ExtHides S) :
    OkClients S fdC_fastlz_compress wrapCompressNegativeSpec :=
  fun q hacc hc => fastlz_compress_negative_ok_lib S hS hacc.2
    (callee_fastlz1_compress hc) (fastlz1_compress_ok_clients S hS q hacc hc)

end SafeCompCert.CsemDirect.FastLZ
