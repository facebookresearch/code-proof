import SafeCompCert.CsemDirect.WP.Call
import SafeCompCert.Testing.FastLZInternalSpec

namespace SafeCompCert.CsemDirect.FastLZ

def internalCompress1Spec : WP.Spec where
  X := Testing.FastLZSpec.CompressVarsC
  Pre := Testing.FastLZSpec.CompressPreC
  Post := Testing.FastLZSpec.Compress1PostC

def internalCompress2Spec : WP.Spec where
  X := Testing.FastLZSpec.CompressVarsC
  Pre := Testing.FastLZSpec.CompressPreC
  Post := Testing.FastLZSpec.Compress2PostC

def internalCompressZeroSpec : WP.Spec where
  X := Testing.FastLZSpec.ZeroVarsC
  Pre := Testing.FastLZSpec.CompressZeroPreC
  Post := Testing.FastLZSpec.ReturnZeroPostC

def internalCompressNegativeSpec : WP.Spec where
  X := Testing.FastLZSpec.CompressNegativeVarsC
  Pre := Testing.FastLZSpec.CompressNegativePreC
  Post := Testing.FastLZSpec.CompressNegativePostC

def internalDecompress1Spec : WP.Spec where
  X := Testing.FastLZSpec.DecompressVarsC
  Pre := Testing.FastLZSpec.DecompressPreC
  Post := Testing.FastLZSpec.Decompress1PostC

def internalDecompress2Spec : WP.Spec where
  X := Testing.FastLZSpec.DecompressVarsC
  Pre := Testing.FastLZSpec.DecompressPreC
  Post := Testing.FastLZSpec.Decompress2PostC

def internalDecompressRejectedSpec : WP.Spec where
  X := Testing.FastLZSpec.DecompressRejectedVarsC
  Pre := Testing.FastLZSpec.DecompressRejectedPreC
  Post := Testing.FastLZSpec.ReturnZeroPostC

end SafeCompCert.CsemDirect.FastLZ
