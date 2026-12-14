import SafeCompCert.CsemDirect.FastLZ.Perms
import SafeCompCert.CsemDirect.WP.Call
import SafeCompCert.Testing.FastLZSpec

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP

structure DecPre (m : Mem) (args : List Val)
    (x : Testing.FastLZSpec.DecompressVarsC) : Prop where
  args_eq : args = [.Vptr x.bi x.oi, .Vint (Wrd.repr 32 x.input.length),
    .Vptr x.bo x.oo, .Vint (Wrd.repr 32 x.maxout)]
  input_in : NBytesIn m x.bi (Ptrofs.unsigned x.oi) x.input
  output_wr : WP.WritableBytes m x.bo (Ptrofs.unsigned x.oo) x.maxout
  disjoint : DisjointRanges x.bi (Ptrofs.unsigned x.oi) x.input.length
    x.bo (Ptrofs.unsigned x.oo) x.maxout
  nowrap_in : Ptrofs.unsigned x.oi + x.input.length ≤ Ptrofs.maxUnsigned
  nowrap_out : Ptrofs.unsigned x.oo + x.maxout ≤ Ptrofs.maxUnsigned
  len_ge : 2 ≤ x.input.length
  len_int : x.input.length ≤ 2147483647
  maxout_int : x.maxout ≤ 2147483647

structure DecPost (r : SafeCompCert.FastLZRef.DecodeResult)
    (x : Testing.FastLZSpec.DecompressVarsC) (m : Mem) (t : Trace)
    (v : Val) (m' : Mem) : Prop where
  trace : t = E0
  ret : v = .Vint (Wrd.repr 32 r.ret)
  written_in : NBytesIn m' x.bo (Ptrofs.unsigned x.oo) r.written
  input_in : NBytesIn m' x.bi (Ptrofs.unsigned x.oi) x.input
  frame : Modifies (locRange x.bo (Ptrofs.unsigned x.oo)
    (Ptrofs.unsigned x.oo + r.written.length)) m m'
  perms : PermsKeptAll m m'
  output_wr : WP.WritableBytes m' x.bo (Ptrofs.unsigned x.oo) x.maxout

def decompress1Spec : WP.Spec where
  X := Testing.FastLZSpec.DecompressVarsC
  Pre := DecPre
  Post := fun x _ m t v m' =>
    DecPost (SafeCompCert.FastLZRef.decompress1 x.input x.maxout) x m t v m'

def decompress2Spec : WP.Spec where
  X := Testing.FastLZSpec.DecompressVarsC
  Pre := DecPre
  Post := fun x _ m t v m' =>
    DecPost (SafeCompCert.FastLZRef.decompress2 x.input x.maxout) x m t v m'

end SafeCompCert.CsemDirect.FastLZ
