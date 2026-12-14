import SafeCompCert.CsemDirect.FastLZ.Perms
import SafeCompCert.CsemDirect.FastLZ.PtrOps
import SafeCompCert.CsemDirect.WP.Call
import SafeCompCert.Testing.FastLZRef

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP

structure CopyMatchVars where
  b : Block
  o : Ptrofs
  out : List Nat
  src : Nat
  count : Nat
  cap : Nat

structure CopyMatchPre (m : Mem) (args : List Val) (x : CopyMatchVars) : Prop where
  args_eq : args = [ptrAt x.b x.o x.out.length, ptrAt x.b x.o x.src,
    .Vint (Wrd.repr 32 x.count)]

  out_in : NBytesIn m x.b (Ptrofs.unsigned x.o) x.out

  output_wr : WP.WritableBytes m x.b (Ptrofs.unsigned x.o) x.cap

  src_lt : x.src < x.out.length
  count_lt : x.count < 4294967296

  fit : x.out.length + x.count ≤ x.cap
  nowrap_out : Ptrofs.unsigned x.o + x.cap ≤ Ptrofs.maxUnsigned

structure CopyMatchPost (x : CopyMatchVars) (m : Mem) (t : Trace) (v : Val)
    (m' : Mem) : Prop where
  trace : t = E0
  ret : v = .Vundef
  out_in : NBytesIn m' x.b (Ptrofs.unsigned x.o)
    (SafeCompCert.FastLZRef.copyMatch x.out x.src x.count)
  output_wr : WP.WritableBytes m' x.b (Ptrofs.unsigned x.o) x.cap
  frame : Modifies (locRange x.b (Ptrofs.unsigned x.o + x.out.length)
    (Ptrofs.unsigned x.o + x.out.length + x.count)) m m'
  perms : PermsKeptAll m m'

def memmoveSpec : WP.Spec where
  X := CopyMatchVars
  Pre := CopyMatchPre
  Post := fun x _ m t v m' => CopyMatchPost x m t v m'

theorem CopyMatchPre.src_add_count_lt {m : Mem} {args : List Val}
    {x : CopyMatchVars} (h : CopyMatchPre m args x) : x.src + x.count < x.cap := by
  have h1 := h.src_lt; have h2 := h.fit; omega

structure LiteralCopyVars where
  bi : Block
  oi : Ptrofs
  bo : Block
  oo : Ptrofs
  src : List Nat
  pre : List Nat
  i : Nat
  count : Nat
  cap : Nat

structure LiteralCopyPre (m : Mem) (args : List Val) (x : LiteralCopyVars) : Prop where
  args_eq : args = [ptrAt x.bo x.oo x.pre.length, ptrAt x.bi x.oi x.i,
    .Vint (Wrd.repr 32 x.count)]
  src_in : NBytesIn m x.bi (Ptrofs.unsigned x.oi + x.i) x.src
  src_length : x.src.length = x.count
  pre_in : NBytesIn m x.bo (Ptrofs.unsigned x.oo) x.pre
  output_wr : WP.WritableBytes m x.bo (Ptrofs.unsigned x.oo) x.cap
  disjoint : DisjointRanges x.bi (Ptrofs.unsigned x.oi + x.i) x.count
    x.bo (Ptrofs.unsigned x.oo + x.pre.length) x.count
  count_pos : 1 ≤ x.count
  count_lt : x.count < 4294967296

  fit : x.pre.length + x.count ≤ x.cap
  nowrap_src : Ptrofs.unsigned x.oi + (x.i + x.count) ≤ Ptrofs.maxUnsigned
  nowrap_out : Ptrofs.unsigned x.oo + x.cap ≤ Ptrofs.maxUnsigned

structure LiteralCopyPost (x : LiteralCopyVars) (m : Mem) (t : Trace) (v : Val)
    (m' : Mem) : Prop where
  trace : t = E0
  ret : v = .Vundef
  out_in : NBytesIn m' x.bo (Ptrofs.unsigned x.oo) (x.pre ++ x.src)
  output_wr : WP.WritableBytes m' x.bo (Ptrofs.unsigned x.oo) x.cap
  frame : Modifies (locRange x.bo (Ptrofs.unsigned x.oo + x.pre.length)
    (Ptrofs.unsigned x.oo + x.pre.length + x.count)) m m'
  perms : PermsKeptAll m m'

def memcpySpec : WP.Spec where
  X := LiteralCopyVars
  Pre := LiteralCopyPre
  Post := fun x _ m t v m' => LiteralCopyPost x m t v m'

end SafeCompCert.CsemDirect.FastLZ
