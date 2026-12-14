import SafeCompCert.CsemDirect.FastLZ.Perms
import SafeCompCert.CsemDirect.WP.Call
import SafeCompCert.Testing.FastLZSpec

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP

structure CompBufPre (m : Mem) (args : List Val)
    (x : Testing.FastLZSpec.CompressVarsC) : Prop where
  args_eq : args = [.Vptr x.bi x.oi, .Vint (Wrd.repr 32 x.input.length),
    .Vptr x.bo x.oo]
  input_in : NBytesIn m x.bi (Ptrofs.unsigned x.oi) x.input
  output_wr : WP.WritableBytes m x.bo (Ptrofs.unsigned x.oo) x.cap
  disjoint : DisjointRanges x.bi (Ptrofs.unsigned x.oi) x.input.length
    x.bo (Ptrofs.unsigned x.oo) x.cap
  cap_ge : x.input.length + x.input.length / 32 + 2 ≤ x.cap
  nowrap_in : Ptrofs.unsigned x.oi + x.input.length ≤ Ptrofs.maxUnsigned
  nowrap_out : Ptrofs.unsigned x.oo + x.cap ≤ Ptrofs.maxUnsigned
  len_pos : 1 ≤ x.input.length
  len_int : x.input.length + x.input.length / 32 + 2 ≤ 2147483647

theorem CompBufPre.len_le_int {m : Mem} {args : List Val}
    {x : Testing.FastLZSpec.CompressVarsC} (h : CompBufPre m args x) :
    x.input.length ≤ 2147483647 := by
  have h1 := h.len_int; omega

structure CompBufPost (out written : List Nat)
    (x : Testing.FastLZSpec.CompressVarsC) (m : Mem) (t : Trace)
    (v : Val) (m' : Mem) : Prop where
  trace : t = E0
  ret : v = .Vint (Wrd.repr 32 out.length)
  written_in : NBytesIn m' x.bo (Ptrofs.unsigned x.oo) written
  input_in : NBytesIn m' x.bi (Ptrofs.unsigned x.oi) x.input
  frame : Modifies (locRange x.bo (Ptrofs.unsigned x.oo)
    (Ptrofs.unsigned x.oo + written.length)) m m'
  perms : PermsKeptAll m m'
  output_wr : WP.WritableBytes m' x.bo (Ptrofs.unsigned x.oo) x.cap

structure CompZeroPre (_m : Mem) (args : List Val)
    (x : Testing.FastLZSpec.ZeroVarsC) : Prop where
  args_eq : args = [x.input, .Vint (Wrd.repr 32 x.length), x.output]
  length_int : Testing.FastLZSpec.IsIntC x.length
  length_zero : x.length = 0
  input_ptr : Testing.FastLZSpec.PointerArg x.input
  output_ptr : Testing.FastLZSpec.PointerArg x.output

structure ZeroPost (m : Mem) (t : Trace) (v : Val) (m' : Mem) : Prop where
  trace : t = E0
  ret : v = .Vint (Wrd.repr 32 0)
  frame : Modifies (fun _ _ => False) m m'

structure CompNegativePre (m : Mem) (args : List Val)
    (x : Testing.FastLZSpec.CompressNegativeVarsC) : Prop where
  args_eq : args = [x.input, .Vint (Wrd.repr 32 x.length), .Vptr x.bo x.oo]
  length_int : Testing.FastLZSpec.IsIntC x.length
  length_neg : x.length < 0
  input_ptr : Testing.FastLZSpec.PointerArg x.input
  output_wr : WP.WritableBytes m x.bo (Ptrofs.unsigned x.oo) 1

structure CompNegativePost (x : Testing.FastLZSpec.CompressNegativeVarsC)
    (m : Mem) (t : Trace) (v : Val) (m' : Mem) : Prop where
  trace : t = E0
  ret : v = .Vint (Wrd.repr 32 (x.length + 1))
  written_in : NBytesIn m' x.bo (Ptrofs.unsigned x.oo)
    [Testing.FastLZSpec.negativeHeader x.length]
  frame : Modifies (locRange x.bo (Ptrofs.unsigned x.oo)
    (Ptrofs.unsigned x.oo + 1)) m m'
  perms : PermsKeptAll m m'
  output_wr : WP.WritableBytes m' x.bo (Ptrofs.unsigned x.oo) 1

abbrev CompVars := Testing.FastLZSpec.CompressVarsC ⊕
  Testing.FastLZSpec.ZeroVarsC ⊕
  Testing.FastLZSpec.CompressNegativeVarsC

def CompPre (m : Mem) (args : List Val) (x : CompVars) : Prop :=
  match x with
  | .inl x => CompBufPre m args x
  | .inr (.inl x) => CompZeroPre m args x
  | .inr (.inr x) => CompNegativePre m args x

def CompPost (out written : List Nat → List Nat) (x : CompVars) (m : Mem)
    (t : Trace) (v : Val) (m' : Mem) : Prop :=
  match x with
  | .inl x => CompBufPost (out x.input) (written x.input) x m t v m'
  | .inr (.inl _) => ZeroPost m t v m'
  | .inr (.inr x) => CompNegativePost x m t v m'

def compress1Spec : WP.Spec where
  X := CompVars
  Pre := CompPre
  Post := fun x _ m t v m' =>
    CompPost SafeCompCert.FastLZRef.compress1
      SafeCompCert.FastLZRef.compress1Written x m t v m'

def compress2Spec : WP.Spec where
  X := CompVars
  Pre := CompPre
  Post := fun x _ m t v m' =>
    CompPost SafeCompCert.FastLZRef.compress2
      SafeCompCert.FastLZRef.compress2Written x m t v m'

end SafeCompCert.CsemDirect.FastLZ
