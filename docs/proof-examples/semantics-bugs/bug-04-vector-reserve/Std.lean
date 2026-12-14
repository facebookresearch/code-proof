import Core.Env
import Cxx.Lib.Text

/-!
# Library models admitted by the slice

Unless marked as a contract, each model matches the pinned
libstdc++ and is checked differentially (`conformance/`). For a
mutating operation the old container value comes first and the
new value is returned, while the interpreter writes it back
(`Stmt.mutate`, value semantics A9). Where the standard leaves
a precondition undefined the outcome is `ub`; documented
exceptions are `exn`, while `abort` and `exit` are `fault`.
-/

namespace CxxLib
open Cxx

def u64 (n : Nat) : Val := .int .u64 n

def stuck {α} (f : String) (args : List Val) : M α :=
  throw (.stuck s!"{f}: unexpected arguments {repr args}")

/-- Library operations that insert elements take their argument as a
forwarding reference (`U&&`) or by `const T&`, construct a `T`
from it and convert inside the library; hence the caller's AST
may carry no conversion (the family of DIVERGENCES #1–#6). A
value as an element of type `t` is an integer converted to the
kind of `t`, a `bool` to an integer kind as 0 or 1 and an integer
to `bool` as non-zero. Converting here is what the library does,
and is the identity when the caller already converted. -/
def coerce (t : Ty) (v : Val) : Val :=
  match t, v with
  | .int k, .int _ z => .int k (convert k z)
  | .int k, .bool b => .int k (if b then 1 else 0)
  | .bool, .int _ z => .bool (z != 0)
  | _, _ => v

/-- The `std::vector` model. -/
def vector (f : String) (args : List Val) : M Val :=
  match f, args with
  | "size", [.seq _ vs] => pure (u64 vs.length)
  | "empty", [.seq _ vs] => pure (.bool vs.isEmpty)
  | "push_back", [.seq t vs, v] => pure (.seq t (vs ++ [coerce t v]))
  | "emplace_back", [.seq t vs, v] => pure (.seq t (vs ++ [coerce t v]))
  | "pop_back", [.seq t vs] =>
      if vs.isEmpty then throw (.ub "pop_back on an empty vector") else pure (.seq t vs.dropLast)
  | "clear", [.seq t _] => pure (.seq t [])
  | "append", [.seq t vs, .seq _ ws] => pure (.seq t (vs ++ ws.map (coerce t)))
  | "reserve", [s@(.seq _ _), _] => pure s
  -- Building `vector(n, v)` out of an empty vector of its type.
  | "replicate", [.seq t _, .int _ n, v] => pure (.seq t (List.replicate n.toNat (coerce t v)))
  | "back", [.seq _ vs] =>
      match vs.getLast? with
      | some v => pure v
      | none => throw (.ub "back on an empty vector")
  | "front", [.seq _ vs] =>
      match vs.head? with
      | some v => pure v
      | none => throw (.ub "front on an empty vector")
  | "at", [.seq _ vs, .int _ i] =>
      if 0 ≤ i ∧ i.toNat < vs.length then pure (vs.getD i.toNat .unit)
      else throw (.exn "std::out_of_range")
  | _, _ => stuck s!"std::vector::{f}" args

/-- The caller may pass any integer kind and value (promoting `char`
to `int`, with overload resolution converting back); reduction
modulo 256 is what `[conv.integral]` gives, also for negative
`signed char` values. A character argument is read as the byte
it denotes ([string.append], [string.op.plus]: `charT` is one
byte of a `basic_string<char>`). -/
def byteOf (_ : IntKind) (z : Int) : UInt8 :=
  UInt8.ofNat (convert .u8 z).toNat

/-- The libstdc++ `std::string` model. -/
def string (f : String) (args : List Val) : M Val :=
  match f, args with
  | "size", [.bytes bs] | "length", [.bytes bs] => pure (u64 bs.length)
  | "empty", [.bytes bs] => pure (.bool bs.isEmpty)
  | "substr", [.bytes bs, .int _ pos, .int _ n] =>
      if pos.toNat > bs.length then throw (.exn "std::out_of_range")
      else pure (.bytes ((bs.drop pos.toNat).take n.toNat))
  | "substr", [.bytes bs, .int _ pos] =>
      if pos.toNat > bs.length then throw (.exn "std::out_of_range")
      else pure (.bytes (bs.drop pos.toNat))
  | "operator[]", [.bytes bs, .int _ i] =>
      -- The terminating `'\0'` is what `s[s.size()]` denotes
      -- ([string.access]).
      if i.toNat < bs.length then pure (.int .i8 (convert .i8 (bs.getD i.toNat 0).toNat))
      else if i.toNat = bs.length then pure (.int .i8 0)
      else throw (.ub "string index out of range")
  | "operator+", [.bytes a, .bytes b] => pure (.bytes (a ++ b))
  -- `s + c` adds one character at the end and `c + s` prepends
  -- one ([string.op.plus]).
  | "operator+", [.bytes a, .int k z] => pure (.bytes (a ++ [byteOf k z]))
  | "operator+", [.int k z, .bytes b] => pure (.bytes ([byteOf k z] ++ b))
  | "append", [.bytes a, .bytes b] => pure (.bytes (a ++ b))
  -- `append(n, c)` adds `n` copies of `c` ([string.append]).
  | "append", [.bytes a, .int _ n, .int k z] =>
      pure (.bytes (a ++ List.replicate n.toNat (byteOf k z)))
  -- The substring of `str` from `pos` of length `n` is what
  -- `append(str, pos, n)` appends ([string.append]): `out_of_range`
  -- when `pos > str.size()`, as for `substr`, with `n` clamped and
  -- `npos` taking the rest.
  | "append", [.bytes a, .bytes b, .int _ pos, .int _ n] =>
      if pos.toNat > b.length then throw (.exn "std::out_of_range")
      else pure (.bytes (a ++ (b.drop pos.toNat).take n.toNat))
  | "append", [.bytes a, .bytes b, .int _ pos] =>
      if pos.toNat > b.length then throw (.exn "std::out_of_range")
      else pure (.bytes (a ++ b.drop pos.toNat))
  -- With three arguments the call is indistinguishable from
  -- `append(str, pos)` once evaluated, so it is emitted under a
  -- distinct name. `append(s, n)` appends the first `n` bytes of the
  -- NUL-terminated string `s` points to ([string.append]): the
  -- frontend passes its bytes up to the first NUL, as
  -- `basic_string(const char*)` does.
  | "append_cstr", [.bytes a, .bytes b, .int _ n] =>
      pure (.bytes (a ++ b.take n.toNat))
  | "clear", [.bytes _] => pure (.bytes [])
  | _, _ => stuck s!"std::string::{f}" args

/-- These are the `std::optional` and `folly::Optional` models:
`value()` throws `std::bad_optional_access` or
`folly::OptionalEmptyException` respectively. -/
def optional (folly : Bool) (f : String) (args : List Val) : M Val :=
  match f, args with
  | "has_value", [.opt _ o] | "hasValue", [.opt _ o] | "operator bool", [.opt _ o] =>
      pure (.bool o.isSome)
  | "value", [.opt _ (some v)] => pure v
  | "value", [.opt _ none] =>
      throw (.exn (if folly then "folly::OptionalEmptyException" else "std::bad_optional_access"))
  | "operator*", [.opt _ (some v)] => pure v
  | "operator*", [.opt _ none] => throw (.ub "dereferencing an empty optional")
  -- Since the conversion happens inside the library, it is not in
  -- the caller's AST: `value_or(U&& d)` returns `static_cast<T>(d)`
  -- ([optional.observe]).
  | "value_or", [.opt t o, d] =>
      match o, t, d with
      | some v, _, _ => pure v
      | none, _, _ => pure (coerce t d)
  | "reset", [.opt t _] => pure (.opt t none)
  | "emplace", [.opt t _, v] => pure (.opt t (some (coerce t v)))
  | _, _ => stuck s!"optional::{f}" args

/-- The frontend supplies the mutators' extra argument: the value
for `operator=` and `emplace`, the field type's default value
for `reset` and `ensure`. This is Thrift's `optional_field_ref`
(`thrift/lib/cpp2/FieldRef.h`), where `value()` and `*` throw
`bad_field_access` when unset. -/
def thriftOptional (f : String) (args : List Val) : M Val :=
  match f, args with
  | "has_value", [.tfield _ b _] | "operator bool", [.tfield _ b _] => pure (.bool b)
  | "value", [.tfield _ true v] | "operator*", [.tfield _ true v] => pure v
  | "value", [.tfield _ false _] | "operator*", [.tfield _ false _] =>
      throw (.exn "apache::thrift::bad_field_access")
  | "value_unchecked", [.tfield _ _ v] => pure v
  | "value_or", [.tfield t b v, d] => pure (if b then v else coerce t d)
  | "to_optional", [.tfield t b v] => pure (.opt t (if b then some v else none))
  | "operator=", [.tfield t _ _, x] => pure (.tfield t true (coerce t x))
  | "emplace", [.tfield t _ _, x] => pure (.tfield t true (coerce t x))
  | "reset", [.tfield t _ _, d] => pure (.tfield t false d)
  | "ensure", [.tfield t b v, d] => pure (if b then .tfield t b v else .tfield t true d)
  | _, _ => stuck s!"apache::thrift::optional_field_ref::{f}" args

/-- For `folly::tryTo`'s `Expected<T,
ConversionCode>`, whose error the slice never reads, the shape
is an optional. Otherwise `folly::Expected<T, E>` is the record
`folly::Expected [optional T,
optional E]` with exactly one side engaged. On an error,
`value()`, `operator*` (and `operator->`, `&value()`) throw
`folly::BadExpectedAccess`, as does `error()` on a value
(`requireValue`, `requireError` in folly/Expected.h). -/
def expected (f : String) (args : List Val) : M Val :=
  match f, args with
  | "hasValue", [.opt _ o] | "operator bool", [.opt _ o] => pure (.bool o.isSome)
  | "hasError", [.opt _ o] => pure (.bool o.isNone)
  | "value", [.opt _ (some v)] | "operator*", [.opt _ (some v)] => pure v
  | "value", [.opt _ none] | "operator*", [.opt _ none] => throw (.exn "folly::BadExpectedAccess")
  | "hasValue", [.record "folly::Expected" [.opt _ v, _]]
  | "operator bool", [.record "folly::Expected" [.opt _ v, _]] => pure (.bool v.isSome)
  | "hasError", [.record "folly::Expected" [_, .opt _ e]] => pure (.bool e.isSome)
  | "value", [.record "folly::Expected" [.opt _ (some v), _]]
  | "operator*", [.record "folly::Expected" [.opt _ (some v), _]] => pure v
  | "value", [.record "folly::Expected" [.opt _ none, _]]
  | "operator*", [.record "folly::Expected" [.opt _ none, _]] => throw (.exn "folly::BadExpectedAccess")
  | "error", [.record "folly::Expected" [_, .opt _ (some e)]] => pure e
  | "error", [.record "folly::Expected" [_, .opt _ none]] => throw (.exn "folly::BadExpectedAccess")
  | _, _ => stuck s!"folly::Expected::{f}" args

/-- The slice never makes an empty `Try`, on which `value()` and
`operator*` would throw `UsingUninitializedTry`. `folly::Try<T>`
as produced by `co_await co_awaitTry(task)` (the frontend's
`try_decl`) is the record `folly::Try [optional T, optional bytes]`
with exactly one side engaged, the bytes holding the captured
exception's type tag (`Abrupt.exn`); on an exception `value()`
and `operator*` rethrow it with the same tag
(`Try::throwUnlessValue` in folly/Try.h). -/
def tryModel (f : String) (args : List Val) : M Val :=
  match f, args with
  | "hasValue", [.record "folly::Try" [.opt _ v, _]] => pure (.bool v.isSome)
  | "hasException", [.record "folly::Try" [_, .opt _ e]] => pure (.bool e.isSome)
  | "value", [.record "folly::Try" [.opt _ (some v), _]]
  | "operator*", [.record "folly::Try" [.opt _ (some v), _]] => pure v
  | "value", [.record "folly::Try" [.opt _ none, .opt _ (some (.bytes tag))]]
  | "operator*", [.record "folly::Try" [.opt _ none, .opt _ (some (.bytes tag))]] =>
      throw (.exn (String.fromUTF8! (ByteArray.mk tag.toArray)))
  | _, _ => stuck s!"folly::Try::{f}" args

/-- An insert of an existing key is a no-op, while initializer-list
construction of a set or map inserts in order: keep the first
entry for each key. -/
def dedupKeys (es : List (Val × Val)) : List (Val × Val) :=
  es.foldl (fun acc e => if acc.any (·.1 == e.1) then acc else acc ++ [e]) []

def pairOf : Val → Option (Val × Val)
  | .record _ [k, v] => some (k, v)
  | _ => none

/-- Kept out of `assoc`, whose equation lemmas proofs unfold, is
map element access: the frontend's iterator idiom read as the
optional element (`find_value`, i.e. `m.find(k)`), `at`, and a
frontend-supplied default element inserted when absent with
`r = v` replacing it (`ensure` / `assign`, for `auto& r = m[k]`). -/
def mapAccess (cls : String) (f : String) (args : List Val) : M Val :=
  match f, args with
  | "find_value", [.umap _ vt es, k] | "find_value", [.omap _ vt es, k] =>
      pure (.opt vt ((es.find? (·.1 == k)).map (·.2)))
  | "at", [.umap _ _ es, k] | "at", [.omap _ _ es, k] =>
      match es.find? (·.1 == k) with
      | some (_, v) => pure v
      | none => throw (.exn "std::out_of_range")
  | "ensure", [.umap kt vt es, k, d] =>
      let k := coerce kt k
      pure (.umap kt vt (if es.any (·.1 == k) then es else es ++ [(k, coerce vt d)]))
  | "ensure", [.omap kt vt es, k, d] =>
      let k := coerce kt k
      pure (.omap kt vt (if es.any (·.1 == k) then es else insertByKey (k, coerce vt d) es))
  | "assign", [.umap kt vt es, k, v] =>
      let k := coerce kt k
      pure (.umap kt vt (if es.any (·.1 == k) then es.map (fun e => if e.1 == k then (k, coerce vt v) else e)
        else es ++ [(k, coerce vt v)]))
  | "assign", [.omap kt vt es, k, v] =>
      let k := coerce kt k
      pure (.omap kt vt (if es.any (·.1 == k) then es.map (fun e => if e.1 == k then (k, coerce vt v) else e)
        else insertByKey (k, coerce vt v) es))
  | _, _ => stuck s!"{cls}::{f}" args
where
  insertByKey (e : Val × Val) : List (Val × Val) → List (Val × Val)
    | [] => [e]
    | x :: xs => if Val.cmp e.1 x.1 == some .lt then e :: x :: xs else x :: insertByKey e xs

/-- From an initializer list come sets and maps
(`std::unordered_set{...}`, `std::map{{k, v}, ...}`,
`F14FastMap{...}`), with `size`, `empty`, `count`, `contains`
and `insert` on them. A `std::map` is kept sorted by key
(`Val.cmp`); an unordered container stays in insertion order,
which is not observable (A11). -/
def assoc (cls : String) (f : String) (args : List Val) : M Val :=
  match cls, f, args with
  | "std::unordered_set", "init", [.uset t _, .seq _ es] =>
      pure (.uset t ((dedupKeys (es.map (coerce t ·, Val.unit))).map (·.1)))
  | "std::map", "init", [.omap kt vt _, .seq _ es] =>
      match es.mapM pairOf with
      | some ps => pure (.omap kt vt ((dedupKeys (ps.map fun (k, v) => (coerce kt k, coerce vt v))).foldr insertByKey []))
      | none => stuck "std::map init" args
  | "folly::F14FastMap", "init", [.umap kt vt _, .seq _ es] =>
      match es.mapM pairOf with
      | some ps => pure (.umap kt vt (dedupKeys (ps.map fun (k, v) => (coerce kt k, coerce vt v))))
      | none => stuck "F14FastMap init" args
  | _, "size", [.uset _ es] => pure (u64 es.length)
  | _, "size", [.omap _ _ es] | _, "size", [.umap _ _ es] => pure (u64 es.length)
  | _, "empty", [.uset _ es] => pure (.bool es.isEmpty)
  | _, "empty", [.omap _ _ es] | _, "empty", [.umap _ _ es] => pure (.bool es.isEmpty)
  | _, "count", [.uset _ es, k] => pure (u64 (if es.any (· == k) then 1 else 0))
  | _, "count", [.omap _ _ es, k] | _, "count", [.umap _ _ es, k] =>
      pure (u64 (if es.any (·.1 == k) then 1 else 0))
  | _, "insert", [.uset t es, k] =>
      let k := coerce t k
      pure (.uset t (if es.any (· == k) then es else es ++ [k]))
  -- Using the translated operator, the frontend's expansion of
  -- `insert` checked that no element equals the key (A10, owner's
  -- option (a)): append such a key under the key type's `operator==`.
  | _, "insert_new", [.uset t es, k] => pure (.uset t (es ++ [coerce t k]))
  | _, "erase", [.uset t es, k] => pure (.uset t (es.filter fun e => !(e == coerce t k)))
  | _, "clear", [.uset t _] => pure (.uset t [])
  | _, "erase", [.omap kt vt es, k] => pure (.omap kt vt (es.filter fun e => !(e.1 == coerce kt k)))
  | _, "clear", [.omap kt vt _] => pure (.omap kt vt [])
  | _, _, _ => mapAccess cls f args
where
  insertByKey (e : Val × Val) : List (Val × Val) → List (Val × Val)
    | [] => [e]
    | x :: xs => if Val.cmp e.1 x.1 == some .lt then e :: x :: xs else x :: insertByKey e xs

/-- Place `x` in the sorted list `xs` so that every element not
greater than `x` comes before it. -/
def insertSorted (x : Val) : List Val → List Val
  | [] => [x]
  | y :: ys => if Val.cmp x y == some .lt then x :: y :: ys else y :: insertSorted x ys

/-- Form runs of equivalent elements from a sorted list. -/
def runs : List Val → List (List Val)
  | [] => []
  | x :: xs =>
      match runs xs with
      | (y :: ys) :: rs => if Val.cmp x y == some .eq then (x :: y :: ys) :: rs else [x] :: (y :: ys) :: rs
      | rs => [x] :: rs

/-- By its contract ([alg.sort]), `std::sort(first, last)` with
`operator<` yields some sorted permutation of the input. Within
each run of equivalent elements the oracle picks the order, so
every sorted permutation is possible and nothing else is. A total
order on the elements is required (`Val.cmp` defined on every
pair); otherwise stuck. -/
def sort (fuel : Nat) (vs : List Val) : M (List Val) := do
  for a in vs do
    for b in vs do
      if Val.cmp a b == none then throw (.stuck "std::sort on incomparable elements")
  let sorted := vs.foldr insertSorted []
  let mut out := []
  for r in runs sorted do
    out := out ++ (← permute fuel r)
  pure out

/-- On integers: `std::min`, `std::max` and `std::abs`. -/
def algorithm (f : String) (args : List Val) : M Val :=
  match f, args with
  | "min", [a@(.int k x), b@(.int k' y)] =>
      if k = k' then pure (if y < x then b else a) else stuck "std::min" args
  | "max", [a@(.int k x), b@(.int k' y)] =>
      if k = k' then pure (if x < y then b else a) else stuck "std::max" args
  | "abs", [.int k x] =>
      match negate k x with
      | some nx => pure (.int k (if x < 0 then nx else x))
      | none => throw (.ub "std::abs of the minimum value")
  | _, _ => stuck s!"std::{f}" args

/-- So that proofs can evaluate a library call's dispatch,
`f.splitOn "::"` is done by structural recursion (`String.splitOn`
is well-founded recursion, which the kernel does not unfold).
Agreement on every key is tested by `check.sh`. -/
def splitName (f : String) : List String := (go f.toList []).map String.ofList
where
  go : List Char → List Char → List (List Char)
    | [], acc => [acc.reverse]
    | ':' :: ':' :: cs, acc => acc.reverse :: go cs []
    | c :: cs, acc => go cs (c :: acc)

mutual
/-- Outermost first come the closure values in a value
(`.record "$closure" [key, captures...]`, the lifted lambdas a
translation hands on); a closure's own code is the only thing
that reaches its captures, so captures are not searched. -/
def closuresIn : Val → List Val
  | .record "$closure" fs => [.record "$closure" fs]
  | .record _ fs => closuresInList fs
  | .seq _ vs => closuresInList vs
  | .opt _ (some v) => closuresIn v
  | .omap _ _ es => closuresInPairs es
  | .umap _ _ es => closuresInPairs es
  | .uset _ es => closuresInList es
  | .tfield _ _ v => closuresIn v
  | _ => []
def closuresInList : List Val → List Val
  | [] => []
  | v :: vs => closuresIn v ++ closuresInList vs
def closuresInPairs : List (Val × Val) → List Val
  | [] => []
  | (k, v) :: es => closuresIn k ++ closuresIn v ++ closuresInPairs es
end

/-- The closures the environment holds (`St.held`) serve a
translation of a program handing closures to the environment
(the frontend's `callbacks`): `$held::push` adds, at the call,
the closures in an environment call's arguments; `$held::next`
picks the next closure to run, or none: a nondeterministic
choice among the held ones and stopping (stopping is choice 0,
and with nothing held no choice is made); `$held::set` replaces
the closure at an index (after a run that may move from its
captures, by its captures' new values). -/
def held (f : String) (args : List Val) : M Val :=
  match f, args with
  | "push", vs => do
      modify fun s => { s with held := s.held ++ closuresInList vs }
      pure .unit
  | "next", [] => do
      let hs := (← get).held
      if hs.isEmpty then pure (.opt (.record "$pick") none)
      else
        let i ← choose (hs.length + 1)
        match i, hs[i - 1]? with
        | 0, _ | _, none => pure (.opt (.record "$pick") none)
        | i + 1, some c => pure (.opt (.record "$pick") (some (.record "$pick" [u64 i, c])))
  | "set", [.int _ i, c] => do
      modify fun s => { s with held := s.held.set i.toNat c }
      pure .unit
  | _, _ => stuck s!"$held::{f}" args

/-- Calls `env::NAME` go to `env`, an environment contract's
behaviour (`slice.json` `environment`) made by `callEnv`:
tests supply one while theorems quantify over `env`. The
closures the environment holds (`held`) are part of its state
too; everything else goes to `base`. Keys split structurally (`splitName`), so
proofs can tell an environment call from a library call. -/
def withEnv (env : Env) (base : Lib) : Lib := fun f args =>
  match splitName f with
  | "env" :: rest => callEnv env ("::".intercalate rest) args
  | ["$held", m] => held m args
  | _ => base f args

/-- Over one integer type, range-v3's
`views::iota(a, b) | to<std::vector>` is the vector
`a, a + 1, …, b - 1`. `RANGES_EXPECT(from_ <= to_)`
(`__builtin_unreachable()` under `NDEBUG`) is the `iota_view`
precondition broken by `a > b`. -/
def iotaToVector (args : List Val) : M Val :=
  match args with
  | [.int k a, .int k' b] =>
      if k ≠ k' then stuck "ranges::iota_to_vector" args
      else if a ≤ b then pure (.seq (.int k) ((List.range (b - a).toNat).map fun (i : Nat) => Val.int k (a + i)))
      else throw (.ub "iota_view with from > to")
  | _ => stuck "ranges::iota_to_vector" args

/-- The environment's object is what the frontend passes on as the
handle itself: receiver of a member call or member read through
`h`, or the `*h` argument bound to a reference — that is `h->`
and `*h` on a handle `h` (`.record "$ptr" [id]`, S3). The
behaviour through the null handle (`id` 0) is undefined:
indirection through a null pointer ([expr.unary.op]), with
`operator->` and `operator*` of an empty `std::shared_ptr`
requiring `get() !=
nullptr` ([util.smartptr.shared.obs]). Any other value passes
unchanged: a handle is whatever the environment's model made
it. -/
def derefHandle (args : List Val) : M Val :=
  match args with
  | [.record "$ptr" [.int .u64 0]] => throw (.ub "indirection through a null handle")
  | [h] => pure h
  | _ => stuck "$ptr::deref" args

/-- Returned normally, `std::make_shared<T>` of an environment
class `T` is a new object's handle, never null
([util.smartptr.shared.create]): both failed allocation and an
environment model answering with the null handle throw
`std::bad_alloc`, while a value that is not a handle is
ill-typed. -/
def newHandle (args : List Val) : M Val :=
  match args with
  | [.record "$ptr" [.int .u64 0]] => throw (.exn "std::bad_alloc")
  | [.record "$ptr" [.int .u64 i]] => pure (.record "$ptr" [.int .u64 i])
  | _ => stuck "$ptr::new" args

/-- The library table is keyed the way the frontend emits calls. -/
def stdLib : Lib := fun f args =>
  match splitName f with
  | ["std", "vector", m] => vector m args
  | ["std", "string", m] => string m args
  | ["std", "string_view", m] => string m args
  | ["std", "unordered_set", m] => assoc "std::unordered_set" m args
  | ["std", "map", m] => assoc "std::map" m args
  | ["folly", "F14FastMap", m] => assoc "folly::F14FastMap" m args
  | ["folly", "StringPiece", m] => string m args
  | ["folly", "ByteRange", m] => string m args
  | ["rocksdb", "Slice", m] => string m args
  | ["folly", "Expected", m] => expected m args
  | ["folly", "Try", m] => tryModel m args
  | ["fmt", "format"] => text f args
  | ["folly", m] => if m.startsWith "tryTo<" || m.startsWith "to<" then text f args else stuck f args
  | ["std", "optional", m] => optional false m args
  | ["folly", "Optional", m] => optional true m args
  | ["apache", "thrift", "optional_field_ref", m] => thriftOptional m args
  | ["std", "sort"] =>
      match args with
      | [.seq t vs] => do pure (.seq t (← sort (vs.length + 1) vs))
      | _ => stuck f args
  | ["std", m] => algorithm m args
  | ["ranges", "iota_to_vector"] => iotaToVector args
  | ["$ptr", "deref"] => derefHandle args
  | ["$ptr", "new"] => newHandle args
  -- For self-checking test programs (GCC torture): C library
  -- termination.
  | ["c", "abort"] => throw (.fault "abort")
  | ["c", "throw"] =>
      match args with
      | [.bytes name] => throw (.exn s!"throw {String.fromUTF8! (ByteArray.mk name.toArray)}")
      | _ => stuck f args
  | ["c", "exit"] =>
      match args with
      | [.int _ code] => throw (.fault s!"exit {code}")
      | _ => stuck f args
  | _ => throw (.stuck s!"no library model for {f}")

end CxxLib
