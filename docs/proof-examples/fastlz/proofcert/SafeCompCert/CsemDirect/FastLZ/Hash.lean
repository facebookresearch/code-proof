import SafeCompCert.CsemDirect.FastLZ.Bytes
import SafeCompCert.CsemDirect.FastLZ.PtrOps2
import SafeCompCert.Testing.FastLZRef

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP SafeCompCert.FastLZRef

variable {ce : CompositeEnv} {m : Mem} {a a' : Attr} {x y : Nat}

theorem byteAt_of_lt {bs : List Nat} {i : Nat} (hi : i < bs.length) :
    byteAt bs i = bs[i] := by
  unfold byteAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

theorem NBytesIn.byteAt_lt {b : Block} {o : Int} {bs : List Nat}
    (h : NBytesIn m b o bs) (i : Nat) : byteAt bs i < 256 := by
  unfold byteAt
  rw [List.getD_eq_getElem?_getD]
  cases e : bs[i]? with
  | none => simp
  | some c => simp [h.bytes c (List.mem_of_getElem? e)]

theorem NBytesIn.loadv_byteAt {b : Block} {o : Ptrofs} {bs : List Nat} {i : Nat}
    (h : NBytesIn m b (Ptrofs.unsigned o) bs)
    (hw : Ptrofs.unsigned o + i ≤ Ptrofs.maxUnsigned) (hi : i < bs.length) :
    Mem.loadv .Mint8unsigned m (ptrAt b o i) = some (u8v (byteAt bs i)) := by
  rw [byteAt_of_lt hi]
  exact h.loadv (unsigned_ptrAt hw) hi

private theorem toNat_repr_nat (x : Nat) :
    (Wrd.repr 32 (x : Int)).toNat = x % 2 ^ 32 := by
  simp only [Wrd.repr, BitVec.toNat_ofInt]
  rfl

theorem xor_repr_nat (x y : Nat) :
    Wrd.xor (Wrd.repr 32 x) (Wrd.repr 32 y) = Wrd.repr 32 (x ^^^ y) := by
  apply bv_ext
  simp only [Wrd.xor, BitVec.toNat_xor, toNat_repr_nat, Nat.xor_mod_two_pow]

theorem hashAt_lt_8192 (input : List Nat) (i : Nat) : hashAt input i < 8192 :=
  Nat.mod_lt _ (by omega)

theorem hashAt_eq (input : List Nat) (i : Nat) :
    hashAt input i = ((byteAt input i + 256 * byteAt input (i + 1)) ^^^
      ((byteAt input (i + 1) + 256 * byteAt input (i + 2)) ^^^
        ((byteAt input i + 256 * byteAt input (i + 1)) / 8))) % 8192 := rfl

theorem semSub_16_13 :
    semBinaryOperation ce .Osub (.Vint (Wrd.repr 32 16)) (.Tint .I32 .Signed a)
      (.Vint (Wrd.repr 32 13)) (.Tint .I32 .Signed a') m =
      some (.Vint (Wrd.repr 32 3)) := by
  show some (Val.Vint (Wrd.sub (Wrd.repr 32 16) (Wrd.repr 32 13))) = _
  rw [sub_repr]; simp only [Int.reduceSub]

theorem semShl_1_13 :
    semBinaryOperation ce .Oshl (.Vint (Wrd.repr 32 1)) (.Tint .I32 .Signed a)
      (.Vint (Wrd.repr 32 13)) (.Tint .I32 .Signed a') m =
      some (.Vint (Wrd.repr 32 8192)) := by
  show some (Val.Vint (Wrd.shl (Wrd.repr 32 1) (Wrd.repr 32 13))) = _
  rw [shl_repr (by constructor <;> omega)]
  rfl

theorem semSub_8192_1 :
    semBinaryOperation ce .Osub (.Vint (Wrd.repr 32 8192)) (.Tint .I32 .Signed a)
      (.Vint (Wrd.repr 32 1)) (.Tint .I32 .Signed a') m =
      some (.Vint (Wrd.repr 32 8191)) := by
  show some (Val.Vint (Wrd.sub (Wrd.repr 32 8192) (Wrd.repr 32 1))) = _
  rw [sub_repr]; simp only [Int.reduceSub]

theorem semShl_u8_8 :
    semBinaryOperation ce .Oshl (u8v y) (.Tint .I8 .Unsigned a)
      (.Vint (Wrd.repr 32 8)) (.Tint .I32 .Signed a') m =
      some (.Vint (Wrd.repr 32 (256 * y : Nat))) := by
  show some (Val.Vint (Wrd.shl (Wrd.repr 32 y) (Wrd.repr 32 8))) = _
  rw [shl_repr (by constructor <;> omega),
    show (2 : Int) ^ (8 : Int).toNat = 256 by decide]
  congr 3
  omega

theorem semOr_readU16 (hx : x < 256) (hy : y < 256) :
    semBinaryOperation ce .Oor (u8v x) (.Tint .I8 .Unsigned a)
      (.Vint (Wrd.repr 32 (256 * y : Nat))) (.Tint .I32 .Signed a') m =
      some (.Vint (Wrd.repr 32 (x + 256 * y : Nat))) := by
  show some (Val.Vint (Wrd.or (Wrd.repr 32 x) (Wrd.repr 32 (256 * y : Nat)))) = _
  have e : ((256 * y : Nat) : Int) = (y : Int) * 256 := by omega
  rw [e, or_repr_mul (by decide) ⟨by omega, by omega⟩ (by omega) (by omega)]
  congr 3
  omega

theorem semShr_u32_3 (hx : x < 4294967296) :
    semBinaryOperation ce .Oshr (.Vint (Wrd.repr 32 x)) (.Tint .I32 .Unsigned a)
      (.Vint (Wrd.repr 32 3)) (.Tint .I32 .Signed a') m =
      some (.Vint (Wrd.repr 32 (x / 8))) := by
  show some (Val.Vint (Wrd.shru (Wrd.repr 32 x) (Wrd.repr 32 3))) = _
  rw [shru_repr ⟨by omega, by omega⟩ (by constructor <;> omega)]
  congr 3

theorem semXor_i32 {sg sg' : Signedness} :
    semBinaryOperation ce .Oxor (.Vint (Wrd.repr 32 x)) (.Tint .I32 sg a)
      (.Vint (Wrd.repr 32 y)) (.Tint .I32 sg' a') m =
      some (.Vint (Wrd.repr 32 (x ^^^ y))) := by
  cases sg <;> cases sg' <;>
    show some (Val.Vint (Wrd.xor (Wrd.repr 32 x) (Wrd.repr 32 y))) = _ <;>
    rw [xor_repr_nat]

theorem semAnd_8191 {sg : Signedness} :
    semBinaryOperation ce .Oand (.Vint (Wrd.repr 32 x)) (.Tint .I32 .Unsigned a)
      (.Vint (Wrd.repr 32 8191)) (.Tint .I32 sg a') m =
      some (.Vint (Wrd.repr 32 (x % 8192))) := by
  cases sg <;>
    show some (Val.Vint (Wrd.and (Wrd.repr 32 x) (Wrd.repr 32 8191))) = _
  all_goals
    rw [and_repr_mask (by decide) (by omega)]
    congr 3

theorem semAnd_hashAt {input : List Nat} {i : Nat} {sg : Signedness} :
    semBinaryOperation ce .Oand
      (.Vint (Wrd.repr 32 ((byteAt input i + 256 * byteAt input (i + 1)) ^^^
        ((byteAt input (i + 1) + 256 * byteAt input (i + 2)) ^^^
          ((byteAt input i + 256 * byteAt input (i + 1)) / 8)))))
      (.Tint .I32 .Unsigned a)
      (.Vint (Wrd.repr 32 8191)) (.Tint .I32 sg a') m =
      some (.Vint (Wrd.repr 32 (hashAt input i))) := by
  rw [semAnd_8191]
  rfl

theorem semCast_i32_i32 {sg sg' : Signedness} {w : Wrd 32} :
    semCast (.Vint w) (.Tint .I32 sg a) (.Tint .I32 sg' a') m = some (.Vint w) := by
  cases sg <;> cases sg' <;> rfl

section MetaCode
open Lean Meta Elab Tactic

elab "csp_binop_goal" op:ident : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (_, lhs, _) := t.eq? | throwError "csp_binop_goal: not an equation"
  unless lhs.isAppOfArity ``semBinaryOperation 7 &&
      (lhs.getArg! 1).constName? == some ((``BinaryOperation).append op.getId.eraseMacroScopes) do
    throwError "csp_binop_goal: not this binary operation"

elab "csp_cast_i32_goal" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (_, lhs, _) := t.eq? | throwError "csp_cast_i32_goal: not an equation"
  unless lhs.isAppOfArity ``semCast 4 do
    throwError "csp_cast_i32_goal: not a cast"
  for i in [1, 2] do
    let ty ← whnf (lhs.getArg! i)
    unless ty.isAppOfArity ``CType.Tint 3 && (ty.getArg! 0).isConstOf ``Intsize.I32 do
      throwError "csp_cast_i32_goal: not a 32-bit integer cast"

end MetaCode

macro_rules | `(tactic| csp_fact) => `(tactic| first
  | exact semSub_16_13
  | exact semShl_1_13
  | exact semSub_8192_1
  | exact semShl_u8_8
  | (csp_binop_goal Oor; refine semOr_readU16 ?_ ?_ <;> omega)
  | (csp_binop_goal Oshr; refine semShr_u32_3 ?_ <;> omega)
  | exact semXor_i32
  | exact semAnd_hashAt
  | exact semAnd_8191
  | (csp_cast_i32_goal; exact semCast_i32_i32))

end SafeCompCert.CsemDirect.FastLZ
