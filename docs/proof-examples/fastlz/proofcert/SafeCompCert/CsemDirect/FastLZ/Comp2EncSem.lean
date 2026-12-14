import SafeCompCert.CsemDirect.FastLZ.Comp2Inv

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP

set_option maxRecDepth 100000

section Sem
variable {ce : CompositeEnv} {m : Mem} {a a' : Attr} {x y : Nat}
  {sg sg' : Signedness}

theorem semLt_u32_8191 (hx : x < 4294967296) :
    semBinaryOperation ce .Olt (.Vint (Wrd.repr 32 x)) (.Tint .I32 .Unsigned a)
      (.Vint (Wrd.repr 32 8191)) (.Tint .I32 .Signed a') m =
      some (Val.ofBool (decide (x < 8191))) :=
  semLt_u32_nat (n := 8191) hx (by omega)

theorem semGe_u32_255 (hx : x < 4294967296) :
    semBinaryOperation ce .Oge (.Vint (Wrd.repr 32 x)) (.Tint .I32 .Unsigned a)
      (.Vint (Wrd.repr 32 255)) (.Tint .I32 .Signed a') m =
      some (Val.ofBool (decide (255 ≤ x))) := by
  show some (Val.ofBool (Wrd.cmpu .Cge (Wrd.repr 32 x) (Wrd.repr 32 255))) = _
  simp only [Wrd.cmpu]
  rw [ltu_repr (w := 32) (x := (x : Int)) (y := 255) ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩]
  have e : decide ((x : Int) < 255) = decide (x < 255) := by
    by_cases h : x < 255 <;> simp [h] <;> omega
  rw [e]
  by_cases h : x < 255 <;> simp [h, show (255 ≤ x) ↔ ¬ x < 255 by omega]

theorem semShl_u32_5 :
    semBinaryOperation ce .Oshl (.Vint (Wrd.repr 32 x)) (.Tint .I32 .Unsigned a)
      (.Vint (Wrd.repr 32 5)) (.Tint .I32 .Signed a') m =
      some (.Vint (Wrd.repr 32 (x * 32 : Nat))) := by
  show some (Val.Vint (Wrd.shl (Wrd.repr 32 x) (Wrd.repr 32 5))) = _
  rw [shl_repr (by constructor <;> omega),
    show (2 : Int) ^ (5 : Int).toNat = 32 by decide]
  congr 3

theorem semShl_7_5 :
    semBinaryOperation ce .Oshl (.Vint (Wrd.repr 32 7)) (.Tint .I32 .Signed a)
      (.Vint (Wrd.repr 32 5)) (.Tint .I32 .Signed a') m =
      some (.Vint (Wrd.repr 32 (224 : Nat))) := by
  show some (Val.Vint (Wrd.shl (Wrd.repr 32 7) (Wrd.repr 32 5))) = _
  rw [shl_repr (by constructor <;> omega)]
  rfl

theorem semShr_u32_8 (hx : x < 4294967296) :
    semBinaryOperation ce .Oshr (.Vint (Wrd.repr 32 x)) (.Tint .I32 .Unsigned a)
      (.Vint (Wrd.repr 32 8)) (.Tint .I32 .Signed a') m =
      some (.Vint (Wrd.repr 32 ((x / 256 : Nat) : Int))) := by
  show some (Val.Vint (Wrd.shru (Wrd.repr 32 x) (Wrd.repr 32 8))) = _
  rw [shru_repr ⟨by omega, by omega⟩ (by constructor <;> omega)]
  congr 3

theorem semAnd_u32_255 :
    semBinaryOperation ce .Oand (.Vint (Wrd.repr 32 x)) (.Tint .I32 .Unsigned a)
      (.Vint (Wrd.repr 32 255)) (.Tint .I32 sg' a') m =
      some (.Vint (Wrd.repr 32 ((x % 256 : Nat) : Int))) := by
  cases sg' <;>
    show some (Val.Vint (Wrd.and (Wrd.repr 32 x) (Wrd.repr 32 255))) = _
  all_goals rw [and_repr_mask (by decide) (by omega)]; congr 3

theorem semAdd_i32_nat :
    semBinaryOperation ce .Oadd (.Vint (Wrd.repr 32 x)) (.Tint .I32 sg a)
      (.Vint (Wrd.repr 32 y)) (.Tint .I32 sg' a') m =
      some (.Vint (Wrd.repr 32 (x + y : Nat))) := by
  cases sg <;> cases sg' <;>
    show some (Val.Vint (Wrd.add (Wrd.repr 32 x) (Wrd.repr 32 y))) = _ <;>
    rw [add_repr] <;> congr 3 <;> omega

theorem semAdd_i32_31 :
    semBinaryOperation ce .Oadd (.Vint (Wrd.repr 32 x)) (.Tint .I32 sg a)
      (.Vint (Wrd.repr 32 31)) (.Tint .I32 .Signed a') m =
      some (.Vint (Wrd.repr 32 (x + 31 : Nat))) := by
  cases sg <;>
    show some (Val.Vint (Wrd.add (Wrd.repr 32 x) (Wrd.repr 32 31))) = _ <;>
    rw [add_repr] <;> congr 3 <;> omega

private theorem semSub_u32_nat {n : Nat} (h : n ≤ x) :
    semBinaryOperation ce .Osub (.Vint (Wrd.repr 32 x)) (.Tint .I32 .Unsigned a)
      (.Vint (Wrd.repr 32 n)) (.Tint .I32 .Signed a') m =
      some (.Vint (Wrd.repr 32 (x - n : Nat))) := by
  show some (Val.Vint (Wrd.sub (Wrd.repr 32 x) (Wrd.repr 32 n))) = _
  rw [sub_repr]
  congr 3
  omega

theorem semSub_u32_7 (h : 7 ≤ x) :
    semBinaryOperation ce .Osub (.Vint (Wrd.repr 32 x)) (.Tint .I32 .Unsigned a)
      (.Vint (Wrd.repr 32 7)) (.Tint .I32 .Signed a') m =
      some (.Vint (Wrd.repr 32 (x - 7 : Nat))) := semSub_u32_nat (n := 7) h

theorem semSub_u32_255 (h : 255 ≤ x) :
    semBinaryOperation ce .Osub (.Vint (Wrd.repr 32 x)) (.Tint .I32 .Unsigned a)
      (.Vint (Wrd.repr 32 255)) (.Tint .I32 .Signed a') m =
      some (.Vint (Wrd.repr 32 (x - 255 : Nat))) := semSub_u32_nat (n := 255) h

theorem semSub_u32_8191 (h : 8191 ≤ x) :
    semBinaryOperation ce .Osub (.Vint (Wrd.repr 32 x)) (.Tint .I32 .Unsigned a)
      (.Vint (Wrd.repr 32 8191)) (.Tint .I32 .Signed a') m =
      some (.Vint (Wrd.repr 32 (x - 8191 : Nat))) := semSub_u32_nat (n := 8191) h

end Sem

section MetaCode
open Lean Meta Elab Tactic

elab "comp2_ev_loc_goal" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``Cstrategy.EvalSimpleRvalue 5 &&
      (t.getArg! 3).isAppOfArity ``Expr.Evalof 2 &&
      ((t.getArg! 3).getArg! 0).isAppOf ``Expr.Evar do
    throwError "comp2_ev_loc_goal: not a local read"

elab "comp2_lv_loc_goal" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``Cstrategy.EvalSimpleLvalue 7 &&
      (t.getArg! 3).isAppOf ``Expr.Evar do
    throwError "comp2_lv_loc_goal: not a local l-value"

elab "comp2_binop_lit" op:ident side:num n:num : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (_, lhs, _) := t.eq? | throwError "comp2_binop_lit: not an equation"
  unless lhs.isAppOfArity ``semBinaryOperation 7 &&
      (lhs.getArg! 1).constName? ==
        some ((``BinaryOperation).append op.getId.eraseMacroScopes) do
    throwError "comp2_binop_lit: not this binary operation"
  let v1 ← whnfR (lhs.getArg! 2)
  unless v1.isAppOfArity ``Val.Vint 1 do
    throwError "comp2_binop_lit: not a count"
  let v ← whnfR (lhs.getArg! side.getNat)
  unless v.isAppOfArity ``Val.Vint 1 do
    throwError "comp2_binop_lit: not a count"
  let r ← whnfR (v.getArg! 0)
  unless r.isAppOfArity ``Wrd.repr 2 && (r.getArg! 1).int? == some n.getNat do
    throwError "comp2_binop_lit: not this literal"

elab "comp2_binop_vint" op:ident : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (_, lhs, _) := t.eq? | throwError "comp2_binop_vint: not an equation"
  unless lhs.isAppOfArity ``semBinaryOperation 7 &&
      (lhs.getArg! 1).constName? ==
        some ((``BinaryOperation).append op.getId.eraseMacroScopes) do
    throwError "comp2_binop_vint: not this binary operation"
  let v1 ← whnfR (lhs.getArg! 2)
  let v2 ← whnfR (lhs.getArg! 4)
  unless v1.isAppOfArity ``Val.Vint 1 && v2.isAppOfArity ``Val.Vint 1 do
    throwError "comp2_binop_vint: not counts"

end MetaCode

macro_rules | `(tactic| csp_fact) => `(tactic| first
  | (comp2_ev_loc_goal; refine' ev_loc ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals (try (csp_assumption <|> decide <|> rfl)))
  | (comp2_lv_loc_goal; refine' lv_loc ?_ ?_ ?_ ?_
      all_goals (try (csp_assumption <|> decide <|> rfl)))
  | (comp2_binop_lit Olt 4 8191; refine semLt_u32_8191 ?_ <;> omega)
  | (comp2_binop_lit Olt 4 7; refine semLt_u32_7 ?_ <;> omega)
  | (comp2_binop_lit Oge 4 255; refine semGe_u32_255 ?_ <;> omega)
  | (comp2_binop_lit Oshl 2 7; exact semShl_7_5)
  | (comp2_binop_lit Oshl 4 5; exact semShl_u32_5)
  | (comp2_binop_lit Oshr 4 8; refine semShr_u32_8 ?_ <;> omega)
  | (comp2_binop_lit Oand 4 255; exact semAnd_u32_255)
  | (comp2_binop_lit Oadd 4 31; exact semAdd_i32_31)
  | (comp2_binop_vint Oadd; exact semAdd_i32_nat)
  | (comp2_binop_lit Osub 4 7; refine semSub_u32_7 ?_ <;> omega)
  | (comp2_binop_lit Osub 4 255; refine semSub_u32_255 ?_ <;> omega)
  | (comp2_binop_lit Osub 4 8191; refine semSub_u32_8191 ?_ <;> omega))

end SafeCompCert.CsemDirect.FastLZ
