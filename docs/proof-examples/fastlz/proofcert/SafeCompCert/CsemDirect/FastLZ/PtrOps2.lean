import SafeCompCert.CsemDirect.FastLZ.PtrOps
import SafeCompCert.CsemDirect.WP.Tactics

namespace SafeCompCert
namespace CsemDirect
namespace FastLZ

open CompCert WP

section MetaCode
open Lean Meta Elab Tactic

elab "csp_ptr_arith" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (_, lhs, _) := t.eq? | throwError "csp_ptr_arith: not an equation"
  unless lhs.isAppOfArity ``semBinaryOperation 7 do
    throwError "csp_ptr_arith: not a binary operation"
  let op := (lhs.getArg! 1).constName?
  unless op == some ``BinaryOperation.Oadd || op == some ``BinaryOperation.Osub do
    throwError "csp_ptr_arith: not + or -"
  let v1 ← whnfR (lhs.getArg! 2)
  unless v1.isAppOfArity ``Val.Vptr 2 do throwError "csp_ptr_arith: not a pointer"
  let off ← whnfR (v1.getArg! 1)
  unless off.isAppOfArity ``Ptrofs.add 2 do
    throwError "csp_ptr_arith: not a canonical pointer"
  let ri ← whnfR (off.getArg! 1)
  unless ri.isAppOfArity ``Ptrofs.repr 1 do
    throwError "csp_ptr_arith: not a canonical pointer"
  let zi := ri.getArg! 0
  unless zi.isAppOf ``Nat.cast do throwError "csp_ptr_arith: index is not a Nat"
  let i := zi.getArg! 2
  let v2 ← whnfR (lhs.getArg! 4)
  unless v2.isAppOfArity ``Val.Vint 1 do throwError "csp_ptr_arith: scalar is not a Vint"
  let rz ← whnfR (v2.getArg! 0)
  unless rz.isAppOfArity ``Wrd.repr 2 do throwError "csp_ptr_arith: scalar is not a repr"
  let z := rz.getArg! 1
  let (n, pos) ←
    if z.isAppOf ``Nat.cast then pure (z.getArg! 2, true)
    else match z.int? with
      | some c => pure (mkNatLit c.natAbs, decide (0 ≤ c))
      | none => throwError "csp_ptr_arith: scalar is neither a Nat nor a literal"
  let t2 ← whnf (lhs.getArg! 5)
  unless t2.isAppOfArity ``CType.Tint 3 do
    throwError "csp_ptr_arith: scalar type is not an int"
  let sg := (t2.getArg! 1).constName?
  let add := op == some ``BinaryOperation.Oadd
  let k ← if add == pos then mkAppM ``HAdd.hAdd #[i, n] else mkAppM ``HSub.hSub #[i, n]
  let lemma : Name := match add, sg with
    | true, some ``Signedness.Signed => ``semAdd_ptrAt_s32
    | true, _ => ``semAdd_ptrAt_u32
    | false, some ``Signedness.Signed => ``semSub_ptrAt_s32
    | false, _ => ``semSub_ptrAt_u32
  let goals ← g.apply (← mkConstWithFreshMVarLevels lemma)
  for goal in goals do
    let gt ← instantiateMVars (← goal.getType)
    if let some (_, _, rhs) := gt.eq? then
      let km := if rhs.isAppOf ``Nat.cast then rhs.getArg! 2 else rhs
      if km.isMVar then km.mvarId!.assign k
  replaceMainGoal goals
  evalTactic (← `(tactic| all_goals first | csp_range | omega))

end MetaCode

macro_rules | `(tactic| csp_fact) => `(tactic| first
  | csp_ptr_arith
  | exact semLt_ptrAt (by csp_assumption) (by csp_assumption) (by omega) (by omega)
  | exact semLe_ptrAt (by csp_assumption) (by csp_assumption) (by omega) (by omega)
  | exact semGt_ptrAt (by csp_assumption) (by csp_assumption) (by omega) (by omega)
  | exact semGe_ptrAt (by csp_assumption) (by csp_assumption) (by omega) (by omega)
  | exact semEq_ptrAt (by csp_assumption) (by csp_assumption) (by omega) (by omega)
  | exact semNe_ptrAt (by csp_assumption) (by csp_assumption) (by omega) (by omega)
  | exact semSub_ptrAt
  | exact semIncr_ptrAt
  | exact semDecr_ptrAt (by omega)
  | exact semIncr_base
  | exact semCast_long_i32
  | exact semLe_u32_long (by csp_range) (by csp_range))

end FastLZ
end CsemDirect
end SafeCompCert
