import SafeCompCert.CsemDirect.FastLZ.Comp2Inv

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP
open SafeCompCert.FastLZ.RefComp
open SafeCompCert.Testing.FastLZSrc (fn_fastlz2_compress)

set_option maxRecDepth 100000

theorem comp2_loop_test {c : WP.Ctx} {e : CEnv} {m₀ m : Mem} {args : List Val}
    {x : CompX} (P : CompFixed m₀ args x) {s : CompS}
    (hip : s.ip ≤ x.input.length)
    (hM : CompMem x m₀ (physical s) s.htab m)
    (hL : Loc c.ge fn_fastlz2_compress e m₀ (compFp x (physLen s)) m
      (comp2VsHead x s)) :
    Cstrategy.EvalSimpleRvalue c.ge e m comp2LoopExpr
      (Val.ofBool (decide (s.ip < x.input.length - 13))) := by
  have h13 := P.len13
  have hnwi := P.hp.nowrap_in
  have hw1 := hM.weak_input P hip
  have hw2 := hM.weak_input P (i := x.input.length - 13) (by omega)
  conv => arg 4; whnf
  csp_eval

end SafeCompCert.CsemDirect.FastLZ
