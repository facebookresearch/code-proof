import SafeCompCert.CsemDirect.FastLZ.Comp2Inv
import SafeCompCert.CsemDirect.FastLZ.CompLiteral

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP
open SafeCompCert.FastLZ.RefEncode SafeCompCert.FastLZ.RefComp
open SafeCompCert.FastLZ.RefStep2 SafeCompCert.FastLZ.RefLoop2
open SafeCompCert.FastLZRef (byteAt pushLiteral leftoverAux compress2State)
open SafeCompCert.Testing.FastLZSrc (fn_fastlz2_compress)

set_option maxRecDepth 100000

structure Comp2TailState (ge : CGenv) (e : CEnv) (m₀ : Mem) (x : CompX)
    (s : CompS) (m : Mem) : Prop where
  inv : CInv x.input.length s
  head : HeadOk s
  mem : CompMem x m₀ (physical s) s.htab m
  loc : Loc ge fn_fastlz2_compress e m₀ (compFp x (physLen s)) m
    (compVsAt x (x.input.length - 1) s.ip (physLen s) s.pending.length
      none none none none none none none none none)

theorem comp2_leftover {c : WP.Ctx} {Q : Trace → Val → Mem → Prop} {k : Cont}
    {N : Nat} {e : CEnv} {m₀ m : Mem} {args : List Val} {x : CompX}
    (P : CompFixed m₀ args x) {f : Nat} {s : CompS}
    (hS : Comp2TailState c.ge e m₀ x s m)
    (hres : compress2State x.input = leftoverAux x.input x.input.length f s)
    (hfuel : x.input.length ≤ s.ip + f)
    (hcont : ∀ m, Comp2TailState c.ge e m₀ x (compress2State x.input) m →
      (compress2State x.input).ip = x.input.length →
      WpA c Q N E0 (.State fn_fastlz2_compress .Sskip k e m)) :
    WpA c Q N E0 (.State fn_fastlz2_compress compLeftoverWhile k e m) := by
  obtain ⟨hinv, hhead, hM, hL⟩ := hS
  exact comp_leftover (R := HeadOk) (Or.inr rfl) P (fun _ h => headOk_pushLiteral h)
    hinv hhead hM hL hres hfuel
    fun m hinv hhead hM hL hip => hcont m ⟨hinv, hhead, hM, hL⟩ hip

end SafeCompCert.CsemDirect.FastLZ
