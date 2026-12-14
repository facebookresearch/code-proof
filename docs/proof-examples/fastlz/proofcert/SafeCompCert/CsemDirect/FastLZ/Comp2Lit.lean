import SafeCompCert.CsemDirect.FastLZ.Comp2Inv
import SafeCompCert.CsemDirect.FastLZ.CompLiteral

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP
open SafeCompCert.FastLZ.RefComp SafeCompCert.FastLZ.RefStep2
open SafeCompCert.FastLZRef (byteAt pushLiteral)
open SafeCompCert.Testing.FastLZSrc (fn_fastlz2_compress)

set_option maxRecDepth 100000

theorem comp2_literal {c : WP.Ctx} {Q : Trace → Val → Mem → Prop} {k : Cont}
    {N : Nat} {e : CEnv} {m₀ m : Mem} {args : List Val} {x : CompX}
    (P : CompFixed m₀ args x) {s : CompS}
    {hval ref dist steps refByte ipByte len xv : Option Val}
    (hip : s.ip < x.input.length) (hpend : s.pending.length < 32)
    (hinv : CInv x.input.length
      { pushLiteral s (byteAt x.input s.ip) with ip := s.ip + 1 })
    (hhead : HeadOk { pushLiteral s (byteAt x.input s.ip) with ip := s.ip + 1 })
    (hM : CompMem x m₀ (physical s) s.htab m)
    (hL : Loc c.ge fn_fastlz2_compress e m₀ (compFp x (physLen s)) m
      (compVsAt x (x.input.length - 2) s.ip (physLen s) s.pending.length
        hval ref dist steps refByte ipByte len (some (ptrAt x.bi x.oi s.ip)) xv))
    (hcont : ∀ m,
      Comp2Core c.ge e m₀ x
        { pushLiteral s (byteAt x.input s.ip) with ip := s.ip + 1 } m →
      WpA c Q N E0 (.State fn_fastlz2_compress .Sskip k e m)) :
    WpA c Q N E0 (.State fn_fastlz2_compress compLitDo
      (.Kseq compLitRest k) e m) :=
  comp_literal (Or.inr rfl) P hip hpend
    (by have h := comp_physLen_le_cap P hinv; exact h) hM hL
    fun m hM hL => hcont m ⟨hinv, hhead, hM, hL⟩

end SafeCompCert.CsemDirect.FastLZ
