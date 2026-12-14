import SafeCompCert.CsemDirect.FastLZ.Comp1Inv
import SafeCompCert.CsemDirect.FastLZ.CompLiteral
namespace SafeCompCert.CsemDirect.FastLZ
open CompCert WP
open SafeCompCert.FastLZRef SafeCompCert.FastLZ.RefEncode
open SafeCompCert.FastLZ.RefComp SafeCompCert.FastLZ.RefStep1
open SafeCompCert.FastLZ.RefLoop1
open SafeCompCert.Testing.FastLZSrc (fn_fastlz1_compress)
set_option maxRecDepth 100000

theorem c1_literal {c : Ctx} {Q : Trace → Val → Mem → Prop} {N : Nat} {e : CEnv} {m₀ : Mem}
    {args : List Val} {x : CompX} (P : CompFixed m₀ args x)
    {s : CompS} {m : Mem} {k : Cont}
    (hinv : CInv x.input.length s) (hguard : s.ip + 13 < x.input.length)
    (hstep : step1 x.input x.input.length s
      = { pushLiteral { s with htab := c1Tab x s } (byteAt x.input s.ip) with
          ip := s.ip + 1 })
    (hB : CompMem x m₀ (physical s) (c1Tab x s) m)
    (hL : Loc c.ge fn_fastlz1_compress e m₀ (compFp x (physLen s)) m
      (c1Vs x s.ip (x.input.length - 2) (physLen s) none (compU s.pending.length)
        none none none none none none (some (ptrAt x.bi x.oi s.ip)) none))
    (hexit : ∀ m, C1State c.ge e m₀ x (x.input.length - 2)
        (step1 x.input x.input.length s) m →
      WpA c Q N E0 (.State fn_fastlz1_compress .Sskip k e m)) :
    WpA c Q N E0 (.State fn_fastlz1_compress compLitDo (.Kseq compLitRest k) e m) := by
  have hres := cInv_step1 hinv P.hp.input_in.bytes hguard
  have hcap : physLen (pushLiteral { s with htab := c1Tab x s }
      (byteAt x.input s.ip)) ≤ x.cap := by
    have h := comp_physLen_le_cap P hres.1
    rwa [hstep] at h
  refine comp_literal (s := { s with htab := c1Tab x s }) (Or.inl rfl) P
    (by dsimp only; omega) hinv.pending_lt hcap hB hL fun m hB hL => ?_
  exact hexit m ⟨hres.1, by rw [hstep]; exact hB, by rw [hstep]; exact hL⟩
end SafeCompCert.CsemDirect.FastLZ
