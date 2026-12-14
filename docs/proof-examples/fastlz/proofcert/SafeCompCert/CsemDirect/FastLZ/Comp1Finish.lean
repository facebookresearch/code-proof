import SafeCompCert.CsemDirect.FastLZ.Comp1Inv
import SafeCompCert.CsemDirect.FastLZ.CompHash
namespace SafeCompCert.CsemDirect.FastLZ
open CompCert WP
open SafeCompCert.FastLZRef SafeCompCert.FastLZ.RefEncode
open SafeCompCert.FastLZ.RefComp SafeCompCert.FastLZ.RefStep1
open SafeCompCert.FastLZ.RefLoop1
open SafeCompCert.Testing.FastLZSrc (fn_fastlz1_compress)
set_option maxRecDepth 100000

theorem c1_match_finish {c : Ctx} {Q : Trace → Val → Mem → Prop} {N : Nat} {e : CEnv}
    {m₀ : Mem} {args : List Val} {x : CompX} (P : CompFixed m₀ args x)
    {s : CompS} {en : Nat} {w : List Nat} {m : Mem} {k : Cont}
    (helo : s.ip + 4 ≤ en) (hehi : en ≤ x.input.length - 2)
    (hinv : CInv x.input.length (step1 x.input x.input.length s))
    (hphys : physical (step1 x.input x.input.length s) = w ++ [31])
    (hlen : physLen (step1 x.input x.input.length s) = w.length + 1)
    (htab : (step1 x.input x.input.length s).htab
      = htabUpdate (htabUpdate (c1Tab x s) (hashAt x.input (en - 3)) (en - 3))
          (hashAt x.input (en - 3 + 1)) (en - 3 + 1))
    (hip : (step1 x.input x.input.length s).ip = en - 1)
    (hpend : (step1 x.input x.input.length s).pending.length = 0)
    (hB : CompMem x m₀ w (c1Tab x s) m)
    (hL : Loc c.ge fn_fastlz1_compress e m₀ (compFp x w.length) m
      (c1Vs x (en - 3) (x.input.length - 2) w.length none (compU 0)
        none none none none none none none none))
    (hexit : ∀ m, C1State c.ge e m₀ x (x.input.length - 2)
        (step1 x.input x.input.length s) m →
      WpA c Q N E0 (.State fn_fastlz1_compress .Scontinue (.Kseq compLitSeq k) e m)) :
    WpA c Q N E0 (.State fn_fastlz1_compress (c1B 17) k e m) := by
  have hcap : w.length + 1 ≤ x.cap := by
    have h := comp_physLen_le_cap P hinv; omega
  have hL := comp_loc_enlarge (L' := w.length + 1) hL (by omega)
  show WpA c Q N E0 (.State fn_fastlz1_compress compBoundarySeq k e m)
  refine comp_match_boundary (p := en - 3) (Or.inl rfl) P (by omega) hcap
    (by omega) hB hL fun m hB hL => ?_
  refine hexit m ⟨hinv, by rw [hphys, htab]; exact hB, ?_⟩
  unfold c1HeadVs
  rw [hlen, hpend, hip]
  rwa [show en - 3 + 2 = en - 1 by omega] at hL
end SafeCompCert.CsemDirect.FastLZ
