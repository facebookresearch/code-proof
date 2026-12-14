import SafeCompCert.CsemDirect.FastLZ.Comp2Inv
import SafeCompCert.CsemDirect.FastLZ.CompExt

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP
open SafeCompCert.FastLZRef (byteAt Htab extendRun extendMatch)
open SafeCompCert.Testing.FastLZSrc (fn_fastlz2_compress T14)

set_option maxRecDepth 100000

def comp2MatchAfterExt : Statement := compDrop 2 comp2MatchRest

theorem comp2_match_front {c : WP.Ctx} {Q : Trace → Val → Mem → Prop}
    {k : Cont} {N : Nat} {e : CEnv} {m₀ m : Mem} {args : List Val} {x : CompX}
    (P : CompFixed m₀ args x) {a i k0 r d ep op copy L : Nat} {bs : List Nat}
    {t : Htab} {hval : Option Val}
    (hk0 : k0 = 3 ∨ k0 = 5) (hg : a + 13 < x.input.length)
    (hdist : r + (d + 1) = a + k0) (hd : d < 73724)
    (hep : ep = if d = 0 then
        extendRun x.input (x.input.length - 2) (byteAt x.input (a + k0 - 1)) r (a + k0)
      else extendMatch x.input (x.input.length - 2) 8 r (a + k0))
    (hM : CompMem x m₀ bs t m)
    (hL : Loc c.ge fn_fastlz2_compress e m₀ (compFp x L) m
      (compVsAt x (x.input.length - 2) i op copy hval
        (some (ptrAt x.bi x.oi r)) (some (.Vint (Wrd.repr 32 (d + 1))))
        none none none (some (.Vint (Wrd.repr 32 k0)))
        (some (ptrAt x.bi x.oi a)) none))
    (hcont : ∀ m, CompMem x m₀ bs t m →
      Loc c.ge fn_fastlz2_compress e m₀ (compFp x L) m
        (compVsAt x (x.input.length - 2) ep op copy hval none
          (some (.Vint (Wrd.repr 32 d))) none none none
          (some (.Vint (Wrd.repr 32 k0))) (some (ptrAt x.bi x.oi a)) none) →
      WpA c Q N E0 (.State fn_fastlz2_compress comp2MatchAfterExt k e m)) :
    WpA c Q N E0 (.State fn_fastlz2_compress comp2MatchDo
      (.Kseq comp2MatchRest k) e m) := by
  intro j hj
  have hsem := semAdd_ptrAt_u32_nat (ce := c.ge.genvCenv) (m := m) (b := x.bi)
    (o := x.oi) (i := a) (n := k0) (a := noattr) (a' := noattr) (ai := noattr)
    (by omega)
  comp_stmt
  csp_steps
  csp_set'
  intro m hL hs
  have hM := hM.store_local P (by decide) hs
  comp2_vs at hL
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  comp_stmt
  csp_steps
  csp_incr'
  csp_int
  intro m hL hs
  have hM := hM.store_local P (by decide) hs
  comp2_vs at hL
  rw [show ((d : Int) + 1 - 1) = (d : Int) by omega] at hL
  refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_seq ?_))
  change Wp c Q j E0 (.State fn_fastlz2_compress compExtIf _ e m)
  refine comp_extIf (Or.inr rfl) P hM hL hk0 hg hdist (by omega) hep ?_ j (Nat.le_refl j)
  intro m hM hL i hi
  refine wp_det det_skip_seq ?_
  change Wp c Q i E0 (.State fn_fastlz2_compress comp2MatchAfterExt k e m)
  exact hcont m hM hL i (by omega)

end SafeCompCert.CsemDirect.FastLZ
