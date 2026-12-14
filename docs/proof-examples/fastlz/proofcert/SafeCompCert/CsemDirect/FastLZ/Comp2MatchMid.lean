import SafeCompCert.CsemDirect.FastLZ.Comp2MatchFront
import SafeCompCert.CsemDirect.FastLZ.CompPatch

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP
open SafeCompCert.FastLZ.RefComp
open SafeCompCert.FastLZRef (finalBytes)
open SafeCompCert.Testing.FastLZSrc (fn_fastlz2_compress)

set_option maxRecDepth 100000

theorem comp2_match_patch {c : WP.Ctx} {Q : Trace → Val → Mem → Prop}
    {k : Cont} {N : Nat} {e : CEnv} {m₀ m : Mem} {args : List Val} {x : CompX}
    (P : CompFixed m₀ args x) {s : CompS} {ep d L k0 : Nat} {hval : Option Val}
    (hep : s.ip + 4 ≤ ep) (hpend : s.pending.length < 32)
    (hLcap : L ≤ x.cap) (hfit : physLen s ≤ L)
    (hM : CompMem x m₀ (physical s) s.htab m)
    (hL : Loc c.ge fn_fastlz2_compress e m₀ (compFp x L) m
      (compVsAt x (x.input.length - 2) ep (physLen s) s.pending.length hval none
        (some (.Vint (Wrd.repr 32 d))) none none none
        (some (.Vint (Wrd.repr 32 k0))) (some (ptrAt x.bi x.oi s.ip)) none))
    (hcont : ∀ m, CompMem x m₀ (finalBytes s) s.htab m →
      Loc c.ge fn_fastlz2_compress e m₀ (compFp x L) m
        (compVsAt x (x.input.length - 2) (ep - 3) (finalBytes s).length 0 hval
          none (some (.Vint (Wrd.repr 32 d))) none none none
          (some (.Vint (Wrd.repr 32 ((ep - 3 - s.ip : Nat)))))
          (some (ptrAt x.bi x.oi s.ip)) none) →
      WpA c Q N E0 (.State fn_fastlz2_compress comp2EncodeIf
        (.Kseq compBoundarySeq k) e m)) :
    WpA c Q N E0 (.State fn_fastlz2_compress comp2MatchAfterExt k e m) := by
  show WpA c Q N E0 (.State fn_fastlz2_compress
    (.Ssequence compPatchStmt (compDrop 3 comp2MatchRest)) k e m)
  refine wpA_det det_seq ?_
  refine comp_patch (Or.inr rfl) P hpend hLcap hfit hM hL fun m hM _ hL => ?_
  refine wpA_det det_skip_seq ?_
  show WpA c Q N E0 (.State fn_fastlz2_compress
    (compLenSeq (compDrop 6 comp2MatchRest)) k e m)
  refine comp_len (Or.inr rfl) P hep hM hL fun m hM hL => ?_
  show WpA c Q N E0 (.State fn_fastlz2_compress
    (.Ssequence comp2EncodeIf compBoundarySeq) k e m)
  exact wpA_det det_seq (hcont m hM hL)

end SafeCompCert.CsemDirect.FastLZ
