import SafeCompCert.CsemDirect.FastLZ.Comp2Inv
import SafeCompCert.CsemDirect.FastLZ.CompPrologue

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP
open SafeCompCert.FastLZ.RefEncode SafeCompCert.FastLZ.RefComp
open SafeCompCert.FastLZ.RefStep2 SafeCompCert.FastLZ.RefLoop2
open SafeCompCert.FastLZRef (byteAt)
open SafeCompCert.Testing.FastLZSrc (fn_fastlz2_compress)

set_option maxRecDepth 100000

theorem comp2_prologue {c : WP.Ctx} {Q : Trace → Val → Mem → Prop} {N : Nat}
    {e : CEnv} {m₀ m : Mem} {args : List Val} {x : CompX}
    (P : CompFixed m₀ args x)
    (hL : Loc c.ge fn_fastlz2_compress e m₀ (fun _ _ => False) m
      (compCastVs (ptrAt x.bi x.oi 0) x.input.length (ptrAt x.bo x.oo 0)))
    (hcont : ∀ m, Comp2Core c.ge e m₀ x (initial2 x.input) m →
      WpA c Q N E0 (.State fn_fastlz2_compress comp2Loop
        (.Kseq comp2Tail .Kstop) e m)) :
    WpA c Q N E0 (.State fn_fastlz2_compress comp2Main .Kstop e m) := by
  show WpA c Q N E0 (.State fn_fastlz2_compress
    (compPrologueSeq (compDrop 12 comp2Main)) .Kstop e m)
  refine comp_prologue (Or.inr rfl) P hL fun m hinv hM hL => ?_
  show WpA c Q N E0 (.State fn_fastlz2_compress
    (.Ssequence comp2Loop comp2Tail) .Kstop e m)
  exact wpA_det det_seq (hcont m ⟨hinv, headOk_initial2 x.input, hM, hL⟩)

end SafeCompCert.CsemDirect.FastLZ
