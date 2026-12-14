import SafeCompCert.CsemDirect.FastLZ.Comp1Inv
import SafeCompCert.CsemDirect.FastLZ.CompPrologue
namespace SafeCompCert.CsemDirect.FastLZ
open CompCert WP
open SafeCompCert.FastLZRef SafeCompCert.FastLZ.RefEncode
open SafeCompCert.FastLZ.RefComp SafeCompCert.FastLZ.RefStep1
open SafeCompCert.FastLZ.RefLoop1
open SafeCompCert.Testing.FastLZSrc (fn_fastlz1_compress)
set_option maxRecDepth 100000

theorem c1_start {c : Ctx} {Q : Trace → Val → Mem → Prop} {N : Nat} {e : CEnv} {m₀ : Mem}
    {args : List Val} {x : CompX} (P : CompFixed m₀ args x) {m : Mem}
    (hL : Loc c.ge fn_fastlz1_compress e m₀ (fun _ _ => False) m
      (compCastVs (ptrAt x.bi x.oi 0) x.input.length (ptrAt x.bo x.oo 0)))
    (hexit : ∀ m, C1Head c.ge e m₀ x (x.input.length + 1)
        { ip := 2, out := [], pending := [byteAt x.input 0, byteAt x.input 1],
          htab := fun _ => 0 } m →
      WpA c Q N E0 (.State fn_fastlz1_compress c1WhileStmt (.Kseq c1TailStmt .Kstop) e m)) :
    WpA c Q N E0 (.State fn_fastlz1_compress comp1Main .Kstop e m) := by
  show WpA c Q N E0 (.State fn_fastlz1_compress
    (compPrologueSeq (c1M 12)) .Kstop e m)
  refine comp_prologue (Or.inl rfl) P hL fun m hinv hB hL => ?_
  rw [c1M12_eq]
  refine wpA_det det_seq ?_
  exact hexit m ⟨rfl, by have := P.len13; dsimp only; omega, hinv, hB, hL⟩
end SafeCompCert.CsemDirect.FastLZ
