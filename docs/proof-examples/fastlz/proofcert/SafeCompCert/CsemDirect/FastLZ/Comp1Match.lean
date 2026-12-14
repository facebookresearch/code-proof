import SafeCompCert.CsemDirect.FastLZ.Comp1Finish
import SafeCompCert.CsemDirect.FastLZ.CompPatch
namespace SafeCompCert.CsemDirect.FastLZ
open CompCert WP
open SafeCompCert.FastLZRef SafeCompCert.FastLZ.RefEncode
open SafeCompCert.FastLZ.RefComp SafeCompCert.FastLZ.RefStep1
open SafeCompCert.FastLZ.RefLoop1
open SafeCompCert.Testing.FastLZSrc (fn_fastlz1_compress)
set_option maxRecDepth 100000

structure C1FinishFacts (x : CompX) (s : CompS) (r en : Nat) (w : List Nat) : Prop where
  phys : physical (step1 x.input x.input.length s)
    = (w ++ encode1 (s.ip - r - 1) (en - 3 - s.ip)) ++ [31]
  len : physLen (step1 x.input x.input.length s)
    = (w ++ encode1 (s.ip - r - 1) (en - 3 - s.ip)).length + 1
  tab : (step1 x.input x.input.length s).htab
    = htabUpdate (htabUpdate (c1Tab x s) (hashAt x.input (en - 3)) (en - 3))
        (hashAt x.input (en - 3 + 1)) (en - 3 + 1)
  ip : (step1 x.input x.input.length s).ip = en - 1
  pend : (step1 x.input x.input.length s).pending.length = 0

structure C1EncodePre (ge : CGenv) (e : CEnv) (m₀ : Mem) (x : CompX)
    (s : CompS) (r en F : Nat) (w : List Nat) (m : Mem) : Prop where
  hF : w.length ≤ F ∧ F ≤ w.length + 1
  fin : C1FinishFacts x s r en w
  bufs : CompMem x m₀ w (c1Tab x s) m
  loc : Loc ge fn_fastlz1_compress e m₀ (compFp x F) m
    (c1Vs x (en - 3) (x.input.length - 2) w.length none (compU 0)
      none (compU (s.ip - r - 1)) none none none (compU (en - 3 - s.ip))
      (some (ptrAt x.bi x.oi s.ip)) none)

theorem c1_match_head {c : Ctx} {Q : Trace → Val → Mem → Prop} {N : Nat} {e : CEnv}
    {m₀ : Mem} {args : List Val} {x : CompX} (P : CompFixed m₀ args x)
    {s : CompS} {r en : Nat} {m : Mem} {k : Cont}
    (hP : C1MatchPre c.ge e m₀ x s r en m)
    (hexit : ∀ (m : Mem) (w : List Nat) (F : Nat), C1EncodePre c.ge e m₀ x s r en F w m →
      WpA c Q N E0 (.State fn_fastlz1_compress (c1B 15) k e m)) :
    WpA c Q N E0 (.State fn_fastlz1_compress (c1B 11) k e m) := by
  obtain ⟨hinv, hguard, hlt, hd, helo, hehi, hstep, hB, hL⟩ := hP
  have hpend := hinv.pending_lt
  have hcap : physLen s ≤ x.cap := comp_physLen_le_cap P hinv
  have hfin : C1FinishFacts x s r en (finalBytes s) := by
    refine ⟨by rw [hstep]; simp [physical, finishMatch, finalBytes, List.append_assoc],
      by rw [hstep]; simp [physLen, finishMatch, finalBytes, List.length_append],
      by rw [hstep]; rfl, by rw [hstep]; rfl, by rw [hstep]; rfl⟩
  have hF : (finalBytes s).length ≤ physLen s ∧ physLen s ≤ (finalBytes s).length + 1 := by
    rw [finalBytes_length]
    by_cases h : s.pending = [] <;> simp [h] <;> omega
  show WpA c Q N E0 (.State fn_fastlz1_compress
    (.Ssequence compPatchStmt (c1B 12)) k e m)
  refine wpA_det det_seq ?_
  refine comp_patch (Or.inl rfl) P hpend hcap (Nat.le_refl _) hB hL
    fun m hB _ hL => ?_
  refine wpA_det det_skip_seq ?_
  show WpA c Q N E0 (.State fn_fastlz1_compress (compLenSeq (c1B 15)) k e m)
  refine comp_len (Or.inl rfl) P helo hB hL fun m hB hL => ?_
  exact hexit m _ _ ⟨hF, hfin, hB, hL⟩
end SafeCompCert.CsemDirect.FastLZ
