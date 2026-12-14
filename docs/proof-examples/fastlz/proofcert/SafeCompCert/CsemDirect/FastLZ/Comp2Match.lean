import SafeCompCert.CsemDirect.FastLZ.CompHash
import SafeCompCert.CsemDirect.FastLZ.Comp2MatchMid
import SafeCompCert.CsemDirect.FastLZ.Comp2Enc

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP
open SafeCompCert.FastLZ.RefComp SafeCompCert.FastLZ.RefStep2
open SafeCompCert.FastLZRef (byteAt finishMatch finalBytes encode2 extendRun extendMatch)
open SafeCompCert.Testing.FastLZSrc (fn_fastlz2_compress)

set_option maxRecDepth 100000

theorem comp2_match {c : WP.Ctx} {Q : Trace → Val → Mem → Prop} {k : Cont}
    {N : Nat} {e : CEnv} {m₀ m : Mem} {args : List Val} {x : CompX}
    (P : CompFixed m₀ args x) {s : CompS} {i k0 r d ep : Nat}
    {hval : Option Val}
    (hg : s.ip + 13 < x.input.length) (hk0 : k0 = 3 ∨ k0 = 5)
    (hdist : r + (d + 1) = s.ip + k0) (hd : d < 73724)
    (hep : ep = if d = 0 then
        extendRun x.input (x.input.length - 2) (byteAt x.input (s.ip + k0 - 1))
          r (s.ip + k0)
      else extendMatch x.input (x.input.length - 2) 8 r (s.ip + k0))
    (hlo : s.ip + 4 ≤ ep) (hhi : ep ≤ x.input.length - 1)
    (hpend : s.pending.length < 32)
    (hinv : CInv x.input.length
      (finishMatch x.input s ep (encode2 d (ep - 3 - s.ip))))
    (hhead : HeadOk (finishMatch x.input s ep (encode2 d (ep - 3 - s.ip))))
    (hM : CompMem x m₀ (physical s) s.htab m)
    (hL : Loc c.ge fn_fastlz2_compress e m₀ (compFp x (physLen s)) m
      (compVsAt x (x.input.length - 2) i (physLen s) s.pending.length hval
        (some (ptrAt x.bi x.oi r)) (some (.Vint (Wrd.repr 32 (d + 1))))
        none none none (some (.Vint (Wrd.repr 32 k0)))
        (some (ptrAt x.bi x.oi s.ip)) none))
    (hcont : ∀ m,
      Comp2Core c.ge e m₀ x
        (finishMatch x.input s ep (encode2 d (ep - 3 - s.ip))) m →
      WpA c Q N E0 (.State fn_fastlz2_compress .Scontinue
        (.Kseq compLitSeq k) e m)) :
    WpA c Q N E0 (.State fn_fastlz2_compress comp2MatchDo
      (.Kseq comp2MatchRest k) e m) := by
  have hLcap : physLen (finishMatch x.input s ep (encode2 d (ep - 3 - s.ip)))
      ≤ x.cap := comp_physLen_le_cap P hinv
  have hbase : (finalBytes s).length + (encode2 d (ep - 3 - s.ip)).length + 1
      = physLen (finishMatch x.input s ep (encode2 d (ep - 3 - s.ip))) := by
    rw [physLen_finishMatch]
    unfold finalBytes
    by_cases hp : s.pending = [] <;> simp [hp, List.length_append] <;> omega
  have hL := comp_loc_enlarge hL (physLen_finishMatch_ge x.input s ep (encode2 d (ep - 3 - s.ip)))
  refine comp2_match_front P hk0 hg hdist hd hep hM hL ?_
  intro m hM hL
  refine comp2_match_patch P hlo hpend hLcap
    (physLen_finishMatch_ge x.input s ep (encode2 d (ep - 3 - s.ip))) hM hL ?_
  intro m hM hL
  refine comp2_encode P hLcap (by omega)
    (by have := P.hp.len_le_int; omega) (by omega) hM hL ?_
  intro m hM hL
  refine wpA_det det_skip_seq ?_
  change WpA c Q N E0 (.State fn_fastlz2_compress compBoundarySeq k e m)
  refine comp_match_boundary (p := ep - 3) (hval := hval) (anchor := some (ptrAt x.bi x.oi s.ip)) (Or.inr rfl) P (by omega) hLcap ?_ hM ?_ ?_
  · simp only [List.length_append]
    omega
  · have : (finalBytes s ++ encode2 d (ep - 3 - s.ip)).length
        = (finalBytes s).length + (encode2 d (ep - 3 - s.ip)).length :=
      List.length_append ..
    rwa [this]
  intro m hM hL
  refine hcont m ⟨hinv, hhead, ?_, ?_⟩
  · show CompMem x m₀
      (physical (finishMatch x.input s ep (encode2 d (ep - 3 - s.ip))))
      (finishMatch x.input s ep (encode2 d (ep - 3 - s.ip))).htab m
    have hbuf : physical (finishMatch x.input s ep (encode2 d (ep - 3 - s.ip)))
        = (finalBytes s ++ encode2 d (ep - 3 - s.ip)) ++ [31] := by
      unfold finishMatch physical finalBytes
      dsimp only
    rw [hbuf]
    exact hM
  · show Loc c.ge fn_fastlz2_compress e m₀
      (compFp x (physLen (finishMatch x.input s ep (encode2 d (ep - 3 - s.ip))))) m
      (compVsAt x (x.input.length - 2) (ep - 1)
        (physLen (finishMatch x.input s ep (encode2 d (ep - 3 - s.ip)))) 0
        none none none none none none none none none)
    have e1 : ep - 3 + 2 = ep - 1 := by omega
    have e2 : (finalBytes s ++ encode2 d (ep - 3 - s.ip)).length + 1
        = physLen (finishMatch x.input s ep (encode2 d (ep - 3 - s.ip))) := by
      simp only [List.length_append]
      omega
    rwa [e1, e2] at hL

end SafeCompCert.CsemDirect.FastLZ
