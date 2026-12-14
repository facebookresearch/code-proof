import SafeCompCert.CsemDirect.FastLZ.Comp2StepFar

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP
open SafeCompCert.FastLZ.RefComp SafeCompCert.FastLZ.RefStep2
open SafeCompCert.FastLZRef (byteAt hashAt htabUpdate Htab finishMatch
  encode2 step2 extendRun extendMatch)
open SafeCompCert.Testing.FastLZSrc (fn_fastlz2_compress)

set_option maxRecDepth 100000

variable {c : Ctx} {Q : Trace → Val → Mem → Prop} {N : Nat} {e : CEnv}
  {m₀ : Mem} {args : List Val} {x : CompX} {s : CompS}

abbrev c2sStepCont (c : Ctx) (Q : Trace → Val → Mem → Prop) (N : Nat) (e : CEnv)
    (m₀ : Mem) (x : CompX) (s : CompS) : Prop :=
  ∀ m, Comp2Core c.ge e m₀ x (step2 x.input x.input.length s) m →
    WpA c Q N E0 (.State fn_fastlz2_compress comp2Loop (.Kseq comp2Tail .Kstop) e m)

private theorem c2s_literalExit (P : CompFixed m₀ args x) {m : Mem} {r : Nat}
    {hval : Option Val} (hinv : CInv x.input.length s) (hhead : HeadOk s)
    (hg : s.ip + 13 < x.input.length) (hrun : ¬ RunCond2 x.input s.ip)
    (hcand : ¬ CandCond2 x.input s.ip (s.htab (hashAt x.input s.ip)))
    (hM : CompMem x m₀ (physical s) (htabUpdate s.htab (hashAt x.input s.ip) s.ip) m)
    (hL : Loc c.ge fn_fastlz2_compress e m₀ (compFp x (physLen s)) m
      (c2sCandVs x s.ip r (physLen s) s.pending.length hval))
    (hcont : c2sStepCont c Q N e m₀ x s) :
    WpA c Q N E0 (.State fn_fastlz2_compress compLitDo
      (.Kseq compLitRest c2sLoopK) e m) := by
  have h1 := (cInv_step2 hinv P.hp.input_in.bytes hg).1
  have h2 := headOk_step2 (input := x.input) (n := x.input.length) hinv.pending_lt hhead
  rw [step2_literal hrun hcand] at h1 h2
  refine comp2_literal
    (s := { s with htab := htabUpdate s.htab (hashAt x.input s.ip) s.ip }) P
    (by dsimp only; omega) hinv.pending_lt h1 h2 hM hL fun m hcore => ?_
  refine wpA_det det_skip_while ?_
  rw [← comp2Loop_eq]
  refine hcont m ?_
  rw [step2_literal hrun hcand]
  exact hcore

private theorem c2s_matchCont {ep : Nat} {s₁ : CompS} {d : Nat}
    (hstep : step2 x.input x.input.length s
      = finishMatch x.input s₁ ep (encode2 d (ep - 3 - s₁.ip)))
    (hcont : c2sStepCont c Q N e m₀ x s) (m : Mem)
    (hcore : Comp2Core c.ge e m₀ x
      (finishMatch x.input s₁ ep (encode2 d (ep - 3 - s₁.ip))) m) :
    WpA c Q N E0 (.State fn_fastlz2_compress .Scontinue
      (.Kseq compLitSeq c2sLoopK) e m) := by
  refine wpA_det det_continue_seq ?_
  refine wpA_det det_continue_while ?_
  rw [← comp2Loop_eq]
  refine hcont m ?_
  rw [hstep]
  exact hcore

private theorem c2s_runExit (P : CompFixed m₀ args x)
    (hMatch : Comp2MatchHandler (c := c) (Q := Q) (N := N) (e := e) (m₀ := m₀) (x := x))
    {m : Mem} (hinv : CInv x.input.length s) (hhead : HeadOk s)
    (hg : s.ip + 13 < x.input.length) (hrun : RunCond2 x.input s.ip)
    (hM : CompMem x m₀ (physical s) s.htab m)
    (hL : Loc c.ge fn_fastlz2_compress e m₀ (compFp x (physLen s)) m
      (compVsAt x (x.input.length - 2) (s.ip + 3) (physLen s) s.pending.length none
        (some (ptrAt x.bi x.oi (s.ip + 2))) (some (.Vint (Wrd.repr 32 1)))
        none none none (some (.Vint (Wrd.repr 32 3)))
        (some (ptrAt x.bi x.oi s.ip)) none))
    (hcont : c2sStepCont c Q N e m₀ x s) :
    WpA c Q N E0 (.State fn_fastlz2_compress comp2MatchDo
      (.Kseq comp2MatchRest c2sLoopK) e m) := by
  have he := run2_endpoint (input := x.input) (n := x.input.length) (a := s.ip) hg
  have h1 := (cInv_step2 hinv P.hp.input_in.bytes hg).1
  have h2 := headOk_step2 (input := x.input) (n := x.input.length) hinv.pending_lt hhead
  rw [step2_run hrun] at h1 h2
  exact hMatch s (s.ip + 3) 3 (s.ip + 2) 0
    (extendRun x.input (x.input.length - 2) (byteAt x.input (s.ip + 2)) (s.ip + 2)
      (s.ip + 3)) none m hg (.inl rfl) (by omega) (by omega)
    rfl he.1 (by omega) hinv.pending_lt h1 h2 hM hL
    (c2s_matchCont (step2_run hrun) hcont)

private theorem c2s_candExit (P : CompFixed m₀ args x)
    (hMatch : Comp2MatchHandler (c := c) (Q := Q) (N := N) (e := e) (m₀ := m₀) (x := x))
    {m : Mem} {r k0 ep : Nat} {hval : Option Val}
    (hinv : CInv x.input.length s) (hhead : HeadOk s)
    (hg : s.ip + 13 < x.input.length) (hc : CandCond2 x.input s.ip r)
    (hd1 : s.ip - r ≠ 1) (hk0 : k0 = 3 ∨ k0 = 5)
    (hep : ep = extendMatch x.input (x.input.length - 2) 8 (r + k0) (s.ip + k0))
    (hlo : s.ip + 4 ≤ ep) (hhi : ep ≤ x.input.length - 1)
    (hstep : step2 x.input x.input.length s = finishMatch x.input
      { s with htab := htabUpdate s.htab (hashAt x.input s.ip) s.ip } ep
      (encode2 (s.ip - r - 1) (ep - 3 - s.ip)))
    (hM : CompMem x m₀ (physical s) (htabUpdate s.htab (hashAt x.input s.ip) s.ip) m)
    (hL : Loc c.ge fn_fastlz2_compress e m₀ (compFp x (physLen s)) m
      (compVsAt x (x.input.length - 2) s.ip (physLen s) s.pending.length hval
        (some (ptrAt x.bi x.oi (r + k0)))
        (some (.Vint (Wrd.repr 32 ((s.ip - r : Nat) : Int)))) none none none
        (some (.Vint (Wrd.repr 32 k0))) (some (ptrAt x.bi x.oi s.ip)) none))
    (hcont : c2sStepCont c Q N e m₀ x s) :
    WpA c Q N E0 (.State fn_fastlz2_compress comp2MatchDo
      (.Kseq comp2MatchRest c2sLoopK) e m) := by
  have hr : r < s.ip := hc.1
  have hd : s.ip - r < 73725 := hc.2.1
  have h1 := (cInv_step2 hinv P.hp.input_in.bytes hg).1
  have h2 := headOk_step2 (input := x.input) (n := x.input.length) hinv.pending_lt hhead
  rw [hstep] at h1 h2
  refine hMatch { s with htab := htabUpdate s.htab (hashAt x.input s.ip) s.ip } s.ip k0
    (r + k0) (s.ip - r - 1) ep hval m hg hk0 (by dsimp only; omega) (by omega)
    ?_ hlo hhi hinv.pending_lt h1 h2 hM ?_ (c2s_matchCont hstep hcont)
  · rw [ite_eq_right (by omega : s.ip - r - 1 ≠ 0)]; exact hep
  · rw [show s.ip - r - 1 + 1 = s.ip - r by omega]; exact hL

private theorem c2s_notCand_bad {a r : Nat} (hr : r < a)
    (h : c2sCandBad x.input a r) : ¬ CandCond2 x.input a r := by
  intro hc
  rcases h with h | h | h | h | h
  · omega
  · have := hc.2.1; omega
  · exact h hc.2.2.1
  · exact h hc.2.2.2.1
  · exact h hc.2.2.2.2.1

private theorem c2s_cand_of {a r : Nat} (hr : r < a)
    (h : ¬ c2sCandBad x.input a r)
    (h5 : a - r < 8191 ∨ (byteAt x.input (r + 3) = byteAt x.input (a + 3)
      ∧ byteAt x.input (r + 4) = byteAt x.input (a + 4))) :
    CandCond2 x.input a r := by
  have hB : ¬ 73725 ≤ a - r := fun hh => h (.inr (.inl hh))
  have hC : ¬ byteAt x.input r ≠ byteAt x.input a := fun hh => h (.inr (.inr (.inl hh)))
  have hD : ¬ byteAt x.input (r + 1) ≠ byteAt x.input (a + 1) :=
    fun hh => h (.inr (.inr (.inr (.inl hh))))
  have hE : ¬ byteAt x.input (r + 2) ≠ byteAt x.input (a + 2) :=
    fun hh => h (.inr (.inr (.inr (.inr hh))))
  exact ⟨hr, by omega, by omega, by omega, by omega, h5⟩

private theorem c2s_notCand_five {a r : Nat} (hfar : 8191 ≤ a - r)
    (h : c2sFiveBad x.input a r) : ¬ CandCond2 x.input a r := by
  intro hc
  have h5 := candCond2_five hc hfar
  rcases h with h | h
  · exact h h5.1.symm
  · exact h h5.2.symm

private theorem c2s_five_eq {a r : Nat} (h : ¬ c2sFiveBad x.input a r) :
    byteAt x.input (r + 3) = byteAt x.input (a + 3)
      ∧ byteAt x.input (r + 4) = byteAt x.input (a + 4) :=
  by
  have hC : ¬ byteAt x.input (a + 3) ≠ byteAt x.input (r + 3) := fun hh => h (.inl hh)
  have hD : ¬ byteAt x.input (a + 4) ≠ byteAt x.input (r + 4) := fun hh => h (.inr hh)
  exact ⟨by omega, by omega⟩

theorem comp2_step (P : CompFixed m₀ args x)
    (hMatch : Comp2MatchHandler (c := c) (Q := Q) (N := N) (e := e) (m₀ := m₀) (x := x))
    {m : Mem} (hcore : Comp2Core c.ge e m₀ x s m)
    (hg : s.ip + 13 < x.input.length)
    (hcont : ∀ m, Comp2Core c.ge e m₀ x (step2 x.input x.input.length s) m →
      WpA c Q N E0 (.State fn_fastlz2_compress comp2Loop (.Kseq comp2Tail .Kstop) e m)) :
    WpA c Q N E0 (.State fn_fastlz2_compress comp2LoopBody
      (.Kwhile2 comp2LoopExpr comp2LoopBody (.Kseq comp2Tail .Kstop)) e m) := by
  obtain ⟨hinv, hhead, hM, hL⟩ := hcore
  have hr_lt := hinv.htab_lt (hashAt x.input s.ip)
  rw [c2sBody_eq]
  refine wpA_det det_seq ?_
  refine c2s_len P hM hL fun m hM hL => ?_
  refine wpA_det det_skip_seq ?_
  rw [c2sRest1_eq]
  refine wpA_det det_seq ?_
  refine c2s_anchor P hM hL fun m hM hL => ?_
  refine wpA_det det_skip_seq ?_
  rw [c2sRest2_eq]
  refine wpA_det det_seq ?_
  refine c2s_runIf P hinv.two_le_ip hg hM hL ?_ ?_
  · intro hrun
    refine c2s_runThen P hinv.two_le_ip rfl hM hL fun m hM hL => ?_
    exact c2s_runExit P hMatch hinv hhead hg hrun hM hL hcont
  · intro hrun
    refine wpA_det det_skip_seq ?_
    rw [c2sRest3_eq]
    refine wpA_det det_seq ?_
    refine comp_hash (Or.inr rfl) P (by omega) hM hL fun m hM hL => ?_
    refine wpA_det det_skip_seq ?_
    rw [c2sRest4_eq]
    refine wpA_det det_seq ?_
    refine c2s_ref P (hashAt_lt_8192 x.input s.ip) hM hL fun m hM hL => ?_
    refine wpA_det det_skip_seq ?_
    rw [c2sRest5_eq]
    refine wpA_det det_seq ?_
    refine c2s_tab P (hashAt_lt_8192 x.input s.ip) hM hL fun m hM hL => ?_
    refine wpA_det det_skip_seq ?_
    rw [c2sRest6_eq]
    refine wpA_det det_seq ?_
    refine c2s_dist P (by omega) hM hL fun m hM hL => ?_
    refine wpA_det det_skip_seq ?_
    rw [c2sRest7_eq]
    refine wpA_det det_seq ?_
    refine c2s_candIf P (by omega) hg hM hL ?_ ?_
    · intro hbad
      refine c2s_gotoLiteral rfl ?_
      exact c2s_literalExit P hinv hhead hg hrun (c2s_notCand_bad hr_lt hbad) hM hL hcont
    · intro hok
      refine wpA_det det_skip_seq ?_
      rw [c2sRest8_eq]
      refine wpA_det det_seq ?_
      refine c2s_farIf P hg hL ?_ ?_
      · intro hfar
        rw [c2sFarThen_eq]
        refine wpA_det det_seq ?_
        refine c2s_fiveIf P (by omega) hg hM hL ?_ ?_
        · intro hbad
          refine c2s_gotoLiteralFive rfl ?_
          exact c2s_literalExit P hinv hhead hg hrun
            (c2s_notCand_five hfar hbad) hM hL hcont
        · intro hgood
          refine wpA_det det_skip_seq ?_
          refine c2s_fiveRest P hM hL fun m hM hL => ?_
          refine wpA_det det_skip_seq ?_
          rw [c2sMatchSeq_eq]
          refine wpA_det det_seq ?_
          refine wpA_det det_label ?_
          have hc := c2s_cand_of hr_lt hok (.inr (c2s_five_eq hgood))
          have he := match5_endpoint (input := x.input) (n := x.input.length)
            (a := s.ip) (r := s.htab (hashAt x.input s.ip)) hg
          exact c2s_candExit P hMatch hinv hhead hg hc (candCond2_dist_ne_one hrun hc)
            (.inr rfl) rfl (by omega) he.2 (step2_five hrun hc hfar) hM hL hcont
      · intro hfar
        refine c2s_nearRef P hM hL fun m hM hL => ?_
        refine wpA_det det_skip_seq ?_
        rw [c2sMatchSeq_eq]
        refine wpA_det det_seq ?_
        refine wpA_det det_label ?_
        have hc := c2s_cand_of hr_lt hok (.inl (by omega))
        have he := match3_endpoint (input := x.input) (n := x.input.length)
          (a := s.ip) (r := s.htab (hashAt x.input s.ip)) hg
        exact c2s_candExit P hMatch hinv hhead hg hc (candCond2_dist_ne_one hrun hc)
          (.inl rfl) rfl he.1 (by omega) (step2_near hrun hc (by omega)) hM hL hcont

end SafeCompCert.CsemDirect.FastLZ
