import SafeCompCert.CsemDirect.FastLZ.RefState

namespace SafeCompCert.FastLZ.RefStep2

open SafeCompCert.FastLZRef
open SafeCompCert.FastLZ.RefEncode
open SafeCompCert.FastLZ.RefComp

abbrev RunCond2 (input : List Nat) (a : Nat) : Prop :=
  byteAt input a = byteAt input (a - 1) ∧ byteAt input a = byteAt input (a + 1)
    ∧ byteAt input (a + 1) = byteAt input (a + 2)

abbrev CandCond2 (input : List Nat) (a r : Nat) : Prop :=
  r < a ∧ a - r < 73725 ∧ byteAt input r = byteAt input a
    ∧ byteAt input (r + 1) = byteAt input (a + 1)
    ∧ byteAt input (r + 2) = byteAt input (a + 2)
    ∧ (a - r < 8191 ∨ (byteAt input (r + 3) = byteAt input (a + 3)
        ∧ byteAt input (r + 4) = byteAt input (a + 4)))

theorem candCond2_five {input : List Nat} {a r : Nat} (hc : CandCond2 input a r)
    (hd : 8191 ≤ a - r) :
    byteAt input (r + 3) = byteAt input (a + 3)
      ∧ byteAt input (r + 4) = byteAt input (a + 4) := by
  cases hc.2.2.2.2.2 with
  | inl h => omega
  | inr h => exact h

theorem candCond2_dist_ne_one {input : List Nat} {a r : Nat}
    (hr : ¬ RunCond2 input a) (hc : CandCond2 input a r) : a - r ≠ 1 := by
  intro hd
  apply hr
  have h0 := hc.2.2.1
  have h1 := hc.2.2.2.1
  have h2 := hc.2.2.2.2.1
  have e0 : r = a - 1 := by omega
  have e1 : r + 1 = a := by omega
  have e2 : r + 2 = a + 1 := by omega
  rw [e0] at h0; rw [e1] at h1; rw [e2] at h2
  exact ⟨h0.symm, h1, h2⟩

theorem step2_run {input : List Nat} {n : Nat} {s : CState}
    (h : RunCond2 input s.ip) :
    step2 input n s = finishMatch input s
      (extendRun input (n - 2) (byteAt input (s.ip + 2)) (s.ip + 2) (s.ip + 3))
      (encode2 0 (extendRun input (n - 2) (byteAt input (s.ip + 2)) (s.ip + 2)
        (s.ip + 3) - 3 - s.ip)) := by
  unfold step2; dsimp only; rw [ite_eq_left h]

theorem step2_literal {input : List Nat} {n : Nat} {s : CState}
    (hr : ¬ RunCond2 input s.ip)
    (hc : ¬ CandCond2 input s.ip (s.htab (hashAt input s.ip))) :
    step2 input n s =
      { pushLiteral { s with htab := htabUpdate s.htab (hashAt input s.ip) s.ip }
          (byteAt input s.ip) with ip := s.ip + 1 } := by
  unfold step2; dsimp only; rw [ite_eq_right hr, ite_eq_right hc]

theorem step2_match {input : List Nat} {n : Nat} {s : CState}
    (hr : ¬ RunCond2 input s.ip)
    (hc : CandCond2 input s.ip (s.htab (hashAt input s.ip))) :
    step2 input n s = finishMatch input
      { s with htab := htabUpdate s.htab (hashAt input s.ip) s.ip }
      (if s.ip - s.htab (hashAt input s.ip) = 1 then
         extendRun input (n - 2) (byteAt input (s.ip + 2))
           (s.htab (hashAt input s.ip) + 3) (s.ip + 3)
       else extendMatch input (n - 2) 8
         (s.htab (hashAt input s.ip)
           + if 8191 ≤ s.ip - s.htab (hashAt input s.ip) then 5 else 3)
         (s.ip + if 8191 ≤ s.ip - s.htab (hashAt input s.ip) then 5 else 3))
      (encode2 (s.ip - s.htab (hashAt input s.ip) - 1)
        ((if s.ip - s.htab (hashAt input s.ip) = 1 then
            extendRun input (n - 2) (byteAt input (s.ip + 2))
              (s.htab (hashAt input s.ip) + 3) (s.ip + 3)
          else extendMatch input (n - 2) 8
            (s.htab (hashAt input s.ip)
              + if 8191 ≤ s.ip - s.htab (hashAt input s.ip) then 5 else 3)
            (s.ip + if 8191 ≤ s.ip - s.htab (hashAt input s.ip) then 5 else 3))
          - 3 - s.ip)) := by
  unfold step2; dsimp only; rw [ite_eq_right hr, ite_eq_left hc]

theorem step2_near {input : List Nat} {n : Nat} {s : CState}
    (hr : ¬ RunCond2 input s.ip)
    (hc : CandCond2 input s.ip (s.htab (hashAt input s.ip)))
    (hd : s.ip - s.htab (hashAt input s.ip) < 8191) :
    step2 input n s = finishMatch input
      { s with htab := htabUpdate s.htab (hashAt input s.ip) s.ip }
      (extendMatch input (n - 2) 8 (s.htab (hashAt input s.ip) + 3) (s.ip + 3))
      (encode2 (s.ip - s.htab (hashAt input s.ip) - 1)
        (extendMatch input (n - 2) 8 (s.htab (hashAt input s.ip) + 3)
          (s.ip + 3) - 3 - s.ip)) := by
  rw [step2_match hr hc, ite_eq_right (candCond2_dist_ne_one hr hc),
    ite_eq_right (show ¬ 8191 ≤ s.ip - s.htab (hashAt input s.ip) by omega)]

theorem step2_five {input : List Nat} {n : Nat} {s : CState}
    (hr : ¬ RunCond2 input s.ip)
    (hc : CandCond2 input s.ip (s.htab (hashAt input s.ip)))
    (hd : 8191 ≤ s.ip - s.htab (hashAt input s.ip)) :
    step2 input n s = finishMatch input
      { s with htab := htabUpdate s.htab (hashAt input s.ip) s.ip }
      (extendMatch input (n - 2) 8 (s.htab (hashAt input s.ip) + 5) (s.ip + 5))
      (encode2 (s.ip - s.htab (hashAt input s.ip) - 1)
        (extendMatch input (n - 2) 8 (s.htab (hashAt input s.ip) + 5)
          (s.ip + 5) - 3 - s.ip)) := by
  rw [step2_match hr hc, ite_eq_right (candCond2_dist_ne_one hr hc),
    ite_eq_left hd]

theorem step2_dist8191 {input : List Nat} {n : Nat} {s : CState}
    (hr : ¬ RunCond2 input s.ip)
    (hc : CandCond2 input s.ip (s.htab (hashAt input s.ip)))
    (hd : s.ip - s.htab (hashAt input s.ip) = 8191) :
    step2 input n s = finishMatch input
      { s with htab := htabUpdate s.htab (hashAt input s.ip) s.ip }
      (extendMatch input (n - 2) 8 (s.htab (hashAt input s.ip) + 5) (s.ip + 5))
      (encode2 8190
        (extendMatch input (n - 2) 8 (s.htab (hashAt input s.ip) + 5)
          (s.ip + 5) - 3 - s.ip)) := by
  rw [step2_five hr hc (by omega),
    show s.ip - s.htab (hashAt input s.ip) - 1 = 8190 by omega]

theorem step2_far {input : List Nat} {n : Nat} {s : CState}
    (hr : ¬ RunCond2 input s.ip)
    (hc : CandCond2 input s.ip (s.htab (hashAt input s.ip)))
    (hd : 8192 ≤ s.ip - s.htab (hashAt input s.ip)) :
    step2 input n s = finishMatch input
      { s with htab := htabUpdate s.htab (hashAt input s.ip) s.ip }
      (extendMatch input (n - 2) 8 (s.htab (hashAt input s.ip) + 5) (s.ip + 5))
      (encode2 (s.ip - s.htab (hashAt input s.ip) - 1)
        (extendMatch input (n - 2) 8 (s.htab (hashAt input s.ip) + 5)
          (s.ip + 5) - 3 - s.ip)) :=
  step2_five hr hc (by omega)

theorem run2_endpoint {input : List Nat} {n a : Nat} (hg : a + 13 < n) :
    a + 4 ≤ extendRun input (n - 2) (byteAt input (a + 2)) (a + 2) (a + 3)
      ∧ extendRun input (n - 2) (byteAt input (a + 2)) (a + 2) (a + 3) ≤ n - 2 :=
  ⟨extendRun_succ_le (by omega) rfl, extendRun_le (by omega)⟩

theorem match3_endpoint {input : List Nat} {n a r : Nat} (hg : a + 13 < n) :
    a + 4 ≤ extendMatch input (n - 2) 8 (r + 3) (a + 3)
      ∧ extendMatch input (n - 2) 8 (r + 3) (a + 3) ≤ n - 2 :=
  ⟨extendMatch_succ_le (by omega), extendMatch_le (by omega) (by omega)⟩

theorem match5_endpoint {input : List Nat} {n a r : Nat} (hg : a + 13 < n) :
    a + 6 ≤ extendMatch input (n - 2) 8 (r + 5) (a + 5)
      ∧ extendMatch input (n - 2) 8 (r + 5) (a + 5) ≤ n - 1 :=
  ⟨extendMatch_succ_le (by omega), extendMatch_le (by omega) (by omega)⟩

theorem match3_covered {input : List Nat} {n a r : Nat} (hc : CandCond2 input a r) :
    ∀ j, j < extendMatch input (n - 2) 8 (r + 3) (a + 3) - 1 - a →
      byteAt input (r + j) = byteAt input (a + j) :=
  match3_covered_of hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1

theorem match5_covered {input : List Nat} {n a r : Nat} (hc : CandCond2 input a r)
    (hd : 8191 ≤ a - r) :
    ∀ j, j < extendMatch input (n - 2) 8 (r + 5) (a + 5) - 1 - a →
      byteAt input (r + j) = byteAt input (a + j) :=
  extendMatch_covered_of_pre (fun j hj => by
    have h5 := candCond2_five hc hd
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    cases this with
    | inl h => subst h; simpa using hc.2.2.1
    | inr h => cases h with
      | inl h => subst h; exact hc.2.2.2.1
      | inr h => cases h with
        | inl h => subst h; exact hc.2.2.2.2.1
        | inr h => cases h with
          | inl h => subst h; exact h5.1
          | inr h => subst h; exact h5.2)

theorem run2_byteAt {input : List Nat} {n a i : Nat} (ha : 1 ≤ a)
    (hr : RunCond2 input a) (hlo : a - 1 ≤ i)
    (hhi : i < extendRun input (n - 2) (byteAt input (a + 2)) (a + 2) (a + 3) - 1) :
    byteAt input i = byteAt input (a + 2) :=
  run_byteAt_of ha (hr.1.symm.trans (hr.2.1.trans hr.2.2))
    (hr.2.1.trans hr.2.2) hr.2.2 hlo hhi

theorem run2_covered {input : List Nat} {n a : Nat} (ha : 1 ≤ a)
    (hr : RunCond2 input a) :
    ∀ j, j < extendRun input (n - 2) (byteAt input (a + 2)) (a + 2) (a + 3) - 1 - a →
      byteAt input (a - 1 + j) = byteAt input (a + j) :=
  run_covered_of ha (hr.1.symm.trans (hr.2.1.trans hr.2.2))
    (hr.2.1.trans hr.2.2) hr.2.2

theorem headOk_step2 {input : List Nat} {n : Nat} {s : CState}
    (hpend : s.pending.length < 32) (h : HeadOk s) : HeadOk (step2 input n s) := by
  by_cases hr : RunCond2 input s.ip
  · rw [step2_run hr]; exact headOk_finishMatch hpend h
  · by_cases hc : CandCond2 input s.ip (s.htab (hashAt input s.ip))
    · rw [step2_match hr hc]; exact headOk_finishMatch hpend h
    · rw [step2_literal hr hc]; exact headOk_pushLiteral h

theorem physLen_step2_ge (input : List Nat) (n : Nat) (s : CState) :
    physLen s ≤ physLen (step2 input n s) := by
  by_cases hr : RunCond2 input s.ip
  · rw [step2_run hr]; exact physLen_finishMatch_ge _ _ _ _
  · by_cases hc : CandCond2 input s.ip (s.htab (hashAt input s.ip))
    · rw [step2_match hr hc]
      show physLen { s with htab := htabUpdate s.htab (hashAt input s.ip) s.ip } ≤ _
      exact physLen_finishMatch_ge _ _ _ _
    · rw [step2_literal hr hc]
      show physLen { s with htab := htabUpdate s.htab (hashAt input s.ip) s.ip } ≤
        physLen (pushLiteral { s with htab := htabUpdate s.htab (hashAt input s.ip) s.ip }
          (byteAt input s.ip))
      exact physLen_pushLiteral_ge _ _

theorem step2_out_prefix (input : List Nat) (n : Nat) (s : CState) :
    s.out <+: (step2 input n s).out := by
  by_cases hr : RunCond2 input s.ip
  · rw [step2_run hr]; exact finishMatch_out_prefix _ _ _ _
  · by_cases hc : CandCond2 input s.ip (s.htab (hashAt input s.ip))
    · rw [step2_match hr hc]
      show ({ s with htab := htabUpdate s.htab (hashAt input s.ip) s.ip }).out <+: _
      exact finishMatch_out_prefix _ _ _ _
    · rw [step2_literal hr hc]
      show ({ s with htab := htabUpdate s.htab (hashAt input s.ip) s.ip }).out <+:
        (pushLiteral { s with htab := htabUpdate s.htab (hashAt input s.ip) s.ip }
          (byteAt input s.ip)).out
      exact pushLiteral_out_prefix _ _

private theorem finish2_ok {n : Nat} {input : List Nat} {s : CState} {e d : Nat}
    (h2 : 2 ≤ s.ip) (hpend : s.pending.length < 32)
    (hpot : 32 * physLen s + s.pending.length ≤ 33 * s.ip + 32)
    (hout : IsBytes s.out) (hpb : IsBytes s.pending)
    (htab : ∀ k, s.htab k < e - 1) (hlo : s.ip + 4 ≤ e) (hhi : e + 1 ≤ n)
    (hd : d < 73727) (hfar : 8191 ≤ d → s.ip + 6 ≤ e) :
    CInv n (finishMatch input s e (encode2 d (e - 3 - s.ip)))
      ∧ s.ip < (finishMatch input s e (encode2 d (e - 3 - s.ip))).ip
      ∧ (finishMatch input s e (encode2 d (e - 3 - s.ip))).ip + 2 ≤ n
      ∧ physLen s ≤ physLen (finishMatch input s e (encode2 d (e - 3 - s.ip))) := by
  have hcost := encode2_length_le (d := d) (len := e - 3 - s.ip) (by omega)
    (fun h => by have := hfar h; omega)
  exact ⟨cInv_finishMatch_of h2 (by omega) (by omega) hpend htab hpot (by omega)
      hout hpb (encode2_isBytes hd),
    by show s.ip < e - 1; omega, by show e - 1 + 2 ≤ n; omega,
    physLen_finishMatch_ge _ _ _ _⟩

theorem cInv_step2 {input : List Nat} {n : Nat} {s : CState}
    (h : CInv n s) (hb : IsBytes input) (hg : s.ip + 13 < n) :
    CInv n (step2 input n s) ∧ s.ip < (step2 input n s).ip
      ∧ (step2 input n s).ip + 2 ≤ n ∧ physLen s ≤ physLen (step2 input n s) := by
  by_cases hr : RunCond2 input s.ip
  · have he := run2_endpoint (input := input) hg
    rw [step2_run hr]
    exact finish2_ok h.two_le_ip h.pending_lt h.potential h.out_bytes
      h.pending_bytes (fun k => by have := h.htab_lt k; omega) he.1 (by omega)
      (by omega) (fun hd => by omega)
  · by_cases hc : CandCond2 input s.ip (s.htab (hashAt input s.ip))
    · by_cases hd : s.ip - s.htab (hashAt input s.ip) < 8191
      · have he := match3_endpoint (input := input)
          (r := s.htab (hashAt input s.ip)) hg
        rw [step2_near hr hc hd]
        exact finish2_ok h.two_le_ip h.pending_lt h.potential h.out_bytes
          h.pending_bytes
          (htabUpdate_lt (fun k => by have := h.htab_lt k; omega) (by omega))
          he.1 (by omega) (by omega) (fun hf => by omega)
      · have he := match5_endpoint (input := input)
          (r := s.htab (hashAt input s.ip)) hg
        have hdist := hc.2.1
        rw [step2_five hr hc (by omega)]
        exact finish2_ok h.two_le_ip h.pending_lt h.potential h.out_bytes
          h.pending_bytes
          (htabUpdate_lt (fun k => by have := h.htab_lt k; omega) (by omega))
          (by dsimp only; omega) (by omega) (by omega) (fun _ => he.1)
    · rw [step2_literal hr hc]
      exact ⟨cInv_literal_insert h (by omega) (byteAt_lt hb _),
        by show s.ip < s.ip + 1; omega, by show s.ip + 1 + 2 ≤ n; omega,
        by
          show physLen { s with htab := htabUpdate s.htab (hashAt input s.ip) s.ip } ≤
        physLen (pushLiteral { s with htab := htabUpdate s.htab (hashAt input s.ip) s.ip }
          (byteAt input s.ip))
          exact physLen_pushLiteral_ge _ _⟩

end SafeCompCert.FastLZ.RefStep2
