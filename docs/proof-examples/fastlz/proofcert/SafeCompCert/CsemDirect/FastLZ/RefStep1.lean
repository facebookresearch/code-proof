import SafeCompCert.CsemDirect.FastLZ.RefState

namespace SafeCompCert.FastLZ.RefStep1

open SafeCompCert.FastLZRef
open SafeCompCert.FastLZ.RefEncode
open SafeCompCert.FastLZ.RefComp

theorem step1_literal {input : List Nat} {n : Nat} {s : CState} {r : Nat}
    (hr : r = s.htab (hashAt input s.ip))
    (h : ¬ (r < s.ip ∧ s.ip - r < 8192 ∧ byteAt input r = byteAt input s.ip
      ∧ byteAt input (r + 1) = byteAt input (s.ip + 1)
      ∧ byteAt input (r + 2) = byteAt input (s.ip + 2))) :
    step1 input n s =
      { pushLiteral { s with htab := htabUpdate s.htab (hashAt input s.ip) s.ip }
          (byteAt input s.ip) with ip := s.ip + 1 } := by
  unfold step1
  dsimp only
  rw [← hr]
  simp only [h, ↓reduceIte]

theorem step1_match_run {input : List Nat} {n : Nat} {s : CState} {r : Nat}
    (hr : r = s.htab (hashAt input s.ip)) (hlt : r < s.ip)
    (hd : s.ip - r < 8192) (h0 : byteAt input r = byteAt input s.ip)
    (h1 : byteAt input (r + 1) = byteAt input (s.ip + 1))
    (h2 : byteAt input (r + 2) = byteAt input (s.ip + 2))
    (hrun : s.ip - r = 1) :
    step1 input n s =
      finishMatch input
        { s with htab := htabUpdate s.htab (hashAt input s.ip) s.ip }
        (extendRun input (n - 2) (byteAt input (s.ip + 2)) (r + 3) (s.ip + 3))
        (encode1 (s.ip - r - 1)
          (extendRun input (n - 2) (byteAt input (s.ip + 2)) (r + 3)
            (s.ip + 3) - 3 - s.ip)) := by
  unfold step1
  dsimp only
  rw [← hr]
  have hc : r < s.ip ∧ s.ip - r < 8192 ∧ byteAt input r = byteAt input s.ip
      ∧ byteAt input (r + 1) = byteAt input (s.ip + 1)
      ∧ byteAt input (r + 2) = byteAt input (s.ip + 2) := ⟨hlt, hd, h0, h1, h2⟩
  simp [hc, hrun]

theorem step1_match_nonrun {input : List Nat} {n : Nat} {s : CState} {r : Nat}
    (hr : r = s.htab (hashAt input s.ip)) (hlt : r < s.ip)
    (hd : s.ip - r < 8192) (h0 : byteAt input r = byteAt input s.ip)
    (h1 : byteAt input (r + 1) = byteAt input (s.ip + 1))
    (h2 : byteAt input (r + 2) = byteAt input (s.ip + 2))
    (hrun : s.ip - r ≠ 1) :
    step1 input n s =
      finishMatch input
        { s with htab := htabUpdate s.htab (hashAt input s.ip) s.ip }
        (extendMatch input (n - 2) 8 (r + 3) (s.ip + 3))
        (encode1 (s.ip - r - 1)
          (extendMatch input (n - 2) 8 (r + 3) (s.ip + 3) - 3 - s.ip)) := by
  unfold step1
  dsimp only
  rw [← hr]
  have hc : r < s.ip ∧ s.ip - r < 8192 ∧ byteAt input r = byteAt input s.ip
      ∧ byteAt input (r + 1) = byteAt input (s.ip + 1)
      ∧ byteAt input (r + 2) = byteAt input (s.ip + 2) := ⟨hlt, hd, h0, h1, h2⟩
  simp [hc, hrun]

theorem extendRun1_bounds {input : List Nat} {n a r : Nat} (hg : a + 13 < n)
    (hrun : a - r = 1) :
    a + 4 ≤ extendRun input (n - 2) (byteAt input (a + 2)) (r + 3) (a + 3)
      ∧ extendRun input (n - 2) (byteAt input (a + 2)) (r + 3) (a + 3)
        ≤ n - 2 := by
  have hr3 : r + 3 = a + 2 := by omega
  constructor
  · have := extendRun_succ_le (input := input) (bound := n - 2)
      (x := byteAt input (a + 2)) (ref := r + 3) (ip := a + 3) (by omega)
      (by rw [hr3])
    omega
  · exact extendRun_le (by omega)

theorem extendMatch1_bounds {input : List Nat} {n a r : Nat} (hg : a + 13 < n) :
    a + 4 ≤ extendMatch input (n - 2) 8 (r + 3) (a + 3)
      ∧ extendMatch input (n - 2) 8 (r + 3) (a + 3) ≤ n - 2 := by
  constructor
  · have := extendMatch_succ_le (input := input) (bound := n - 2) (count := 8)
      (ref := r + 3) (ip := a + 3) (by omega)
    omega
  · exact extendMatch_le (by omega) (Nat.le_refl _)

theorem cInv_finish1_of {input : List Nat} {n : Nat} {s : CState} {r e : Nat}
    (h : CInv n s) (hd : s.ip - r < 8192) (hlo : s.ip + 4 ≤ e)
    (hhi : e ≤ n - 2) :
    CInv n (finishMatch input
      { s with htab := htabUpdate s.htab (hashAt input s.ip) s.ip } e
      (encode1 (s.ip - r - 1) (e - 3 - s.ip))) := by
  have hcost := encode1_length_le (d := s.ip - r - 1) (len := e - 3 - s.ip)
    (by omega)
  exact cInv_finishMatch_of h.two_le_ip (by show s.ip + 3 ≤ e; omega)
    (by omega) h.pending_lt
    (htabUpdate_lt (fun k => by have := h.htab_lt k; omega) (by omega))
    h.potential
    (by show (encode1 (s.ip - r - 1) (e - 3 - s.ip)).length + 1 ≤ e - 1 - s.ip
        omega)
    h.out_bytes h.pending_bytes
    (encode1_isBytes (by omega))

theorem finish1_spec {input : List Nat} {n : Nat} {s : CState} {r e : Nat}
    (h : CInv n s) (hd : s.ip - r < 8192) (hlo : s.ip + 4 ≤ e)
    (hhi : e ≤ n - 2) :
    CInv n (finishMatch input
        { s with htab := htabUpdate s.htab (hashAt input s.ip) s.ip } e
        (encode1 (s.ip - r - 1) (e - 3 - s.ip)))
      ∧ s.ip + 3 ≤ (finishMatch input
          { s with htab := htabUpdate s.htab (hashAt input s.ip) s.ip } e
          (encode1 (s.ip - r - 1) (e - 3 - s.ip))).ip
      ∧ (finishMatch input
          { s with htab := htabUpdate s.htab (hashAt input s.ip) s.ip } e
          (encode1 (s.ip - r - 1) (e - 3 - s.ip))).ip + 3 ≤ n
      ∧ physLen s ≤ physLen (finishMatch input
          { s with htab := htabUpdate s.htab (hashAt input s.ip) s.ip } e
          (encode1 (s.ip - r - 1) (e - 3 - s.ip))) :=
  ⟨cInv_finish1_of h hd hlo hhi, by rw [finishMatch_ip]; omega,
    by rw [finishMatch_ip]; omega, physLen_finishMatch_ge input
      { s with htab := htabUpdate s.htab (hashAt input s.ip) s.ip } e _⟩

theorem cInv_step1 {input : List Nat} {n : Nat} {s : CState}
    (h : CInv n s) (hb : IsBytes input) (hg : s.ip + 13 < n) :
    CInv n (step1 input n s) ∧ s.ip < (step1 input n s).ip
      ∧ (step1 input n s).ip + 3 ≤ n
      ∧ physLen s ≤ physLen (step1 input n s) := by
  obtain ⟨r, hr⟩ : ∃ r, r = s.htab (hashAt input s.ip) := ⟨_, rfl⟩
  by_cases hc : r < s.ip ∧ s.ip - r < 8192 ∧ byteAt input r = byteAt input s.ip
      ∧ byteAt input (r + 1) = byteAt input (s.ip + 1)
      ∧ byteAt input (r + 2) = byteAt input (s.ip + 2)
  · obtain ⟨hlt, hd, h0, h1, h2⟩ := hc
    by_cases hrun : s.ip - r = 1
    · rw [step1_match_run hr hlt hd h0 h1 h2 hrun]
      have he := extendRun1_bounds (input := input) hg hrun
      have hspec := finish1_spec (input := input) h hd he.1 he.2
      exact ⟨hspec.1, by omega, hspec.2.2.1, hspec.2.2.2⟩
    · rw [step1_match_nonrun hr hlt hd h0 h1 h2 hrun]
      have he := extendMatch1_bounds (input := input) (r := r) hg
      have hspec := finish1_spec (input := input) h hd he.1 he.2
      exact ⟨hspec.1, by omega, hspec.2.2.1, hspec.2.2.2⟩
  · rw [step1_literal hr hc]
    refine ⟨cInv_literal_insert h (by omega) (byteAt_lt hb _), by
      show s.ip < s.ip + 1; omega, by show s.ip + 1 + 3 ≤ n; omega, ?_⟩
    show physLen { s with htab := htabUpdate s.htab (hashAt input s.ip) s.ip }
      ≤ physLen (pushLiteral
        { s with htab := htabUpdate s.htab (hashAt input s.ip) s.ip }
        (byteAt input s.ip))
    rw [physLen_pushLiteral]
    split <;> omega

theorem step1_ip_bounds {input : List Nat} {n : Nat} {s : CState}
    (hg : s.ip + 13 < n) :
    s.ip < (step1 input n s).ip ∧ (step1 input n s).ip + 3 ≤ n := by
  obtain ⟨r, hr⟩ : ∃ r, r = s.htab (hashAt input s.ip) := ⟨_, rfl⟩
  by_cases hc : r < s.ip ∧ s.ip - r < 8192 ∧ byteAt input r = byteAt input s.ip
      ∧ byteAt input (r + 1) = byteAt input (s.ip + 1)
      ∧ byteAt input (r + 2) = byteAt input (s.ip + 2)
  · obtain ⟨hlt, hd, h0, h1, h2⟩ := hc
    by_cases hrun : s.ip - r = 1
    · rw [step1_match_run hr hlt hd h0 h1 h2 hrun, finishMatch_ip]
      have he := extendRun1_bounds (input := input) hg hrun
      omega
    · rw [step1_match_nonrun hr hlt hd h0 h1 h2 hrun, finishMatch_ip]
      have he := extendMatch1_bounds (input := input) (r := r) hg
      omega
  · rw [step1_literal hr hc]
    show s.ip < s.ip + 1 ∧ s.ip + 1 + 3 ≤ n
    omega

theorem step1_ip_gt {input : List Nat} {n : Nat} {s : CState}
    (hg : s.ip + 13 < n) : s.ip < (step1 input n s).ip :=
  (step1_ip_bounds hg).1

theorem step1_ip_add_three_le {input : List Nat} {n : Nat} {s : CState}
    (hg : s.ip + 13 < n) : (step1 input n s).ip + 3 ≤ n :=
  (step1_ip_bounds hg).2

theorem physLen_step1_ge {input : List Nat} {n : Nat} {s : CState}
    (h : CInv n s) (hb : IsBytes input) (hg : s.ip + 13 < n) :
    physLen s ≤ physLen (step1 input n s) := (cInv_step1 h hb hg).2.2.2

theorem physLen_step1_le {input : List Nat} {n : Nat} {s : CState}
    (h : CInv n s) (hb : IsBytes input) (hg : s.ip + 13 < n) :
    physLen (step1 input n s) ≤ n + n / 32 + 1 :=
  physLen_le_of_cInv (cInv_step1 h hb hg).1

theorem step1_out_prefix (input : List Nat) (n : Nat) (s : CState) :
    s.out <+: (step1 input n s).out := by
  obtain ⟨r, hr⟩ : ∃ r, r = s.htab (hashAt input s.ip) := ⟨_, rfl⟩
  by_cases hc : r < s.ip ∧ s.ip - r < 8192 ∧ byteAt input r = byteAt input s.ip
      ∧ byteAt input (r + 1) = byteAt input (s.ip + 1)
      ∧ byteAt input (r + 2) = byteAt input (s.ip + 2)
  · obtain ⟨hlt, hd, h0, h1, h2⟩ := hc
    by_cases hrun : s.ip - r = 1
    · rw [step1_match_run hr hlt hd h0 h1 h2 hrun]
      exact finishMatch_out_prefix input
        { s with htab := htabUpdate s.htab (hashAt input s.ip) s.ip } _ _
    · rw [step1_match_nonrun hr hlt hd h0 h1 h2 hrun]
      exact finishMatch_out_prefix input
        { s with htab := htabUpdate s.htab (hashAt input s.ip) s.ip } _ _
  · rw [step1_literal hr hc]
    show s.out <+: (pushLiteral
      { s with htab := htabUpdate s.htab (hashAt input s.ip) s.ip }
      (byteAt input s.ip)).out
    exact pushLiteral_out_prefix
      { s with htab := htabUpdate s.htab (hashAt input s.ip) s.ip } _

end SafeCompCert.FastLZ.RefStep1
