import SafeCompCert.CsemDirect.FastLZ.RefContent
import SafeCompCert.CsemDirect.FastLZ.RefLoop1

namespace SafeCompCert.FastLZ.RefContent1

open SafeCompCert.FastLZRef
open SafeCompCert.FastLZ.RefEncode
open SafeCompCert.FastLZ.RefComp
open SafeCompCert.FastLZ.RefTokens
open SafeCompCert.FastLZ.RefContent
open SafeCompCert.FastLZ.RefStep1
open SafeCompCert.FastLZ.RefLoop1
open SafeCompCert.FastLZ.RefLoopGen

abbrev Content1 (input : List Nat) (s : CState) : Prop :=
  CContent encode1 (fun d len => d < 8192 ∧ 1 ≤ len ∧ len ≤ 262) input s

theorem content_finish1 {input : List Nat} {s : CState} {r e : Nat}
    (h : Content1 input s) (hr : r < s.ip) (hd : s.ip - r < 8192)
    (hlo : s.ip + 4 ≤ e) (hhi : e ≤ input.length - 2)
    (hcov : ∀ j, j < e - 1 - s.ip →
      byteAt input (r + j) = byteAt input (s.ip + j)) :
    Content1 input (finishMatch input s e (encode1 (s.ip - r - 1) (e - 3 - s.ip)))
      ∧ s.ip < (finishMatch input s e (encode1 (s.ip - r - 1) (e - 3 - s.ip))).ip
      ∧ (finishMatch input s e (encode1 (s.ip - r - 1) (e - 3 - s.ip))).ip + 2
          ≤ input.length := by
  have htok := tokenSeq1_encode1 (x := input) (a := s.ip) (r := r)
    (len := e - 3 - s.ip) hr (by omega) (by omega) (by
      have := h.ip_le; omega) (fun j hj => hcov j (by omega))
  rw [show s.ip + (e - 3 - s.ip + 2) = e - 1 by omega] at htok
  have hcost := encode1_length_le (d := s.ip - r - 1) (len := e - 3 - s.ip) (by omega)
  refine ⟨h.finish (by omega) (by have := h.ip_le; omega) htok (by omega),
    by show s.ip < e - 1; omega, by show e - 1 + 2 ≤ input.length; omega⟩

theorem run1_covered {input : List Nat} {n a r : Nat} (ha : 2 ≤ a)
    (h0 : byteAt input r = byteAt input a)
    (h1 : byteAt input (r + 1) = byteAt input (a + 1))
    (h2 : byteAt input (r + 2) = byteAt input (a + 2)) (hrun : a - r = 1) :
    ∀ j, j < extendRun input (n - 2) (byteAt input (a + 2)) (r + 3) (a + 3) - 1 - a →
      byteAt input (r + j) = byteAt input (a + j) := by
  have hr : r = a - 1 := by omega
  subst hr
  rw [show a - 1 + 1 = a by omega] at h1
  rw [show a - 1 + 2 = a + 1 by omega] at h2
  rw [show a - 1 + 3 = a + 2 by omega]
  exact run_covered_of (by omega)
    (by rw [h0, h1, h2]) (by rw [h1, h2]) h2

theorem content_step1 {input : List Nat} {s : CState} (h : Content1 input s)
    (hg : s.ip + 13 < input.length) :
    Content1 input (step1 input input.length s)
      ∧ s.ip < (step1 input input.length s).ip
      ∧ (step1 input input.length s).ip + 2 ≤ input.length := by
  by_cases hc : s.htab (hashAt input s.ip) < s.ip
      ∧ s.ip - s.htab (hashAt input s.ip) < 8192
      ∧ byteAt input (s.htab (hashAt input s.ip)) = byteAt input s.ip
      ∧ byteAt input (s.htab (hashAt input s.ip) + 1) = byteAt input (s.ip + 1)
      ∧ byteAt input (s.htab (hashAt input s.ip) + 2) = byteAt input (s.ip + 2)
  · obtain ⟨hlt, hd, h0, h1, h2⟩ := hc
    by_cases hrun : s.ip - s.htab (hashAt input s.ip) = 1
    · rw [step1_match_run rfl hlt hd h0 h1 h2 hrun]
      have hb := extendRun1_bounds (input := input) (n := input.length) hg hrun
      exact content_finish1 (h.htab _) hlt hd hb.1 hb.2
        (run1_covered h.two_le_ip h0 h1 h2 hrun)
    · rw [step1_match_nonrun rfl hlt hd h0 h1 h2 hrun]
      have hb := extendMatch1_bounds (input := input) (n := input.length)
        (a := s.ip) (r := s.htab (hashAt input s.ip)) hg
      exact content_finish1 (h.htab _) hlt hd hb.1 hb.2
        (match3_covered_of h0 h1 h2)
  · rw [step1_literal rfl hc]
    exact ⟨((h.htab (htabUpdate s.htab (hashAt input s.ip) s.ip)).push
        (by show s.ip < input.length; omega)).1, by show s.ip < s.ip + 1; omega,
      by show s.ip + 1 + 2 ≤ input.length; omega⟩

theorem content_compLoop1Aux {input : List Nat} : ∀ (fuel : Nat) {s : CState},
    Content1 input s → s.ip + 2 ≤ input.length →
    Content1 input (compLoop1Aux input input.length fuel s)
      ∧ (compLoop1Aux input input.length fuel s).ip + 2 ≤ input.length :=
  fun fuel {s} h hp => guardedAux_preserve (compLoop1Aux_zero input input.length)
    (compLoop1Aux_succ input input.length)
    (P := fun t => Content1 input t ∧ t.ip + 2 ≤ input.length)
    (fun _ hg ht => by have hs := content_step1 ht.1 hg; exact ⟨hs.1, hs.2.2⟩)
    fuel ⟨h, hp⟩

theorem compress1State_content {input : List Nat} (hn : 4 ≤ input.length) :
    Content1 input (compress1State input)
      ∧ (compress1State input).ip = input.length
      ∧ EndsInLiteral encode1 (fun d len => d < 8192 ∧ 1 ≤ len ∧ len ≤ 262)
          input (compress1State input) := by
  unfold compress1State; dsimp only
  have hloop := content_compLoop1Aux (input := input) (input.length + 1)
    (content_initial (by omega)) (by show 2 + 2 ≤ input.length; omega)
  have htail := content_leftoverAux (input.length + 1) hloop.1
  refine ⟨htail.1, ?_, htail.2 (Or.inl ⟨by omega, by have := hloop.2; omega⟩)⟩
  exact leftoverAux_ip _ hloop.1.ip_le (by have := hloop.1.ip_le; omega)

theorem compress1State_final_tokens {input : List Nat} (hn : 4 ≤ input.length) :
    TokenSeq1 input 0 (finalBytes (compress1State input)) input.length :=
  (compress1State_content hn).1.final_tokens (compress1State_content hn).2.1

end SafeCompCert.FastLZ.RefContent1
