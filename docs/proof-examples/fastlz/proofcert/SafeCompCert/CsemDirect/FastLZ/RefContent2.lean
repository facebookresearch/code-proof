import SafeCompCert.CsemDirect.FastLZ.RefContent
import SafeCompCert.CsemDirect.FastLZ.RefLoop2

namespace SafeCompCert.FastLZ.RefContent2

open SafeCompCert.FastLZRef
open SafeCompCert.FastLZ.RefEncode
open SafeCompCert.FastLZ.RefComp
open SafeCompCert.FastLZ.RefTokens
open SafeCompCert.FastLZ.RefContent
open SafeCompCert.FastLZ.RefStep2
open SafeCompCert.FastLZ.RefLoop2
open SafeCompCert.FastLZ.RefLoopGen

abbrev Content2 (input : List Nat) (s : CState) : Prop :=
  CContent encode2 (fun _ len => 1 ≤ len) input s

theorem content_finish2 {input : List Nat} {s : CState} {r e : Nat}
    (h : Content2 input s) (hr : r < s.ip)
    (hlo : s.ip + 4 ≤ e) (hhi : e + 1 ≤ input.length)
    (hfar : 8191 ≤ s.ip - r - 1 → s.ip + 6 ≤ e)
    (hcov : ∀ j, j < e - 1 - s.ip →
      byteAt input (r + j) = byteAt input (s.ip + j)) :
    Content2 input (finishMatch input s e (encode2 (s.ip - r - 1) (e - 3 - s.ip)))
      ∧ s.ip < (finishMatch input s e (encode2 (s.ip - r - 1) (e - 3 - s.ip))).ip
      ∧ (finishMatch input s e (encode2 (s.ip - r - 1) (e - 3 - s.ip))).ip + 2
          ≤ input.length := by
  have htok := tokenSeq2_append_encode2 (x := input) (s := []) (a := s.ip)
    (b := s.ip) (r := r) (len := e - 3 - s.ip) (TokenSeq.nil _) hr (by omega)
    (by omega) (fun j hj => hcov j (by omega))
  rw [List.nil_append, show s.ip + (e - 3 - s.ip + 2) = e - 1 by omega] at htok
  have hcost := encode2_length_le (d := s.ip - r - 1) (len := e - 3 - s.ip)
    (by omega) (fun hd => by have := hfar hd; omega)
  refine ⟨h.finish (by omega) (by omega) htok (by omega),
    by show s.ip < e - 1; omega, by show e - 1 + 2 ≤ input.length; omega⟩

theorem content_step2 {input : List Nat} {s : CState} (h : Content2 input s)
    (hg : s.ip + 13 < input.length) :
    Content2 input (step2 input input.length s)
      ∧ s.ip < (step2 input input.length s).ip
      ∧ (step2 input input.length s).ip + 2 ≤ input.length := by
  by_cases hrun : RunCond2 input s.ip
  · rw [step2_run hrun]
    have hb := run2_endpoint (input := input) (n := input.length) hg
    have hf := content_finish2 h (r := s.ip - 1) (by have := h.two_le_ip; omega)
      hb.1 (by omega) (fun hd => by have := h.two_le_ip; omega)
      (run2_covered (by have := h.two_le_ip; omega) hrun)
    rwa [show s.ip - (s.ip - 1) - 1 = 0 by have := h.two_le_ip; omega] at hf
  · by_cases hc : CandCond2 input s.ip (s.htab (hashAt input s.ip))
    · by_cases hd : s.ip - s.htab (hashAt input s.ip) < 8191
      · rw [step2_near hrun hc hd]
        have hb := match3_endpoint (input := input) (n := input.length)
          (a := s.ip) (r := s.htab (hashAt input s.ip)) hg
        exact content_finish2 (h.htab _) hc.1 hb.1 (by omega)
          (fun hfar => by dsimp only at hfar ⊢; omega) (match3_covered hc)
      · have hd' : 8191 ≤ s.ip - s.htab (hashAt input s.ip) := by omega
        rw [step2_five hrun hc hd']
        have hb := match5_endpoint (input := input) (n := input.length)
          (a := s.ip) (r := s.htab (hashAt input s.ip)) hg
        exact content_finish2 (h.htab _) hc.1 (by dsimp only; omega) (by omega)
          (fun _ => hb.1) (match5_covered hc hd')
    · rw [step2_literal hrun hc]
      exact ⟨((h.htab (htabUpdate s.htab (hashAt input s.ip) s.ip)).push
          (by show s.ip < input.length; omega)).1,
        by show s.ip < s.ip + 1; omega,
        by show s.ip + 1 + 2 ≤ input.length; omega⟩

theorem content_compLoop2Aux {input : List Nat} : ∀ (fuel : Nat) {s : CState},
    Content2 input s → s.ip + 2 ≤ input.length →
    Content2 input (compLoop2Aux input input.length fuel s)
      ∧ (compLoop2Aux input input.length fuel s).ip + 2 ≤ input.length :=
  fun fuel {s} h hp => guardedAux_preserve (compLoop2Aux_zero input input.length)
    (compLoop2Aux_succ input input.length)
    (P := fun t => Content2 input t ∧ t.ip + 2 ≤ input.length)
    (fun _ hg ht => by have hs := content_step2 ht.1 hg; exact ⟨hs.1, hs.2.2⟩)
    fuel ⟨h, hp⟩

theorem compress2State_content {input : List Nat} (hn : 4 ≤ input.length) :
    Content2 input (compress2State input)
      ∧ (compress2State input).ip = input.length
      ∧ EndsInLiteral encode2 (fun _ len => 1 ≤ len) input (compress2State input) := by
  unfold compress2State; dsimp only
  have hloop := content_compLoop2Aux (input := input) (input.length + 1)
    (content_initial (by omega)) (by show 2 + 2 ≤ input.length; omega)
  have htail := content_leftoverAux (input.length + 1) hloop.1
  refine ⟨htail.1, ?_, htail.2 (Or.inl ⟨by omega, by have := hloop.2; omega⟩)⟩
  exact leftoverAux_ip _ hloop.1.ip_le (by have := hloop.1.ip_le; omega)

theorem compress2State_final_tokens {input : List Nat} (hn : 4 ≤ input.length) :
    TokenSeq2 input 0 (finalBytes (compress2State input)) input.length :=
  (compress2State_content hn).1.final_tokens (compress2State_content hn).2.1

end SafeCompCert.FastLZ.RefContent2
