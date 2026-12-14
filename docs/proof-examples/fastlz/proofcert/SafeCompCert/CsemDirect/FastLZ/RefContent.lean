import SafeCompCert.CsemDirect.FastLZ.RefState
import SafeCompCert.CsemDirect.FastLZ.RefRoundTrip

namespace SafeCompCert.FastLZ.RefContent

open SafeCompCert.FastLZRef
open SafeCompCert.FastLZ.RefEncode
open SafeCompCert.FastLZ.RefComp
open SafeCompCert.FastLZ.RefTokens

variable {enc : Nat → Nat → List Nat} {ok : Nat → Nat → Prop}

structure CContent (enc : Nat → Nat → List Nat) (ok : Nat → Nat → Prop)
    (input : List Nat) (s : CState) : Prop where
  two_le_ip : 2 ≤ s.ip
  ip_le : s.ip ≤ input.length
  pending_lt : s.pending.length < 32
  pending_le_ip : s.pending.length ≤ s.ip
  potential : 32 * physLen s + s.pending.length ≤ 33 * s.ip + 32
  pending_eq : s.pending =
    (input.drop (s.ip - s.pending.length)).take s.pending.length
  out_tokens : TokenSeq enc ok input 0 s.out (s.ip - s.pending.length)

def EndsInLiteral (enc : Nat → Nat → List Nat) (ok : Nat → Nat → Prop)
    (input : List Nat) (s : CState) : Prop :=
  ∃ t bs b, finalBytes s = t ++ (bs.length - 1) :: bs
    ∧ TokenSeq enc ok input 0 t b ∧ 1 ≤ bs.length ∧ bs.length ≤ 32
    ∧ bs = (input.drop b).take bs.length ∧ b + bs.length = s.ip

theorem CContent.pending_append_byteAt {input : List Nat} {s : CState}
    (h : CContent enc ok input s) (hn : s.ip < input.length) :
    s.pending ++ [byteAt input s.ip]
      = (input.drop (s.ip - s.pending.length)).take (s.pending.length + 1) := by
  have htake := take_succ_byteAt (xs := input.drop (s.ip - s.pending.length))
    (i := s.pending.length) (by
      simp only [List.length_drop]
      have := h.pending_le_ip; omega)
  rw [← h.pending_eq, ← byteAt_drop,
    show s.ip - s.pending.length + s.pending.length = s.ip from by
      have := h.pending_le_ip; omega] at htake
  exact htake.symm

theorem CContent.push {input : List Nat} {s : CState}
    (h : CContent enc ok input s) (hn : s.ip < input.length) :
    CContent enc ok input { pushLiteral s (byteAt input s.ip) with ip := s.ip + 1 }
      ∧ EndsInLiteral enc ok input
          { pushLiteral s (byteAt input s.ip) with ip := s.ip + 1 } := by
  have hslice := h.pending_append_byteAt hn
  have hpot := h.potential
  have hps : physLen s = s.out.length + 1 + s.pending.length := rfl
  by_cases h31 : s.pending.length = 31
  · rw [pushLiteral_of_length_eq h31]
    have hlen : (s.pending ++ [byteAt input s.ip]).length = 32 := by simp [h31]
    have htok : TokenSeq enc ok input 0
        (s.out ++ (32 - 1) :: (s.pending ++ [byteAt input s.ip])) (s.ip + 1) := by
      have ht := h.out_tokens.append_literal (bs := s.pending ++ [byteAt input s.ip])
        (by omega) (by omega)
        (by rw [hlen, h31]; rw [h31] at hslice; exact hslice) (by
          rw [hlen]; have := h.pending_le_ip; omega)
      rwa [hlen, show s.ip - s.pending.length + 32 = s.ip + 1 by omega] at ht
    constructor
    · refine ⟨by show 2 ≤ s.ip + 1; have := h.two_le_ip; omega,
        by show s.ip + 1 ≤ input.length; omega, by simp, by simp, ?_, by simp, ?_⟩
      · show 32 * physLen _ + ([] : List Nat).length ≤ 33 * (s.ip + 1) + 32
        unfold physLen; simp [List.length_append, hlen]; omega
      · show TokenSeq enc ok input 0 (s.out ++ 31 :: (s.pending ++ [byteAt input s.ip]))
            (s.ip + 1 - ([] : List Nat).length)
        simpa using htok
    · refine ⟨s.out, s.pending ++ [byteAt input s.ip], s.ip - s.pending.length,
        ?_, h.out_tokens, by omega, by omega,
        by rw [hlen, h31]; rw [h31] at hslice; exact hslice,
        by show s.ip - s.pending.length + (s.pending ++ [byteAt input s.ip]).length = s.ip + 1
           rw [hlen]; have := h.pending_le_ip; omega⟩
      show finalBytes _ = s.out ++ ((s.pending ++ [byteAt input s.ip]).length - 1)
        :: (s.pending ++ [byteAt input s.ip])
      unfold finalBytes; simp [hlen]
  · rw [pushLiteral_of_length_ne h31]
    have hlen : (s.pending ++ [byteAt input s.ip]).length = s.pending.length + 1 := by
      simp
    constructor
    · refine ⟨by show 2 ≤ s.ip + 1; have := h.two_le_ip; omega,
        by show s.ip + 1 ≤ input.length; omega,
        by show (s.pending ++ [byteAt input s.ip]).length < 32
           rw [hlen]; have := h.pending_lt; omega,
        by show (s.pending ++ [byteAt input s.ip]).length ≤ s.ip + 1
           rw [hlen]; have := h.pending_le_ip; omega, ?_, ?_, ?_⟩
      · show 32 * physLen _ + (s.pending ++ [byteAt input s.ip]).length
            ≤ 33 * (s.ip + 1) + 32
        unfold physLen; simp [List.length_append]; omega
      · show s.pending ++ [byteAt input s.ip]
            = (input.drop (s.ip + 1 - (s.pending ++ [byteAt input s.ip]).length)).take
                (s.pending ++ [byteAt input s.ip]).length
        rw [hlen, show s.ip + 1 - (s.pending.length + 1) = s.ip - s.pending.length by
          have := h.pending_le_ip; omega]
        exact hslice
      · show TokenSeq enc ok input 0 s.out
            (s.ip + 1 - (s.pending ++ [byteAt input s.ip]).length)
        rw [hlen, show s.ip + 1 - (s.pending.length + 1) = s.ip - s.pending.length by
          have := h.pending_le_ip; omega]
        exact h.out_tokens
    · refine ⟨s.out, s.pending ++ [byteAt input s.ip], s.ip - s.pending.length,
        ?_, h.out_tokens, by rw [hlen]; omega,
        by rw [hlen]; have := h.pending_lt; omega,
        by rw [hlen]; exact hslice,
        by show s.ip - s.pending.length + (s.pending ++ [byteAt input s.ip]).length = s.ip + 1
           rw [hlen]; have := h.pending_le_ip; omega⟩
      show finalBytes _ = s.out ++ ((s.pending ++ [byteAt input s.ip]).length - 1)
        :: (s.pending ++ [byteAt input s.ip])
      unfold finalBytes
      have hne : s.pending ++ [byteAt input s.ip] ≠ [] := by simp
      simp [hne]

theorem CContent.htab {input : List Nat} {s : CState} (t : Htab)
    (h : CContent enc ok input s) : CContent enc ok input { s with htab := t } :=
  ⟨h.two_le_ip, h.ip_le, h.pending_lt, h.pending_le_ip, h.potential,
    h.pending_eq, h.out_tokens⟩

theorem CContent.tokens_to_ip {input : List Nat} {s : CState}
    (h : CContent enc ok input s) :
    TokenSeq enc ok input 0
      (if s.pending = [] then s.out
       else s.out ++ (s.pending.length - 1) :: s.pending) s.ip := by
  by_cases hp : s.pending = []
  · rw [ite_eq_left hp]
    have h0 : s.pending.length = 0 := by simp [hp]
    have ht := h.out_tokens
    rwa [h0, Nat.sub_zero] at ht
  · rw [ite_eq_right hp]
    have ht := h.out_tokens.append_literal (bs := s.pending)
      (by
        have hne : s.pending.length ≠ 0 := by simp [hp]
        omega)
      (by have := h.pending_lt; omega) h.pending_eq (by
        have := h.pending_le_ip; have := h.ip_le; omega)
    rwa [show s.ip - s.pending.length + s.pending.length = s.ip from by
      have := h.pending_le_ip; omega] at ht

theorem CContent.finish {input : List Nat} {s : CState} {e : Nat}
    {code : List Nat} (h : CContent enc ok input s)
    (hlo : s.ip + 3 ≤ e) (hhi : e - 1 ≤ input.length)
    (htok : TokenSeq enc ok input s.ip code (e - 1))
    (hcost : code.length + 1 ≤ e - 1 - s.ip) :
    CContent enc ok input (finishMatch input s e code) := by
  have hphys := physLen_finishMatch input s e code
  have hpot := h.potential
  have hps : physLen s = s.out.length + 1 + s.pending.length := rfl
  refine ⟨by show 2 ≤ e - 1; have := h.two_le_ip; omega, hhi,
    by rw [finishMatch_pending]; simp, by rw [finishMatch_pending]; simp,
    ?_, by rw [finishMatch_pending]; simp, ?_⟩
  · show 32 * physLen (finishMatch input s e code)
        + (finishMatch input s e code).pending.length ≤ 33 * (e - 1) + 32
    rw [finishMatch_pending]
    by_cases hp : s.pending = []
    · have h0 : s.pending.length = 0 := by simp [hp]
      simp only [hp, ↓reduceIte] at hphys; simp; omega
    · simp only [hp, ↓reduceIte] at hphys; simp; omega
  · show TokenSeq enc ok input 0 (finishMatch input s e code).out
        (e - 1 - (finishMatch input s e code).pending.length)
    rw [finishMatch_pending]
    simp only [List.length_nil, Nat.sub_zero]
    have hout : (finishMatch input s e code).out
        = (if s.pending = [] then s.out
           else s.out ++ (s.pending.length - 1) :: s.pending) ++ code := rfl
    rw [hout]
    exact h.tokens_to_ip.append htok

theorem content_initial {input : List Nat} (hn : 2 ≤ input.length) :
    CContent enc ok input
      { ip := 2, out := [], pending := [byteAt input 0, byteAt input 1],
        htab := fun _ => 0 } := by
  have h1 : input.take 1 = [byteAt input 0] := by
    have := take_succ_byteAt (xs := input) (i := 0) (by omega)
    simpa using this
  have htake : [byteAt input 0, byteAt input 1] = (input.drop 0).take 2 := by
    have h := take_succ_byteAt (xs := input) (i := 1) (by omega)
    rw [h1] at h; simpa using h.symm
  exact ⟨by show 2 ≤ 2; omega, hn, by simp, by simp, by
    show 32 * physLen _ + 2 ≤ 33 * 2 + 32; unfold physLen; simp,
    htake, TokenSeq.nil 0⟩

theorem content_leftoverAux {input : List Nat} : ∀ (fuel : Nat) {s : CState},
    CContent enc ok input s →
    CContent enc ok input (leftoverAux input input.length fuel s)
      ∧ ((0 < fuel ∧ s.ip < input.length) ∨ EndsInLiteral enc ok input s →
          EndsInLiteral enc ok input (leftoverAux input input.length fuel s))
  | 0, s, h => ⟨h, fun hh => by cases hh with | inl hh => omega | inr hh => exact hh⟩
  | fuel + 1, s, h => by
    rw [leftoverAux_succ]
    by_cases hg : s.ip < input.length
    · rw [ite_eq_left hg]
      have hpush := h.push hg
      have ih := content_leftoverAux fuel hpush.1
      exact ⟨ih.1, fun _ => ih.2 (Or.inr hpush.2)⟩
    · rw [ite_eq_right hg]
      exact ⟨h, fun hh => by cases hh with | inl hh => omega | inr hh => exact hh⟩

theorem CContent.final_tokens {input : List Nat} {s : CState}
    (h : CContent enc ok input s) (hip : s.ip = input.length) :
    TokenSeq enc ok input 0 (finalBytes s) input.length := by
  have ht := h.tokens_to_ip
  rw [hip] at ht
  unfold finalBytes
  exact ht

theorem CContent.physLen_le {input : List Nat} {s : CState}
    (h : CContent enc ok input s) :
    physLen s ≤ input.length + input.length / 32 + 1 := by
  have h1 := h.potential; have h2 := h.ip_le; omega

theorem CContent.finalBytes_length_le {input : List Nat} {s : CState}
    (h : CContent enc ok input s) :
    (finalBytes s).length ≤ input.length + (input.length + 31) / 32 := by
  have h1 := h.potential; have h2 := h.ip_le
  have hlen := finalBytes_length s
  by_cases hp : s.pending = []
  · have h0 : s.pending.length = 0 := by simp [hp]
    simp only [hp, ↓reduceIte] at hlen; omega
  · have hpos : s.pending.length ≠ 0 := by simp [hp]
    simp only [hp, ↓reduceIte] at hlen; omega

end SafeCompCert.FastLZ.RefContent
