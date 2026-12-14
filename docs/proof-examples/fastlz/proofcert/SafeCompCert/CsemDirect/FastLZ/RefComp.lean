import SafeCompCert.CsemDirect.FastLZ.RefEncode

namespace SafeCompCert.FastLZ.RefComp

open SafeCompCert.FastLZRef
open SafeCompCert.FastLZ.RefEncode

theorem extendRunAux_succ (input : List Nat) (bound x fuel ref ip : Nat) :
    extendRunAux input bound x (fuel + 1) ref ip =
      if ip < bound then
        if byteAt input ref = x then extendRunAux input bound x fuel (ref + 1) (ip + 1)
        else ip
      else ip := rfl

theorem extendRunAux_bounds (input : List Nat) (bound x : Nat) :
    ∀ (fuel ref ip : Nat), ip ≤ extendRunAux input bound x fuel ref ip ∧
      extendRunAux input bound x fuel ref ip ≤ max ip bound
  | 0, _, ip => ⟨Nat.le_refl _, by show ip ≤ max ip bound; omega⟩
  | fuel + 1, ref, ip => by
    rw [extendRunAux_succ]
    by_cases hb : ip < bound
    · simp only [hb, ↓reduceIte]
      by_cases hm : byteAt input ref = x
      · simp only [hm, ↓reduceIte]
        have ih := extendRunAux_bounds input bound x fuel (ref + 1) (ip + 1)
        constructor <;> omega
      · simp only [hm, ↓reduceIte]
        constructor <;> omega
    · simp only [hb, ↓reduceIte]
      constructor <;> omega

theorem extendRunAux_byteAt (input : List Nat) (bound x : Nat) :
    ∀ (fuel ref ip j : Nat), ip + j < extendRunAux input bound x fuel ref ip →
      byteAt input (ref + j) = x
  | 0, _, ip, j, h => by change ip + j < ip at h; omega
  | fuel + 1, ref, ip, j, h => by
    rw [extendRunAux_succ] at h
    by_cases hb : ip < bound
    · simp only [hb, ↓reduceIte] at h
      by_cases hm : byteAt input ref = x
      · simp only [hm, ↓reduceIte] at h
        cases j with
        | zero => simpa using hm
        | succ j =>
          have ih := extendRunAux_byteAt input bound x fuel (ref + 1) (ip + 1) j (by omega)
          have e : ref + (j + 1) = ref + 1 + j := by omega
          rw [e]; exact ih
      · simp only [hm, ↓reduceIte] at h; omega
    · simp only [hb, ↓reduceIte] at h; omega

theorem extendRun_ge (input : List Nat) (bound x ref ip : Nat) :
    ip ≤ extendRun input bound x ref ip :=
  (extendRunAux_bounds input bound x (bound + 1) ref ip).1

theorem extendRun_le_max (input : List Nat) (bound x ref ip : Nat) :
    extendRun input bound x ref ip ≤ max ip bound :=
  (extendRunAux_bounds input bound x (bound + 1) ref ip).2

theorem extendRun_le {input : List Nat} {bound x ref ip : Nat} (h : ip ≤ bound) :
    extendRun input bound x ref ip ≤ bound := by
  have := extendRun_le_max input bound x ref ip
  omega

theorem extendRun_byteAt {input : List Nat} {bound x ref ip j : Nat}
    (h : ip + j < extendRun input bound x ref ip) : byteAt input (ref + j) = x :=
  extendRunAux_byteAt input bound x (bound + 1) ref ip j h

theorem extendRun_succ_le {input : List Nat} {bound x ref ip : Nat}
    (hb : ip < bound) (hm : byteAt input ref = x) :
    ip + 1 ≤ extendRun input bound x ref ip := by
  unfold extendRun
  rw [extendRunAux_succ]
  simp only [hb, hm, ↓reduceIte]
  exact (extendRunAux_bounds input bound x bound (ref + 1) (ip + 1)).1

theorem extendWhileAux_succ (input : List Nat) (bound fuel ref ip : Nat) :
    extendWhileAux input bound (fuel + 1) ref ip =
      if ip < bound then
        if byteAt input ref = byteAt input ip then
          extendWhileAux input bound fuel (ref + 1) (ip + 1)
        else ip + 1
      else ip := rfl

theorem extendWhileAux_bounds (input : List Nat) (bound : Nat) :
    ∀ (fuel ref ip : Nat), ip ≤ extendWhileAux input bound fuel ref ip ∧
      extendWhileAux input bound fuel ref ip ≤ max ip bound
  | 0, _, ip => ⟨Nat.le_refl _, by show ip ≤ max ip bound; omega⟩
  | fuel + 1, ref, ip => by
    rw [extendWhileAux_succ]
    by_cases hb : ip < bound
    · simp only [hb, ↓reduceIte]
      by_cases hm : byteAt input ref = byteAt input ip
      · simp only [hm, ↓reduceIte]
        have ih := extendWhileAux_bounds input bound fuel (ref + 1) (ip + 1)
        constructor <;> omega
      · simp only [hm, ↓reduceIte]
        constructor <;> omega
    · simp only [hb, ↓reduceIte]
      constructor <;> omega

theorem extendWhileAux_byteAt (input : List Nat) (bound : Nat) :
    ∀ (fuel ref ip j : Nat), ip + j + 1 < extendWhileAux input bound fuel ref ip →
      byteAt input (ref + j) = byteAt input (ip + j)
  | 0, _, ip, j, h => by change ip + j + 1 < ip at h; omega
  | fuel + 1, ref, ip, j, h => by
    rw [extendWhileAux_succ] at h
    by_cases hb : ip < bound
    · simp only [hb, ↓reduceIte] at h
      by_cases hm : byteAt input ref = byteAt input ip
      · simp only [hm, ↓reduceIte] at h
        cases j with
        | zero => simpa using hm
        | succ j =>
          have ih := extendWhileAux_byteAt input bound fuel (ref + 1) (ip + 1) j (by omega)
          have e1 : ref + (j + 1) = ref + 1 + j := by omega
          have e2 : ip + (j + 1) = ip + 1 + j := by omega
          rw [e1, e2]; exact ih
      · simp only [hm, ↓reduceIte] at h; omega
    · simp only [hb, ↓reduceIte] at h; omega

theorem extendMatch_succ (input : List Nat) (bound count ref ip : Nat) :
    extendMatch input bound (count + 1) ref ip =
      if byteAt input ref = byteAt input ip then
        extendMatch input bound count (ref + 1) (ip + 1)
      else ip + 1 := rfl

theorem extendMatch_bounds (input : List Nat) (bound : Nat) :
    ∀ (count ref ip : Nat), ip ≤ extendMatch input bound count ref ip ∧
      extendMatch input bound count ref ip ≤ max (ip + count) bound
  | 0, ref, ip => by
    have h := extendWhileAux_bounds input bound (bound + 1) ref ip
    constructor
    · exact h.1
    · have := h.2
      show extendWhileAux input bound (bound + 1) ref ip ≤ max (ip + 0) bound
      omega
  | count + 1, ref, ip => by
    rw [extendMatch_succ]
    by_cases hm : byteAt input ref = byteAt input ip
    · simp only [hm, ↓reduceIte]
      have ih := extendMatch_bounds input bound count (ref + 1) (ip + 1)
      constructor <;> omega
    · simp only [hm, ↓reduceIte]
      constructor <;> omega

theorem extendMatch_ge (input : List Nat) (bound count ref ip : Nat) :
    ip ≤ extendMatch input bound count ref ip :=
  (extendMatch_bounds input bound count ref ip).1

theorem extendMatch_le {input : List Nat} {bound count ref ip cap : Nat}
    (hcount : ip + count ≤ cap) (hbound : bound ≤ cap) :
    extendMatch input bound count ref ip ≤ cap := by
  have := (extendMatch_bounds input bound count ref ip).2
  omega

theorem extendMatch_succ_le {input : List Nat} {bound count ref ip : Nat}
    (h : 0 < count) : ip + 1 ≤ extendMatch input bound count ref ip := by
  cases count with
  | zero => omega
  | succ count =>
    rw [extendMatch_succ]
    by_cases hm : byteAt input ref = byteAt input ip
    · simp only [hm, ↓reduceIte]
      exact extendMatch_ge input bound count (ref + 1) (ip + 1)
    · simp only [hm, ↓reduceIte]
      omega

theorem extendMatch_byteAt (input : List Nat) (bound : Nat) :
    ∀ (count ref ip j : Nat), ip + j + 1 < extendMatch input bound count ref ip →
      byteAt input (ref + j) = byteAt input (ip + j)
  | 0, ref, ip, j, h => extendWhileAux_byteAt input bound (bound + 1) ref ip j h
  | count + 1, ref, ip, j, h => by
    rw [extendMatch_succ] at h
    by_cases hm : byteAt input ref = byteAt input ip
    · simp only [hm, ↓reduceIte] at h
      cases j with
      | zero => simpa using hm
      | succ j =>
        have ih := extendMatch_byteAt input bound count (ref + 1) (ip + 1) j (by omega)
        have e1 : ref + (j + 1) = ref + 1 + j := by omega
        have e2 : ip + (j + 1) = ip + 1 + j := by omega
        rw [e1, e2]; exact ih
    · simp only [hm, ↓reduceIte] at h; omega

def physical (s : CState) : List Nat := s.out ++ 31 :: s.pending

def physLen (s : CState) : Nat := s.out.length + 1 + s.pending.length

theorem physical_length (s : CState) : (physical s).length = physLen s := by
  unfold physical physLen; simp; omega

theorem pushLiteral_ip (s : CState) (b : Nat) : (pushLiteral s b).ip = s.ip := by
  unfold pushLiteral; dsimp only; split <;> rfl

theorem pushLiteral_htab (s : CState) (b : Nat) :
    (pushLiteral s b).htab = s.htab := by
  unfold pushLiteral; dsimp only; split <;> rfl

theorem pushLiteral_pending_length (s : CState) (b : Nat) :
    (pushLiteral s b).pending.length =
      if s.pending.length = 31 then 0 else s.pending.length + 1 := by
  unfold pushLiteral; dsimp only
  by_cases h : s.pending.length = 31 <;> simp [h, List.length_append]

theorem pushLiteral_out_length (s : CState) (b : Nat) :
    (pushLiteral s b).out.length =
      if s.pending.length = 31 then s.out.length + 33 else s.out.length := by
  unfold pushLiteral; dsimp only
  by_cases h : s.pending.length = 31 <;> simp [h, List.length_append] <;> omega

theorem pushLiteral_pending_lt {s : CState} {b : Nat} (h : s.pending.length < 32) :
    (pushLiteral s b).pending.length < 32 := by
  rw [pushLiteral_pending_length]
  by_cases h31 : s.pending.length = 31 <;> simp [h31] <;> omega

theorem physLen_pushLiteral (s : CState) (b : Nat) :
    physLen (pushLiteral s b) =
      physLen s + if s.pending.length = 31 then 2 else 1 := by
  unfold physLen
  rw [pushLiteral_pending_length, pushLiteral_out_length]
  by_cases h : s.pending.length = 31 <;> simp [h] <;> omega

theorem physical_pushLiteral (s : CState) (b : Nat) :
    physical (pushLiteral s b) =
      physical s ++ if s.pending.length = 31 then [b, 31] else [b] := by
  by_cases h : s.pending.length = 31
  · have hc : (s.pending ++ [b]).length = 32 := by simp [h]
    unfold pushLiteral physical
    dsimp only
    simp only [hc, ↓reduceIte, h]
    simp [List.append_assoc]
  · have hc : ¬ (s.pending ++ [b]).length = 32 := by simp; omega
    unfold pushLiteral physical
    dsimp only
    simp only [hc, ↓reduceIte, h]
    simp [List.append_assoc]

theorem pushLiteral_out_isBytes {s : CState} {b : Nat} (hout : IsBytes s.out)
    (hpend : IsBytes s.pending) (hb : b < 256) :
    IsBytes (pushLiteral s b).out := by
  unfold pushLiteral; dsimp only; split
  · exact isBytes_append hout (isBytes_cons (by omega)
      (isBytes_append hpend (isBytes_cons hb isBytes_nil)))
  · exact hout

theorem pushLiteral_pending_isBytes {s : CState} {b : Nat}
    (hpend : IsBytes s.pending) (hb : b < 256) :
    IsBytes (pushLiteral s b).pending := by
  unfold pushLiteral; dsimp only; split
  · exact isBytes_nil
  · exact isBytes_append hpend (isBytes_cons hb isBytes_nil)

structure CInv (n : Nat) (s : CState) : Prop where
  two_le_ip : 2 ≤ s.ip
  ip_le : s.ip ≤ n
  pending_lt : s.pending.length < 32
  pending_le_ip : s.pending.length ≤ s.ip
  htab_lt : ∀ k, s.htab k < s.ip
  potential : 32 * physLen s + s.pending.length ≤ 33 * s.ip + 32
  out_bytes : IsBytes s.out
  pending_bytes : IsBytes s.pending

theorem cInv_literal_of {n : Nat} {s : CState} {b : Nat} (h2 : 2 ≤ s.ip)
    (hn : s.ip < n) (hpend : s.pending.length < 32)
    (hple : s.pending.length ≤ s.ip) (htab : ∀ k, s.htab k ≤ s.ip)
    (hpot : 32 * physLen s + s.pending.length ≤ 33 * s.ip + 32)
    (hout : IsBytes s.out) (hpb : IsBytes s.pending) (hb : b < 256) :
    CInv n { pushLiteral s b with ip := s.ip + 1 } := by
  have hphys := physLen_pushLiteral s b
  have hlen := pushLiteral_pending_length s b
  have h31 : s.pending.length = 31 ∨ s.pending.length ≠ 31 :=
    Classical.em _
  refine ⟨by show 2 ≤ s.ip + 1; omega, by show s.ip + 1 ≤ n; omega, pushLiteral_pending_lt hpend, ?_, ?_, ?_,
    pushLiteral_out_isBytes hout hpb hb, pushLiteral_pending_isBytes hpb hb⟩
  · show (pushLiteral s b).pending.length ≤ s.ip + 1
    cases h31 with
    | inl h => simp only [h, ↓reduceIte] at hlen; omega
    | inr h => simp only [h, ↓reduceIte] at hlen; omega
  · intro k
    show (pushLiteral s b).htab k < s.ip + 1
    rw [pushLiteral_htab]
    have := htab k; omega
  · show 32 * physLen (pushLiteral s b) + (pushLiteral s b).pending.length ≤
        33 * (s.ip + 1) + 32
    cases h31 with
    | inl h => simp only [h, ↓reduceIte] at hphys hlen; omega
    | inr h => simp only [h, ↓reduceIte] at hphys hlen; omega

theorem cInv_literal {n : Nat} {s : CState} {b : Nat} (h : CInv n s)
    (hn : s.ip < n) (hb : b < 256) :
    CInv n { pushLiteral s b with ip := s.ip + 1 } :=
  cInv_literal_of h.two_le_ip hn h.pending_lt h.pending_le_ip
    (fun k => Nat.le_of_lt (h.htab_lt k)) h.potential h.out_bytes
    h.pending_bytes hb

theorem cInv_literal_insert {n : Nat} {s : CState} {hkey b : Nat}
    (h : CInv n s) (hn : s.ip < n) (hb : b < 256) :
    CInv n { pushLiteral { s with htab := htabUpdate s.htab hkey s.ip } b with
      ip := s.ip + 1 } :=
  cInv_literal_of (s := { s with htab := htabUpdate s.htab hkey s.ip })
    h.two_le_ip hn h.pending_lt h.pending_le_ip
    (htabUpdate_le (fun k => Nat.le_of_lt (h.htab_lt k)) (Nat.le_refl _))
    h.potential h.out_bytes h.pending_bytes hb

theorem finishMatch_ip (input : List Nat) (s : CState) (e : Nat)
    (enc : List Nat) : (finishMatch input s e enc).ip = e - 1 := rfl

theorem finishMatch_pending (input : List Nat) (s : CState) (e : Nat)
    (enc : List Nat) : (finishMatch input s e enc).pending = [] := rfl

theorem physLen_finishMatch (input : List Nat) (s : CState) (e : Nat)
    (enc : List Nat) :
    physLen (finishMatch input s e enc) = s.out.length +
      (if s.pending = [] then 0 else s.pending.length + 1) + enc.length + 1 := by
  unfold finishMatch physLen
  dsimp only
  by_cases h : s.pending = [] <;> simp only [h, ↓reduceIte] <;>
    simp [List.length_append] <;> omega

theorem finishMatch_out_isBytes {input : List Nat} {s : CState} {e : Nat}
    {enc : List Nat} (hpend : s.pending.length < 32) (hout : IsBytes s.out)
    (hpb : IsBytes s.pending) (henc : IsBytes enc) :
    IsBytes (finishMatch input s e enc).out := by
  unfold finishMatch
  dsimp only
  split
  · exact isBytes_append hout henc
  · exact isBytes_append
      (isBytes_append hout (isBytes_cons (by omega) hpb)) henc

theorem cInv_finishMatch_of {n : Nat} {input : List Nat} {s : CState} {e : Nat}
    {enc : List Nat} (h2 : 2 ≤ s.ip) (he : s.ip + 3 ≤ e) (hen : e - 1 ≤ n)
    (hpend : s.pending.length < 32) (htab : ∀ k, s.htab k < e - 1)
    (hpot : 32 * physLen s + s.pending.length ≤ 33 * s.ip + 32)
    (hcost : enc.length + 1 ≤ e - 1 - s.ip)
    (hout : IsBytes s.out) (hpb : IsBytes s.pending) (henc : IsBytes enc) :
    CInv n (finishMatch input s e enc) := by
  have hphys := physLen_finishMatch input s e enc
  have hs : physLen s = s.out.length + 1 + s.pending.length := rfl
  refine ⟨by show 2 ≤ e - 1; omega, hen, by show 0 < 32; omega, by show 0 ≤ e - 1; omega, ?_, ?_,
    finishMatch_out_isBytes hpend hout hpb henc, isBytes_nil⟩
  · show ∀ k, htabUpdate (htabUpdate s.htab (hashAt input (e - 3)) (e - 3))
        (hashAt input (e - 3 + 1)) (e - 3 + 1) k < e - 1
    exact htabUpdate_lt (htabUpdate_lt htab (by omega)) (by omega)
  · show 32 * physLen (finishMatch input s e enc) +
        (finishMatch input s e enc).pending.length ≤ 33 * (e - 1) + 32
    rw [finishMatch_pending]
    by_cases h : s.pending = []
    · have h0 : s.pending.length = 0 := by simp [h]
      simp only [h, ↓reduceIte] at hphys
      simp
      omega
    · simp only [h, ↓reduceIte] at hphys
      simp
      omega

theorem cInv_initial {input : List Nat} (hn : 2 ≤ input.length)
    (h : IsBytes input) :
    CInv input.length
      { ip := 2, out := [], pending := [byteAt input 0, byteAt input 1],
        htab := fun _ => 0 } :=
  ⟨by show 2 ≤ 2; omega, hn, by show 2 < 32; omega, by show 2 ≤ 2; omega,
    fun _ => by show 0 < 2; omega, by
      show 32 * 3 + 2 ≤ 33 * 2 + 32; omega, isBytes_nil,
    isBytes_cons (byteAt_lt h 0)
      (isBytes_cons (byteAt_lt h 1) isBytes_nil)⟩

theorem finalWritten_length (s : CState) :
    (finalWritten s).length = physLen s := by
  unfold finalWritten physLen
  by_cases h : s.pending = [] <;> simp only [h, ↓reduceIte] <;>
    simp [List.length_append] <;> omega

theorem finalBytes_length (s : CState) :
    (finalBytes s).length =
      physLen s - if s.pending = [] then 1 else 0 := by
  unfold finalBytes physLen
  by_cases h : s.pending = [] <;> simp only [h, ↓reduceIte] <;>
    simp [List.length_append] <;> omega

theorem physLen_le_of_cInv {n : Nat} {s : CState} (h : CInv n s) :
    physLen s ≤ n + n / 32 + 1 := by
  have h1 := h.potential
  have h2 := h.ip_le
  omega

theorem finalWritten_length_le {n : Nat} {s : CState} (h : CInv n s) :
    (finalWritten s).length ≤ n + n / 32 + 1 := by
  rw [finalWritten_length]; exact physLen_le_of_cInv h

theorem finalBytes_length_le {n : Nat} {s : CState} (h : CInv n s) :
    (finalBytes s).length ≤ n + (n + 31) / 32 := by
  have h1 := h.potential
  have h2 := h.ip_le
  have hlen := finalBytes_length s
  by_cases hp : s.pending = []
  · have h0 : s.pending.length = 0 := by simp [hp]
    simp only [hp, ↓reduceIte] at hlen
    omega
  · have hpos : s.pending.length ≠ 0 := by simp [hp]
    simp only [hp, ↓reduceIte] at hlen
    omega

end SafeCompCert.FastLZ.RefComp
