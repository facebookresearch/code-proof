import SafeCompCert.CsemDirect.FastLZ.RefDec2

namespace SafeCompCert.FastLZDec

open SafeCompCert.FastLZRef

def matchTail2 (input : List Nat) (n maxout ctrl : Nat) (s : DState)
    (ip1 L0 : Nat) : Option DState :=
  if ip1 < n then
    if byteAt input ip1 = 255 ∧ ctrl % 32 = 31 then
      if ip1 + 3 < n then
        decodedMatch maxout s (ip1 + 3) ((L0 + 3) % 4294967296)
          (8192 + byteAt input (ip1 + 1) * 256 + byteAt input (ip1 + 2))
      else none
    else
      decodedMatch maxout s (ip1 + 1) ((L0 + 3) % 4294967296)
        ((ctrl % 32) * 256 + 1 + byteAt input ip1)
  else none

theorem matchTail2_none_of_not_lt {input : List Nat} {n maxout ctrl ip1 L0 : Nat}
    {s : DState} (h : ¬ ip1 < n) :
    matchTail2 input n maxout ctrl s ip1 L0 = none := by
  simp [matchTail2, h]

theorem matchTail2_near {input : List Nat} {n maxout ctrl ip1 L0 : Nat}
    {s : DState} (h : ip1 < n)
    (hnear : ¬ (byteAt input ip1 = 255 ∧ ctrl % 32 = 31)) :
    matchTail2 input n maxout ctrl s ip1 L0
      = decodedMatch maxout s (ip1 + 1) ((L0 + 3) % 4294967296)
          ((ctrl % 32) * 256 + 1 + byteAt input ip1) := by
  simp [matchTail2, h, hnear]

theorem matchTail2_far {input : List Nat} {n maxout ctrl ip1 L0 : Nat}
    {s : DState} (h : ip1 < n)
    (hfar : byteAt input ip1 = 255 ∧ ctrl % 32 = 31) (hb : ip1 + 3 < n) :
    matchTail2 input n maxout ctrl s ip1 L0
      = decodedMatch maxout s (ip1 + 3) ((L0 + 3) % 4294967296)
          (8192 + byteAt input (ip1 + 1) * 256 + byteAt input (ip1 + 2)) := by
  simp [matchTail2, h, hfar, hb]

theorem matchTail2_far_none {input : List Nat} {n maxout ctrl ip1 L0 : Nat}
    {s : DState} (h : ip1 < n)
    (hfar : byteAt input ip1 = 255 ∧ ctrl % 32 = 31) (hb : ¬ ip1 + 3 < n) :
    matchTail2 input n maxout ctrl s ip1 L0 = none := by
  simp [matchTail2, h, hfar, hb]

theorem token2_short_tail {input : List Nat} {n maxout ctrl : Nat} {s : DState}
    (h : 32 ≤ ctrl) (h6 : ctrl / 32 - 1 ≠ 6) :
    token2 input n maxout ctrl s
      = matchTail2 input n maxout ctrl s s.ip (ctrl / 32 - 1) := by
  by_cases hip : s.ip < n
  · by_cases hfar : byteAt input s.ip = 255 ∧ ctrl % 32 = 31
    · by_cases hb : s.ip + 3 < n
      · rw [token2_short_far h h6 hip hfar (by omega),
          matchTail2_far hip hfar hb]
      · rw [token2_short_far_none h h6 hip hfar (by omega),
          matchTail2_far_none hip hfar hb]
    · rw [token2_short_near h h6 hip hfar, matchTail2_near hip hfar]
  · rw [token2_short_none h h6 (by omega), matchTail2_none_of_not_lt hip]

theorem token2_long_tail {input : List Nat} {n maxout ctrl len ip : Nat}
    {s : DState} (h6 : ctrl / 32 - 1 = 6)
    (hch : lengthChainAux input n (n + 1) 6 s.ip = some (len, ip)) :
    token2 input n maxout ctrl s = matchTail2 input n maxout ctrl s ip len := by
  have hip : ip < n := (lengthChainAux_spec hch).ip_lt_n
  by_cases hfar : byteAt input ip = 255 ∧ ctrl % 32 = 31
  · by_cases hb : ip + 3 < n
    · rw [token2_long_far h6 hch hfar (by omega), matchTail2_far hip hfar hb]
    · rw [token2_long_far_none h6 hch hfar (by omega),
        matchTail2_far_none hip hfar hb]
  · rw [token2_long_near h6 hch hfar, matchTail2_near hip hfar]

end SafeCompCert.FastLZDec
