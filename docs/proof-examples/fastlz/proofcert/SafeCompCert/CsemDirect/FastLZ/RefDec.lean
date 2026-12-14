import SafeCompCert.CsemDirect.FastLZ.RefCopy

namespace SafeCompCert.FastLZDec

open SafeCompCert.FastLZRef

structure TokenSpec (input : List Nat) (n maxout : Nat) (s s' : DState) : Prop where
  ip_lt : s.ip < s'.ip
  ip_le : s'.ip ≤ n
  out_le_maxout : s'.out.length ≤ maxout
  exists_append : ∃ t, s'.out = s.out ++ t
  length_le : s.out.length ≤ s'.out.length
  isBytes : IsBytes input → IsBytes s.out → IsBytes s'.out

structure LoopSpec (input : List Nat) (maxout : Nat) (s : DState)
    (r : DecodeResult) : Prop where
  written_le_maxout : r.written.length ≤ maxout
  exists_append : ∃ t, r.written = s.out ++ t
  ret_eq_zero_or_length : r.ret = 0 ∨ r.ret = r.written.length
  isBytes : IsBytes input → IsBytes s.out → IsBytes r.written

theorem LoopSpec.ret_le {input : List Nat} {maxout : Nat} {s : DState}
    {r : DecodeResult} (h : LoopSpec input maxout s r) :
    r.ret ≤ r.written.length := by
  rcases h.ret_eq_zero_or_length with h0 | h0 <;> omega

theorem fuel_irrel_of_succ {α : Type} {F : Nat → α} {k f g : Nat}
    (h : ∀ m, k ≤ m → F (m + 1) = F m) (hf : k ≤ f) (hg : k ≤ g) :
    F f = F g := by
  have up : ∀ a b, k ≤ a → a ≤ b → F a = F b := by
    intro a b ha hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih => rw [show a + (d + 1) = (a + d) + 1 by omega, h _ (by omega), ih (by omega)]
  by_cases hfg : f ≤ g
  · exact up f g hf hfg
  · exact (up g f hg (by omega)).symm

theorem not_lt_32_of_long {ctrl : Nat} (h : ctrl / 32 - 1 = 6) :
    ¬ ctrl < 32 := by
  intro hc
  have : ctrl / 32 = 0 := Nat.div_eq_of_lt hc
  omega

theorem literalToken_eq_some {input : List Nat} {n maxout ctrl : Nat}
    {s s' : DState} :
    literalToken input n maxout ctrl s = some s' ↔
      (s.out.length + (ctrl + 1) ≤ maxout ∧ s.ip + (ctrl + 1) ≤ n) ∧
      s' = { ip := s.ip + (ctrl + 1),
             out := s.out ++ (input.drop s.ip).take (ctrl + 1) } := by
  by_cases h : s.out.length + (ctrl + 1) ≤ maxout ∧ s.ip + (ctrl + 1) ≤ n <;>
    simp [literalToken, h, eq_comm]

theorem literalToken_eq_none {input : List Nat} {n maxout ctrl : Nat}
    {s : DState} :
    literalToken input n maxout ctrl s = none ↔
      ¬ (s.out.length + (ctrl + 1) ≤ maxout ∧ s.ip + (ctrl + 1) ≤ n) := by
  by_cases h : s.out.length + (ctrl + 1) ≤ maxout ∧ s.ip + (ctrl + 1) ≤ n <;>
    simp [literalToken, h]

theorem literalToken_spec {input : List Nat} {n maxout ctrl : Nat}
    {s s' : DState} (h : literalToken input n maxout ctrl s = some s') :
    TokenSpec input n maxout s s' := by
  obtain ⟨⟨h1, h2⟩, rfl⟩ := literalToken_eq_some.mp h
  have hlen : ((input.drop s.ip).take (ctrl + 1)).length ≤ ctrl + 1 :=
    slice_length_le _ _ _
  refine ⟨by show s.ip < s.ip + (ctrl + 1); omega,
    by show s.ip + (ctrl + 1) ≤ n; omega, ?_, ⟨_, rfl⟩, ?_, ?_⟩ <;>
    simp only [List.length_append]
  · omega
  · omega
  · exact fun hi ho => isBytes_append ho (isBytes_slice hi _ _)

theorem literalToken_out_length {input : List Nat} {n maxout ctrl : Nat}
    {s s' : DState} (h : literalToken input n maxout ctrl s = some s')
    (hn : n ≤ input.length) : s'.out.length = s.out.length + (ctrl + 1) := by
  obtain ⟨⟨-, h2⟩, rfl⟩ := literalToken_eq_some.mp h
  simp [List.length_append,
    slice_length_of_le (show s.ip + (ctrl + 1) ≤ input.length by omega)]

theorem byteAt_literalToken {input : List Nat} {n maxout ctrl j : Nat}
    {s s' : DState} (h : literalToken input n maxout ctrl s = some s')
    (hj : j < ctrl + 1) :
    byteAt s'.out (s.out.length + j) = byteAt input (s.ip + j) := by
  obtain ⟨-, rfl⟩ := literalToken_eq_some.mp h
  simp only [byteAt_append_length_add]
  exact byteAt_slice hj

theorem decodedMatch_eq_some {maxout ip len dist : Nat} {s s' : DState} :
    decodedMatch maxout s ip len dist = some s' ↔
      (s.out.length + len ≤ maxout ∧ dist ≤ s.out.length) ∧
      s' = { ip := ip, out := copyMatch s.out (s.out.length - dist) len } := by
  by_cases h : s.out.length + len ≤ maxout ∧ dist ≤ s.out.length <;>
    simp [decodedMatch, h, eq_comm]

theorem decodedMatch_eq_none {maxout ip len dist : Nat} {s : DState} :
    decodedMatch maxout s ip len dist = none ↔
      ¬ (s.out.length + len ≤ maxout ∧ dist ≤ s.out.length) := by
  by_cases h : s.out.length + len ≤ maxout ∧ dist ≤ s.out.length <;>
    simp [decodedMatch, h]

theorem decodedMatch_out_length {maxout ip len dist : Nat} {s s' : DState}
    (h : decodedMatch maxout s ip len dist = some s') :
    s'.out.length = s.out.length + len ∧ s'.ip = ip := by
  obtain ⟨-, rfl⟩ := decodedMatch_eq_some.mp h
  exact ⟨copyMatch_length _ _ _, rfl⟩

theorem decodedMatch_zero {maxout ip dist : Nat} {s : DState} :
    decodedMatch maxout s ip 0 dist
      = if s.out.length ≤ maxout ∧ dist ≤ s.out.length
        then some { ip := ip, out := s.out } else none := by
  simp [decodedMatch, copyMatch_zero]

theorem decodedMatch_spec {input : List Nat} {n maxout ip len dist : Nat}
    {s s' : DState} (h1 : s.ip < ip) (h2 : ip ≤ n)
    (h : decodedMatch maxout s ip len dist = some s') :
    TokenSpec input n maxout s s' := by
  obtain ⟨⟨h4, -⟩, rfl⟩ := decodedMatch_eq_some.mp h
  obtain ⟨t, ht, -⟩ := copyMatch_exists_append s.out (s.out.length - dist) len
  exact ⟨h1, h2, by simp [copyMatch_length]; omega, ⟨t, ht⟩,
    by simp [copyMatch_length], fun _ ho => isBytes_copyMatch ho _ _⟩

theorem short_length_bounds {ctrl : Nat} (hc : ctrl < 256) (h1 : 32 ≤ ctrl)
    (h6 : ctrl / 32 - 1 ≠ 6) :
    3 ≤ ctrl / 32 - 1 + 3 ∧ ctrl / 32 - 1 + 3 ≤ 8 := by omega

theorem short_length_mod {ctrl : Nat} (hc : ctrl < 256) (h1 : 32 ≤ ctrl)
    (h6 : ctrl / 32 - 1 ≠ 6) :
    (ctrl / 32 - 1 + 3) % 4294967296 = ctrl / 32 - 1 + 3 :=
  Nat.mod_eq_of_lt (by have := (short_length_bounds hc h1 h6).2; omega)

theorem near_dist_bounds (ctrl : Nat) {b : Nat} (hb : b < 256) :
    1 ≤ (ctrl % 32) * 256 + 1 + b ∧ (ctrl % 32) * 256 + 1 + b ≤ 8192 := by omega

theorem far_dist_bounds {a b : Nat} (ha : a < 256) (hb : b < 256) :
    8192 ≤ 8192 + a * 256 + b ∧ 8192 + a * 256 + b ≤ 73727 := by omega

theorem LoopSpec.error {input : List Nat} {maxout : Nat} {s : DState}
    (h : s.out.length ≤ maxout) : LoopSpec input maxout s ⟨0, s.out⟩ :=
  ⟨h, ⟨[], by simp⟩, Or.inl rfl, fun _ ho => ho⟩

theorem LoopSpec.stop {input : List Nat} {n maxout : Nat} {s s' : DState}
    (h : TokenSpec input n maxout s s') :
    LoopSpec input maxout s ⟨s'.out.length, s'.out⟩ :=
  ⟨h.out_le_maxout, h.exists_append, Or.inr rfl, h.isBytes⟩

theorem LoopSpec.cont {input : List Nat} {n maxout : Nat} {s s' s'' : DState}
    {r : DecodeResult} (h : TokenSpec input n maxout s s')
    (hout : s''.out = s'.out) (hr : LoopSpec input maxout s'' r) :
    LoopSpec input maxout s r := by
  obtain ⟨t1, ht1⟩ := h.exists_append
  obtain ⟨t2, ht2⟩ := hr.exists_append
  exact ⟨hr.written_le_maxout,
    ⟨t1 ++ t2, by rw [ht2, hout, ht1, List.append_assoc]⟩,
    hr.ret_eq_zero_or_length,
    fun hi ho => hr.isBytes hi (hout ▸ h.isBytes hi ho)⟩

end SafeCompCert.FastLZDec
