import SafeCompCert.Testing.FastLZRef

namespace SafeCompCert.FastLZ.RefEncode

open SafeCompCert.FastLZRef

theorem isBytes_nil : IsBytes [] := by intro b hb; cases hb

theorem isBytes_cons {b : Nat} {xs : List Nat} (hb : b < 256) (hxs : IsBytes xs) :
    IsBytes (b :: xs) := by
  intro c hc
  cases hc with
  | head => exact hb
  | tail _ hc => exact hxs c hc

theorem isBytes_append {xs ys : List Nat} (hxs : IsBytes xs) (hys : IsBytes ys) :
    IsBytes (xs ++ ys) := by
  intro b hb
  cases List.mem_append.mp hb with
  | inl hb => exact hxs b hb
  | inr hb => exact hys b hb

private theorem isBytes_pair {a b : Nat} (ha : a < 256) (hb : b < 256) :
    IsBytes [a, b] :=
  isBytes_cons ha (isBytes_cons hb isBytes_nil)

private theorem isBytes_triple {a b c : Nat} (ha : a < 256) (hb : b < 256)
    (hc : c < 256) : IsBytes [a, b, c] :=
  isBytes_cons ha (isBytes_pair hb hc)

private theorem isBytes_quad {a b c e : Nat} (ha : a < 256) (hb : b < 256)
    (hc : c < 256) (he : e < 256) : IsBytes [a, b, c, e] :=
  isBytes_cons ha (isBytes_triple hb hc he)

theorem byteAt_lt {xs : List Nat} (hxs : IsBytes xs) (i : Nat) : byteAt xs i < 256 := by
  unfold byteAt
  rw [List.getD_eq_getElem?_getD]
  cases e : xs[i]? with
  | none => simp
  | some b => simp [hxs b (List.mem_of_getElem? e)]

theorem hashAt_lt (input : List Nat) (i : Nat) : hashAt input i < 8192 :=
  Nat.mod_lt _ (by omega)

theorem htabUpdate_self (t : Htab) (h p : Nat) : htabUpdate t h p h = p := by
  simp [htabUpdate]

theorem htabUpdate_other {t : Htab} {h p k : Nat} (hk : k ≠ h) :
    htabUpdate t h p k = t k := by
  simp [htabUpdate, hk]

theorem htabUpdate_htabUpdate_same (t : Htab) (h p q : Nat) :
    htabUpdate (htabUpdate t h p) h q = htabUpdate t h q := by
  funext k
  by_cases hk : k = h <;> simp [htabUpdate, hk]

theorem htabUpdate_lt {t : Htab} {h p m : Nat} (ht : ∀ k, t k < m) (hp : p < m) :
    ∀ k, htabUpdate t h p k < m := by
  intro k
  by_cases hk : k = h
  · subst hk; rw [htabUpdate_self]; exact hp
  · rw [htabUpdate_other hk]; exact ht k

theorem htabUpdate_le {t : Htab} {h p m : Nat} (ht : ∀ k, t k ≤ m) (hp : p ≤ m) :
    ∀ k, htabUpdate t h p k ≤ m := by
  intro k
  by_cases hk : k = h
  · subst hk; rw [htabUpdate_self]; exact hp
  · rw [htabUpdate_other hk]; exact ht k

private theorem lengthExtAux_succ (fuel k : Nat) :
    lengthExtAux (fuel + 1) k =
      if 255 ≤ k then 255 :: lengthExtAux fuel (k - 255) else [k] := rfl

theorem lengthExtAux_eq : ∀ (fuel k : Nat), k < fuel →
    lengthExtAux fuel k = List.replicate (k / 255) 255 ++ [k % 255]
  | 0, _, h => by omega
  | fuel + 1, k, h => by
    rw [lengthExtAux_succ]
    by_cases hk : 255 ≤ k
    · simp only [hk, ↓reduceIte]
      rw [lengthExtAux_eq fuel (k - 255) (by omega)]
      have hdiv : k / 255 = (k - 255) / 255 + 1 := by omega
      have hmod : k % 255 = (k - 255) % 255 := by omega
      rw [hdiv, hmod]
      rfl
    · simp only [hk, ↓reduceIte]
      have : k / 255 = 0 ∧ k % 255 = k := by omega
      rw [this.1, this.2]
      rfl

theorem lengthExt_eq (k : Nat) :
    lengthExt k = List.replicate (k / 255) 255 ++ [k % 255] :=
  lengthExtAux_eq (k + 1) k (by omega)

theorem lengthExt_length (k : Nat) : (lengthExt k).length = k / 255 + 1 := by
  rw [lengthExt_eq]; simp

theorem lengthExt_isBytes (k : Nat) : IsBytes (lengthExt k) := by
  rw [lengthExt_eq]
  refine isBytes_append (fun b hb => ?_) (isBytes_cons (by omega) isBytes_nil)
  have : b = 255 := (List.mem_replicate.mp hb).2
  omega

private theorem encode1Aux_succ (d fuel len : Nat) :
    encode1Aux d (fuel + 1) len =
      if 262 < len then [224 + d / 256, 253, d % 256] ++ encode1Aux d fuel (len - 262)
      else if len < 7 then [len * 32 + d / 256, d % 256]
      else [224 + d / 256, len - 7, d % 256] := rfl

theorem encode1Aux_fuel (d : Nat) : ∀ (f g len : Nat), len < f → len < g →
    encode1Aux d f len = encode1Aux d g len
  | 0, _, _, h, _ => by omega
  | _ + 1, 0, _, _, h => by omega
  | f + 1, g + 1, len, hf, hg => by
    rw [encode1Aux_succ, encode1Aux_succ]
    by_cases h : 262 < len
    · simp only [h, ↓reduceIte]
      rw [encode1Aux_fuel d f g (len - 262) (by omega) (by omega)]
    · simp only [h, ↓reduceIte]

theorem encode1_short {d len : Nat} (h : len < 7) :
    encode1 d len = [len * 32 + d / 256, d % 256] := by
  unfold encode1
  rw [encode1Aux_succ]
  simp [h, show ¬ 262 < len by omega]

theorem encode1_long {d len : Nat} (h7 : 7 ≤ len) (h262 : len ≤ 262) :
    encode1 d len = [224 + d / 256, len - 7, d % 256] := by
  unfold encode1
  rw [encode1Aux_succ]
  simp [show ¬ 262 < len by omega, show ¬ len < 7 by omega]

theorem encode1_chunk {d len : Nat} (h : 262 < len) :
    encode1 d len = [224 + d / 256, 253, d % 256] ++ encode1 d (len - 262) := by
  unfold encode1
  rw [encode1Aux_succ]
  simp only [h, ↓reduceIte]
  rw [encode1Aux_fuel d len (len - 262 + 1) (len - 262) (by omega) (by omega)]

theorem encode1_length_short {d len : Nat} (h : len < 7) :
    (encode1 d len).length = 2 := by rw [encode1_short h]; rfl

theorem encode1_length_long {d len : Nat} (h7 : 7 ≤ len) (h262 : len ≤ 262) :
    (encode1 d len).length = 3 := by rw [encode1_long h7 h262]; rfl

theorem encode1_length_chunk {d len : Nat} (h : 262 < len) :
    (encode1 d len).length = 3 + (encode1 d (len - 262)).length := by
  rw [encode1_chunk h]; simp; omega

private theorem encode1Aux_length_le (d : Nat) : ∀ (fuel len : Nat), len < fuel →
    1 ≤ len → (encode1Aux d fuel len).length ≤ len + 1
  | 0, _, h, _ => by omega
  | fuel + 1, len, h, h1 => by
    rw [encode1Aux_succ]
    by_cases hc : 262 < len
    · simp only [hc, ↓reduceIte]
      have ih := encode1Aux_length_le d fuel (len - 262) (by omega) (by omega)
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · simp only [hc, ↓reduceIte]
      split <;> simp <;> omega

theorem encode1_length_le {d len : Nat} (h : 1 ≤ len) :
    (encode1 d len).length + 1 ≤ len + 2 := by
  have := encode1Aux_length_le d (len + 1) len (by omega) h
  unfold encode1
  omega

theorem encode1_length_ge (d len : Nat) : 2 ≤ (encode1 d len).length := by
  unfold encode1
  rw [encode1Aux_succ]
  split
  · simp
  · split <;> simp

private theorem encode1Aux_isBytes {d : Nat} (hd : d < 8192) :
    ∀ (fuel len : Nat), len < fuel → IsBytes (encode1Aux d fuel len)
  | 0, _, h => by omega
  | fuel + 1, len, h => by
    rw [encode1Aux_succ]
    by_cases hc : 262 < len
    · simp only [hc, ↓reduceIte]
      exact isBytes_append (isBytes_triple (by omega) (by omega) (by omega))
        (encode1Aux_isBytes hd fuel (len - 262) (by omega))
    · simp only [hc, ↓reduceIte]
      split
      · exact isBytes_pair (by omega) (by omega)
      · exact isBytes_triple (by omega) (by omega) (by omega)

theorem encode1_isBytes {d len : Nat} (hd : d < 8192) : IsBytes (encode1 d len) :=
  encode1Aux_isBytes hd (len + 1) len (by omega)

theorem encode2_near_short {d len : Nat} (hd : d < 8191) (hl : len < 7) :
    encode2 d len = [len * 32 + d / 256, d % 256] := by
  unfold encode2; simp [hd, hl]

theorem encode2_near_long {d len : Nat} (hd : d < 8191) (hl : 7 ≤ len) :
    encode2 d len = (224 + d / 256) :: lengthExt (len - 7) ++ [d % 256] := by
  unfold encode2; simp [hd, show ¬ len < 7 by omega]

theorem encode2_far_short {d len : Nat} (hd : 8191 ≤ d) (hl : len < 7) :
    encode2 d len = [len * 32 + 31, 255, (d - 8191) / 256, (d - 8191) % 256] := by
  unfold encode2; simp [show ¬ d < 8191 by omega, hl]

theorem encode2_far_long {d len : Nat} (hd : 8191 ≤ d) (hl : 7 ≤ len) :
    encode2 d len =
      255 :: lengthExt (len - 7) ++ [255, (d - 8191) / 256, (d - 8191) % 256] := by
  unfold encode2; simp [show ¬ d < 8191 by omega, show ¬ len < 7 by omega]

theorem encode2_length_near_short {d len : Nat} (hd : d < 8191) (hl : len < 7) :
    (encode2 d len).length = 2 := by rw [encode2_near_short hd hl]; rfl

theorem encode2_length_near_long {d len : Nat} (hd : d < 8191) (hl : 7 ≤ len) :
    (encode2 d len).length = (len - 7) / 255 + 3 := by
  rw [encode2_near_long hd hl]
  simp [lengthExt_length]

theorem encode2_length_far_short {d len : Nat} (hd : 8191 ≤ d) (hl : len < 7) :
    (encode2 d len).length = 4 := by rw [encode2_far_short hd hl]; rfl

theorem encode2_length_far_long {d len : Nat} (hd : 8191 ≤ d) (hl : 7 ≤ len) :
    (encode2 d len).length = (len - 7) / 255 + 5 := by
  rw [encode2_far_long hd hl]
  simp [lengthExt_length]

theorem encode2_length_le {d len : Nat} (h1 : 1 ≤ len)
    (hfar : 8191 ≤ d → 3 ≤ len) : (encode2 d len).length + 1 ≤ len + 2 := by
  by_cases hd : d < 8191
  · by_cases hl : len < 7
    · rw [encode2_length_near_short hd hl]; omega
    · rw [encode2_length_near_long hd (by omega)]; omega
  · have h3 := hfar (by omega)
    by_cases hl : len < 7
    · rw [encode2_length_far_short (by omega) hl]; omega
    · rw [encode2_length_far_long (by omega) (by omega)]; omega

theorem encode2_length_ge (d len : Nat) : 2 ≤ (encode2 d len).length := by
  by_cases hd : d < 8191
  · by_cases hl : len < 7
    · rw [encode2_length_near_short hd hl]; omega
    · rw [encode2_length_near_long hd (by omega)]; omega
  · by_cases hl : len < 7
    · rw [encode2_length_far_short (by omega) hl]; omega
    · rw [encode2_length_far_long (by omega) (by omega)]; omega

theorem encode2_isBytes {d len : Nat} (hd : d < 73727) : IsBytes (encode2 d len) := by
  by_cases hn : d < 8191
  · by_cases hl : len < 7
    · rw [encode2_near_short hn hl]
      exact isBytes_pair (by omega) (by omega)
    · rw [encode2_near_long hn (by omega)]
      exact isBytes_cons (by omega)
        (isBytes_append (lengthExt_isBytes _)
          (isBytes_cons (by omega) isBytes_nil))
  · by_cases hl : len < 7
    · rw [encode2_far_short (by omega) hl]
      exact isBytes_quad (by omega) (by omega) (by omega) (by omega)
    · rw [encode2_far_long (by omega) (by omega)]
      exact isBytes_cons (by omega)
        (isBytes_append (lengthExt_isBytes _)
          (isBytes_triple (by omega) (by omega) (by omega)))

theorem shortControl_div {d len : Nat} (hd : d < 8192) :
    (len * 32 + d / 256) / 32 = len := by omega

theorem shortControl_mod {d len : Nat} (hd : d < 8192) :
    (len * 32 + d / 256) % 32 = d / 256 := by omega

theorem shortControl_decoded {d len : Nat} (hd : d < 8192) (h1 : 1 ≤ len) :
    (len * 32 + d / 256) / 32 - 1 + 3 = len + 2 := by omega

theorem shortControl_distance {d len : Nat} (hd : d < 8192) :
    (len * 32 + d / 256) % 32 * 256 + 1 + d % 256 = d + 1 := by omega

theorem longControl_div {d : Nat} (hd : d < 8192) :
    (224 + d / 256) / 32 - 1 = 6 := by omega

theorem longControl_mod {d : Nat} (hd : d < 8192) :
    (224 + d / 256) % 32 = d / 256 := by omega

theorem longControl_distance {d : Nat} (hd : d < 8192) :
    (224 + d / 256) % 32 * 256 + 1 + d % 256 = d + 1 := by omega

theorem long1_decoded {len : Nat} (h : 7 ≤ len) : 6 + (len - 7) + 3 = len + 2 := by
  omega

theorem chunk_decoded : 6 + 253 + 3 = 262 := rfl

theorem near_not_sentinel {d : Nat} (hd : d < 8191) :
    ¬ (d % 256 = 255 ∧ d / 256 = 31) := by omega

theorem farShortControl_div (len : Nat) : (len * 32 + 31) / 32 = len := by omega

theorem farShortControl_mod (len : Nat) : (len * 32 + 31) % 32 = 31 := by omega

theorem farShortControl_decoded {len : Nat} (h1 : 1 ≤ len) :
    (len * 32 + 31) / 32 - 1 + 3 = len + 2 := by omega

theorem farLongControl : 255 / 32 - 1 = 6 ∧ 255 % 32 = 31 := ⟨rfl, rfl⟩

theorem far_distance {d : Nat} (hd : 8191 ≤ d) :
    8192 + (d - 8191) / 256 * 256 + (d - 8191) % 256 = d + 1 := by omega

end SafeCompCert.FastLZ.RefEncode
