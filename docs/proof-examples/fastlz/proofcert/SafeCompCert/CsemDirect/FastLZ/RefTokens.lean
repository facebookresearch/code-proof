import SafeCompCert.CsemDirect.FastLZ.RefDec2
import SafeCompCert.CsemDirect.FastLZ.RefEncode

namespace SafeCompCert.FastLZ.RefTokens

open SafeCompCert.FastLZRef
open SafeCompCert.FastLZ.RefEncode
open SafeCompCert.FastLZDec

theorem byteAt_drop (xs : List Nat) (i k : Nat) :
    byteAt xs (i + k) = byteAt (xs.drop i) k := by simp [byteAt]

theorem drop_of_drop {xs ys : List Nat} {i : Nat} (h : xs.drop i = ys) (k : Nat) :
    xs.drop (i + k) = ys.drop k := by
  rw [← List.drop_drop, h]

theorem byteAt_of_drop {xs ys : List Nat} {i : Nat} (h : xs.drop i = ys) (k : Nat) :
    byteAt xs (i + k) = byteAt ys k := by rw [byteAt_drop, h]

private theorem length_take_of_le {x : List Nat} {a : Nat} (h : a ≤ x.length) :
    (x.take a).length = a := by simp [h]

inductive TokenSeq (enc : Nat → Nat → List Nat) (ok : Nat → Nat → Prop)
    (x : List Nat) : Nat → List Nat → Nat → Prop where
  | nil (a : Nat) : TokenSeq enc ok x a [] a
  | literal {a b : Nat} {bs rest : List Nat} (h1 : 1 ≤ bs.length)
      (h32 : bs.length ≤ 32) (hbs : bs = (x.drop a).take bs.length)
      (hend : a + bs.length ≤ x.length)
      (h : TokenSeq enc ok x (a + bs.length) rest b) :
      TokenSeq enc ok x a ((bs.length - 1) :: bs ++ rest) b
  | matchToken {a r len b : Nat} {rest : List Nat} (hr : r < a)
      (hok : ok (a - r - 1) len) (hend : a + (len + 2) ≤ x.length)
      (hm : ∀ j, j < len + 2 → byteAt x (r + j) = byteAt x (a + j))
      (h : TokenSeq enc ok x (a + (len + 2)) rest b) :
      TokenSeq enc ok x a (enc (a - r - 1) len ++ rest) b

abbrev TokenSeq1 (x : List Nat) : Nat → List Nat → Nat → Prop :=
  TokenSeq encode1 (fun d len => d < 8192 ∧ 1 ≤ len ∧ len ≤ 262) x

abbrev TokenSeq2 (x : List Nat) : Nat → List Nat → Nat → Prop :=
  TokenSeq encode2 (fun _ len => 1 ≤ len) x

theorem TokenSeq.append {enc : Nat → Nat → List Nat} {ok : Nat → Nat → Prop}
    {x s t : List Nat} {a b c : Nat} (h : TokenSeq enc ok x a s b)
    (h' : TokenSeq enc ok x b t c) : TokenSeq enc ok x a (s ++ t) c := by
  induction h with
  | nil => simpa using h'
  | literal h1 h32 hbs hend _ ih =>
    simpa [List.append_assoc] using
      TokenSeq.literal h1 h32 hbs hend (ih h')
  | matchToken hr hok hend hm _ ih =>
    rw [List.append_assoc]
    exact TokenSeq.matchToken hr hok hend hm (ih h')

theorem TokenSeq.append_literal {enc : Nat → Nat → List Nat}
    {ok : Nat → Nat → Prop} {x s bs : List Nat} {a b : Nat}
    (h : TokenSeq enc ok x a s b) (h1 : 1 ≤ bs.length) (h32 : bs.length ≤ 32)
    (hbs : bs = (x.drop b).take bs.length) (hend : b + bs.length ≤ x.length) :
    TokenSeq enc ok x a (s ++ (bs.length - 1) :: bs) (b + bs.length) :=
  h.append (by simpa using TokenSeq.literal h1 h32 hbs hend (TokenSeq.nil _))

theorem TokenSeq.append_matchToken {enc : Nat → Nat → List Nat}
    {ok : Nat → Nat → Prop} {x s : List Nat} {a b r len : Nat}
    (h : TokenSeq enc ok x a s b) (hr : r < b) (hok : ok (b - r - 1) len)
    (hend : b + (len + 2) ≤ x.length)
    (hm : ∀ j, j < len + 2 → byteAt x (r + j) = byteAt x (b + j)) :
    TokenSeq enc ok x a (s ++ enc (b - r - 1) len) (b + (len + 2)) :=
  h.append (by simpa using TokenSeq.matchToken hr hok hend hm (TokenSeq.nil _))

theorem TokenSeq.le {enc : Nat → Nat → List Nat} {ok : Nat → Nat → Prop}
    {x s : List Nat} {a b : Nat} (h : TokenSeq enc ok x a s b) : a ≤ b := by
  induction h with
  | nil => omega
  | literal _ _ _ _ _ ih => omega
  | matchToken _ _ _ _ _ ih => omega

theorem TokenSeq.end_le {enc : Nat → Nat → List Nat} {ok : Nat → Nat → Prop}
    {x s : List Nat} {a b : Nat} (h : TokenSeq enc ok x a s b)
    (ha : a ≤ x.length) : b ≤ x.length := by
  induction h with
  | nil => exact ha
  | literal _ _ _ hend _ ih => exact ih hend
  | matchToken _ _ hend _ _ ih => exact ih hend

theorem TokenSeq.length_ge_of_ne {enc : Nat → Nat → List Nat}
    {ok : Nat → Nat → Prop} {x s : List Nat} {a b : Nat}
    (henc : ∀ d len, ok d len → 2 ≤ (enc d len).length)
    (h : TokenSeq enc ok x a s b) (hne : s ≠ []) : 2 ≤ s.length := by
  cases h with
  | nil => exact absurd rfl hne
  | literal h1 _ _ _ _ => simp; omega
  | matchToken _ hok _ _ _ =>
    have := henc _ _ hok
    simp; omega

theorem TokenSeq.eq_of_nil {enc : Nat → Nat → List Nat} {ok : Nat → Nat → Prop}
    {x : List Nat} {a b : Nat}
    (henc : ∀ d len, ok d len → 2 ≤ (enc d len).length)
    (h : TokenSeq enc ok x a [] b) : a = b := by
  have aux : ∀ {a b : Nat} {s : List Nat}, TokenSeq enc ok x a s b →
      s = [] → a = b := by
    intro a b s h
    induction h with
    | nil => intro _; rfl
    | literal _ _ _ _ _ _ => intro hnil; simp at hnil
    | matchToken _ hok _ _ _ _ =>
      intro hnil
      have h2 := henc _ _ hok
      have hlen := congrArg List.length hnil
      simp only [List.length_append, List.length_nil] at hlen
      omega
  exact aux h rfl

theorem TokenSeq.exists_literal_of_zero {enc : Nat → Nat → List Nat}
    {ok : Nat → Nat → Prop} {x s : List Nat} {b : Nat}
    (h : TokenSeq enc ok x 0 s b) (hne : s ≠ []) :
    ∃ bs rest, s = (bs.length - 1) :: bs ++ rest ∧ 1 ≤ bs.length ∧
      bs.length ≤ 32 ∧ bs = (x.drop 0).take bs.length ∧
      bs.length ≤ x.length ∧ TokenSeq enc ok x bs.length rest b := by
  cases h with
  | nil => exact absurd rfl hne
  | literal h1 h32 hbs hend h =>
    exact ⟨_, _, rfl, h1, h32, hbs, by simpa using hend, by simpa using h⟩
  | matchToken hr _ _ _ _ => omega

theorem tokenSeq1_encode1 {x : List Nat} : ∀ {len a r : Nat}, r < a →
    a - r - 1 < 8192 → 1 ≤ len → a + (len + 2) ≤ x.length →
    (∀ j, j < len + 2 → byteAt x (r + j) = byteAt x (a + j)) →
    TokenSeq1 x a (encode1 (a - r - 1) len) (a + (len + 2)) := by
  intro len
  induction len using Nat.strongRecOn with
  | _ len ih =>
    intro a r hr hd h1 hend hm
    by_cases hc : 262 < len
    · have hchunk : encode1 (a - r - 1) len
          = encode1 (a - r - 1) 260 ++ encode1 (a - r - 1) (len - 262) := by
        rw [encode1_chunk hc, encode1_long (d := a - r - 1) (len := 260) (by omega) (by omega)]
      rw [hchunk]
      have hrest := ih (len - 262) (by omega) (a := a + 262) (r := r + 262)
        (by omega) (by omega) (by omega) (by omega) (fun j hj => by
          have := hm (262 + j) (by omega)
          rwa [show r + (262 + j) = r + 262 + j by omega,
            show a + (262 + j) = a + 262 + j by omega] at this)
      rw [show a + 262 - (r + 262) - 1 = a - r - 1 by omega,
        show a + 262 + (len - 262 + 2) = a + (len + 2) by omega] at hrest
      exact TokenSeq.matchToken hr ⟨hd, by omega, by omega⟩ (by omega)
        (fun j hj => hm j (by omega)) hrest
    · simpa using TokenSeq.matchToken (enc := encode1) hr
        ⟨hd, h1, by omega⟩ hend hm (TokenSeq.nil _)

theorem tokenSeq1_append_encode1 {x s : List Nat} {a b r len : Nat}
    (h : TokenSeq1 x a s b) (hr : r < b) (hd : b - r - 1 < 8192)
    (h1 : 1 ≤ len) (hend : b + (len + 2) ≤ x.length)
    (hm : ∀ j, j < len + 2 → byteAt x (r + j) = byteAt x (b + j)) :
    TokenSeq1 x a (s ++ encode1 (b - r - 1) len) (b + (len + 2)) :=
  h.append (tokenSeq1_encode1 hr hd h1 hend hm)

theorem tokenSeq2_append_encode2 {x s : List Nat} {a b r len : Nat}
    (h : TokenSeq2 x a s b) (hr : r < b) (h1 : 1 ≤ len)
    (hend : b + (len + 2) ≤ x.length)
    (hm : ∀ j, j < len + 2 → byteAt x (r + j) = byteAt x (b + j)) :
    TokenSeq2 x a (s ++ encode2 (b - r - 1) len) (b + (len + 2)) :=
  h.append_matchToken hr h1 hend hm

private theorem byteAt_take_of_lt {x : List Nat} {i k : Nat} (h : i < k) :
    byteAt (x.take k) i = byteAt x i := by simp [byteAt, h]

theorem copyMatch_take_of_match {x : List Nat} {a d m : Nat} (hdist : d + 1 ≤ a)
    (hend : a + m ≤ x.length)
    (hm : ∀ j, j < m → byteAt x (a - (d + 1) + j) = byteAt x (a + j)) :
    copyMatch (x.take a) (a - (d + 1)) m = x.take (a + m) := by
  have hlen : (x.take a).length = a := length_take_of_le (by omega)
  apply list_ext_byteAt
  · rw [copyMatch_length, hlen, length_take_of_le hend]
  · intro i
    induction i using Nat.strongRecOn with
    | _ i ih =>
      intro hi
      rw [copyMatch_length, hlen] at hi
      by_cases h : i < a
      · rw [byteAt_copyMatch_of_lt (by rw [hlen]; exact h),
          byteAt_take_of_lt h, byteAt_take_of_lt (by omega : i < a + m)]
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ i by omega)
        have hj : j < m := by omega
        have hrec := byteAt_copyMatch_new (out := x.take a) (ref := a - (d + 1))
          (k := m) (j := j) (by rw [hlen]; omega) hj
        rw [hlen] at hrec
        rw [hrec, ih _ (by omega) (by rw [copyMatch_length, hlen]; omega),
          byteAt_take_of_lt (by omega : a - (d + 1) + j < a + m), hm j hj,
          byteAt_take_of_lt (by omega : a + j < a + m)]

private theorem decodedMatch_take {x : List Nat} {a d len i ip maxout : Nat}
    (hdist : d + 1 ≤ a) (hend : a + (len + 2) ≤ x.length)
    (hm : ∀ j, j < len + 2 → byteAt x (a - (d + 1) + j) = byteAt x (a + j))
    (hmax : a + (len + 2) ≤ maxout) :
    decodedMatch maxout { ip := i, out := x.take a } ip (len + 2) (d + 1)
      = some { ip := ip, out := x.take (a + (len + 2)) } := by
  have hlen : (x.take a).length = a := length_take_of_le (by omega)
  rw [decodedMatch_eq_some]
  refine ⟨⟨by simp [hlen]; omega, by simp [hlen]; omega⟩, ?_⟩
  simp only [hlen]
  rw [copyMatch_take_of_match hdist hend hm]

theorem literalToken_take {x stream bs rest : List Nat}
    {a i n maxout ctrl : Nat} (hctrl : ctrl = bs.length - 1)
    (h1 : 1 ≤ bs.length) (hbs : bs = (x.drop a).take bs.length)
    (hend : a + bs.length ≤ x.length) (hdrop : stream.drop (i + 1) = bs ++ rest)
    (hn : i + 1 + bs.length ≤ n) (hmax : a + bs.length ≤ maxout) :
    literalToken stream n maxout ctrl { ip := i + 1, out := x.take a }
      = some { ip := i + 1 + bs.length, out := x.take (a + bs.length) } := by
  have hlen : (x.take a).length = a := length_take_of_le (by omega)
  rw [literalToken_eq_some]
  refine ⟨⟨by simp [hlen, hctrl]; omega, by simp [hctrl]; omega⟩, ?_⟩
  have htake : (stream.drop (i + 1)).take (ctrl + 1) = bs := by
    rw [hdrop, show ctrl + 1 = bs.length by omega, List.take_left]
  have hout : x.take a ++ bs = x.take (a + bs.length) := by
    rw [List.take_add, ← hbs]
  dsimp only
  rw [htake, hout, show ctrl + 1 = bs.length by omega]

theorem token1_literal_take {x stream bs rest : List Nat}
    {a i n maxout ctrl : Nat} (hctrl : ctrl = bs.length - 1)
    (h1 : 1 ≤ bs.length) (h32 : bs.length ≤ 32)
    (hbs : bs = (x.drop a).take bs.length) (hend : a + bs.length ≤ x.length)
    (hdrop : stream.drop (i + 1) = bs ++ rest) (hn : i + 1 + bs.length ≤ n)
    (hmax : a + bs.length ≤ maxout) :
    token1 stream n maxout ctrl { ip := i + 1, out := x.take a }
      = some { ip := i + 1 + bs.length, out := x.take (a + bs.length) } := by
  rw [token1_literal (by omega)]
  exact literalToken_take hctrl h1 hbs hend hdrop hn hmax

theorem token2_literal_take {x stream bs rest : List Nat}
    {a i n maxout ctrl : Nat} (hctrl : ctrl = bs.length - 1)
    (h1 : 1 ≤ bs.length) (h32 : bs.length ≤ 32)
    (hbs : bs = (x.drop a).take bs.length) (hend : a + bs.length ≤ x.length)
    (hdrop : stream.drop (i + 1) = bs ++ rest) (hn : i + 1 + bs.length ≤ n)
    (hmax : a + bs.length ≤ maxout) :
    token2 stream n maxout ctrl { ip := i + 1, out := x.take a }
      = some { ip := i + 1 + bs.length, out := x.take (a + bs.length) } := by
  rw [token2_literal (by omega)]
  exact literalToken_take hctrl h1 hbs hend hdrop hn hmax

theorem token1_encode1_token {x stream rest : List Nat} {a d len i n maxout : Nat}
    (hd : d < 8192) (h1 : 1 ≤ len) (h262 : len ≤ 262) (hdist : d + 1 ≤ a)
    (hend : a + (len + 2) ≤ x.length)
    (hm : ∀ j, j < len + 2 → byteAt x (a - (d + 1) + j) = byteAt x (a + j))
    (hdrop : stream.drop i = encode1 d len ++ rest)
    (hn : i + (encode1 d len).length ≤ n) (hmax : a + (len + 2) ≤ maxout) :
    token1 stream n maxout (byteAt stream i) { ip := i + 1, out := x.take a }
      = some { ip := i + (encode1 d len).length, out := x.take (a + (len + 2)) } := by
  by_cases hl : len < 7
  · rw [encode1_short hl] at hdrop hn ⊢
    have hctrl : byteAt stream i = len * 32 + d / 256 := by
      simpa [byteAt] using byteAt_of_drop hdrop 0
    have hlow : byteAt stream (i + 1) = d % 256 := byteAt_of_drop hdrop 1
    rw [hctrl, token1_short (by omega)
      (by have := shortControl_div (d := d) (len := len) hd; omega)
      (by dsimp only; simp at hn; omega)]
    dsimp only
    rw [hlow, shortControl_decoded hd h1, shortControl_distance hd]
    exact decodedMatch_take hdist hend hm hmax
  · rw [encode1_long (by omega) h262] at hdrop hn ⊢
    have hctrl : byteAt stream i = 224 + d / 256 := by
      simpa [byteAt] using byteAt_of_drop hdrop 0
    have hext : byteAt stream (i + 1) = len - 7 := byteAt_of_drop hdrop 1
    have hlow : byteAt stream (i + 2) = d % 256 := byteAt_of_drop hdrop 2
    rw [hctrl, token1_long (longControl_div hd)
      (by dsimp only; simp at hn; omega)]
    dsimp only
    rw [show i + 1 + 1 = i + 2 by omega, hext, hlow,
      show 6 + (len - 7) + 3 = len + 2 by omega, longControl_distance hd]
    exact decodedMatch_take hdist hend hm hmax

theorem byteAt_of_drop_cons {stream ys : List Nat} {i b : Nat}
    (h : stream.drop i = b :: ys) : byteAt stream i = b := by
  simpa [byteAt] using byteAt_of_drop h 0

private theorem byteAt_cons_zero {a : Nat} {ys : List Nat} :
    byteAt (a :: ys) 0 = a := rfl
private theorem byteAt_cons_one {a b : Nat} {ys : List Nat} :
    byteAt (a :: b :: ys) 1 = b := rfl
private theorem byteAt_cons_two {a b c : Nat} {ys : List Nat} :
    byteAt (a :: b :: c :: ys) 2 = c := rfl
private theorem byteAt_cons_three {a b c d : Nat} {ys : List Nat} :
    byteAt (a :: b :: c :: d :: ys) 3 = d := rfl

private theorem byteAt_after {stream ys rest : List Nat} {i : Nat}
    (h : stream.drop i = ys ++ rest) (k : Nat) :
    byteAt stream (i + ys.length + k) = byteAt rest k := by
  have h' := byteAt_of_drop h (ys.length + k)
  rw [byteAt_append_length_add, show i + (ys.length + k) = i + ys.length + k by omega] at h'
  exact h'

private theorem lengthChainAux_replicate {stream rest : List Nat} {n e : Nat}
    (he : e < 255) : ∀ {q fuel len i : Nat}, q + 1 ≤ fuel →
    stream.drop i = List.replicate q 255 ++ e :: rest → i + q + 1 < n →
    lengthChainAux stream n fuel len i = some (len + q * 255 + e, i + q + 1) := by
  intro q
  induction q with
  | zero =>
    intro fuel len i hfuel hdrop hn
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [lengthChainAux_succ_final (by omega)
        (by rw [byteAt_of_drop_cons (by simpa using hdrop)]; omega),
        byteAt_of_drop_cons (by simpa using hdrop)]
      simp
  | succ q ih =>
    intro fuel len i hfuel hdrop hn
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hcons : stream.drop i = 255 :: (List.replicate q 255 ++ e :: rest) := hdrop
      rw [lengthChainAux_succ_255 (by omega) (byteAt_of_drop_cons hcons),
        ih (by omega) (by simpa using drop_of_drop hcons 1) (by omega)]
      have e1 : len + 255 + q * 255 + e = len + (q + 1) * 255 + e := by
        rw [Nat.succ_mul]; omega
      rw [e1, show i + 1 + q + 1 = i + (q + 1) + 1 by omega]

theorem lengthChainAux_lengthExt {stream rest : List Nat} {n k len i fuel : Nat}
    (hfuel : (lengthExt k).length ≤ fuel)
    (hdrop : stream.drop i = lengthExt k ++ rest)
    (hn : i + (lengthExt k).length < n) :
    lengthChainAux stream n fuel len i = some (len + k, i + (lengthExt k).length) := by
  rw [lengthExt_eq] at hdrop
  rw [lengthExt_length] at hfuel hn ⊢
  have h := lengthChainAux_replicate (stream := stream) (rest := rest) (n := n)
    (e := k % 255) (by omega) (q := k / 255) (fuel := fuel) (len := len) (i := i)
    (by omega) (by simpa [List.append_assoc] using hdrop) (by omega)
  rw [h, show len + k / 255 * 255 + k % 255 = len + k by omega,
    show i + k / 255 + 1 = i + (k / 255 + 1) by omega]

theorem token2_encode2 {x stream rest : List Nat} {a d len i n maxout : Nat}
    (h1 : 1 ≤ len) (hlen : len + 2 < 4294967296) (hdist : d + 1 ≤ a)
    (hend : a + (len + 2) ≤ x.length)
    (hm : ∀ j, j < len + 2 → byteAt x (a - (d + 1) + j) = byteAt x (a + j))
    (hdrop : stream.drop i = encode2 d len ++ rest)
    (hn : i + (encode2 d len).length ≤ n)
    (hfar : 8191 ≤ d → i + (encode2 d len).length < n)
    (hmax : a + (len + 2) ≤ maxout) :
    token2 stream n maxout (byteAt stream i) { ip := i + 1, out := x.take a }
      = some { ip := i + (encode2 d len).length, out := x.take (a + (len + 2)) } := by
  have hmod : (len + 2) % 4294967296 = len + 2 := Nat.mod_eq_of_lt hlen
  by_cases hd : d < 8191
  · by_cases hl : len < 7
    · rw [encode2_near_short hd hl] at hdrop hn ⊢
      have hctrl : byteAt stream i = len * 32 + d / 256 := by
        simpa [byteAt] using byteAt_of_drop hdrop 0
      have hlow : byteAt stream (i + 1) = d % 256 := byteAt_of_drop hdrop 1
      rw [hctrl, token2_short_near (by omega)
        (by have := shortControl_div (d := d) (len := len) (by omega); omega)
        (by dsimp only; simp at hn; omega)
        (by dsimp only; rw [hlow, shortControl_mod (by omega : d < 8192)]
            exact near_not_sentinel hd)]
      dsimp only
      rw [hlow, shortControl_decoded (by omega) h1, hmod, shortControl_distance (by omega)]
      exact decodedMatch_take hdist hend hm hmax
    · rw [encode2_near_long hd (by omega)] at hdrop hn ⊢
      have hencLen : ((224 + d / 256) :: lengthExt (len - 7) ++ [d % 256]).length
          = (lengthExt (len - 7)).length + 2 := by simp
      rw [hencLen] at hn ⊢
      have hctrl : byteAt stream i = 224 + d / 256 := by
        simpa [byteAt] using byteAt_of_drop hdrop 0
      have hdrop1 : stream.drop (i + 1)
          = lengthExt (len - 7) ++ d % 256 :: rest := by
        simpa [List.append_assoc] using drop_of_drop hdrop 1
      have hch := lengthChainAux_lengthExt (k := len - 7) (len := 6) (i := i + 1) (n := n)
        (fuel := n + 1)
        (by omega) hdrop1 (by omega)
      have hlow : byteAt stream (i + 1 + (lengthExt (len - 7)).length)
          = d % 256 := by
        have := byteAt_after hdrop1 0
        simpa [byteAt] using this
      rw [hctrl, token2_long_near (longControl_div (by omega)) hch
        (by rw [hlow, longControl_mod (by omega : d < 8192)]
            exact near_not_sentinel hd)]
      rw [hlow, show 6 + (len - 7) + 3 = len + 2 by omega, hmod,
        longControl_distance (by omega),
        show i + 1 + (lengthExt (len - 7)).length + 1
          = i + ((lengthExt (len - 7)).length + 2) by omega]
      exact decodedMatch_take hdist hend hm hmax
  · have hd' : 8191 ≤ d := Nat.not_lt.mp hd
    have hstrict := hfar hd'
    by_cases hl : len < 7
    · rw [encode2_far_short hd' hl] at hdrop hstrict ⊢
      simp at hstrict
      have hctrl : byteAt stream i = len * 32 + 31 := by
        simpa [byteAt] using byteAt_of_drop hdrop 0
      have hsent : byteAt stream (i + 1) = 255 := by
        rw [byteAt_of_drop hdrop 1]; exact byteAt_cons_one
      have hhi : byteAt stream (i + 2) = (d - 8191) / 256 := by
        rw [byteAt_of_drop hdrop 2]; exact byteAt_cons_two
      have hlo : byteAt stream (i + 3) = (d - 8191) % 256 := by
        rw [byteAt_of_drop hdrop 3]; exact byteAt_cons_three
      rw [hctrl, token2_short_far (by omega)
        (by rw [farShortControl_div]; omega) (by dsimp only; omega)
        (by dsimp only; exact ⟨hsent, farShortControl_mod len⟩)
        (by dsimp only; omega)]
      dsimp only
      rw [show i + 1 + 1 = i + 2 by omega, show i + 1 + 2 = i + 3 by omega,
        hhi, hlo, farShortControl_decoded h1, hmod, far_distance hd']
      exact decodedMatch_take hdist hend hm hmax
    · rw [encode2_far_long hd' (by omega)] at hdrop hstrict ⊢
      have hencLen : (255 :: lengthExt (len - 7)
            ++ [255, (d - 8191) / 256, (d - 8191) % 256]).length
          = (lengthExt (len - 7)).length + 4 := by simp
      rw [hencLen] at hstrict ⊢
      have hctrl : byteAt stream i = 255 := by
        simpa [byteAt] using byteAt_of_drop hdrop 0
      have hdrop1 : stream.drop (i + 1) = lengthExt (len - 7)
          ++ 255 :: (d - 8191) / 256 :: (d - 8191) % 256 :: rest := by
        simpa [List.append_assoc] using drop_of_drop hdrop 1
      have hch := lengthChainAux_lengthExt (k := len - 7) (len := 6) (i := i + 1) (n := n)
        (fuel := n + 1)
        (by omega) hdrop1 (by omega)
      have hsent : byteAt stream (i + 1 + (lengthExt (len - 7)).length) = 255 := by
        have h := byteAt_after hdrop1 0
        rw [byteAt_cons_zero] at h; simpa using h
      have hhi : byteAt stream (i + 1 + (lengthExt (len - 7)).length + 1)
          = (d - 8191) / 256 := by
        rw [byteAt_after hdrop1 1]; exact byteAt_cons_one
      have hlo : byteAt stream (i + 1 + (lengthExt (len - 7)).length + 2)
          = (d - 8191) % 256 := by
        rw [byteAt_after hdrop1 2]; exact byteAt_cons_two
      rw [hctrl, token2_long_far farLongControl.1 hch ⟨hsent, farLongControl.2⟩
        (by omega)]
      rw [hhi, hlo, show 6 + (len - 7) + 3 = len + 2 by omega, hmod,
        far_distance hd',
        show i + 1 + (lengthExt (len - 7)).length + 3
          = i + ((lengthExt (len - 7)).length + 4) by omega]
      exact decodedMatch_take hdist hend hm hmax

end SafeCompCert.FastLZ.RefTokens
