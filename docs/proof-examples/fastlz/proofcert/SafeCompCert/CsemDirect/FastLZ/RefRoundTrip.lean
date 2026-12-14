import SafeCompCert.CsemDirect.FastLZ.RefTokens

namespace SafeCompCert.FastLZ.RefRoundTrip

open SafeCompCert.FastLZRef
open SafeCompCert.FastLZ.RefEncode
open SafeCompCert.FastLZDec
open SafeCompCert.FastLZ.RefTokens

private theorem enc1_ge (d len : Nat) (_ : d < 8192 ∧ 1 ≤ len ∧ len ≤ 262) :
    2 ≤ (encode1 d len).length := encode1_length_ge d len

private theorem enc2_ge (d len : Nat) (_ : 1 ≤ len) :
    2 ≤ (encode2 d len).length := encode2_length_ge d len

private theorem drop_literal_rest {stream bs rest : List Nat} {i k : Nat}
    (h : stream.drop i = k :: bs ++ rest) :
    stream.drop (i + 1 + bs.length) = rest := by
  have h' := drop_of_drop h (bs.length + 1)
  rw [show i + (bs.length + 1) = i + 1 + bs.length by omega] at h'
  rwa [show (k :: bs ++ rest).drop (bs.length + 1) = rest from List.drop_left] at h'

private theorem drop_append_rest {stream ys rest : List Nat} {i : Nat}
    (h : stream.drop i = ys ++ rest) : stream.drop (i + ys.length) = rest := by
  have h' := drop_of_drop h ys.length
  rwa [List.drop_left] at h'

theorem decodeLoop1_tokenSeq {x stream s : List Nat} {a b i n maxout fuel : Nat}
    (h : TokenSeq1 x a s b) (hne : s ≠ []) (hdrop : stream.drop i = s)
    (hn : i + s.length = n) (hmax : b ≤ maxout) (hfuel : s.length ≤ fuel) :
    decodeLoop1Aux stream n maxout fuel (byteAt stream i)
        { ip := i + 1, out := x.take a }
      = ⟨(x.take b).length, x.take b⟩ := by
  induction h generalizing i fuel with
  | nil => exact absurd rfl hne
  | literal h1 h32 hbs hend h ih =>
    rename_i a b bs rest
    have hlen : ((bs.length - 1) :: bs ++ rest).length
        = bs.length + rest.length + 1 := by simp
    rw [hlen] at hn hfuel
    cases fuel with
    | zero => omega
    | succ fuel =>
      have htok := token1_literal_take (stream := stream) (rest := rest) (a := a) (i := i)
        (n := n) (maxout := maxout)
        (byteAt_of_drop_cons hdrop) h1 h32 hbs hend
        (by simpa using drop_of_drop hdrop 1) (by omega)
        (by have := h.le; omega)
      by_cases hrest : rest = []
      · subst hrest
        rw [decodeLoop1Aux_stop htok (by show n < i + 1 + bs.length + 2; simp at hn; omega),
          h.eq_of_nil enc1_ge]
      · rw [decodeLoop1Aux_cont htok
          (by show i + 1 + bs.length + 2 ≤ n
              have := h.length_ge_of_ne enc1_ge hrest; omega)]
        exact ih (i := i + 1 + bs.length) (fuel := fuel) hrest (drop_literal_rest hdrop) (by omega) hmax (by omega)
  | matchToken hr hok hend hm h ih =>
    rename_i a r len b rest
    obtain ⟨hd, h1, h262⟩ := hok
    have hlen : (encode1 (a - r - 1) len ++ rest).length
        = (encode1 (a - r - 1) len).length + rest.length := List.length_append
    rw [hlen] at hn hfuel
    have hge := encode1_length_ge (a - r - 1) len
    cases fuel with
    | zero => omega
    | succ fuel =>
      have htok := token1_encode1_token (stream := stream) (rest := rest) (a := a) (i := i)
        (n := n) (maxout := maxout) (d := a - r - 1) (len := len) hd h1 h262
        (by omega) hend (fun j hj => by
          rw [show a - (a - r - 1 + 1) = r by omega]; exact hm j hj)
        hdrop (by omega) (by have := h.le; omega)
      by_cases hrest : rest = []
      · subst hrest
        rw [decodeLoop1Aux_stop htok
            (by show n < i + (encode1 (a - r - 1) len).length + 2; simp at hn; omega),
          h.eq_of_nil enc1_ge]
      · rw [decodeLoop1Aux_cont htok
          (by show i + (encode1 (a - r - 1) len).length + 2 ≤ n
              have := h.length_ge_of_ne enc1_ge hrest; omega)]
        exact ih (i := i + (encode1 (a - r - 1) len).length) (fuel := fuel) hrest
          (drop_append_rest hdrop) (by omega) hmax (by omega)

theorem decodeLoop2_tokenSeq_literal {x stream s bs : List Nat}
    {a b i n maxout fuel : Nat} (h : TokenSeq2 x a s b)
    (hx : x.length ≤ 4294967296) (hf1 : 1 ≤ bs.length)
    (hf32 : bs.length ≤ 32) (hfbs : bs = (x.drop b).take bs.length)
    (hfend : b + bs.length ≤ x.length)
    (hdrop : stream.drop i = s ++ (bs.length - 1) :: bs)
    (hn : i + s.length + 1 + bs.length = n) (hmax : b + bs.length ≤ maxout)
    (hfuel : s.length + 1 + bs.length ≤ fuel) :
    decodeLoop2Aux stream n maxout fuel (byteAt stream i)
        { ip := i + 1, out := x.take a }
      = ⟨(x.take (b + bs.length)).length, x.take (b + bs.length)⟩ := by
  induction h generalizing i fuel with
  | nil a =>
    cases fuel with
    | zero => simp at hfuel
    | succ fuel =>
      have htok := token2_literal_take (stream := stream) (rest := []) (a := a)
        (i := i) (n := n) (maxout := maxout) (byteAt_of_drop_cons hdrop) hf1 hf32
        hfbs hfend (by simpa using drop_of_drop hdrop 1) (by simp at hn; omega) hmax
      exact decodeLoop2Aux_stop htok (by show n ≤ i + 1 + bs.length; simp at hn; omega)
  | literal h1 h32 hbs hend h ih =>
    rename_i a b bs0 rest
    have hlen : ((bs0.length - 1) :: bs0 ++ rest).length
        = bs0.length + rest.length + 1 := by simp
    rw [hlen] at hn hfuel
    have hdrop' : stream.drop i
        = (bs0.length - 1) :: bs0 ++ (rest ++ (bs.length - 1) :: bs) := by
      simpa [List.append_assoc] using hdrop
    cases fuel with
    | zero => omega
    | succ fuel =>
      have htok := token2_literal_take (stream := stream)
        (rest := rest ++ (bs.length - 1) :: bs) (a := a) (i := i) (n := n)
        (maxout := maxout) (byteAt_of_drop_cons hdrop') h1 h32 hbs hend
        (by simpa using drop_of_drop hdrop' 1) (by omega)
        (by have := h.le; omega)
      rw [decodeLoop2Aux_cont htok (by show i + 1 + bs0.length < n; omega)]
      exact ih (i := i + 1 + bs0.length) (fuel := fuel) hfbs hfend
        (drop_literal_rest hdrop') (by omega) hmax (by omega)
  | matchToken hr hok hend hm h ih =>
    rename_i a r len b rest
    have hlen : (encode2 (a - r - 1) len ++ rest).length
        = (encode2 (a - r - 1) len).length + rest.length := List.length_append
    rw [hlen] at hn hfuel
    have hge := encode2_length_ge (a - r - 1) len
    have hdrop' : stream.drop i
        = encode2 (a - r - 1) len ++ (rest ++ (bs.length - 1) :: bs) := by
      rwa [List.append_assoc] at hdrop
    cases fuel with
    | zero => omega
    | succ fuel =>
      have htok := token2_encode2 (stream := stream)
        (rest := rest ++ (bs.length - 1) :: bs) (a := a) (i := i) (n := n)
        (maxout := maxout) (d := a - r - 1) (len := len) hok (by omega) (by omega) hend
        (fun j hj => by
          rw [show a - (a - r - 1 + 1) = r by omega]; exact hm j hj)
        hdrop' (by omega) (fun _ => by omega) (by have := h.le; omega)
      rw [decodeLoop2Aux_cont htok
        (by show i + (encode2 (a - r - 1) len).length < n; omega)]
      exact ih (i := i + (encode2 (a - r - 1) len).length) (fuel := fuel)
        hfbs hfend (drop_append_rest hdrop') (by omega) hmax (by omega)

private theorem exists_cons_lt {enc : Nat → Nat → List Nat}
    {ok : Nat → Nat → Prop} {x s : List Nat} {b : Nat}
    (h : TokenSeq enc ok x 0 s b) (hne : s ≠ []) :
    ∃ k ys, s = k :: ys ∧ k < 32 := by
  obtain ⟨bs, rest, hs, h1, h32, -⟩ := h.exists_literal_of_zero hne
  exact ⟨bs.length - 1, bs ++ rest, hs, by omega⟩

private theorem exists_cons_lt_literal {enc : Nat → Nat → List Nat}
    {ok : Nat → Nat → Prop} {x s bs : List Nat} {b : Nat}
    (h : TokenSeq enc ok x 0 s b) (h1 : 1 ≤ bs.length) (h32 : bs.length ≤ 32) :
    ∃ k ys, s ++ (bs.length - 1) :: bs = k :: ys ∧ k < 32 := by
  by_cases hs : s = []
  · subst hs; exact ⟨bs.length - 1, bs, rfl, by omega⟩
  · obtain ⟨k, ys, rfl, hk⟩ := exists_cons_lt h hs
    exact ⟨k, ys ++ (bs.length - 1) :: bs, rfl, hk⟩

theorem decompress1_of_tokenSeq {x enc : List Nat} {maxout : Nat}
    (h : TokenSeq1 x 0 enc x.length) (hx : 0 < x.length) (hmax : x.length ≤ maxout) :
    decompress1 enc maxout = ⟨x.length, x⟩ := by
  have hne : enc ≠ [] := fun he => by
    rw [he] at h; have := h.eq_of_nil enc1_ge; omega
  obtain ⟨k, ys, rfl, hk⟩ := exists_cons_lt h hne
  rw [decompress1_of_ne (by simp),
    show byteAt (k :: ys) 0 % 32 = byteAt (k :: ys) 0 from by
      show k % 32 = k; omega]
  have hloop := decodeLoop1_tokenSeq (i := 0) (n := (k :: ys).length)
    (fuel := (k :: ys).length + 1) (maxout := maxout) h (by simp) rfl (by omega)
    hmax (by omega)
  simpa using hloop

theorem decompress_of_tokenSeq1 {x enc : List Nat} {maxout : Nat}
    (h : TokenSeq1 x 0 enc x.length) (hx : 0 < x.length) (hmax : x.length ≤ maxout) :
    decompress enc maxout = ⟨x.length, x⟩ := by
  have hne : enc ≠ [] := fun he => by
    rw [he] at h; have := h.eq_of_nil enc1_ge; omega
  obtain ⟨k, ys, rfl, hk⟩ := exists_cons_lt h hne
  rw [decompress_level1 (by simp) (by show k / 32 = 0; omega)]
  exact decompress1_of_tokenSeq h hx hmax

theorem decompress2_of_tokenSeq_literal {x s bs : List Nat} {b maxout : Nat}
    (h : TokenSeq2 x 0 s b) (hx : x.length ≤ 4294967296)
    (hf1 : 1 ≤ bs.length) (hf32 : bs.length ≤ 32)
    (hfbs : bs = (x.drop b).take bs.length) (hcov : b + bs.length = x.length)
    (hmax : x.length ≤ maxout) :
    decompress2 (s ++ (bs.length - 1) :: bs) maxout = ⟨x.length, x⟩ := by
  obtain ⟨k, ys, henc, hk⟩ := exists_cons_lt_literal h hf1 hf32
  have hlen : (s ++ (bs.length - 1) :: bs).length = s.length + 1 + bs.length := by
    simp; omega
  rw [decompress2_of_ne (by rw [henc]; simp),
    show byteAt (s ++ (bs.length - 1) :: bs) 0 % 32
        = byteAt (s ++ (bs.length - 1) :: bs) 0 from by
      rw [henc]; show k % 32 = k; omega]
  have hloop := decodeLoop2_tokenSeq_literal (i := 0) (maxout := maxout)
    (n := (s ++ (bs.length - 1) :: bs).length)
    (fuel := (s ++ (bs.length - 1) :: bs).length + 1) h hx hf1 hf32 hfbs
    (by omega) rfl (by omega) (by omega) (by omega)
  rw [hcov] at hloop
  simpa using hloop

theorem decompress2_mark2_of_tokenSeq_literal {x s bs : List Nat} {b maxout : Nat}
    (h : TokenSeq2 x 0 s b) (hx : x.length ≤ 4294967296)
    (hf1 : 1 ≤ bs.length) (hf32 : bs.length ≤ 32)
    (hfbs : bs = (x.drop b).take bs.length) (hcov : b + bs.length = x.length)
    (hmax : x.length ≤ maxout) :
    decompress2 (mark2 (s ++ (bs.length - 1) :: bs)) maxout = ⟨x.length, x⟩ := by
  by_cases hs : s = []
  · subst hs
    have hb : b = 0 := (h.eq_of_nil enc2_ge).symm
    subst hb
    have hstream : mark2 ([] ++ (bs.length - 1) :: bs) = (bs.length - 1 + 32) :: bs := rfl
    rw [hstream, decompress2_of_ne (by simp),
      show byteAt ((bs.length - 1 + 32) :: bs) 0 % 32 = bs.length - 1 from by
        show (bs.length - 1 + 32) % 32 = bs.length - 1; omega]
    have htok := token2_literal_take (stream := (bs.length - 1 + 32) :: bs)
      (rest := []) (a := 0) (i := 0) (n := ((bs.length - 1 + 32) :: bs).length)
      (maxout := maxout) rfl hf1 hf32 hfbs (by omega) (by simp)
      (by simp; omega) (by omega)
    have hstop := decodeLoop2Aux_stop (f := ((bs.length - 1 + 32) :: bs).length) htok
      (by show ((bs.length - 1 + 32) :: bs).length ≤ 0 + 1 + bs.length; simp; omega)
    rw [hcov] at hstop
    simpa using hstop
  · obtain ⟨bs0, rest, hs', h1, h32, hbs0, hend0, hrest⟩ :=
      h.exists_literal_of_zero hs
    have hstream : mark2 (s ++ (bs.length - 1) :: bs)
        = (bs0.length - 1 + 32) :: (bs0 ++ (rest ++ (bs.length - 1) :: bs)) := by
      rw [hs']; simp [mark2, List.append_assoc]
    rw [hstream, decompress2_of_ne (by simp),
      show byteAt ((bs0.length - 1 + 32) :: (bs0 ++ (rest ++ (bs.length - 1) :: bs))) 0 % 32
          = bs0.length - 1 from by
        show (bs0.length - 1 + 32) % 32 = bs0.length - 1; omega]
    have hlen : ((bs0.length - 1 + 32)
          :: (bs0 ++ (rest ++ (bs.length - 1) :: bs))).length
        = bs0.length + rest.length + bs.length + 2 := by
      simp [List.length_append]; omega
    have htok := token2_literal_take
      (stream := (bs0.length - 1 + 32) :: (bs0 ++ (rest ++ (bs.length - 1) :: bs)))
      (rest := rest ++ (bs.length - 1) :: bs) (a := 0) (i := 0)
      (n := ((bs0.length - 1 + 32) :: (bs0 ++ (rest ++ (bs.length - 1) :: bs))).length)
      (maxout := maxout) rfl h1 h32 hbs0 (by omega) rfl (by omega)
      (by have := hrest.le; omega)
    have hcont := decodeLoop2Aux_cont
      (f := ((bs0.length - 1 + 32) :: (bs0 ++ (rest ++ (bs.length - 1) :: bs))).length)
      htok (by
        show 0 + 1 + bs0.length
          < ((bs0.length - 1 + 32) :: (bs0 ++ (rest ++ (bs.length - 1) :: bs))).length
        omega)
    have hloop := decodeLoop2_tokenSeq_literal (i := 0 + 1 + bs0.length)
      (maxout := maxout)
      (stream := (bs0.length - 1 + 32) :: (bs0 ++ (rest ++ (bs.length - 1) :: bs)))
      (n := ((bs0.length - 1 + 32) :: (bs0 ++ (rest ++ (bs.length - 1) :: bs))).length)
      (fuel := ((bs0.length - 1 + 32)
        :: (bs0 ++ (rest ++ (bs.length - 1) :: bs))).length)
      hrest hx hf1 hf32 hfbs (by omega) (drop_literal_rest rfl) (by omega)
      (by omega) (by omega)
    rw [hcov] at hloop
    simp only [List.take_zero, Nat.zero_add] at hcont
    rw [hcont]
    simpa using hloop

theorem decompress_mark2_of_tokenSeq_literal {x s bs : List Nat} {b maxout : Nat}
    (h : TokenSeq2 x 0 s b) (hx : x.length ≤ 4294967296)
    (hf1 : 1 ≤ bs.length) (hf32 : bs.length ≤ 32)
    (hfbs : bs = (x.drop b).take bs.length) (hcov : b + bs.length = x.length)
    (hmax : x.length ≤ maxout) :
    decompress (mark2 (s ++ (bs.length - 1) :: bs)) maxout = ⟨x.length, x⟩ := by
  obtain ⟨k, ys, henc, hk⟩ := exists_cons_lt_literal h hf1 hf32
  rw [henc]
  have hstream : mark2 (k :: ys) = (k + 32) :: ys := rfl
  rw [hstream, decompress_level2 (by simp) (by show (k + 32) / 32 = 1; omega),
    ← hstream, ← henc]
  exact decompress2_mark2_of_tokenSeq_literal h hx hf1 hf32 hfbs hcov hmax

end SafeCompCert.FastLZ.RefRoundTrip
