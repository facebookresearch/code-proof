import SafeCompCert.CsemDirect.FastLZ.Comp1Inv
namespace SafeCompCert.CsemDirect.FastLZ
open CompCert WP
open SafeCompCert.FastLZRef SafeCompCert.FastLZ.RefEncode
open SafeCompCert.FastLZ.RefComp SafeCompCert.FastLZ.RefStep1
open SafeCompCert.FastLZ.RefLoop1
open SafeCompCert.Testing.FastLZSrc (fn_fastlz1_compress)
set_option maxRecDepth 100000

private def c1ChunkIf : Statement := compHead (c1B 15)

private def c1FinalIf : Statement := compHead (c1B 16)

private def c1ChunkWhile : Statement :=
  match c1ChunkIf with | .Sifthenelse _ s _ => s | _ => .Sskip

private def c1ChunkTest : Expr :=
  match c1ChunkWhile with
  | .Swhile a _ => a
  | _ => .Eval (.Vint 0) SafeCompCert.Testing.FastLZSrc.T7

private def c1ChunkBody : Statement :=
  match c1ChunkWhile with | .Swhile _ b => b | _ => .Sskip

private def c1ShortStmt : Statement :=
  match c1FinalIf with | .Sifthenelse _ s _ => s | _ => .Sskip

private def c1LongStmt : Statement :=
  match c1FinalIf with | .Sifthenelse _ _ s => s | _ => .Sskip

private theorem c1B15_eq : c1B 15 = .Ssequence c1ChunkIf (c1B 16) := rfl
private theorem c1B16_eq : c1B 16 = .Ssequence c1FinalIf (c1B 17) := rfl
private theorem c1ChunkWhile_eq :
    c1ChunkWhile = .Swhile c1ChunkTest c1ChunkBody := rfl

private structure C1EncAt (ge : CGenv) (e : CEnv) (m₀ : Mem) (x : CompX)
    (t : Htab) (ip d : Nat) (anchor : Option Val) (w : List Nat)
    (F L : Nat) (m : Mem) : Prop where
  bufs : CompMem x m₀ w t m
  loc : Loc ge fn_fastlz1_compress e m₀ (compFp x F) m
    (c1Vs x ip (x.input.length - 2) w.length none (compU 0) none (compU d)
      none none none (compU L) anchor none)

private theorem c1Enc_u8v_of {z : Int} {n : Nat} (h : z = (n : Int)) :
    Val.Vint (Wrd.repr 32 z) = u8v n := by rw [h]; rfl

private theorem c1Enc_loc_fp {ge : CGenv} {e : CEnv} {m₀ m : Mem} {x : CompX}
    {F G : Nat} {vs : List (Option Val)}
    (hL : Loc ge fn_fastlz1_compress e m₀ (compFp x F) m vs) (h : F = G) :
    Loc ge fn_fastlz1_compress e m₀ (compFp x G) m vs := h ▸ hL

private theorem c1Enc_store_at {m m' : Mem} {b : Block} {o o' : Int} {v : Val}
    (hs : Mem.store .Mint8unsigned m b o v = some m') (h : o = o') :
    Mem.store .Mint8unsigned m b o' v = some m' := h ▸ hs

set_option hygiene false in
macro "c1_enc_byte" b:term : tactic => `(tactic|
  (csp_store
   rw [unsigned_ptrAt (by omega)]
   exact writableBytes_access hB.wr (by omega)
   intro m hs
   csp_int at hs
   rw [unsigned_ptrAt (by omega), c1Enc_u8v_of (n := $b) (by omega)] at hs
   have hL := comp_loc_store_byte P hL (by omega) hs
   have hB := hB.store_byte P (b := $b) (by omega)
     (by (try simp only [List.length_append, List.length_cons,
       List.length_nil]) <;> omega)
     (c1Enc_store_at hs (by (try simp only [List.length_append,
       List.length_cons, List.length_nil]) <;> omega))
   csp_steps
   csp_incr'
   intro m hL hs
   have hB := hB.store_local P (by decide) hs))

private theorem c1_chunk_body {c : Ctx} {Q : Trace → Val → Mem → Prop}
    {N : Nat} {e : CEnv} {m₀ : Mem} {args : List Val} {x : CompX}
    (P : CompFixed m₀ args x)
    {w : List Nat} {t : Htab} {F d L ip : Nat} {anchor : Option Val}
    {m : Mem} {k : Cont}
    (hd : d < 8191) (h262 : 262 < L) (hF : w.length ≤ F ∧ F ≤ w.length + 1)
    (hcap : w.length + (encode1 d L).length ≤ x.cap)
    (h : C1EncAt c.ge e m₀ x t ip d anchor w F L m)
    (hexit : ∀ m, C1EncAt c.ge e m₀ x t ip d anchor
        (w ++ [224 + d / 256, 253, d % 256]) (w.length + 3) (L - 262) m →
      WpA c Q N E0 (.State fn_fastlz1_compress .Sskip k e m)) :
    WpA c Q N E0 (.State fn_fastlz1_compress c1ChunkBody k e m) := by
  have hbi := P.bi_lt; have hbo := P.bo_lt; have hbopos := P.bo_pos
  obtain ⟨hB, hL⟩ := h
  have hnwO := P.hp.nowrap_out
  have hcap3 : w.length + 3 ≤ x.cap := by
    have h1 := encode1_length_chunk (d := d) h262
    have h2 := encode1_length_ge d (L - 262)
    omega
  intro j hj
  unfold c1ChunkBody c1ChunkWhile c1ChunkIf c1B c1LoopBody c1WhileStmt c1M
    comp1Main comp1Rest
  c1_expose
  csp_steps
  c1_enc_byte (224 + d / 256)
  csp_steps
  c1_enc_byte 253
  csp_steps
  c1_enc_byte (d % 256)
  csp_steps
  csp_assignop'
  csp_int
  intro m hL hs
  have hB := hB.store_local P (by decide) hs
  c1_vs at hL
  csp_steps
  rw [show ((L : Int) - 262) = (((L - 262 : Nat)) : Int) by omega] at hL
  rw [show w.length + 1 + 1 + 1 = (w ++ [224 + d / 256, 253, d % 256]).length
    by simp] at hL
  have hL := c1Enc_loc_fp hL (G := w.length + 3) (by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  exact hexit m ⟨by simpa [List.append_assoc] using hB, hL⟩ j hj

private abbrev C1EncExit (c : Ctx) (Q : Trace → Val → Mem → Prop) (N : Nat)
    (e : CEnv) (m₀ : Mem) (x : CompX) (t : Htab) (ip d L : Nat)
    (w : List Nat) (k : Cont) : Prop :=
  ∀ m, CompMem x m₀ (w ++ encode1 d L) t m →
    Loc c.ge fn_fastlz1_compress e m₀ (compFp x (w ++ encode1 d L).length) m
      (c1Vs x ip (x.input.length - 2) (w ++ encode1 d L).length none
        (compU 0) none none none none none none none none) →
    WpA c Q N E0 (.State fn_fastlz1_compress .Sskip k e m)

private theorem c1_short {c : Ctx} {Q : Trace → Val → Mem → Prop}
    {N : Nat} {e : CEnv} {m₀ : Mem} {args : List Val} {x : CompX}
    (P : CompFixed m₀ args x)
    {w : List Nat} {t : Htab} {F d L ip : Nat} {anchor : Option Val}
    {m : Mem} {k : Cont}
    (hd : d < 8191) (h7 : L < 7) (hF : w.length ≤ F ∧ F ≤ w.length + 1)
    (hcap : w.length + (encode1 d L).length ≤ x.cap)
    (h : C1EncAt c.ge e m₀ x t ip d anchor w F L m)
    (hexit : C1EncExit c Q N e m₀ x t ip d L w k) :
    WpA c Q N E0 (.State fn_fastlz1_compress c1ShortStmt k e m) := by
  have hbi := P.bi_lt; have hbo := P.bo_lt; have hbopos := P.bo_pos
  obtain ⟨hB, hL⟩ := h
  have hnwO := P.hp.nowrap_out
  have hcap2 : w.length + 2 ≤ x.cap := by
    have h2 := encode1_length_ge d L
    omega
  have hlen2 : (w ++ encode1 d L).length = w.length + 2 := by
    rw [encode1_short h7]; simp
  intro j hj
  unfold c1ShortStmt c1FinalIf c1B c1LoopBody c1WhileStmt c1M comp1Main
    comp1Rest
  c1_expose
  csp_steps
  c1_enc_byte (L * 32 + d / 256)
  csp_steps
  c1_enc_byte (d % 256)
  c1_vs at hL
  csp_steps
  rw [show w.length + 1 + 1 = (w ++ encode1 d L).length by omega] at hL
  have hL := c1Enc_loc_fp hL (G := (w ++ encode1 d L).length) (by omega)
  refine hexit m ?_ (comp_loc_forget hL) j hj
  rw [encode1_short h7]
  simpa [List.append_assoc] using hB

private theorem c1_long {c : Ctx} {Q : Trace → Val → Mem → Prop}
    {N : Nat} {e : CEnv} {m₀ : Mem} {args : List Val} {x : CompX}
    (P : CompFixed m₀ args x)
    {w : List Nat} {t : Htab} {F d L ip : Nat} {anchor : Option Val}
    {m : Mem} {k : Cont}
    (hd : d < 8191) (h7 : 7 ≤ L) (h262 : L ≤ 262)
    (hF : w.length ≤ F ∧ F ≤ w.length + 1)
    (hcap : w.length + (encode1 d L).length ≤ x.cap)
    (h : C1EncAt c.ge e m₀ x t ip d anchor w F L m)
    (hexit : C1EncExit c Q N e m₀ x t ip d L w k) :
    WpA c Q N E0 (.State fn_fastlz1_compress c1LongStmt k e m) := by
  have hbi := P.bi_lt; have hbo := P.bo_lt; have hbopos := P.bo_pos
  obtain ⟨hB, hL⟩ := h
  have hnwO := P.hp.nowrap_out
  have hlen3 : (w ++ encode1 d L).length = w.length + 3 := by
    rw [encode1_long h7 h262]; simp
  have hcap3 : w.length + 3 ≤ x.cap := by
    have h3 := encode1_length_long (d := d) h7 h262
    omega
  intro j hj
  unfold c1LongStmt c1FinalIf c1B c1LoopBody c1WhileStmt c1M comp1Main
    comp1Rest
  c1_expose
  csp_steps
  c1_enc_byte (224 + d / 256)
  csp_steps
  c1_enc_byte (L - 7)
  csp_steps
  c1_enc_byte (d % 256)
  c1_vs at hL
  csp_steps
  rw [show w.length + 1 + 1 + 1 = (w ++ encode1 d L).length by omega] at hL
  have hL := c1Enc_loc_fp hL (G := (w ++ encode1 d L).length) (by omega)
  refine hexit m ?_ (comp_loc_forget hL) j hj
  rw [encode1_long h7 h262]
  simpa [List.append_assoc] using hB

private theorem c1_final {c : Ctx} {Q : Trace → Val → Mem → Prop}
    {N : Nat} {e : CEnv} {m₀ : Mem} {args : List Val} {x : CompX}
    (P : CompFixed m₀ args x)
    {w : List Nat} {t : Htab} {F d L ip : Nat} {anchor : Option Val}
    {m : Mem} {k : Cont}
    (hd : d < 8191) (h262 : L ≤ 262)
    (hF : w.length ≤ F ∧ F ≤ w.length + 1)
    (hcap : w.length + (encode1 d L).length ≤ x.cap)
    (h : C1EncAt c.ge e m₀ x t ip d anchor w F L m)
    (hexit : C1EncExit c Q N e m₀ x t ip d L w k) :
    WpA c Q N E0 (.State fn_fastlz1_compress c1FinalIf k e m) := by
  have hL := h.loc
  have htest := semLt_u32_7 (ce := c.ge.genvCenv) (m := m) (a := noattr)
    (a' := noattr) (k := L) (by omega)
  intro j hj
  unfold c1FinalIf c1B c1LoopBody c1WhileStmt c1M comp1Main comp1Rest
  c1_expose
  csp_steps
  csp_simple
  csp_int
  csp_steps
  · intro hb
    simp only [decide_eq_true_eq] at hb
    exact c1_short P hd (by omega) hF hcap h hexit j hj
  · intro hb
    simp only [decide_eq_false_iff_not] at hb
    exact c1_long P hd (by omega) h262 hF hcap h hexit j hj

private structure C1ChunkInv (ge : CGenv) (e : CEnv) (m₀ : Mem) (x : CompX)
    (t : Htab) (ip d : Nat) (anchor : Option Val) (w₀ : List Nat) (L₀ : Nat)
    (w : List Nat) (F L : Nat) (m : Mem) : Prop where
  h1 : 1 ≤ L
  hle : L ≤ x.input.length
  hF : w.length ≤ F ∧ F ≤ w.length + 1
  hcap : w.length + (encode1 d L).length ≤ x.cap
  heq : w ++ encode1 d L = w₀ ++ encode1 d L₀
  st : C1EncAt ge e m₀ x t ip d anchor w F L m

private theorem c1_chunk_loop {c : Ctx} {Q : Trace → Val → Mem → Prop}
    {N : Nat} {e : CEnv} {m₀ : Mem} {args : List Val} {x : CompX}
    (P : CompFixed m₀ args x)
    {w₀ : List Nat} {t : Htab} {F d L₀ ip : Nat} {anchor : Option Val}
    {m : Mem} {k : Cont}
    (hd : d < 8191)
    (h : C1ChunkInv c.ge e m₀ x t ip d anchor w₀ L₀ w₀ F L₀ m)
    (hexit : ∀ (w : List Nat) (F L : Nat) (m : Mem),
      C1ChunkInv c.ge e m₀ x t ip d anchor w₀ L₀ w F L m → L ≤ 262 →
      WpA c Q N E0 (.State fn_fastlz1_compress .Sskip k e m)) :
    WpA c Q N E0 (.State fn_fastlz1_compress c1ChunkWhile k e m) := by
  refine wpA_loop (Inv := fun tr m => tr = E0 ∧ ∃ (w : List Nat) (F L : Nat),
      C1ChunkInv c.ge e m₀ x t ip d anchor w₀ L₀ w F L m)
    (mkS := fun m => .State fn_fastlz1_compress c1ChunkWhile k e m) ?_ E0 m
    ⟨rfl, w₀, F, L₀, h⟩
  intro n hn ih tr m hI
  obtain ⟨rfl, w, F, L, hI⟩ := hI
  have hL := hI.st.loc
  have hlen := P.hp.len_le_int
  have hle := hI.hle
  rw [c1ChunkWhile_eq]
  refine wpA_det_later det_while ?_
  intro j hj
  unfold c1ChunkTest c1ChunkWhile c1ChunkIf c1B c1LoopBody c1WhileStmt c1M
    comp1Main comp1Rest
  c1_expose
  csp_simple
  csp_int
  csp_steps
  · intro hb
    simp only [decide_eq_true_eq] at hb
    have h262 : 262 < L := by omega
    refine c1_chunk_body P hd h262 hI.hF hI.hcap hI.st ?_ j hj
    intro m hAt j' hj'
    csp_steps
    refine ih E0 m ⟨rfl, w ++ [224 + d / 256, 253, d % 256], w.length + 3,
      L - 262, ⟨by omega, by omega, by simp, ?_, ?_, hAt⟩⟩ j' hj'
    · have h1 := encode1_length_chunk (d := d) h262
      have h2 := hI.hcap
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · rw [← hI.heq, encode1_chunk h262, List.append_assoc]
  · intro hb
    simp only [decide_eq_false_iff_not] at hb
    exact hexit w F L m hI (by omega) j (by omega)

private theorem c1_chunk_if {c : Ctx} {Q : Trace → Val → Mem → Prop}
    {N : Nat} {e : CEnv} {m₀ : Mem} {args : List Val} {x : CompX}
    (P : CompFixed m₀ args x)
    {w₀ : List Nat} {t : Htab} {F d L₀ ip : Nat} {anchor : Option Val}
    {m : Mem} {k : Cont}
    (hd : d < 8191)
    (h : C1ChunkInv c.ge e m₀ x t ip d anchor w₀ L₀ w₀ F L₀ m)
    (hexit : ∀ (w : List Nat) (F L : Nat) (m : Mem),
      C1ChunkInv c.ge e m₀ x t ip d anchor w₀ L₀ w F L m → L ≤ 262 →
      WpA c Q N E0 (.State fn_fastlz1_compress .Sskip k e m)) :
    WpA c Q N E0 (.State fn_fastlz1_compress c1ChunkIf k e m) := by
  have hL := h.st.loc
  have hlen := P.hp.len_le_int
  have hle := h.hle
  intro j hj
  unfold c1ChunkIf c1B c1LoopBody c1WhileStmt c1M comp1Main comp1Rest
  c1_expose
  csp_steps
  csp_simple
  csp_int
  csp_steps
  · intro _
    exact c1_chunk_loop P hd h hexit j hj
  · intro hb
    simp only [decide_eq_false_iff_not] at hb
    exact hexit w₀ F L₀ m h (by omega) j hj

theorem c1_encode {c : Ctx} {Q : Trace → Val → Mem → Prop} {N : Nat}
    {e : CEnv} {m₀ : Mem} {args : List Val} {x : CompX}
    (P : CompFixed m₀ args x)
    {w : List Nat} {t : Htab} {F d L ip : Nat} {anchor : Option Val}
    {m : Mem} {k : Cont}
    (hd : d < 8191) (hL1 : 1 ≤ L) (hLle : L ≤ x.input.length)
    (hF : w.length ≤ F ∧ F ≤ w.length + 1)
    (hcap : w.length + (encode1 d L).length ≤ x.cap)
    (hB : CompMem x m₀ w t m)
    (hL : Loc c.ge fn_fastlz1_compress e m₀ (compFp x F) m
      (c1Vs x ip (x.input.length - 2) w.length none (compU 0) none (compU d)
        none none none (compU L) anchor none))
    (hexit : ∀ m, CompMem x m₀ (w ++ encode1 d L) t m →
      Loc c.ge fn_fastlz1_compress e m₀ (compFp x (w ++ encode1 d L).length) m
        (c1Vs x ip (x.input.length - 2) (w ++ encode1 d L).length none
          (compU 0) none none none none none none none none) →
      WpA c Q N E0 (.State fn_fastlz1_compress (c1B 17) k e m)) :
    WpA c Q N E0 (.State fn_fastlz1_compress (c1B 15) k e m) := by
  rw [c1B15_eq]
  refine wpA_det det_seq ?_
  refine c1_chunk_if P hd ⟨hL1, hLle, hF, hcap, rfl, ⟨hB, hL⟩⟩ ?_
  intro w' F' L' m hI h262
  refine wpA_det det_skip_seq ?_
  rw [c1B16_eq]
  refine wpA_det det_seq ?_
  refine c1_final P hd h262 hI.hF hI.hcap hI.st ?_
  intro m hB hL
  rw [hI.heq] at hB hL
  exact wpA_det det_skip_seq (hexit m hB hL)

end SafeCompCert.CsemDirect.FastLZ
