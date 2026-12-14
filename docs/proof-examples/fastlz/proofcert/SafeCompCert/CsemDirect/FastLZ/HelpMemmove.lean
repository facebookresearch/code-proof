import SafeCompCert.CsemDirect.FastLZ.HelpCommon

namespace SafeCompCert.CsemDirect.FastLZ
open CompCert WP SafeCompCert.Testing.FastLZSrc SafeCompCert.FastLZRef
  SafeCompCert.FastLZDec
set_option maxRecDepth 100000

private def copyStmt : Statement :=
  .Ssequence
    (.Sdo (.Eassign (.Ederef (.Evalof (.Evar 24494989 T15) T15) T14)
      (.Evalof (.Ederef (.Evalof (.Evar 313052 T15) T15) T14) T14) T14))
    (.Ssequence (.Sdo (.Epostincr .Incr (.Evar 24494989 T15) T15))
      (.Sdo (.Epostincr .Incr (.Evar 313052 T15) T15)))

private structure MatchState (c : WP.Ctx) (e : CEnv) (m₀ : Mem) (b : Block) (o : Ptrofs)
    (out : List Nat) (src cap j : Nat) (vc : Val) (mi : Mem) : Prop where
  loc : Loc c.ge fn_fastlz_memmove e m₀
    (locRange b (o.unsigned + out.length) (o.unsigned + out.length + j)) mi
    [some (ptrAt b o (out.length + j)), some (ptrAt b o (src + j)), some vc]
  out_in : NBytesIn mi b o.unsigned (copyMatch out src j)
  wr : WP.WritableBytes mi b o.unsigned cap
  pk : PermsKeptAll m₀ mi

private theorem copy_step {c : WP.Ctx} {Q : Trace → Val → Mem → Prop} {n : Nat} {k : Cont}
    {e : CEnv} {m₀ mi : Mem} {b : Block} {o : Ptrofs} {out : List Nat}
    {src cap j : Nat} {vc : Val}
    (hsrc : src < out.length) (hj : out.length + j < cap)
    (hnw : o.unsigned + cap ≤ Ptrofs.maxUnsigned) (hpos : 1 ≤ b) (hb : b < m₀.nextblock)
    (h : MatchState c e m₀ b o out src cap j vc mi)
    (hk : ∀ m', MatchState c e m₀ b o out src cap (j + 1) vc m' →
      Wp c Q n E0 (.State fn_fastlz_memmove .Sskip k e m')) :
    Wp c Q n E0 (.State fn_fastlz_memmove copyStmt k e mi) := by
  obtain ⟨hL, hOut, hWr, hpk⟩ := h
  have hbyte : byteAt (copyMatch out src j) (src + j) < 256 :=
    byteAt_lt_256 hOut.bytes _
  have hload : Mem.loadv .Mint8unsigned mi (ptrAt b o (src + j)) =
      some (u8v (byteAt (copyMatch out src j) (src + j))) := by
    have h1 := hOut.load_copyMatch hsrc
    show Mem.load .Mint8unsigned mi b (o.add (Ptrofs.repr ((src + j : Nat) : Int))).unsigned = _
    rw [unsigned_ptrAt (by omega)]
    exact h1
  unfold copyStmt
  csp_steps
  csp_store
  · rw [unsigned_ptrAt (by omega)]
    exact writableBytes_access hWr hj
  · intro m₁ hs
    rw [unsigned_ptrAt (by omega)] at hs
    csp_int at hs
    have hOut₁ := hOut.store_copyMatch_step hpos hs
    have hWr₁ := writableBytes_store hWr hs
    have eoff : o.unsigned + ((out.length + j : Nat) : Int) =
        o.unsigned + out.length + j := by push_cast; omega
    rw [eoff] at hs
    have hL₁ := loc_store_byte_range hL (by omega) hs hpos hb
    csp_steps
    csp_incr'
    intro m₂ hL₂ hs₂
    rw [show idx fn_fastlz_memmove 24494989 = 0 from by decide] at hL₂ hs₂
    have hOut₂ := hOut₁.store_local hs₂ hb
    have hWr₂ := writableBytes_store hWr₁ hs₂
    csp_steps
    csp_incr'
    intro m₃ hL₃ hs₃
    rw [show idx fn_fastlz_memmove 313052 = 1 from by decide] at hL₃ hs₃
    have hOut₃ := hOut₂.store_local hs₃ hb
    have hWr₃ := writableBytes_store hWr₂ hs₃
    csp_steps
    refine hk m₃ ⟨?_, hOut₃, hWr₃, pk_store (pk_store (pk_store hpk hs) hs₂) hs₃⟩
    have ehi : o.unsigned + out.length + ((j + 1 : Nat) : Int) =
        o.unsigned + out.length + j + 1 := by push_cast; omega
    rw [ehi]
    exact hL₃

private theorem copy_step_seq {c : WP.Ctx} {Q : Trace → Val → Mem → Prop} {n : Nat} {k : Cont}
    {e : CEnv} {m₀ mi : Mem} {b : Block} {o : Ptrofs} {out : List Nat}
    {src cap j : Nat} {vc : Val} {s : Statement}
    (hsrc : src < out.length) (hj : out.length + j < cap)
    (hnw : o.unsigned + cap ≤ Ptrofs.maxUnsigned) (hpos : 1 ≤ b) (hb : b < m₀.nextblock)
    (h : MatchState c e m₀ b o out src cap j vc mi)
    (hk : ∀ m', MatchState c e m₀ b o out src cap (j + 1) vc m' →
      Wp c Q n E0 (.State fn_fastlz_memmove s k e m')) :
    Wp c Q n E0 (.State fn_fastlz_memmove (.Ssequence copyStmt s) k e mi) :=
  wp_det det_seq (copy_step hsrc hj hnw hpos hb h fun m' h' => wp_det det_skip_seq (hk m' h'))

private def loopStmt : Statement :=
  .Sdowhile (.Eassignop .Osub (.Evar 1566434828 T2)
    (.Eval (.Vint (Wrd.repr 32 1)) T7) T2 T2) copyStmt

private def switchStmt : Statement :=
  .Sswitch (.Evalof (.Evar 1566434828 T2) T2)
    (.LScons none (.Ssequence loopStmt .Sbreak)
      (.LScons (some 3) copyStmt
        (.LScons (some 2) copyStmt
          (.LScons (some 1) copyStmt
            (.LScons (some 0) .Sbreak .LSnil)))))

private theorem loop_copy {c : WP.Ctx} {Q : Trace → Val → Mem → Prop} {n : Nat} {k : Cont}
    {e : CEnv} {m₀ mi : Mem} {b : Block} {o : Ptrofs} {out : List Nat}
    {src cap count : Nat}
    (hsrc : src < out.length) (hcount : 1 ≤ count) (hlt : count < 4294967296)
    (hfit : out.length + count ≤ cap) (hnw : o.unsigned + cap ≤ Ptrofs.maxUnsigned)
    (hpos : 1 ≤ b) (hb : b < m₀.nextblock)
    (h : MatchState c e m₀ b o out src cap 0 (.Vint (Wrd.repr 32 count)) mi)
    (hk : ∀ N m' vc, MatchState c e m₀ b o out src cap count vc m' →
      Wp c Q N E0 (.State fn_fastlz_memmove .Sskip k e m')) :
    Wp c Q n E0 (.State fn_fastlz_memmove loopStmt k e mi) := by
  refine wp_loop (m₀ := mi) (Inv := fun t mi => t = E0 ∧ ∃ j, j < count ∧
      MatchState c e m₀ b o out src cap j (.Vint (Wrd.repr 32 ((count : Int) - j))) mi)
    ?_ ⟨rfl, 0, by omega, by simpa using h⟩
  rintro N ih t mi ⟨rfl, j, hj, hst⟩
  unfold loopStmt
  apply wp_det_later det_dowhile
  refine copy_step hsrc (by omega) hnw hpos hb hst fun m₁ hst₁ => ?_
  obtain ⟨hL₁, hOut₁, hWr₁, hpk₁⟩ := hst₁
  csp_steps
  have hjlt : count - j < 4294967296 := by omega
  have hjpos : 1 ≤ count - j := by omega
  csp_assignop'
  intro m₂ hL₂ hs₂
  rw [show idx fn_fastlz_memmove 1566434828 = 2 from by decide] at hL₂ hs₂
  have hst₂ : MatchState c e m₀ b o out src cap (j + 1)
      (.Vint (Wrd.repr 32 ((count : Int) - j - 1))) m₂ :=
    ⟨hL₂, hOut₁.store_local hs₂ hb, writableBytes_store hWr₁ hs₂, pk_store hpk₁ hs₂⟩
  apply wp_val_dowhile (boolVal_int _ _ _ ⟨by omega, by omega⟩)
  · intro htrue
    simp only [decide_eq_true_eq] at htrue
    refine ih E0 m₂ ⟨rfl, j + 1, by omega, ?_⟩
    have e : (count : Int) - ((j + 1 : Nat) : Int) = (count : Int) - j - 1 := by
      push_cast; omega
    rw [e]
    exact hst₂
  · intro hfalse
    simp only [decide_eq_false_iff_not, ne_eq, Decidable.not_not] at hfalse
    have e : j + 1 = count := by omega
    rw [e] at hst₂
    exact hk N m₂ _ hst₂

private theorem switch_copy {c : WP.Ctx} {Q : Trace → Val → Mem → Prop} {n : Nat} {k : Cont}
    {e : CEnv} {m₀ mi : Mem} {b : Block} {o : Ptrofs} {out : List Nat}
    {src cap count : Nat}
    (hsrc : src < out.length) (hlt : count < 4294967296)
    (hfit : out.length + count ≤ cap) (hnw : o.unsigned + cap ≤ Ptrofs.maxUnsigned)
    (hpos : 1 ≤ b) (hb : b < m₀.nextblock)
    (h : MatchState c e m₀ b o out src cap 0 (.Vint (Wrd.repr 32 count)) mi)
    (hk : ∀ N m' vc, MatchState c e m₀ b o out src cap count vc m' →
      Wp c Q N E0 (.State fn_fastlz_memmove .Sskip k e m')) :
    Wp c Q n E0 (.State fn_fastlz_memmove switchStmt k e mi) := by
  have hL := h.loc
  unfold switchStmt
  csp_steps
  csp_simple
  apply wp_val_switch (z := (count : Int)) (by
    show some (Wrd.unsigned (Wrd.repr 32 (count : Int))) = some (count : Int)
    rw [unsigned_repr ⟨by omega, by omega⟩])
  by_cases h0 : count = 0
  · subst h0
    show Wp c Q n E0 (.State fn_fastlz_memmove
      (.Ssequence .Sbreak .Sskip) (.Kswitch2 k) e mi)
    csp_steps
    exact hk n mi _ h
  by_cases h1 : count = 1
  · subst h1
    show Wp c Q n E0 (.State fn_fastlz_memmove
      (.Ssequence copyStmt (.Ssequence .Sbreak .Sskip)) (.Kswitch2 k) e mi)
    refine copy_step_seq hsrc (by omega) hnw hpos hb h fun m₁ hst₁ => ?_
    csp_steps
    exact hk n m₁ _ hst₁
  by_cases h2 : count = 2
  · subst h2
    show Wp c Q n E0 (.State fn_fastlz_memmove
      (.Ssequence copyStmt (.Ssequence copyStmt (.Ssequence .Sbreak .Sskip)))
      (.Kswitch2 k) e mi)
    refine copy_step_seq hsrc (by omega) hnw hpos hb h fun m₁ hst₁ => ?_
    refine copy_step_seq hsrc (by omega) hnw hpos hb hst₁ fun m₂ hst₂ => ?_
    csp_steps
    exact hk n m₂ _ hst₂
  by_cases h3 : count = 3
  · subst h3
    show Wp c Q n E0 (.State fn_fastlz_memmove
      (.Ssequence copyStmt (.Ssequence copyStmt
        (.Ssequence copyStmt (.Ssequence .Sbreak .Sskip)))) (.Kswitch2 k) e mi)
    refine copy_step_seq hsrc (by omega) hnw hpos hb h fun m₁ hst₁ => ?_
    refine copy_step_seq hsrc (by omega) hnw hpos hb hst₁ fun m₂ hst₂ => ?_
    refine copy_step_seq hsrc (by omega) hnw hpos hb hst₂ fun m₃ hst₃ => ?_
    csp_steps
    exact hk n m₃ _ hst₃
  have h4 : 4 ≤ count := by omega
  have hsel : seqOfLabeledStatement (selectSwitch (count : Int)
      (.LScons none (.Ssequence loopStmt .Sbreak)
        (.LScons (some 3) copyStmt
          (.LScons (some 2) copyStmt
            (.LScons (some 1) copyStmt (.LScons (some 0) .Sbreak .LSnil)))))) =
      .Ssequence (.Ssequence loopStmt .Sbreak)
        (.Ssequence copyStmt (.Ssequence copyStmt
          (.Ssequence copyStmt (.Ssequence .Sbreak .Sskip)))) := by
    simp [selectSwitch, selectSwitchCase, selectSwitchDefault, seqOfLabeledStatement,
      show ¬ (3 : Int) = count by omega, show ¬ (2 : Int) = count by omega,
      show ¬ (1 : Int) = count by omega, show ¬ (0 : Int) = count by omega]
  rw [hsel]
  apply wp_det det_seq
  apply wp_det det_seq
  refine loop_copy hsrc (by omega) hlt hfit hnw hpos hb h fun N m₁ vc hst₁ => ?_
  csp_steps
  exact hk N m₁ vc hst₁

theorem fastlz_memmove_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hHas : Libc.LibcMayHas S)
    {q : CsyntaxProgram} (hq : LocalStore.checkProgram q = true)
    (h_mmov : AnyClient.LibCallee q "memmove" fdC_memmove) :
    ∀ m args x, memmoveSpec.Pre m args x → WP.Flat (globalenvC q) fdC_fastlz_memmove m args →
      ∀ n, WP.Wp (AnyClient.Ctx.ofClient S hS q hq) (memmoveSpec.Post x args m) n E0
        (.Callstate fdC_fastlz_memmove args .Kstop m) := by
  obtain ⟨b_mv, hsym_mv, hptr_mv⟩ := h_mmov
  rw [name_memmove] at hsym_mv
  have hfun_mv := AnyClient.findFunct_of_ptr hptr_mv
  rintro m args ⟨b, o, out, src, count, cap⟩
    ⟨rfl, hout, hwr, hsrc, hlt, hfit, hnw⟩ hflat n
  dsimp only [] at hout hwr hsrc hlt hfit hnw hflat ⊢
  have hb : b < m.nextblock := writable_lt_next hwr hflat.1 (by omega)
  have hposb : 1 ≤ b := writable_pos hwr hflat.1 (by omega)
  unfold fdC_fastlz_memmove
  refine AnyClient.wp_entry_loc_client (f := fn_fastlz_memmove) entry0_fastlz_memmove
    frame0_fastlz_memmove (ceAgree_of_declTags_nil declTags_fastlz_memmove) rfl hflat.1
    fun e m₂ hL => ?_
  have hL₀ : Loc (AnyClient.Ctx.ofClient S hS q hq).ge fn_fastlz_memmove e m
      (fun _ _ => False) m₂
      [some (ptrAt b o out.length), some (ptrAt b o src),
        some (.Vint (Wrd.repr 32 count))] := hL
  clear hL
  have hout₂ := hout.loc hL₀ hb (fun _ _ _ h => h)
  have hwr₂ := writable_loc hwr hL₀ hb (fun _ _ _ h => h)
  have finish : ∀ (N : Nat) (mi : Mem) (vs : List (Option Val)),
      Loc (AnyClient.Ctx.ofClient S hS q hq).ge fn_fastlz_memmove e m
          (locRange b (o.unsigned + out.length) (o.unsigned + out.length + count)) mi vs →
        NBytesIn mi b o.unsigned (copyMatch out src count) →
        WP.WritableBytes mi b o.unsigned cap → PermsKeptAll m mi →
        Wp (AnyClient.Ctx.ofClient S hS q hq)
          (memmoveSpec.Post { b := b, o := o, out := out, src := src, count := count, cap := cap }
            [ptrAt b o out.length, ptrAt b o src, .Vint (Wrd.repr 32 count)] m)
          N E0 (.State fn_fastlz_memmove .Sskip .Kstop e mi) := by
    intro N mi vs hL' hOut' hWr' hpk'
    refine wp_skip_ret_loc hL' fun m' hu hu' => ?_
    exact ⟨rfl, rfl, hOut'.unchanged_entry hu' (validBlock_of_loc hL' hb) hb,
      writable_unchanged_entry hWr' hu' (validBlock_of_loc hL' hb) hb, ⟨hu⟩,
      pk_ret hpk' hu'⟩
  have hst : MatchState (AnyClient.Ctx.ofClient S hS q hq) e m b o out src cap 0
      (.Vint (Wrd.repr 32 count)) m₂ :=
    ⟨hL₀.mono (fun _ _ h => h.elim), by simpa [copyMatch_zero] using hout₂, hwr₂,
      pk_of_loc_false hL₀⟩
  have hwdest : Mem.weakValidPointer m₂ b (o.unsigned + out.length) = true :=
    writable_weakValid hwr₂ (by omega) (by omega)
  have hwsrc : Mem.weakValidPointer m₂ b (o.unsigned + ((src + count : Nat) : Int)) = true :=
    writable_weakValid hwr₂ (by omega) (by omega)
  have hadd : semBinaryOperation (AnyClient.Ctx.ofClient S hS q hq).ge.genvCenv .Oadd
        (ptrAt b o src) T15 (.Vint (Wrd.repr 32 count)) T2 m₂ =
      some (ptrAt b o (src + count)) := semAdd_ptrAt_u32_nat hlt
  have hge : semBinaryOperation (AnyClient.Ctx.ofClient S hS q hq).ge.genvCenv .Oge
        (ptrAt b o out.length) T15 (ptrAt b o (src + count)) T15 m₂ =
      some (Val.ofBool (decide (src + count ≤ out.length))) :=
    semGe_ptrAt hwdest hwsrc (by omega) (by omega)
  csp_steps
  csp_seqand
  csp_int
  by_cases hc : 4 < count
  · rw [ite_eq_left (by simp; omega)]
    apply wp_paren_at rfl
    · csp_eval
    · csp_eval
    · apply wp_val_if (boolVal_ofBool _ _ _ _)
      · intro hle
        simp only [decide_eq_true_eq] at hle
        csp_steps
        csp_call_ext (Libc.memmove_callOK hHas.memmove)
        csp_int
        have hdo : (o.add (Ptrofs.repr (out.length : Int))).unsigned =
            o.unsigned + out.length := unsigned_ptrAt (by omega)
        have hso : (o.add (Ptrofs.repr (src : Int))).unsigned = o.unsigned + src :=
          unsigned_ptrAt (by omega)
        have hbslen : ((out.drop src).take count).length = count := by
          rw [List.length_take, List.length_drop]; omega
        have hn : Wrd.unsigned (Wrd.repr 64 (count : Int)) = count :=
          unsigned_repr64_of_lt hlt
        have hsrc' : NBytesIn m₂ b (o.add (Ptrofs.repr (src : Int))).unsigned
            ((out.drop src).take count) := by
          rw [hso]; exact hout₂.slice src count
        refine ⟨⟨b, o.add (Ptrofs.repr (out.length : Int)), b,
          o.add (Ptrofs.repr (src : Int)), Wrd.repr 64 (count : Int)⟩, ?_, ?_⟩
        · refine memmovePre_bytes (x := ⟨b, o.add (Ptrofs.repr (out.length : Int)), b,
              o.add (Ptrofs.repr (src : Int)), Wrd.repr 64 (count : Int)⟩)
              (bs := (out.drop src).take count) ?_ ?_ ?_ ?_ ?_
          · rw [hn, hbslen]
          · exact hsrc'
          · rw [hdo, hbslen]; exact writable_sub hwr₂ hfit
          · rw [hdo]; exact hwdest
          · rw [hso]; exact writable_weakValid hwr₂ (by omega) (by omega)
        · intro t₁ v m₃ hpost _
          have ht : t₁ = E0 := hpost.1
          subst ht
          obtain ⟨hout₃, hmod⟩ := memmovePost_copyMatch hpost hn hout₂ rfl hso hdo hle hposb
          have hwr₃ := writable_memcpyPost hpost hwr₂
          have hL₃ := loc_of_false_or (loc_modifies_locRange hL₀ hmod hb)
          csp_steps
          exact finish n m₃ _ hL₃ hout₃ hwr₃
            ((pk_of_loc_false hL₀).trans (pk_memcpyPost hpost))
      · intro _
        exact switch_copy hsrc hlt hfit hnw hposb hb hst
          (fun N m₁ vc hst₁ => finish N m₁ _ hst₁.loc hst₁.out_in hst₁.wr hst₁.pk)
  · rw [ite_eq_right (by simp; omega)]
    apply wp_val_if (b := false) rfl
    · intro h; cases h
    · intro _
      exact switch_copy hsrc hlt hfit hnw hposb hb hst
        (fun N m₁ vc hst₁ => finish N m₁ _ hst₁.loc hst₁.out_in hst₁.wr hst₁.pk)

theorem fastlz_memmove_ok_lib (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hHas : Libc.LibcMayHas S) {q : CsyntaxProgram}
    (hq : LocalStore.checkProgram q = true)
    (h_mmov : AnyClient.LibCallee q "memmove" fdC_memmove) :
    Transport.SpecOK S q fdC_fastlz_memmove
      (memmoveSpec.full (globalenvC q) fdC_fastlz_memmove) :=
  AnyClient.specOK_client (fastlz_memmove_body S hS hHas hq h_mmov)

theorem fastlz_memmove_ok (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hHas : Libc.LibcMayHas S) :
    Transport.SpecOK S p fdC_fastlz_memmove (memmoveSpec.full ge fdC_fastlz_memmove) :=
  fastlz_memmove_ok_lib S hS hHas check_p callee_p_memmove

end SafeCompCert.CsemDirect.FastLZ
