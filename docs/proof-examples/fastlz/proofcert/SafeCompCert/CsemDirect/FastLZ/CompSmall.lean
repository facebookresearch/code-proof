import SafeCompCert.CsemDirect.FastLZ.CompEntry
import SafeCompCert.CsemDirect.FastLZ.FrameOps

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP SafeCompCert.Testing.FastLZSrc

set_option maxRecDepth 100000

abbrev compSmallVs (x : Testing.FastLZSpec.CompressVarsC) (i : Nat) : List (Option Val) :=
  compVs (some (ptrAt x.bi x.oi 0)) (some (.Vint (Wrd.repr 32 x.input.length)))
    (some (ptrAt x.bo x.oo 0)) (some (ptrAt x.bi x.oi i))
    (some (ptrAt x.bi x.oi (x.input.length - 1))) none (some (ptrAt x.bo x.oo (i + 1)))
    none none none none none none none none none none

theorem compFn_small {c : WP.Ctx} {Q : Trace → Val → Mem → Prop} {n : Nat}
    {tail main : Statement} {m₀ : Mem} {args : List Val}
    {x : Testing.FastLZSpec.CompressVarsC}
    (hwf : Mem.Wf m₀) (h : CompBufPre m₀ args x) (h13 : x.input.length < 13)
    (hw : ∀ (e : CEnv) (j : Nat) (m : Mem),
      Loc c.ge (compFn (.Ssequence (compSmallStmt tail) main)) e m₀
          (locRange x.bo (Ptrofs.unsigned x.oo)
            (Ptrofs.unsigned x.oo + ((x.input.length + 1 : Nat) : Int))) m
          (compSmallVs x x.input.length) →
      NBytesIn m x.bo (Ptrofs.unsigned x.oo) ((x.input.length - 1) :: x.input) →
      NBytesIn m x.bi (Ptrofs.unsigned x.oi) x.input →
      WP.WritableBytes m x.bo (Ptrofs.unsigned x.oo) x.cap →
      PermsKeptAll m₀ m →
      Wp c Q j E0 (.State (compFn (.Ssequence (compSmallStmt tail) main)) tail
        (.Kseq main .Kstop) e m)) :
    Wp c Q n E0 (.Callstate (.Internal (compFn (.Ssequence (compSmallStmt tail) main)))
      args .Kstop m₀) := by
  have hlen := h.len_le_int
  have hpos := h.len_pos
  have hcap : x.input.length + 1 ≤ x.cap := by have := h.cap_ge; omega
  have hnwi := h.nowrap_in
  have hnwo := h.nowrap_out
  have hbi : x.bi < m₀.nextblock := h.input_in.lt_next hwf (by omega)
  have hbo : x.bo < m₀.nextblock := writable_lt_next h.output_wr hwf (by omega)
  have hbopos : 1 ≤ x.bo := writable_pos h.output_wr hwf (by omega)
  refine compFn_entry_buf hwf h fun e m hL hIn hWr => ?_
  comp_idx_facts (.Ssequence (compSmallStmt tail) main)
  csp_steps
  csp_simple
  csp_int
  apply wp_val_if (boolVal_ofBool _ _ _ _)
  · intro _
    csp_steps
    csp_store
    · rw [unsigned_ptrAt (by omega)]
      exact writableBytes_access hWr (by omega)
    · intro m₁ hs
      rw [unsigned_ptrAt (by omega), byteVal_zeroExt (by omega) (by omega),
        show ((x.input.length : Int) - 1).toNat = x.input.length - 1 by omega] at hs
      have hOut : NBytesIn m₁ x.bo (Ptrofs.unsigned x.oo) [x.input.length - 1] :=
        NBytesIn.nil.store_snoc (by omega) hbopos hs
      have hIn₁ := hIn.store_disjoint hbopos hs (disjoint_sub_right h.disjoint (by omega))
      have hWr₁ := writableBytes_store hWr hs
      have hpk₁ : PermsKeptAll m₀ m₁ := pk_store (pk_of_loc_false hL) hs
      have hL₀ : Loc c.ge (compFn (.Ssequence (compSmallStmt tail) main)) e m₀
          (locRange x.bo (Ptrofs.unsigned x.oo) (Ptrofs.unsigned x.oo + 0)) m
          (compCastVs (ptrAt x.bi x.oi 0) x.input.length (ptrAt x.bo x.oo 0)) :=
        hL.mono (fun _ _ hF => hF.elim)
      have hL₁ := loc_store_byte_snoc hL₀ hs hbopos hbo
      clear hL hL₀ hIn hWr
      csp_steps
      csp_incr'
      intro m₂ hL₂ hs₂
      have hOut₂ := nBytesIn_store_local hOut hbo hs₂
      have hIn₂ := nBytesIn_store_local hIn₁ hbi hs₂
      have hWr₂ := writableBytes_store hWr₁ hs₂
      have hpk₂ := pk_store hpk₁ hs₂
      clear hL₁ hOut hIn₁ hWr₁ hpk₁ hs hs₂
      csp_steps
      csp_set'
      intro m₃ hL₃ hs₃
      have hOut₃ := nBytesIn_store_local hOut₂ hbo hs₃
      have hIn₃ := nBytesIn_store_local hIn₂ hbi hs₃
      have hWr₃ := writableBytes_store hWr₂ hs₃
      have hpk₃ := pk_store hpk₂ hs₃
      clear hL₂ hOut₂ hIn₂ hWr₂ hpk₂ hs₃
      csp_steps
      simp only [Nat.zero_add] at hL₃
      refine wp_loop (m₀ := m₃) (Inv := fun t mi => t = E0 ∧ ∃ i : Nat,
          i ≤ x.input.length ∧
          Loc c.ge (compFn (.Ssequence (compSmallStmt tail) main)) e m₀
            (locRange x.bo (Ptrofs.unsigned x.oo) (Ptrofs.unsigned x.oo + ((i + 1 : Nat) : Int))) mi
            (compSmallVs x i) ∧
          NBytesIn mi x.bo (Ptrofs.unsigned x.oo) ((x.input.length - 1) :: x.input.take i) ∧
          NBytesIn mi x.bi (Ptrofs.unsigned x.oi) x.input ∧
          WP.WritableBytes mi x.bo (Ptrofs.unsigned x.oo) x.cap ∧
          PermsKeptAll m₀ mi) ?_
        ⟨rfl, 0, by omega, hL₃, hOut₃, hIn₃, hWr₃, hpk₃⟩
      rintro j ih t mi ⟨rfl, i, hi, hLi, hOuti, hIni, hWri, hpki⟩
      apply wp_det_later det_while
      have hwv₁ : Mem.weakValidPointer mi x.bi (Ptrofs.unsigned x.oi + i) = true :=
        hIni.weakValid hi (by omega)
      have hwv₂ : Mem.weakValidPointer mi x.bi
          (Ptrofs.unsigned x.oi + ((x.input.length - 1 : Nat) : Int)) = true :=
        hIni.weakValid (by omega) (by omega)
      csp_simple
      apply wp_val_while (boolVal_ofBool _ _ _ _)
      · intro hlt
        simp only [decide_eq_true_eq] at hlt
        have hi' : i < x.input.length := by omega
        csp_steps
        have hl := hIni.loadv (unsigned_ptrAt (i := i) (by omega)) hi'
        csp_store
        · rw [unsigned_ptrAt (by omega)]
          exact writableBytes_access hWri (by omega)
        · intro m₄ hs
          rw [unsigned_ptrAt (by omega), byteVal_zeroExt (by omega) (by
            have := hIni.byte_lt hi'; omega)] at hs
          simp only [Int.toNat_natCast] at hs
          have hwl : ((x.input.length - 1) :: x.input.take i).length = i + 1 := by
            simp [List.length_take, hi]
          have hOut₄ : NBytesIn m₄ x.bo (Ptrofs.unsigned x.oo)
              ((x.input.length - 1) :: x.input.take (i + 1)) := by
            have hs' : Mem.store .Mint8unsigned mi x.bo
                (Ptrofs.unsigned x.oo + ((x.input.length - 1) :: x.input.take i).length)
                (u8v x.input[i]) = some m₄ := by rw [hwl]; exact hs
            have := hOuti.store_snoc (hIni.byte_lt hi') hbopos hs'
            rwa [show ((x.input.length - 1) :: x.input.take i) ++ [x.input[i]] =
                (x.input.length - 1) :: x.input.take (i + 1) by
              rw [List.take_add_one, List.getElem?_eq_getElem hi']; simp] at this
          have hIn₄ := hIni.store_disjoint hbopos hs
            (disjoint_sub_right h.disjoint (i := i + 1) (by omega))
          have hWr₄ := writableBytes_store hWri hs
          have hpk₄ := pk_store hpki hs
          have hL₄ := loc_store_byte_snoc hLi hs hbopos hbo
          clear hLi hOuti hIni hWri hpki hs hl
          csp_steps
          csp_incr'
          intro m₅ hL₅ hs₅
          have hOut₅ := nBytesIn_store_local hOut₄ hbo hs₅
          have hIn₅ := nBytesIn_store_local hIn₄ hbi hs₅
          have hWr₅ := writableBytes_store hWr₄ hs₅
          have hpk₅ := pk_store hpk₄ hs₅
          clear hL₄ hOut₄ hIn₄ hWr₄ hpk₄ hs₅
          csp_steps
          csp_incr'
          intro m₆ hL₆ hs₆
          have hOut₆ := nBytesIn_store_local hOut₅ hbo hs₆
          have hIn₆ := nBytesIn_store_local hIn₅ hbi hs₆
          have hWr₆ := writableBytes_store hWr₅ hs₆
          have hpk₆ := pk_store hpk₅ hs₆
          clear hL₅ hOut₅ hIn₅ hWr₅ hpk₅ hs₆
          csp_steps
          exact ih E0 m₆ ⟨rfl, i + 1, by omega, hL₆, hOut₆, hIn₆, hWr₆, hpk₆⟩
      · intro hge
        simp only [decide_eq_false_iff_not] at hge
        obtain rfl : i = x.input.length := by omega
        rw [List.take_length] at hOuti
        exact wp_det det_skip_seq (hw e _ mi hLi hOuti hIni hWri hpki)
  · intro hbad
    simp only [decide_eq_false_iff_not] at hbad
    omega

theorem compSmallReturn_wp {c : WP.Ctx} {n : Nat} {rest : Statement} {k : Cont}
    {e : CEnv} {m₀ m : Mem} {x : Testing.FastLZSpec.CompressVarsC}
    {written : List Nat} (hk : callCont k = .Kstop)
    (hbi : x.bi < m₀.nextblock) (hbo : x.bo < m₀.nextblock)
    (hwl : written.length = x.input.length + 1)
    (hL : Loc c.ge (compFn rest) e m₀
      (locRange x.bo (Ptrofs.unsigned x.oo)
        (Ptrofs.unsigned x.oo + ((x.input.length + 1 : Nat) : Int)))
      m (compSmallVs x x.input.length))
    (hOut : NBytesIn m x.bo (Ptrofs.unsigned x.oo) written)
    (hIn : NBytesIn m x.bi (Ptrofs.unsigned x.oi) x.input)
    (hWr : WP.WritableBytes m x.bo (Ptrofs.unsigned x.oo) x.cap)
    (hpk : PermsKeptAll m₀ m) :
    Wp c (fun t v m' => CompBufPost written written x m₀ t v m') n E0
      (.State (compFn rest) compSmallReturn k e m) := by
  comp_idx_facts rest
  csp_ret
  intro m' hu hu'
  have hv : ∀ b : Block, b < m₀.nextblock → Mem.validBlock m b = true := by
    intro b hb
    simp only [Mem.validBlock, decide_eq_true_eq]
    have := hL.next
    bomega
  refine ⟨rfl, by rw [hwl]; simp, nBytesIn_unchanged_lt hOut hu' hbo (hv _ hbo),
    nBytesIn_unchanged_lt hIn hu' hbi (hv _ hbi), ⟨by rw [hwl]; exact hu⟩,
    pk_ret hpk hu', writable_unchanged_entry hWr hu' (hv _ hbo) hbo⟩

theorem compress1_small (S : ExtSpec) (hS : LocalStore.ExtHides S) {q : CsyntaxProgram}
    (hq : LocalStore.checkProgram q = true) {m₀ : Mem} {args : List Val}
    {x : Testing.FastLZSpec.CompressVarsC}
    (h : CompBufPre m₀ args x) (hflat : Flat (globalenvC q) fdC_fastlz1_compress m₀ args)
    (h13 : x.input.length < 13) (n : Nat) :
    Wp (AnyClient.Ctx.ofClient S hS q hq)
      (fun t v m' => CompBufPost ((x.input.length - 1) :: x.input)
        ((x.input.length - 1) :: x.input) x m₀ t v m') n E0
      (.Callstate fdC_fastlz1_compress args .Kstop m₀) := by
  refine compFn_small (tail := compSmallReturn) (main := comp1Main) hflat.1 h h13
    fun e j m hL hOut hIn hWr hpk => ?_
  exact compSmallReturn_wp rfl (h.input_in.lt_next hflat.1 (by have := h.len_pos; omega))
    (writable_lt_next h.output_wr hflat.1 (by have := h.cap_ge; have := h.len_pos; omega))
    (by simp) hL hOut hIn hWr hpk

theorem compress2_small (S : ExtSpec) (hS : LocalStore.ExtHides S) {q : CsyntaxProgram}
    (hq : LocalStore.checkProgram q = true) {m₀ : Mem} {args : List Val}
    {x : Testing.FastLZSpec.CompressVarsC}
    (h : CompBufPre m₀ args x) (hflat : Flat (globalenvC q) fdC_fastlz2_compress m₀ args)
    (h13 : x.input.length < 13) (n : Nat) :
    Wp (AnyClient.Ctx.ofClient S hS q hq)
      (fun t v m' => CompBufPost
        ((if 4 ≤ x.input.length then x.input.length + 31 else x.input.length - 1) :: x.input)
        ((if 4 ≤ x.input.length then x.input.length + 31 else x.input.length - 1) :: x.input)
        x m₀ t v m') n E0
      (.Callstate fdC_fastlz2_compress args .Kstop m₀) := by
  have hpos := h.len_pos
  have hcap : x.input.length + 1 ≤ x.cap := by have := h.cap_ge; omega
  have hbi : x.bi < m₀.nextblock := h.input_in.lt_next hflat.1 (by omega)
  have hbo : x.bo < m₀.nextblock := writable_lt_next h.output_wr hflat.1 (by omega)
  have hbopos : 1 ≤ x.bo := writable_pos h.output_wr hflat.1 (by omega)
  refine compFn_small (tail := comp2SmallTail) (main := comp2Main) hflat.1 h h13
    fun e j m hL hOut hIn hWr hpk => ?_
  comp_idx_facts (.Ssequence (compSmallStmt comp2SmallTail) comp2Main)
  csp_steps
  csp_simple
  csp_int
  apply wp_val_if (boolVal_ofBool _ _ _ _)
  · intro h4
    simp only [decide_eq_true_eq] at h4
    rw [ite_eq_left (by omega : 4 ≤ x.input.length)]
    csp_steps
    have hl : Mem.load .Mint8unsigned m x.bo (Ptrofs.unsigned x.oo + 0) =
        some (u8v (x.input.length - 1)) := hOut.load (by simp)
    apply wp_assignop_mem_at rfl
    case hl => csp_eval
    case hty => rfl
    case hacc => rfl
    case hvol => rfl
    case hld =>
      rw [unsigned_ptrAt (by have := h.nowrap_out; omega)]
      exact hl
    case hr => csp_eval
    case hop => rfl
    case hc => rfl
    case hva =>
      rw [unsigned_ptrAt (by have := h.nowrap_out; omega)]
      exact writableBytes_access hWr (by omega)
    intro m' hs
    dsimp only [castIntInt] at hs
    csp_int at hs
    rw [unsigned_ptrAt (by have := h.nowrap_out; omega), byteVal_or32 (by omega),
      show x.input.length - 1 + 32 = x.input.length + 31 by omega] at hs
    have hOut' : NBytesIn m' x.bo (Ptrofs.unsigned x.oo) ((x.input.length + 31) :: x.input) := by
      have := hOut.store_set (i := 0) (by simp) (by omega) hbopos hs
      simpa using this
    have hIn' := hIn.store_disjoint hbopos hs (disjoint_sub_right h.disjoint (by omega))
    have hWr' := writableBytes_store hWr hs
    have hpk' := pk_store hpk hs
    have hL' : Loc (AnyClient.Ctx.ofClient S hS q hq).ge
        (compFn (.Ssequence (compSmallStmt comp2SmallTail) comp2Main)) e m₀
        (locRange x.bo (Ptrofs.unsigned x.oo)
          (Ptrofs.unsigned x.oo + ((x.input.length + 1 : Nat) : Int))) m'
        (compSmallVs x x.input.length) := by
      refine (loc_store_caller hL hs hbopos hbo).mono fun b' o' hh => ?_
      rcases hh with hh | ⟨rfl, h1, h2⟩
      · exact hh
      · exact ⟨rfl, by omega, by simp only [MemoryChunk.size] at h2; omega⟩
    exact wp_det det_val_do
      (wp_det det_skip_seq
        (compSmallReturn_wp rfl hbi hbo (by simp) hL' hOut' hIn' hWr' hpk'))
  · intro h4
    simp only [decide_eq_false_iff_not] at h4
    rw [ite_eq_right (by omega)]
    exact wp_det det_skip_seq
      (compSmallReturn_wp rfl hbi hbo (by simp) hL hOut hIn hWr hpk)

theorem compFn_entry_main {c : WP.Ctx} {Q : Trace → Val → Mem → Prop} {n : Nat}
    {tail main : Statement} {m₀ : Mem} {args : List Val}
    {x : Testing.FastLZSpec.CompressVarsC}
    (hwf : Mem.Wf m₀) (h : CompBufPre m₀ args x) (h13 : 13 ≤ x.input.length)
    (hw : ∀ e m, Loc c.ge (compFn (.Ssequence (compSmallStmt tail) main)) e m₀
          (fun _ _ => False) m
          (compCastVs (ptrAt x.bi x.oi 0) x.input.length (ptrAt x.bo x.oo 0)) →
      NBytesIn m x.bi (Ptrofs.unsigned x.oi) x.input →
      WP.WritableBytes m x.bo (Ptrofs.unsigned x.oo) x.cap →
      Wp c Q n E0 (.State (compFn (.Ssequence (compSmallStmt tail) main)) main .Kstop e m)) :
    Wp c Q n E0 (.Callstate (.Internal (compFn (.Ssequence (compSmallStmt tail) main)))
      args .Kstop m₀) := by
  have hlen := h.len_le_int
  refine compFn_entry_buf hwf h fun e m hL hIn hWr => ?_
  comp_idx_facts (.Ssequence (compSmallStmt tail) main)
  csp_steps
  csp_simple
  csp_int
  apply wp_val_if (boolVal_ofBool _ _ _ _)
  · intro hbad
    simp only [decide_eq_true_eq] at hbad
    omega
  · intro _
    exact wp_det det_skip_seq (hw e m hL hIn hWr)

theorem compress1_entry_main (S : ExtSpec) (hS : LocalStore.ExtHides S) {q : CsyntaxProgram}
    (hq : LocalStore.checkProgram q = true) {m₀ : Mem} {args : List Val}
    {x : Testing.FastLZSpec.CompressVarsC} {Q : Trace → Val → Mem → Prop} {n : Nat}
    (h : CompBufPre m₀ args x) (hflat : Flat (globalenvC q) fdC_fastlz1_compress m₀ args)
    (h13 : 13 ≤ x.input.length)
    (hw : ∀ e m, Loc (globalenvC q) fn_fastlz1_compress e m₀ (fun _ _ => False) m
        (compCastVs (ptrAt x.bi x.oi 0) x.input.length (ptrAt x.bo x.oo 0)) →
      NBytesIn m x.bi (Ptrofs.unsigned x.oi) x.input →
      WP.WritableBytes m x.bo (Ptrofs.unsigned x.oo) x.cap →
      Wp (AnyClient.Ctx.ofClient S hS q hq) Q n E0
        (.State fn_fastlz1_compress comp1Main .Kstop e m)) :
    Wp (AnyClient.Ctx.ofClient S hS q hq) Q n E0
      (.Callstate fdC_fastlz1_compress args .Kstop m₀) :=
  compFn_entry_main (tail := compSmallReturn) (main := comp1Main) hflat.1 h h13 hw

theorem compress2_entry_main (S : ExtSpec) (hS : LocalStore.ExtHides S) {q : CsyntaxProgram}
    (hq : LocalStore.checkProgram q = true) {m₀ : Mem} {args : List Val}
    {x : Testing.FastLZSpec.CompressVarsC} {Q : Trace → Val → Mem → Prop} {n : Nat}
    (h : CompBufPre m₀ args x) (hflat : Flat (globalenvC q) fdC_fastlz2_compress m₀ args)
    (h13 : 13 ≤ x.input.length)
    (hw : ∀ e m, Loc (globalenvC q) fn_fastlz2_compress e m₀ (fun _ _ => False) m
        (compCastVs (ptrAt x.bi x.oi 0) x.input.length (ptrAt x.bo x.oo 0)) →
      NBytesIn m x.bi (Ptrofs.unsigned x.oi) x.input →
      WP.WritableBytes m x.bo (Ptrofs.unsigned x.oo) x.cap →
      Wp (AnyClient.Ctx.ofClient S hS q hq) Q n E0
        (.State fn_fastlz2_compress comp2Main .Kstop e m)) :
    Wp (AnyClient.Ctx.ofClient S hS q hq) Q n E0
      (.Callstate fdC_fastlz2_compress args .Kstop m₀) :=
  compFn_entry_main (tail := comp2SmallTail) (main := comp2Main) hflat.1 h h13 hw

end SafeCompCert.CsemDirect.FastLZ
