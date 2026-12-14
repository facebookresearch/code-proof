import SafeCompCert.CsemDirect.Pilot.CDDijkSwap

namespace SafeCompCert
namespace CsemDirect
namespace Pilot
namespace CDDijk

open CompCert SafeCompCert.Testing.CDDijkstraSrc
open SafeCompCert.Testing.CDGraph SafeCompCert.Testing.CDGraph2
open SafeCompCert.Testing.CDSupport (fldPtr ValidBlk RangesDisjoint StructDisjoint)
open SafeCompCert.Testing.CDDijkstraInv (Walk DGraphOk NoOverflow DijkPost)
open SafeCompCert.Testing.CDDijkstraCsem
open WP AnyClient

set_option maxRecDepth 100000

theorem inHeap_root_replace_pp {ks vs : List Int} {sz : Nat} (h0 : 0 < sz)
    (hk0 : 0 < ks.length) (hv0 : 0 < vs.length) (k w : Int) :
    InHeap ks vs sz k w ↔
      InHeap (ks.set 0 (ks.getD (sz - 1) 0)) (vs.set 0 (vs.getD (sz - 1) 0)) (sz - 1) k w ∨
        (k = ks.getD 0 0 ∧ w = vs.getD 0 0) := by
  constructor
  · rintro ⟨n, hn, hk, hv⟩
    by_cases hn0 : n = 0
    · exact .inr ⟨by rw [hn0] at hk; exact hk.symm, by rw [hn0] at hv; exact hv.symm⟩
    · by_cases hns : n = sz - 1
      · have hz2 : 0 < sz - 1 := by omega
        exact .inl ⟨0, hz2,
          by rw [getD_set_eq hk0]; rw [hns] at hk; exact hk,
          by rw [getD_set_eq hv0]; rw [hns] at hv; exact hv⟩
      · exact .inl ⟨n, by omega,
          by rw [getD_set_ne (i := 0) (j := n) (fun hh => hn0 hh.symm)]; exact hk,
          by rw [getD_set_ne (i := 0) (j := n) (fun hh => hn0 hh.symm)]; exact hv⟩
  · rintro (⟨n, hn, hk, hv⟩ | ⟨hk, hv⟩)
    · by_cases hn0 : n = 0
      · exact ⟨sz - 1, by omega,
          by rw [hn0, getD_set_eq hk0] at hk; exact hk,
          by rw [hn0, getD_set_eq hv0] at hv; exact hv⟩
      · exact ⟨n, by omega,
          by rw [getD_set_ne (i := 0) (j := n) (fun hh => hn0 hh.symm)] at hk; exact hk,
          by rw [getD_set_ne (i := 0) (j := n) (fun hh => hn0 hh.symm)] at hv; exact hv⟩
    · exact ⟨0, h0, hk.symm, hv.symm⟩

variable {m m' : Mem}

theorem rangesDisj_sub_pp {b₁ : Block} {o₁ : Int} {n₁ : Nat} {b₂ : Block} {o₂ : Int}
    {n₂ : Nat} {o₂' : Int} {n₂' : Nat} (h : RangesDisjoint b₁ o₁ n₁ b₂ o₂ n₂)
    (h1 : o₂ ≤ o₂') (h2 : o₂' + (n₂' : Int) ≤ o₂ + (n₂ : Int)) :
    RangesDisjoint b₁ o₁ n₁ b₂ o₂' n₂' := by
  rcases h with hb | hb | hb
  · exact .inl hb
  · exact .inr (.inl (by omega))
  · exact .inr (.inr (by omega))

theorem fldLoad_store_arr_pp {chunk chunk' : MemoryChunk} {bh : Block} {oh : Ptrofs}
    {b' : Block} {o₂ : Int} {n : Nat} {o' : Int} {v w : Val} {c : Int}
    (hdisj : RangesDisjoint bh (Ptrofs.unsigned oh) 24 b' o₂ n)
    (hbndh : Ptrofs.unsigned oh + 24 ≤ Ptrofs.maxUnsigned + 1)
    (hin1 : o₂ ≤ o') (hin2 : o' + chunk'.size ≤ o₂ + n)
    (hpos : 1 ≤ b') (hs : Mem.store chunk' m b' o' v = some m')
    (hc0 : 0 ≤ c) (hcb : c + chunk.size ≤ 24)
    (hl : Mem.loadv chunk m (fldPtr bh oh c) = some w) :
    Mem.loadv chunk m' (fldPtr bh oh c) = some w := by
  have hpos' : 0 < chunk.size := by cases chunk <;> decide
  have hpos'' : 0 < chunk'.size := by cases chunk' <;> decide
  rw [load_fldPtr _ _ _ _ hc0 (by omega)] at hl ⊢
  apply Mem.load_store_other hpos hs hl
  rcases hdisj with hb | h1 | h1
  · exact .inl hb
  · exact .inr (.inl (by omega))
  · exact .inr (.inr (by omega))

theorem heapAt_store_cell_pp {bh bk bv bu : Block} {oh ok ov ou : Ptrofs} {ks vs : List Int}
    {sz : Nat} {v : Val}
    (h : HeapAt m bh oh bk ok bv ov ks vs sz)
    (hdh : StructDisjoint bh oh 24 bu (Ptrofs.unsigned ou) 4)
    (hdk : RangesDisjoint bk (Ptrofs.unsigned ok) (4 * ks.length) bu (Ptrofs.unsigned ou) 4)
    (hdv : RangesDisjoint bv (Ptrofs.unsigned ov) (4 * vs.length) bu (Ptrofs.unsigned ou) 4)
    (hpos : 1 ≤ bu)
    (hs : Mem.store .Mint32 m bu (Ptrofs.unsigned ou) v = some m') :
    HeapAt m' bh oh bk ok bv ov ks vs sz := by
  have hsep : ∀ {chunk : MemoryChunk} {c : Int} {w : Val},
      0 ≤ c → c + chunk.size ≤ 24 → Mem.loadv chunk m (fldPtr bh oh c) = some w →
      Mem.loadv chunk m' (fldPtr bh oh c) = some w := fun hc0 hc hl =>
    fldLoad_store_arr_pp hdh.1 h.bndh (by omega) (by simp only [MemoryChunk.size]; omega)
      hpos hs hc0 hc hl
  refine ⟨hsep (by omega) (by simp only [MemoryChunk.size]; omega) h.ldkey,
    hsep (by omega) (by simp only [MemoryChunk.size]; omega) h.ldvert,
    hsep (by omega) (by simp only [MemoryChunk.size]; omega) h.ldsize,
    by rw [Mem.rangePerm_store hs]; exact h.rangeW,
    arrCap_store_other_range h.keyA h.szle hs hpos hdk (by omega)
      (by simp only [MemoryChunk.size]; omega),
    arrCap_store_other_range h.vertA (by rw [h.lenv]; exact h.szle) hs hpos hdv (by omega)
      (by simp only [MemoryChunk.size]; omega),
    h.lenv, h.szle, h.capB, h.bndh, h.bndk, h.bndv, h.disj_hk, h.disj_hv, h.disj_kv,
    h.posh, h.posk, h.posv,
    by rw [Mem.validBlock_store hs]; exact h.validh,
    by rw [Mem.validBlock_store hs]; exact h.validk,
    by rw [Mem.validBlock_store hs]; exact h.validv⟩

theorem sift_up_callee_facts_pp {p : CsyntaxProgram}
    (h_su : AnyClient.LibCallee p "sift_up" fdC_sift_up) :
    ∃ bsu, Genv.findSymbol (globalenvC p).genvGenv 6149293536412 = some bsu ∧
      Genv.findFunct (globalenvC p).genvGenv (.Vptr bsu Ptrofs.zero) = some fdC_sift_up := by
  obtain ⟨b, hb, hf⟩ := h_su
  refine ⟨b, ?_, AnyClient.findFunct_of_ptr hf⟩
  have hname : NameIdent.ofString "sift_up" = 6149293536412 := rfl
  rw [hname] at hb; exact hb

theorem heapSizeWritable_pp {bh bk bv : Block} {oh ok ov : Ptrofs} {ks vs : List Int} {sz : Nat}
    (h : HeapAt m bh oh bk ok bv ov ks vs sz) :
    Mem.validAccess m .Mint32 bh (Ptrofs.unsigned oh + 16) .Writable = true := by
  have hl : Mem.load .Mint32 m bh (Ptrofs.unsigned oh + 16) =
      some (.Vint (Wrd.repr 32 (sz : Int))) := by
    have h3 := h.ldsize
    rw [load_fldPtr _ _ _ _ (by omega) (by have := h.bndh; omega)] at h3
    exact h3
  have hvr : Mem.validAccess m .Mint32 bh (Ptrofs.unsigned oh + 16) .Readable = true := by
    unfold Mem.load at hl
    split at hl
    · rename_i hv; simpa using hv
    · cases hl
  refine validAccess_of_rangePerm h.rangeW (by omega)
    (by simp only [MemoryChunk.size]; omega) ?_
  simp only [Mem.validAccess, Bool.and_eq_true] at hvr
  exact hvr.2

theorem sift_down_callee_facts_pp {p : CsyntaxProgram}
    (h_sd : AnyClient.LibCallee p "sift_down" fdC_sift_down) :
    ∃ bsd, Genv.findSymbol (globalenvC p).genvGenv 24630724736119964 = some bsd ∧
      Genv.findFunct (globalenvC p).genvGenv (.Vptr bsd Ptrofs.zero) = some fdC_sift_down := by
  obtain ⟨b, hb, hf⟩ := h_sd
  refine ⟨b, ?_, AnyClient.findFunct_of_ptr hf⟩
  have hname : NameIdent.ofString "sift_down" = 24630724736119964 := rfl
  rw [hname] at hb; exact hb

theorem sift_up_core_pp (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true)
    (h_swap : AnyClient.LibCallee p "swap" fdC_swap)
    (hag : AnyClient.CeAgree (globalenvC p).genvCenv ceDijk tagsDijk) :
    Transport.SpecOK S p fdC_sift_up (siftUpSpec.full (globalenvC p) fdC_sift_up) := by
  have hswap_ok := swap_core_dj S hS hp hag
  obtain ⟨bsw, hsym_sw, hfun_sw⟩ := swap_callee_facts_dj h_swap
  refine specOK_client (hS := hS) (hp := hp) ?_
  rintro m args ⟨hx, hi_⟩ hpre hflat n
  obtain ⟨rfl, hat, hi_sz, hup0⟩ := hpre
  obtain ⟨bh, oh, bk, ok, bv, ov, ks0, vs0, sz⟩ := hx
  dsimp only [HeapX.at, HeapX.fp] at hat ⊢
  have hsz_T0 := sizeof_T0_dj (ge := globalenvC p) hag
  have hge_p : (AnyClient.Ctx.ofClient S hS p hp).ge.genvCenv = (globalenvC p).genvCenv := rfl
  have hbv_h : bh < m.nextblock := LibMem.validBlock_iff.1 hat.validh
  have hbv_k : bk < m.nextblock := LibMem.validBlock_iff.1 hat.validk
  have hbv_v : bv < m.nextblock := LibMem.validBlock_iff.1 hat.validv
  unfold fdC_sift_up
  refine wp_entry_loc_client (f := fn_sift_up) entry0_sift_up frame0_sift_up
    (agree_of_hag (ge := globalenvC p) hag (Or.inr (Or.inl rfl))) rfl hflat.1 fun e m₂ hL => ?_
  have hat₂ : HeapAt m₂ bh oh bk ok bv ov ks0 vs0 sz := heapAt_entry_dj hL hat
  have hpk₀ : PermsGe (fun _ _ => True) m m₂ := hL.pk_entry
  have hldkey₂ : Mem.loadv .Mptr m₂ (fldPtr bh oh 0) = some (.Vptr bk ok) := hat₂.ldkey
  csp_steps
  csp_set'
  intro m₃ hL₃ hs₃
  have hpk₃ : PermsGe (fun _ _ => True) m m₃ := pk_store hpk₀ hs₃
  have hat₃ : HeapAt m₃ bh oh bk ok bv ov ks0 vs0 sz := heapAt_entry_dj hL₃ hat
  csp_steps
  refine wp_loop (m₀ := m₃)
    (Inv := fun t mi => t = E0 ∧ ∃ ks vs i pv,
      HeapAt mi bh oh bk ok bv ov ks vs sz ∧
      ks.length = ks0.length ∧ vs.length = vs0.length ∧ i < sz ∧
      UpInvSub ks sz i ∧
      (∀ k w, InHeap ks vs sz k w ↔ InHeap ks0 vs0 sz k w) ∧
      PermsGe (fun _ _ => True) m mi ∧
      Loc (globalenvC p) fn_sift_up e m (heapFP bh oh bk ok bv ov ks0.length) mi
        [some (.Vptr bh oh), some (.Vint (Wrd.repr 32 (i : Int))),
          some (.Vptr bk ok), pv])
    ?_ ⟨rfl, ks0, vs0, hi_, none, hat₃, rfl, rfl, hi_sz, hup0, fun k w => Iff.rfl, hpk₃,
      hL₃.mono (fun b o h => h.elim)⟩
  rintro n ih t mi ⟨rfl, ks, vs, i, pv, hatᵢ, hkl, hvl, hi_sz, hup, hiff, hpkᵢ, hLi⟩
  have hcap2 : ks.length ≤ 2147483647 := (lenBound_dj hatᵢ.capB).1
  have hi_len : i < ks.length := Nat.lt_of_lt_of_le hi_sz hatᵢ.szle
  have hi_int : i ≤ 2147483647 := Nat.le_trans (Nat.le_of_lt hi_len) hcap2
  apply wp_det_later det_while
  csp_simple
  csp_int
  apply wp_val_while (boolVal_ofBool _ _ _ _)
  ·
    intro hgt
    simp only [decide_eq_true_eq] at hgt
    have hi0 : 0 < i := by omega
    csp_steps

    have hdiv : semBinaryOperation (AnyClient.Ctx.ofClient S hS p hp).ge.genvCenv .Odiv
        (.Vint (Wrd.repr 32 ((i : Int) - 1))) T0 (.Vint (Wrd.repr 32 2)) T0 mi =
        some (.Vint (Wrd.repr 32 (((i : Int) - 1).tdiv 2))) := by
      have h := semDiv_int_pos (ce := (AnyClient.Ctx.ofClient S hS p hp).ge.genvCenv) (m := mi) (a1 := noattr) (a2 := noattr)
        (n1 := Wrd.repr 32 ((i : Int) - 1)) (y := 2) (by omega) (by omega)
      rwa [divs_repr (w := 32) (by omega) (by
        show SR 32 ((i : Int) - 1); constructor <;> omega) (by decide)] at h
    csp_set'
    · exact hdiv
    · rfl
    intro mi₁ hLi₁ hs₁
    have hpk₁ : PermsGe (fun _ _ => True) m mi₁ := pk_store hpkᵢ hs₁
    have hatᵢ₁ : HeapAt mi₁ bh oh bk ok bv ov ks vs sz := by
      have hpos1 : 1 ≤ m.nextblock + idx fn_sift_up 89 := hLi₁.local_pos _
      have hu₁ : Mem.UnchangedOn (heapFP bh oh bk ok bv ov ks.length) mi mi₁ :=
        storeUnchangedOn hpos1 hs₁ (fun o _ _ hFP => by
          rcases hFP with ⟨hbh, _, _⟩ | ⟨hbk, _, _⟩ | ⟨hbv, _, _⟩
          · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbh ▸ hbv_h)
          · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbk ▸ hbv_k)
          · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbv ▸ hbv_v))
      exact heapAt_unchanged hatᵢ hu₁ (fun _ _ hP => hP)
    have hp_nat : (((i : Int) - 1).tdiv 2) = (parentD i : Int) := by
      unfold parentD
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : Int) ≤ ((i : Int) - 1))]
      rw [show ((i : Int) - 1) = ((i - 1 : Nat) : Int) by omega, Int.natCast_ediv]
      rfl
    have hp_len : parentD i < ks.length :=
      Nat.lt_trans (parentD_lt hi0) hi_len
    have hp_int : parentD i ≤ 2147483647 := Nat.le_trans (Nat.le_of_lt hp_len) hcap2
    have hp_sz : parentD i < sz := Nat.lt_of_lt_of_le (parentD_lt hi0) (Nat.le_of_lt hi_sz)
    have hlki : Mem.loadv .Mint32 mi₁ (.Vptr bk (Ptrofs.add ok
        (Ptrofs.mul (Ptrofs.repr (sizeof (globalenvC p).genvCenv T0))
          (ptrofsOfInt .Signed (Wrd.repr 32 (i : Int)))))) =
        some (.Vint (Wrd.repr 32 (ks.getD i 0))) := by
      show Mem.load .Mint32 mi₁ bk _ = _
      rw [idx_unsigned_sz_dj ok hi_len hi_int hsz_T0 hatᵢ₁.bndk]
      exact arrCap_load_cell hatᵢ₁.keyA hi_sz
    have hlkp : Mem.loadv .Mint32 mi₁ (.Vptr bk (Ptrofs.add ok
        (Ptrofs.mul (Ptrofs.repr (sizeof (globalenvC p).genvCenv T0))
          (ptrofsOfInt .Signed (Wrd.repr 32 (((i : Int) - 1).tdiv 2)))))) =
        some (.Vint (Wrd.repr 32 (ks.getD (parentD i) 0))) := by
      rw [hp_nat]
      show Mem.load .Mint32 mi₁ bk _ = _
      rw [idx_unsigned_sz_dj ok hp_len hp_int hsz_T0 hatᵢ₁.bndk]
      exact arrCap_load_cell hatᵢ₁.keyA hp_sz
    csp_steps
    csp_simple
    have hki_int : InInt (ks.getD i 0) := hatᵢ₁.keyA.ints i hi_sz
    have hkp_int : InInt (ks.getD (parentD i) 0) := hatᵢ₁.keyA.ints _ hp_sz
    csp_int
    apply wp_val_if (boolVal_ofBool _ _ _ _)
    ·
      intro hlt
      simp only [decide_eq_true_eq] at hlt
      csp_steps
      csp_call hswap_ok
      refine ⟨⟨⟨bh, oh, bk, ok, bv, ov, ks, vs, sz⟩, i, parentD i⟩, ⟨by rw [hp_nat], hatᵢ₁, hi_sz, hp_sz⟩, ?_⟩
      rintro t₁ v m₄ ⟨rfl, rfl, hat₄, hmod₄, hpg₄⟩ hu₄
      have hL₄ := loc_modifies hLi₁ hmod₄.unchanged (fun j _ o' hf => by
        rcases hf with ⟨hbh, _, _⟩ | ⟨hbk, _, _⟩ | ⟨hbv, _, _⟩
        · have hbh' : m.nextblock + j = bh := hbh
          exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbh' ▸ hbv_h)
        · have hbk' : m.nextblock + j = bk := hbk
          exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbk' ▸ hbv_k)
        · have hbv' : m.nextblock + j = bv := hbv
          exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbv' ▸ hbv_v))
      have hpk₄ : PermsGe (fun _ _ => True) m m₄ :=
        hLi₁.pk_call hpk₁ hmod₄.unchanged hpg₄
      csp_steps
      csp_set'
      intro m₅ hL₅ hs₅
      have hpk₅ : PermsGe (fun _ _ => True) m m₅ := pk_store hpk₄ hs₅
      have hat₅ : HeapAt m₅ bh oh bk ok bv ov (swapL ks i (parentD i))
          (swapL vs i (parentD i)) sz := by
        have hpos5 : 1 ≤ m.nextblock + idx fn_sift_up 82 := hL₅.local_pos _
        have hu₅ : Mem.UnchangedOn
            (heapFP bh oh bk ok bv ov (swapL ks i (parentD i)).length) m₄ m₅ :=
          storeUnchangedOn hpos5 hs₅ (fun o _ _ hFP => by
            rcases hFP with ⟨hbh, _, _⟩ | ⟨hbk, _, _⟩ | ⟨hbv, _, _⟩
            · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbh ▸ hbv_h)
            · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbk ▸ hbv_k)
            · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbv ▸ hbv_v))
        exact heapAt_unchanged hat₄ hu₅ (fun _ _ hP => hP)
      csp_steps
      refine ih E0 m₅ ⟨rfl, swapL ks i (parentD i), swapL vs i (parentD i), parentD i,
        some (.Vint (Wrd.repr 32 (parentD i : Int))),
        hat₅, ?_, ?_, hp_sz,
        upInv_swap hi0 hi_sz hi_len hp_len hup hlt,
        fun k w => Iff.trans (inHeap_swapL hi_sz hp_sz hi_len
          (by rw [hatᵢ₁.lenv]; exact hi_len) hp_len
          (by rw [hatᵢ₁.lenv]; exact hp_len) k w) (hiff k w),
        hpk₅, ?_⟩
      · rw [swapL_length]; exact hkl
      · rw [swapL_length]; exact hvl
      · have hW₁₀ : ∀ b o, (fun b o => heapFP bh oh bk ok bv ov ks0.length b o ∨
            heapFP bh oh bk ok bv ov ks.length b o) b o →
            heapFP bh oh bk ok bv ov ks0.length b o := by
          intro b o h
          rcases h with h | h
          · exact h
          · rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
            · exact Or.inl ⟨rfl, h1, h2⟩
            · exact Or.inr (Or.inl ⟨rfl, h1, by have := hkl; omega⟩)
            · exact Or.inr (Or.inr ⟨rfl, h1, by have := hkl; omega⟩)
        have hLm := hL₅.mono hW₁₀
        have hidx89 : idx fn_sift_up 89 = 3 := by decide +kernel
        have hidx82 : idx fn_sift_up 82 = 1 := by decide +kernel
        rw [hidx89, hidx82] at hLm
        show Loc (globalenvC p) fn_sift_up e m _ m₅ _
        rw [hp_nat] at hLm
        exact hLm
    ·
      intro hge
      simp only [decide_eq_false_iff_not] at hge
      have hge' : ks.getD (parentD i) 0 ≤ ks.getD i 0 := by omega
      csp_steps
      apply wp_ret_none_loc hLi₁ rfl
      intro m' hu' hu''
      have hord : HeapOrd ks sz :=
        heapOrd_of_upInv hup.1 (Or.inr hge')
      have hat' : HeapAt m' bh oh bk ok bv ov ks vs sz :=
        heapAt_unchanged hatᵢ₁ hu'' (fun b o hFP => by
          rcases hFP with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
          · exact hbv_h
          · exact hbv_k
          · exact hbv_v)
      have hpk' : PermsGe (fun _ _ => True) m m' := hLi₁.pk_ret hpk₁ hu''
      exact siftPost_exit_dj hord hiff hkl hvl hat' ⟨hu'⟩
        (fun b' o' k q _ hq => hpk' b' o' k q trivial hq)
  ·
    intro hge
    simp only [decide_eq_false_iff_not] at hge
    have hi0 : i = 0 := by
      have : ¬ (0 : Int) < (i : Int) := hge
      omega
    csp_steps
    apply wp_skip_ret_loc hLi
    intro m' hu' hu''
    have hord : HeapOrd ks sz := heapOrd_of_upInv hup.1 (Or.inl hi0)
    have hat' : HeapAt m' bh oh bk ok bv ov ks vs sz :=
      heapAt_unchanged hatᵢ hu'' (fun b o hFP => by
        rcases hFP with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
        · exact hbv_h
        · exact hbv_k
        · exact hbv_v)
    have hpk' : PermsGe (fun _ _ => True) m m' := hLi.pk_ret hpkᵢ hu''
    exact siftPost_exit_dj hord hiff hkl hvl hat' ⟨hu'⟩
      (fun b' o' k q _ hq => hpk' b' o' k q trivial hq)

theorem sift_down_core_pp (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true)
    (h_swap : AnyClient.LibCallee p "swap" fdC_swap)
    (hag : AnyClient.CeAgree (globalenvC p).genvCenv ceDijk tagsDijk) :
    Transport.SpecOK S p fdC_sift_down (siftDownSpec.full (globalenvC p) fdC_sift_down) := by
  have hswap_ok := swap_core_dj S hS hp hag
  obtain ⟨bsw, hsym_sw, hfun_sw⟩ := swap_callee_facts_dj h_swap
  refine specOK_client (hS := hS) (hp := hp) ?_
  rintro m args ⟨hx, hi_⟩ hpre hflat n
  obtain ⟨rfl, hat, hi_cap, hdown0⟩ := hpre
  obtain ⟨bh, oh, bk, ok, bv, ov, ks0, vs0, sz⟩ := hx
  dsimp only [HeapX.at, HeapX.fp] at hat ⊢
  have hsz_T0 := sizeof_T0_dj (ge := globalenvC p) hag
  have hge_p : (AnyClient.Ctx.ofClient S hS p hp).ge.genvCenv = (globalenvC p).genvCenv := rfl
  have hbv_h : bh < m.nextblock := LibMem.validBlock_iff.1 hat.validh
  have hbv_k : bk < m.nextblock := LibMem.validBlock_iff.1 hat.validk
  have hbv_v : bv < m.nextblock := LibMem.validBlock_iff.1 hat.validv
  unfold fdC_sift_down
  refine wp_entry_loc_client (f := fn_sift_down) entry0_sift_down frame0_sift_down
    (agree_of_hag (ge := globalenvC p) hag (Or.inr (Or.inr (Or.inl rfl)))) rfl hflat.1 fun e m₂ hL => ?_
  have hat₂ : HeapAt m₂ bh oh bk ok bv ov ks0 vs0 sz := heapAt_entry_dj hL hat
  have hpk₀ : PermsGe (fun _ _ => True) m m₂ := hL.pk_entry
  have hldkey₂ : Mem.loadv .Mptr m₂ (fldPtr bh oh 0) = some (.Vptr bk ok) := hat₂.ldkey

  csp_steps
  csp_set'
  intro m₃ hL₃ hs₃
  have hpk₃ : PermsGe (fun _ _ => True) m m₃ := pk_store hpk₀ hs₃
  have hat₃ : HeapAt m₃ bh oh bk ok bv ov ks0 vs0 sz := heapAt_entry_dj hL₃ hat
  have hldsize₃ : Mem.loadv .Mint32 m₃ (fldPtr bh oh 16) =
      some (.Vint (Wrd.repr 32 (sz : Int))) := hat₃.ldsize

  csp_steps
  csp_set'
  intro m₄ hL₄ hs₄
  have hpk₄ : PermsGe (fun _ _ => True) m m₄ := pk_store hpk₃ hs₄
  have hat₄ : HeapAt m₄ bh oh bk ok bv ov ks0 vs0 sz := heapAt_entry_dj hL₄ hat
  csp_steps
  refine wp_loop (m₀ := m₄)
    (Inv := fun t mi => t = E0 ∧ ∃ ks vs i pv₁ pv₂,
      HeapAt mi bh oh bk ok bv ov ks vs sz ∧
      ks.length = ks0.length ∧ vs.length = vs0.length ∧ i < ks.length ∧
      DownInv ks sz i ∧
      (∀ k w, InHeap ks vs sz k w ↔ InHeap ks0 vs0 sz k w) ∧
      PermsGe (fun _ _ => True) m mi ∧
      Loc (globalenvC p) fn_sift_down e m (heapFP bh oh bk ok bv ov ks0.length) mi
        [some (.Vptr bh oh), some (.Vint (Wrd.repr 32 (i : Int))),
          some (.Vptr bk ok), some (.Vint (Wrd.repr 32 (sz : Int))), pv₁, pv₂])
    ?_ ⟨rfl, ks0, vs0, hi_, none, none, hat₄, rfl, rfl, hi_cap, hdown0,
      fun k w => Iff.rfl, hpk₄, hL₄.mono (fun b o h => h.elim)⟩
  rintro n ih t mi ⟨rfl, ks, vs, i, pv₁, pv₂, hatᵢ, hkl, hvl, hi_cap', hdown, hiff, hpkᵢ, hLi⟩
  have hcap2 : ks.length ≤ 2147483647 := (lenBound_dj hatᵢ.capB).1
  have hszle : sz ≤ ks.length := hatᵢ.szle
  have hi_int : i ≤ 2147483647 := Nat.le_trans (Nat.le_of_lt hi_cap') hcap2
  have hsz_int : sz ≤ 2147483647 := Nat.le_trans hatᵢ.szle hcap2
  have h2i1_int : (2 : Int) * (i : Int) + 1 ≤ 2147483647 := by
    have hcap := hatᵢ.capB
    have hszle := hatᵢ.szle
    omega
  have hsz_int2 : (sz : Int) ≤ 2147483647 := by omega
  apply wp_det_later det_while
  csp_simple
  csp_int
  apply wp_val_while (boolVal_ofBool _ _ _ _)
  ·
    intro hlt
    simp only [decide_eq_true_eq] at hlt
    have hl_sz : 2 * i + 1 < sz := by
      have h1 : (2 : Int) * (i : Int) + 1 < (sz : Int) := hlt
      omega
    have hi_sz : i < sz := by omega
    have hl_len : 2 * i + 1 < ks.length := by omega
    have hl_int : 2 * i + 1 ≤ 2147483647 := Nat.le_trans (Nat.le_of_lt hl_len) hcap2
    csp_steps

    csp_set'
    intro mi₁ hLi₁ hs₁
    have hpk₁ : PermsGe (fun _ _ => True) m mi₁ := pk_store hpkᵢ hs₁
    have hatᵢ₁ : HeapAt mi₁ bh oh bk ok bv ov ks vs sz := by
      have hpos1 : 1 ≤ m.nextblock + idx fn_sift_down 85 := hLi₁.local_pos _
      have hu₁ : Mem.UnchangedOn (heapFP bh oh bk ok bv ov ks.length) mi mi₁ :=
        storeUnchangedOn hpos1 hs₁ (fun o _ _ hFP => by
          rcases hFP with ⟨hbh, _, _⟩ | ⟨hbk, _, _⟩ | ⟨hbv, _, _⟩
          · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbh ▸ hbv_h)
          · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbk ▸ hbv_k)
          · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbv ▸ hbv_v))
      exact heapAt_unchanged hatᵢ hu₁ (fun _ _ hP => hP)
    csp_steps

    csp_set'
    intro mi₂ hLi₂ hs₂
    have hpk₂ : PermsGe (fun _ _ => True) m mi₂ := pk_store hpk₁ hs₂
    have hatᵢ₂ : HeapAt mi₂ bh oh bk ok bv ov ks vs sz := by
      have hpos2 : 1 ≤ m.nextblock + idx fn_sift_down 92 := hLi₂.local_pos _
      have hu₂ : Mem.UnchangedOn (heapFP bh oh bk ok bv ov ks.length) mi₁ mi₂ :=
        storeUnchangedOn hpos2 hs₂ (fun o _ _ hFP => by
          rcases hFP with ⟨hbh, _, _⟩ | ⟨hbk, _, _⟩ | ⟨hbv, _, _⟩
          · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbh ▸ hbv_h)
          · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbk ▸ hbv_k)
          · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbv ▸ hbv_v))
      exact heapAt_unchanged hatᵢ₁ hu₂ (fun _ _ hP => hP)

    have hlkl : Mem.loadv .Mint32 mi₂ (.Vptr bk (Ptrofs.add ok
        (Ptrofs.mul (Ptrofs.repr (sizeof (globalenvC p).genvCenv T0))
          (ptrofsOfInt .Signed (Wrd.repr 32 ((2 : Int) * (i : Int) + 1)))))) =
        some (.Vint (Wrd.repr 32 (ks.getD (2 * i + 1) 0))) := by
      rw [childL_int_dj hl_int]
      show Mem.load .Mint32 mi₂ bk _ = _
      rw [idx_unsigned_sz_dj ok hl_len hl_int hsz_T0 hatᵢ₂.bndk]
      exact arrCap_load_cell hatᵢ₂.keyA hl_sz
    have hlki : Mem.loadv .Mint32 mi₂ (.Vptr bk (Ptrofs.add ok
        (Ptrofs.mul (Ptrofs.repr (sizeof (globalenvC p).genvCenv T0))
          (ptrofsOfInt .Signed (Wrd.repr 32 (i : Int)))))) =
        some (.Vint (Wrd.repr 32 (ks.getD i 0))) := by
      show Mem.load .Mint32 mi₂ bk _ = _
      rw [idx_unsigned_sz_dj ok hi_cap' hi_int hsz_T0 hatᵢ₂.bndk]
      exact arrCap_load_cell hatᵢ₂.keyA hi_sz
    have hki_int : InInt (ks.getD i 0) := hatᵢ₂.keyA.ints i hi_sz
    have hkl_int : InInt (ks.getD (2 * i + 1) 0) := hatᵢ₂.keyA.ints _ hl_sz
    csp_steps
    csp_simple
    csp_int

    apply wp_val_if (boolVal_ofBool _ _ _ _)
    ·
      intro hlt1
      simp only [decide_eq_true_eq] at hlt1
      csp_steps
      csp_set'
      intro mi₃ hLi₃ hs₃
      have hpk₃ : PermsGe (fun _ _ => True) m mi₃ := pk_store hpk₂ hs₃
      have hatᵢ₃ : HeapAt mi₃ bh oh bk ok bv ov ks vs sz := by
        have hpos3 : 1 ≤ m.nextblock + idx fn_sift_down 92 := hLi₃.local_pos _
        have hu₃ : Mem.UnchangedOn (heapFP bh oh bk ok bv ov ks.length) mi₂ mi₃ :=
          storeUnchangedOn hpos3 hs₃ (fun o _ _ hFP => by
            rcases hFP with ⟨hbh, _, _⟩ | ⟨hbk, _, _⟩ | ⟨hbv, _, _⟩
            · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbh ▸ hbv_h)
            · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbk ▸ hbv_k)
            · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbv ▸ hbv_v))
        exact heapAt_unchanged hatᵢ₂ hu₃ (fun _ _ hP => hP)
      have hs_min_l : (2 * i + 1 < sz → ks.getD (2 * i + 1) 0 ≤ ks.getD (2 * i + 1) 0) :=
        fun _ => Int.le_refl _
      have hlkl₃ : Mem.loadv .Mint32 mi₃ (.Vptr bk (Ptrofs.add ok
          (Ptrofs.mul (Ptrofs.repr (sizeof (globalenvC p).genvCenv T0))
            (ptrofsOfInt .Signed (Wrd.repr 32 ((2 : Int) * (i : Int) + 1)))))) =
          some (.Vint (Wrd.repr 32 (ks.getD (2 * i + 1) 0))) := by
        rw [childL_int_dj hl_int]
        show Mem.load .Mint32 mi₃ bk _ = _
        rw [idx_unsigned_sz_dj ok hl_len hl_int hsz_T0 hatᵢ₃.bndk]
        exact arrCap_load_cell hatᵢ₃.keyA hl_sz
      csp_steps
      csp_seqand
      rw [lt_repr32 (show InInt ((2 : Int) * (i : Int) + 1 + 1) from ⟨by omega, by omega⟩)
        (show InInt (sz : Int) from ⟨by omega, hsz_int2⟩)]
      by_cases hr2 : (2 : Int) * (i : Int) + 1 + 1 < (sz : Int)
      · have hr2n : 2 * i + 2 < sz := by omega
        have hr_len : 2 * i + 2 < ks.length := by omega
        have hr_int : 2 * i + 2 ≤ 2147483647 := Nat.le_trans (Nat.le_of_lt hr_len) hcap2
        have hlkr₃ : Mem.loadv .Mint32 mi₃ (.Vptr bk (Ptrofs.add ok
            (Ptrofs.mul (Ptrofs.repr (sizeof (globalenvC p).genvCenv T0))
              (ptrofsOfInt .Signed (Wrd.repr 32 ((2 : Int) * (i : Int) + 1 + 1)))))) =
            some (.Vint (Wrd.repr 32 (ks.getD (2 * i + 2) 0))) := by
          rw [show (2 : Int) * (i : Int) + 1 + 1 = ((2 * i + 2 : Nat) : Int) by omega]
          show Mem.load .Mint32 mi₃ bk _ = _
          rw [idx_unsigned_sz_dj ok hr_len hr_int hsz_T0 hatᵢ₃.bndk]
          exact arrCap_load_cell hatᵢ₃.keyA hr2n
        have hkr_int : InInt (ks.getD (2 * i + 2) 0) := hatᵢ₃.keyA.ints _ hr2n
        rw [if_pos (decide_eq_true hr2)]
        csp_paren
        · show Mem.load .Mint32 mi₃ bk _ = _
          rw [hge_p, hsz_T0, ptrofsOfInt_signed]
          rw [show (2 : Int) * (i : Int) + 1 + 1 = ((2 * i + 2 : Nat) : Int) by omega]
          rw [idx_unsigned_dj ok hr_len hr_int hatᵢ₃.bndk]
          exact arrCap_load_cell hatᵢ₃.keyA hr2n
        all_goals csp_eval
        csp_norm
        csp_int
        apply wp_val_if (boolVal_ofBool _ _ _ _)
        ·
          intro hlt2
          simp only [decide_eq_true_eq] at hlt2
          csp_steps
          csp_set'
          intro mi₄ hLi₄ hs₄
          have hpk₄ : PermsGe (fun _ _ => True) m mi₄ := pk_store hpk₃ hs₄
          have hatᵢ₄ : HeapAt mi₄ bh oh bk ok bv ov ks vs sz := by
            have hpos4 : 1 ≤ m.nextblock + idx fn_sift_down 92 := hLi₄.local_pos _
            have hu₄ : Mem.UnchangedOn (heapFP bh oh bk ok bv ov ks.length) mi₃ mi₄ :=
              storeUnchangedOn hpos4 hs₄ (fun o _ _ hFP => by
                rcases hFP with ⟨hbh, _, _⟩ | ⟨hbk, _, _⟩ | ⟨hbv, _, _⟩
                · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbh ▸ hbv_h)
                · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbk ▸ hbv_k)
                · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbv ▸ hbv_v))
            exact heapAt_unchanged hatᵢ₃ hu₄ (fun _ _ hP => hP)
          csp_steps
          csp_simple
          csp_int
          apply wp_val_if (boolVal_ofBool _ _ _ _)
          · intro heq
            simp only [decide_eq_true_eq] at heq
            omega
          · intro _
            csp_steps
            csp_call hswap_ok
            refine ⟨⟨⟨bh, oh, bk, ok, bv, ov, ks, vs, sz⟩, i, 2 * i + 2⟩,
              ⟨by rw [show (2 : Int) * (i : Int) + 1 + 1 = ((2 * i + 2 : Nat) : Int) by omega], hatᵢ₄, hi_sz, hr2n⟩, ?_⟩
            rintro t₁ v m₄ ⟨rfl, rfl, hat₄, hmod₄, hpg₄⟩ hu₄
            have hL₄ := loc_modifies hLi₄ hmod₄.unchanged (fun j _ o' hf => by
              rcases hf with ⟨hbh, _, _⟩ | ⟨hbk, _, _⟩ | ⟨hbv, _, _⟩
              · have hbh' : m.nextblock + j = bh := hbh
                exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbh' ▸ hbv_h)
              · have hbk' : m.nextblock + j = bk := hbk
                exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbk' ▸ hbv_k)
              · have hbv' : m.nextblock + j = bv := hbv
                exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbv' ▸ hbv_v))
            have hpk₄ : PermsGe (fun _ _ => True) m m₄ := hLi₄.pk_call hpk₄ hmod₄.unchanged hpg₄
            csp_steps
            csp_set'
            intro m₅ hL₅ hs₅
            have hpk₅ : PermsGe (fun _ _ => True) m m₅ := pk_store hpk₄ hs₅
            have hat₅ : HeapAt m₅ bh oh bk ok bv ov (swapL ks i (2 * i + 2))
                (swapL vs i (2 * i + 2)) sz := by
              have hpos5 : 1 ≤ m.nextblock + idx fn_sift_down 82 := hL₅.local_pos _
              have hu₅ : Mem.UnchangedOn
                  (heapFP bh oh bk ok bv ov (swapL ks i (2 * i + 2)).length) m₄ m₅ :=
                storeUnchangedOn hpos5 hs₅ (fun o _ _ hFP => by
                  rcases hFP with ⟨hbh, _, _⟩ | ⟨hbk, _, _⟩ | ⟨hbv, _, _⟩
                  · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbh ▸ hbv_h)
                  · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbk ▸ hbv_k)
                  · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbv ▸ hbv_v))
              exact heapAt_unchanged hat₄ hu₅ (fun _ _ hP => hP)
            csp_steps
            refine ih E0 m₅ ⟨rfl, swapL ks i (2 * i + 2), swapL vs i (2 * i + 2), 2 * i + 2,
              some (.Vint (Wrd.repr 32 ((2 : Int) * (i : Int) + 1))),
              some (.Vint (Wrd.repr 32 (2 * i + 2 : Int))),
              hat₅, ?_, ?_, (by rw [swapL_length]; exact hr_len),
              downInv_swap hi_cap' hr_len hdown (Or.inr rfl) hr2n ⟨fun _ => Int.le_trans (Int.le_of_lt hlt2) (Int.le_refl _), fun _ => Int.le_refl _⟩ (Int.lt_trans hlt2 hlt1),
              fun k w => Iff.trans (inHeap_swapL hi_sz hr2n hi_cap'
                (by rw [hatᵢ₂.lenv]; exact hi_cap') hr_len
                (by rw [hatᵢ₂.lenv]; exact hr_len) k w) (hiff k w),
              hpk₅, ?_⟩
            · rw [swapL_length]; exact hkl
            · rw [swapL_length]; exact hvl
            · have hW₁₀ : ∀ b o, (fun b o => heapFP bh oh bk ok bv ov ks0.length b o ∨
                  heapFP bh oh bk ok bv ov ks.length b o) b o →
                  heapFP bh oh bk ok bv ov ks0.length b o := by
                intro b o h
                rcases h with h | h
                · exact h
                · rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
                  · exact Or.inl ⟨rfl, h1, h2⟩
                  · exact Or.inr (Or.inl ⟨rfl, h1, by have := hkl; omega⟩)
                  · exact Or.inr (Or.inr ⟨rfl, h1, by have := hkl; omega⟩)
              have hLm := hL₅.mono hW₁₀
              have hidx92 : idx fn_sift_down 92 = 5 := by decide +kernel
              have hidx85 : idx fn_sift_down 85 = 4 := by decide +kernel
              have hidx82 : idx fn_sift_down 82 = 1 := by decide +kernel
              rw [hidx92, hidx85, hidx82] at hLm
              show Loc (globalenvC p) fn_sift_down e m _ m₅ _
              rw [show (2 : Int) * (i : Int) + 1 + 1 = ((2 * i + 2 : Nat) : Int) by omega] at hLm
              exact hLm
        ·
          intro hge2
          simp only [decide_eq_false_iff_not] at hge2
          have hge2' : ks.getD (2 * i + 1) 0 ≤ ks.getD (2 * i + 2) 0 := by omega
          csp_steps
          csp_steps
          csp_simple
          csp_int
          apply wp_val_if (boolVal_ofBool _ _ _ _)
          · intro heq
            simp only [decide_eq_true_eq] at heq
            omega
          · intro _
            csp_steps
            csp_call hswap_ok
            refine ⟨⟨⟨bh, oh, bk, ok, bv, ov, ks, vs, sz⟩, i, 2 * i + 1⟩,
              ⟨by rw [show (2 : Int) * (i : Int) + 1 = ((2 * i + 1 : Nat) : Int) by omega], hatᵢ₃, hi_sz, hl_sz⟩, ?_⟩
            rintro t₁ v m₄ ⟨rfl, rfl, hat₄, hmod₄, hpg₄⟩ hu₄
            have hL₄ := loc_modifies hLi₃ hmod₄.unchanged (fun j _ o' hf => by
              rcases hf with ⟨hbh, _, _⟩ | ⟨hbk, _, _⟩ | ⟨hbv, _, _⟩
              · have hbh' : m.nextblock + j = bh := hbh
                exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbh' ▸ hbv_h)
              · have hbk' : m.nextblock + j = bk := hbk
                exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbk' ▸ hbv_k)
              · have hbv' : m.nextblock + j = bv := hbv
                exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbv' ▸ hbv_v))
            have hpk₄ : PermsGe (fun _ _ => True) m m₄ := hLi₃.pk_call hpk₃ hmod₄.unchanged hpg₄
            csp_steps
            csp_set'
            intro m₅ hL₅ hs₅
            have hpk₅ : PermsGe (fun _ _ => True) m m₅ := pk_store hpk₄ hs₅
            have hat₅ : HeapAt m₅ bh oh bk ok bv ov (swapL ks i (2 * i + 1))
                (swapL vs i (2 * i + 1)) sz := by
              have hpos5 : 1 ≤ m.nextblock + idx fn_sift_down 82 := hL₅.local_pos _
              have hu₅ : Mem.UnchangedOn
                  (heapFP bh oh bk ok bv ov (swapL ks i (2 * i + 1)).length) m₄ m₅ :=
                storeUnchangedOn hpos5 hs₅ (fun o _ _ hFP => by
                  rcases hFP with ⟨hbh, _, _⟩ | ⟨hbk, _, _⟩ | ⟨hbv, _, _⟩
                  · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbh ▸ hbv_h)
                  · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbk ▸ hbv_k)
                  · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbv ▸ hbv_v))
              exact heapAt_unchanged hat₄ hu₅ (fun _ _ hP => hP)
            csp_steps
            refine ih E0 m₅ ⟨rfl, swapL ks i (2 * i + 1), swapL vs i (2 * i + 1), 2 * i + 1,
              some (.Vint (Wrd.repr 32 ((2 : Int) * (i : Int) + 1))),
              some (.Vint (Wrd.repr 32 (2 * i + 1 : Int))),
              hat₅, ?_, ?_, (by rw [swapL_length]; exact hl_len),
              downInv_swap hi_cap' hl_len hdown (Or.inl rfl) hl_sz ⟨fun _ => Int.le_refl _, fun _ => hge2'⟩ hlt1,
              fun k w => Iff.trans (inHeap_swapL hi_sz hl_sz hi_cap'
                (by rw [hatᵢ₂.lenv]; exact hi_cap') hl_len
                (by rw [hatᵢ₂.lenv]; exact hl_len) k w) (hiff k w),
              hpk₅, ?_⟩
            · rw [swapL_length]; exact hkl
            · rw [swapL_length]; exact hvl
            · have hW₁₀ : ∀ b o, (fun b o => heapFP bh oh bk ok bv ov ks0.length b o ∨
                  heapFP bh oh bk ok bv ov ks.length b o) b o →
                  heapFP bh oh bk ok bv ov ks0.length b o := by
                intro b o h
                rcases h with h | h
                · exact h
                · rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
                  · exact Or.inl ⟨rfl, h1, h2⟩
                  · exact Or.inr (Or.inl ⟨rfl, h1, by have := hkl; omega⟩)
                  · exact Or.inr (Or.inr ⟨rfl, h1, by have := hkl; omega⟩)
              have hLm := hL₅.mono hW₁₀
              have hidx92 : idx fn_sift_down 92 = 5 := by decide +kernel
              have hidx85 : idx fn_sift_down 85 = 4 := by decide +kernel
              have hidx82 : idx fn_sift_down 82 = 1 := by decide +kernel
              rw [hidx92, hidx85, hidx82] at hLm
              show Loc (globalenvC p) fn_sift_down e m _ m₅ _
              rw [show (2 : Int) * (i : Int) + 1 = ((2 * i + 1 : Nat) : Int) by omega] at hLm
              exact hLm
      ·
        rw [if_neg (fun h => hr2 (by
          have : decide ((2 : Int) * (i : Int) + 1 + 1 < (sz : Int)) = true := h
          exact decide_eq_true_iff.1 this))]
        apply wp_val_if rfl
        · intro hcontra; cases hcontra
        · intro _
          csp_steps
          csp_steps
          csp_simple
          csp_int
          apply wp_val_if (boolVal_ofBool _ _ _ _)
          · intro heq
            simp only [decide_eq_true_eq] at heq
            omega
          · intro _
            csp_steps
            csp_call hswap_ok
            refine ⟨⟨⟨bh, oh, bk, ok, bv, ov, ks, vs, sz⟩, i, 2 * i + 1⟩,
              ⟨by rw [show (2 : Int) * (i : Int) + 1 = ((2 * i + 1 : Nat) : Int) by omega], hatᵢ₃, hi_sz, hl_sz⟩, ?_⟩
            rintro t₁ v m₄ ⟨rfl, rfl, hat₄, hmod₄, hpg₄⟩ hu₄
            have hL₄ := loc_modifies hLi₃ hmod₄.unchanged (fun j _ o' hf => by
              rcases hf with ⟨hbh, _, _⟩ | ⟨hbk, _, _⟩ | ⟨hbv, _, _⟩
              · have hbh' : m.nextblock + j = bh := hbh
                exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbh' ▸ hbv_h)
              · have hbk' : m.nextblock + j = bk := hbk
                exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbk' ▸ hbv_k)
              · have hbv' : m.nextblock + j = bv := hbv
                exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbv' ▸ hbv_v))
            have hpk₄ : PermsGe (fun _ _ => True) m m₄ := hLi₃.pk_call hpk₃ hmod₄.unchanged hpg₄
            csp_steps
            csp_set'
            intro m₅ hL₅ hs₅
            have hpk₅ : PermsGe (fun _ _ => True) m m₅ := pk_store hpk₄ hs₅
            have hat₅ : HeapAt m₅ bh oh bk ok bv ov (swapL ks i (2 * i + 1))
                (swapL vs i (2 * i + 1)) sz := by
              have hpos5 : 1 ≤ m.nextblock + idx fn_sift_down 82 := hL₅.local_pos _
              have hu₅ : Mem.UnchangedOn
                  (heapFP bh oh bk ok bv ov (swapL ks i (2 * i + 1)).length) m₄ m₅ :=
                storeUnchangedOn hpos5 hs₅ (fun o _ _ hFP => by
                  rcases hFP with ⟨hbh, _, _⟩ | ⟨hbk, _, _⟩ | ⟨hbv, _, _⟩
                  · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbh ▸ hbv_h)
                  · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbk ▸ hbv_k)
                  · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbv ▸ hbv_v))
              exact heapAt_unchanged hat₄ hu₅ (fun _ _ hP => hP)
            csp_steps
            refine ih E0 m₅ ⟨rfl, swapL ks i (2 * i + 1), swapL vs i (2 * i + 1), 2 * i + 1,
              some (.Vint (Wrd.repr 32 ((2 : Int) * (i : Int) + 1))),
              some (.Vint (Wrd.repr 32 (2 * i + 1 : Int))),
              hat₅, ?_, ?_, (by rw [swapL_length]; exact hl_len),
              downInv_swap hi_cap' hl_len hdown (Or.inl rfl) hl_sz ⟨fun _ => Int.le_refl _, fun h2 => by omega⟩ hlt1,
              fun k w => Iff.trans (inHeap_swapL hi_sz hl_sz hi_cap'
                (by rw [hatᵢ₂.lenv]; exact hi_cap') hl_len
                (by rw [hatᵢ₂.lenv]; exact hl_len) k w) (hiff k w),
              hpk₅, ?_⟩
            · rw [swapL_length]; exact hkl
            · rw [swapL_length]; exact hvl
            · have hW₁₀ : ∀ b o, (fun b o => heapFP bh oh bk ok bv ov ks0.length b o ∨
                  heapFP bh oh bk ok bv ov ks.length b o) b o →
                  heapFP bh oh bk ok bv ov ks0.length b o := by
                intro b o h
                rcases h with h | h
                · exact h
                · rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
                  · exact Or.inl ⟨rfl, h1, h2⟩
                  · exact Or.inr (Or.inl ⟨rfl, h1, by have := hkl; omega⟩)
                  · exact Or.inr (Or.inr ⟨rfl, h1, by have := hkl; omega⟩)
              have hLm := hL₅.mono hW₁₀
              have hidx92 : idx fn_sift_down 92 = 5 := by decide +kernel
              have hidx85 : idx fn_sift_down 85 = 4 := by decide +kernel
              have hidx82 : idx fn_sift_down 82 = 1 := by decide +kernel
              rw [hidx92, hidx85, hidx82] at hLm
              show Loc (globalenvC p) fn_sift_down e m _ m₅ _
              rw [show (2 : Int) * (i : Int) + 1 = ((2 * i + 1 : Nat) : Int) by omega] at hLm
              exact hLm
    ·
      intro hge1
      simp only [decide_eq_false_iff_not] at hge1
      have hge1' : ks.getD i 0 ≤ ks.getD (2 * i + 1) 0 := by omega
      have hlki₂ : Mem.loadv .Mint32 mi₂ (.Vptr bk (Ptrofs.add ok
          (Ptrofs.mul (Ptrofs.repr (sizeof (globalenvC p).genvCenv T0))
            (ptrofsOfInt .Signed (Wrd.repr 32 (i : Int)))))) =
          some (.Vint (Wrd.repr 32 (ks.getD i 0))) := hlki
      csp_steps
      csp_seqand
      rw [lt_repr32 (show InInt ((2 : Int) * (i : Int) + 1 + 1) from ⟨by omega, by omega⟩)
        (show InInt (sz : Int) from ⟨by omega, hsz_int2⟩)]
      by_cases hr2 : (2 : Int) * (i : Int) + 1 + 1 < (sz : Int)
      · have hr2n : 2 * i + 2 < sz := by omega
        have hr_len : 2 * i + 2 < ks.length := by omega
        have hr_int : 2 * i + 2 ≤ 2147483647 := Nat.le_trans (Nat.le_of_lt hr_len) hcap2
        have hlkr₂ : Mem.loadv .Mint32 mi₂ (.Vptr bk (Ptrofs.add ok
            (Ptrofs.mul (Ptrofs.repr (sizeof (globalenvC p).genvCenv T0))
              (ptrofsOfInt .Signed (Wrd.repr 32 ((2 : Int) * (i : Int) + 1 + 1)))))) =
            some (.Vint (Wrd.repr 32 (ks.getD (2 * i + 2) 0))) := by
          rw [show (2 : Int) * (i : Int) + 1 + 1 = ((2 * i + 2 : Nat) : Int) by omega]
          show Mem.load .Mint32 mi₂ bk _ = _
          rw [idx_unsigned_sz_dj ok hr_len hr_int hsz_T0 hatᵢ₂.bndk]
          exact arrCap_load_cell hatᵢ₂.keyA hr2n
        have hkr_int : InInt (ks.getD (2 * i + 2) 0) := hatᵢ₂.keyA.ints _ hr2n
        rw [if_pos (decide_eq_true hr2)]
        csp_paren
        · show Mem.load .Mint32 mi₂ bk _ = _
          rw [hge_p, hsz_T0, ptrofsOfInt_signed]
          rw [show (2 : Int) * (i : Int) + 1 + 1 = ((2 * i + 2 : Nat) : Int) by omega]
          rw [idx_unsigned_dj ok hr_len hr_int hatᵢ₂.bndk]
          exact arrCap_load_cell hatᵢ₂.keyA hr2n
        all_goals csp_eval
        csp_norm
        csp_int
        apply wp_val_if (boolVal_ofBool _ _ _ _)
        ·
          intro hlt2
          simp only [decide_eq_true_eq] at hlt2
          csp_steps
          csp_set'
          intro mi₄ hLi₄ hs₄
          have hpk₄ : PermsGe (fun _ _ => True) m mi₄ := pk_store hpk₂ hs₄
          have hatᵢ₄ : HeapAt mi₄ bh oh bk ok bv ov ks vs sz := by
            have hpos4 : 1 ≤ m.nextblock + idx fn_sift_down 92 := hLi₄.local_pos _
            have hu₄ : Mem.UnchangedOn (heapFP bh oh bk ok bv ov ks.length) mi₂ mi₄ :=
              storeUnchangedOn hpos4 hs₄ (fun o _ _ hFP => by
                rcases hFP with ⟨hbh, _, _⟩ | ⟨hbk, _, _⟩ | ⟨hbv, _, _⟩
                · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbh ▸ hbv_h)
                · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbk ▸ hbv_k)
                · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbv ▸ hbv_v))
            exact heapAt_unchanged hatᵢ₂ hu₄ (fun _ _ hP => hP)
          csp_steps
          csp_simple
          csp_int
          apply wp_val_if (boolVal_ofBool _ _ _ _)
          · intro heq
            simp only [decide_eq_true_eq] at heq
            omega
          · intro _
            csp_steps
            csp_call hswap_ok
            refine ⟨⟨⟨bh, oh, bk, ok, bv, ov, ks, vs, sz⟩, i, 2 * i + 2⟩,
              ⟨by rw [show (2 : Int) * (i : Int) + 1 + 1 = ((2 * i + 2 : Nat) : Int) by omega], hatᵢ₄, hi_sz, hr2n⟩, ?_⟩
            rintro t₁ v m₄ ⟨rfl, rfl, hat₄, hmod₄, hpg₄⟩ hu₄
            have hL₄ := loc_modifies hLi₄ hmod₄.unchanged (fun j _ o' hf => by
              rcases hf with ⟨hbh, _, _⟩ | ⟨hbk, _, _⟩ | ⟨hbv, _, _⟩
              · have hbh' : m.nextblock + j = bh := hbh
                exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbh' ▸ hbv_h)
              · have hbk' : m.nextblock + j = bk := hbk
                exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbk' ▸ hbv_k)
              · have hbv' : m.nextblock + j = bv := hbv
                exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbv' ▸ hbv_v))
            have hpk₄ : PermsGe (fun _ _ => True) m m₄ := hLi₄.pk_call hpk₄ hmod₄.unchanged hpg₄
            csp_steps
            csp_set'
            intro m₅ hL₅ hs₅
            have hpk₅ : PermsGe (fun _ _ => True) m m₅ := pk_store hpk₄ hs₅
            have hat₅ : HeapAt m₅ bh oh bk ok bv ov (swapL ks i (2 * i + 2))
                (swapL vs i (2 * i + 2)) sz := by
              have hpos5 : 1 ≤ m.nextblock + idx fn_sift_down 82 := hL₅.local_pos _
              have hu₅ : Mem.UnchangedOn
                  (heapFP bh oh bk ok bv ov (swapL ks i (2 * i + 2)).length) m₄ m₅ :=
                storeUnchangedOn hpos5 hs₅ (fun o _ _ hFP => by
                  rcases hFP with ⟨hbh, _, _⟩ | ⟨hbk, _, _⟩ | ⟨hbv, _, _⟩
                  · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbh ▸ hbv_h)
                  · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbk ▸ hbv_k)
                  · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbv ▸ hbv_v))
              exact heapAt_unchanged hat₄ hu₅ (fun _ _ hP => hP)
            csp_steps
            refine ih E0 m₅ ⟨rfl, swapL ks i (2 * i + 2), swapL vs i (2 * i + 2), 2 * i + 2,
              some (.Vint (Wrd.repr 32 ((2 : Int) * (i : Int) + 1))),
              some (.Vint (Wrd.repr 32 (2 * i + 2 : Int))),
              hat₅, ?_, ?_, (by rw [swapL_length]; exact hr_len),
              downInv_swap hi_cap' hr_len hdown (Or.inr rfl) hr2n ⟨fun _ => Int.le_trans (Int.le_of_lt hlt2) hge1', fun _ => Int.le_refl _⟩ hlt2,
              fun k w => Iff.trans (inHeap_swapL hi_sz hr2n hi_cap'
                (by rw [hatᵢ₂.lenv]; exact hi_cap') hr_len
                (by rw [hatᵢ₂.lenv]; exact hr_len) k w) (hiff k w),
              hpk₅, ?_⟩
            · rw [swapL_length]; exact hkl
            · rw [swapL_length]; exact hvl
            · have hW₁₀ : ∀ b o, (fun b o => heapFP bh oh bk ok bv ov ks0.length b o ∨
                  heapFP bh oh bk ok bv ov ks.length b o) b o →
                  heapFP bh oh bk ok bv ov ks0.length b o := by
                intro b o h
                rcases h with h | h
                · exact h
                · rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
                  · exact Or.inl ⟨rfl, h1, h2⟩
                  · exact Or.inr (Or.inl ⟨rfl, h1, by have := hkl; omega⟩)
                  · exact Or.inr (Or.inr ⟨rfl, h1, by have := hkl; omega⟩)
              have hLm := hL₅.mono hW₁₀
              have hidx92 : idx fn_sift_down 92 = 5 := by decide +kernel
              have hidx85 : idx fn_sift_down 85 = 4 := by decide +kernel
              have hidx82 : idx fn_sift_down 82 = 1 := by decide +kernel
              rw [hidx92, hidx85, hidx82] at hLm
              show Loc (globalenvC p) fn_sift_down e m _ m₅ _
              rw [show (2 : Int) * (i : Int) + 1 + 1 = ((2 * i + 2 : Nat) : Int) by omega] at hLm
              exact hLm
        ·
          intro hge2
          simp only [decide_eq_false_iff_not] at hge2
          have hge2' : ks.getD i 0 ≤ ks.getD (2 * i + 2) 0 := by omega
          csp_steps
          csp_simple
          csp_int
          apply wp_val_if (boolVal_ofBool _ _ _ _)
          · intro heq
            csp_steps
            apply wp_ret_none_loc hLi₂ rfl
            intro m' hu' hu''
            have hord : HeapOrd ks sz :=
              heapOrd_of_downInv hdown (Or.inr ⟨hge1', fun _ => hge2'⟩)
            have hat' : HeapAt m' bh oh bk ok bv ov ks vs sz :=
              heapAt_unchanged hatᵢ₂ hu'' (fun b o hFP => by
                rcases hFP with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
                · exact hbv_h
                · exact hbv_k
                · exact hbv_v)
            have hpk' : PermsGe (fun _ _ => True) m m' := hLi₂.pk_ret hpk₂ hu''
            exact siftPost_exit_dj hord hiff hkl hvl hat' ⟨hu'⟩
              (fun b' o' k q _ hq => hpk' b' o' k q trivial hq)
          · intro hne
            simp only [decide_eq_false_iff_not] at hne
            exfalso
            exact hne trivial
      ·
        rw [if_neg (fun h => hr2 (by
          have : decide ((2 : Int) * (i : Int) + 1 + 1 < (sz : Int)) = true := h
          exact decide_eq_true_iff.1 this))]
        apply wp_val_if rfl
        · intro hcontra; cases hcontra
        · intro _
          csp_steps
          csp_simple
          csp_int
          apply wp_val_if (boolVal_ofBool _ _ _ _)
          · intro heq
            csp_steps
            apply wp_ret_none_loc hLi₂ rfl
            intro m' hu' hu''
            have hord : HeapOrd ks sz :=
              heapOrd_of_downInv hdown (Or.inr ⟨hge1', fun h2 => by omega⟩)
            have hat' : HeapAt m' bh oh bk ok bv ov ks vs sz :=
              heapAt_unchanged hatᵢ₂ hu'' (fun b o hFP => by
                rcases hFP with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
                · exact hbv_h
                · exact hbv_k
                · exact hbv_v)
            have hpk' : PermsGe (fun _ _ => True) m m' := hLi₂.pk_ret hpk₂ hu''
            exact siftPost_exit_dj hord hiff hkl hvl hat' ⟨hu'⟩
              (fun b' o' k q _ hq => hpk' b' o' k q trivial hq)
          · intro hne
            simp only [decide_eq_false_iff_not] at hne
            exfalso
            exact hne trivial
  ·
    intro hge
    simp only [decide_eq_false_iff_not] at hge
    have hge' : sz ≤ 2 * i + 1 := by
      have h1 : ¬ (2 : Int) * (i : Int) + 1 < (sz : Int) := hge
      omega
    csp_steps
    apply wp_skip_ret_loc hLi
    intro m' hu' hu''
    have hord : HeapOrd ks sz := heapOrd_of_downInv hdown (Or.inl hge')
    have hat' : HeapAt m' bh oh bk ok bv ov ks vs sz :=
      heapAt_unchanged hatᵢ hu'' (fun b o hFP => by
        rcases hFP with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
        · exact hbv_h
        · exact hbv_k
        · exact hbv_v)
    have hpk' : PermsGe (fun _ _ => True) m m' := hLi.pk_ret hpkᵢ hu''
    exact siftPost_exit_dj hord hiff hkl hvl hat' ⟨hu'⟩
      (fun b' o' k q _ hq => hpk' b' o' k q trivial hq)

theorem push_body_pp (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true)
    (h_swap : AnyClient.LibCallee p "swap" fdC_swap)
    (h_sift_up : AnyClient.LibCallee p "sift_up" fdC_sift_up)
    (hag : AnyClient.CeAgree (globalenvC p).genvCenv ceDijk tagsDijk) :
    Transport.SpecOK S p fdC_push (pushSpec.full (globalenvC p) fdC_push) := by
  have hup_ok := sift_up_core_pp S hS hp h_swap hag
  obtain ⟨bsu, hsym_su, hfun_su⟩ := sift_up_callee_facts_pp h_sift_up
  refine specOK_client (hS := hS) (hp := hp) ?_
  rintro m args ⟨hx, kv, vv⟩ hpre hflat n
  obtain ⟨rfl, hat, hord0, hszlt, hki, hvi⟩ := hpre
  obtain ⟨bh, oh, bk, ok, bv, ov, ks, vs, sz⟩ := hx
  dsimp only [HeapX.at, HeapX.fp] at hat ⊢
  replace hord0 : HeapOrd ks sz := hord0
  replace hszlt : sz < ks.length := hszlt
  replace hki : WP.IsInt kv := hki
  replace hvi : WP.IsInt vv := hvi
  have hsz_T0 := sizeof_T0_dj (ge := globalenvC p) hag
  have hge_p : (AnyClient.Ctx.ofClient S hS p hp).ge.genvCenv = (globalenvC p).genvCenv := rfl
  have hbv_h : bh < m.nextblock := LibMem.validBlock_iff.1 hat.validh
  have hbv_k : bk < m.nextblock := LibMem.validBlock_iff.1 hat.validk
  have hbv_v : bv < m.nextblock := LibMem.validBlock_iff.1 hat.validv
  have hszlen : (ks.set sz kv).length = ks.length := List.length_set
  have hvslen : (vs.set sz vv).length = vs.length := List.length_set
  have hszltV : sz < vs.length := by rw [hat.lenv]; exact hszlt
  have hcap2 : ks.length ≤ 2147483647 := (lenBound_dj hat.capB).1
  have hsz_int : sz ≤ 2147483647 := Nat.le_trans (Nat.le_of_lt hszlt) hcap2
  have hva0 := heapSizeWritable_pp hat
  unfold fdC_push
  refine wp_entry_loc_client (f := fn_push) entry0_push frame0_push
    (agree_of_hag (ge := globalenvC p) hag (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) rfl hflat.1
    fun e m₂ hL => ?_
  have hat₂ : HeapAt m₂ bh oh bk ok bv ov ks vs sz := heapAt_entry_dj hL hat
  have hpk₀ : PermsGe (fun _ _ => True) m m₂ := hL.pk_entry
  have hldkey₂ : Mem.loadv .Mptr m₂ (fldPtr bh oh 0) = some (.Vptr bk ok) := hat₂.ldkey

  csp_steps
  csp_set'
  intro m₃ hL₃ hs₃
  have hpk₃ : PermsGe (fun _ _ => True) m m₃ := pk_store hpk₀ hs₃
  have hat₃ : HeapAt m₃ bh oh bk ok bv ov ks vs sz := heapAt_entry_dj hL₃ hat
  have hldvert₃ : Mem.loadv .Mptr m₃ (fldPtr bh oh 8) = some (.Vptr bv ov) := hat₃.ldvert

  csp_steps
  csp_set'
  intro m₄ hL₄ hs₄
  have hpk₄ : PermsGe (fun _ _ => True) m m₄ := pk_store hpk₃ hs₄
  have hat₄ : HeapAt m₄ bh oh bk ok bv ov ks vs sz := heapAt_entry_dj hL₄ hat
  have hldsize₄ : Mem.loadv .Mint32 m₄ (fldPtr bh oh 16) =
      some (.Vint (Wrd.repr 32 (sz : Int))) := hat₄.ldsize

  csp_steps
  csp_set'
  intro m₅ hL₅ hs₅
  have hpk₅ : PermsGe (fun _ _ => True) m m₅ := pk_store hpk₄ hs₅
  have hat₅ : HeapAt m₅ bh oh bk ok bv ov ks vs sz := heapAt_entry_dj hL₅ hat

  csp_steps
  csp_store
  · rw [hge_p, idx_unsigned_sz_dj ok hszlt hsz_int hsz_T0 hat₅.bndk]
    exact hat₅.keyA.writable sz hszlt
  · intro m₆ hs₆
    rw [hge_p, idx_unsigned_sz_dj ok hszlt hsz_int hsz_T0 hat₅.bndk] at hs₆
    obtain ⟨hkeyA₆, hvertA₆, hldk₆, hldv₆, hlds₆, hrw₆, hvbh₆, hvbk₆, hvbv₆⟩ :=
      heapAt_key_store_extend hat₅ hszlt hki hs₆
    have hL₆ := loc_store_caller hL₅ hs₆ hat.posk hbv_k
    have hpk₆ : PermsGe (fun _ _ => True) m m₆ := pk_store hpk₅ hs₆

    csp_steps
    csp_store
    · rw [hge_p, idx_unsigned_sz_dj ov hszltV hsz_int hsz_T0 hat₅.bndv]
      exact hvertA₆.writable sz hszltV
    · intro m₇ hs₇
      rw [hge_p, idx_unsigned_sz_dj ov hszltV hsz_int hsz_T0 hat₅.bndv] at hs₇
      have hvertA₇ : ArrCap m₇ bv (Ptrofs.unsigned ov) (vs.set sz vv) (sz + 1) :=
        arrCap_store_extend hvertA₆ hszltV hvi hat.posv hs₇
      have hkeyA₇ : ArrCap m₇ bk (Ptrofs.unsigned ok) (ks.set sz kv) (sz + 1) := by
        have hdkv' : RangesDisjoint bk (Ptrofs.unsigned ok) (4 * (ks.set sz kv).length) bv
            (Ptrofs.unsigned ov) (4 * vs.length) := by
          rw [hszlen]; exact hat₅.disj_kv
        have hdk : RangesDisjoint bk (Ptrofs.unsigned ok) (4 * (ks.set sz kv).length) bv
            (Ptrofs.unsigned ov + 4 * (sz : Int)) 4 :=
          rangesDisj_sub_pp hdkv' (by omega) (by omega)
        exact arrCap_store_other_range hkeyA₆ (by rw [hszlen]; omega) hs₇ hat.posv
          hdk (by omega) (by simp only [MemoryChunk.size]; omega)
      have hL₇ := loc_store_caller hL₆ hs₇ hat.posv hbv_v
      have hpk₇ : PermsGe (fun _ _ => True) m m₇ := pk_store hpk₆ hs₇
      have hat₇ : HeapAt m₇ bh oh bk ok bv ov (ks.set sz kv) (vs.set sz vv) sz := by
        have hsep : ∀ {chunk : MemoryChunk} {c : Int} {w : Val},
            0 ≤ c → c + chunk.size ≤ 24 → Mem.loadv chunk m₆ (fldPtr bh oh c) = some w →
            Mem.loadv chunk m₇ (fldPtr bh oh c) = some w := fun hc0 hc hl =>
          fldLoad_store_arr_pp hat₅.disj_hv.1 hat₅.bndh (by omega)
            (by simp only [MemoryChunk.size]; omega) hat.posv hs₇ hc0 hc hl
        exact ⟨hsep (by omega) (by simp only [MemoryChunk.size]; omega) hldk₆,
          hsep (by omega) (by simp only [MemoryChunk.size]; omega) hldv₆,
          hsep (by omega) (by simp only [MemoryChunk.size]; omega) hlds₆,
          by rw [Mem.rangePerm_store hs₇]; exact hrw₆,
          ⟨hkeyA₇.writable, fun i hi => hkeyA₇.load i (by omega),
            fun i hi => hkeyA₇.ints i (by omega)⟩,
          ⟨hvertA₇.writable, fun i hi => hvertA₇.load i (by omega),
            fun i hi => hvertA₇.ints i (by omega)⟩,
          by simp [hat.lenv], by simpa using hat.szle, by simpa using hat.capB, hat.bndh,
          by simpa using hat.bndk, by simpa using hat.bndv, by simpa using hat.disj_hk,
          by simpa using hat.disj_hv, by simpa using hat.disj_kv, hat.posh, hat.posk, hat.posv,
          by rw [Mem.validBlock_store hs₇]; exact hvbh₆,
          by rw [Mem.validBlock_store hs₇]; exact hvbk₆,
          by rw [Mem.validBlock_store hs₇]; exact hvbv₆⟩
      have hva₇ : Mem.validAccess m₇ .Mint32 bh (Ptrofs.unsigned oh + 16) .Writable = true :=
        WP.validAccess_pk hpk₇ (fun _ _ _ => trivial) hva0

      csp_steps
      csp_store
      · rw [fldPtr_unsigned (by omega) (by have := hat.bndh; omega)]
        exact hva₇
      · intro m₈ hs₈
        rw [fldPtr_unsigned (by omega) (by have := hat.bndh; omega)] at hs₈
        have hs₈' : Mem.store .Mint32 m₇ bh (Ptrofs.unsigned oh + 16)
            (.Vint (Wrd.repr 32 ((sz + 1 : Nat) : Int))) = some m₈ := by
          have hc : ((sz + 1 : Nat) : Int) = (sz : Int) + 1 := by omega
          rw [hc]; exact hs₈
        have hL₈ := loc_store_caller hL₇ hs₈' hat.posh hbv_h
        have hpk₈ : PermsGe (fun _ _ => True) m m₈ := pk_store hpk₇ hs₈'
        have hat₈ : HeapAt m₈ bh oh bk ok bv ov (ks.set sz kv) (vs.set sz vv) (sz + 1) := by
          refine heapAt_store_size_of hat₇ hs₈' ?_ ?_ (by rw [hszlen]; omega)
          · have hdk : RangesDisjoint bk (Ptrofs.unsigned ok) (4 * (ks.set sz kv).length) bh
                (Ptrofs.unsigned oh + 16) 4 :=
              rangesDisj_sub_pp (rangesDisjoint_symm hat₇.disj_hk.1) (by omega) (by omega)
            exact arrCap_store_other_range hkeyA₇ (by rw [hszlen]; omega) hs₈' hat.posh
              hdk (by omega) (by simp only [MemoryChunk.size]; omega)
          · have hdv : RangesDisjoint bv (Ptrofs.unsigned ov) (4 * (vs.set sz vv).length) bh
                (Ptrofs.unsigned oh + 16) 4 :=
              rangesDisj_sub_pp (rangesDisjoint_symm hat₇.disj_hv.1) (by omega) (by omega)
            exact arrCap_store_other_range hvertA₇ (by rw [hvslen, hat.lenv]; omega) hs₈' hat.posh
              hdv (by omega) (by simp only [MemoryChunk.size]; omega)

        csp_steps
        csp_call hup_ok
        refine ⟨⟨⟨bh, oh, bk, ok, bv, ov, ks.set sz kv, vs.set sz vv, sz + 1⟩, sz⟩,
          ⟨rfl, hat₈, by show sz < sz + 1; omega, upInvSub_set_snoc kv hord0 hszlt⟩, ?_⟩
        rintro t₁ v m₉ ⟨rfl, rfl, ks', vs', hat₉, hkl', hvl', hord', hiff', hmod₉, hpg₉⟩ hu₉
        have hL₉ := loc_modifies hL₈ hmod₉.unchanged (fun j _ o' hf => by
          rcases hf with ⟨hbh, _, _⟩ | ⟨hbk, _, _⟩ | ⟨hbv, _, _⟩
          · have hbh' : m.nextblock + j = bh := hbh
            exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbh' ▸ hbv_h)
          · have hbk' : m.nextblock + j = bk := hbk
            exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbk' ▸ hbv_k)
          · have hbv' : m.nextblock + j = bv := hbv
            exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbv' ▸ hbv_v))
        have hpk₉ : PermsGe (fun _ _ => True) m m₉ := hL₈.pk_call hpk₈ hmod₉.unchanged hpg₉
        have hL₉' := hL₉.mono (W' := heapFP bh oh bk ok bv ov ks.length) (by
          intro b o hW
          rcases hW with (((hf | ⟨rfl, h1, h2⟩) | ⟨rfl, h1, h2⟩) | ⟨rfl, h1, h2⟩) | hf
          · exact hf.elim
          · exact heapFP_key b o ⟨rfl, by omega, by simp only [MemoryChunk.size] at h2; omega⟩
          · exact Or.inr (Or.inr ⟨rfl, by omega, by simp only [MemoryChunk.size] at h2; omega⟩)
          · exact Or.inl ⟨rfl, by omega, by simp only [MemoryChunk.size] at h2; omega⟩
          · rcases hf with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
            · exact Or.inl ⟨rfl, h1, h2⟩
            · exact Or.inr (Or.inl ⟨rfl, h1, by dsimp only [] at h2; have := hszlen; omega⟩)
            · exact Or.inr (Or.inr ⟨rfl, h1, by dsimp only [] at h2; have := hszlen; omega⟩))
        csp_steps
        apply wp_skip_ret_loc hL₉'
        intro m' hu hu'
        have hat' : HeapAt m' bh oh bk ok bv ov ks' vs' (sz + 1) :=
          heapAt_unchanged hat₉ hu' (fun b o hFP => by
            rcases hFP with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
            · exact hbv_h
            · exact hbv_k
            · exact hbv_v)
        have hpk' : PermsGe (fun _ _ => True) m m' := hL₉'.pk_ret hpk₉ hu'
        refine ⟨rfl, rfl, ks', vs', hat', ?_, ?_, hord',
          fun k w => (hiff' k w).trans (inHeap_set_extend hszlt hszltV k w), ⟨hu⟩,
          fun b' o' kk q _ hq => hpk' b' o' kk q trivial hq⟩
        · rw [hszlen] at hkl'; exact hkl'
        · rw [hvslen] at hvl'; exact hvl'

theorem push_ok_lib (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true)
    (h_swap : AnyClient.LibCallee p "swap" fdC_swap)
    (h_sift_up : AnyClient.LibCallee p "sift_up" fdC_sift_up)
    (h_sift_down : AnyClient.LibCallee p "sift_down" fdC_sift_down)
    (h_pop : AnyClient.LibCallee p "pop" fdC_pop)
    (h_relax : AnyClient.LibCallee p "relax" fdC_relax)
    (h_dijkstra : AnyClient.LibCallee p "dijkstra" fdC_dijkstra)
    (hag : AnyClient.CeAgree (globalenvC p).genvCenv ceDijk tagsDijk) :
    Transport.SpecOK S p fdC_push (pushSpec.full (globalenvC p) fdC_push) :=
  push_body_pp S hS hp h_swap h_sift_up hag

theorem pop_body_pp (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true)
    (h_swap : AnyClient.LibCallee p "swap" fdC_swap)
    (h_sift_down : AnyClient.LibCallee p "sift_down" fdC_sift_down)
    (hag : AnyClient.CeAgree (globalenvC p).genvCenv ceDijk tagsDijk) :
    Transport.SpecOK S p fdC_pop (popSpec.full (globalenvC p) fdC_pop) := by
  have hdown_ok := sift_down_core_pp S hS hp h_swap hag
  obtain ⟨bsd, hsym_sd, hfun_sd⟩ := sift_down_callee_facts_pp h_sift_down
  refine specOK_client (hS := hS) (hp := hp) ?_
  rintro m args ⟨hx, bu, ou⟩ hpre hflat n
  obtain ⟨rfl, hat, hord0, hsz0, hout⟩ := hpre
  obtain ⟨bh, oh, bk, ok, bv, ov, ks, vs, sz⟩ := hx
  dsimp only [HeapX.at, HeapX.fp] at hat ⊢
  dsimp only [PopVars.outOk] at hout
  obtain ⟨hout_va, hout_bnd, hout_vb, hout_dh, hout_dk, hout_dv⟩ := hout
  replace hord0 : HeapOrd ks sz := hord0
  replace hsz0 : 0 < sz := hsz0
  replace hout_va : Mem.validAccess m .Mint32 bu (Ptrofs.unsigned ou) .Writable = true := hout_va
  replace hbu_pos_lt : 1 ≤ bu ∧ bu < m.nextblock := hout_vb
  replace hout_dh : StructDisjoint bh oh 24 bu (Ptrofs.unsigned ou) 4 := hout_dh
  replace hout_dk : RangesDisjoint bk (Ptrofs.unsigned ok) (4 * ks.length) bu
      (Ptrofs.unsigned ou) 4 := hout_dk
  replace hout_dv : RangesDisjoint bv (Ptrofs.unsigned ov) (4 * vs.length) bu
      (Ptrofs.unsigned ou) 4 := hout_dv
  obtain ⟨hbu_pos, hbu_lt⟩ := hbu_pos_lt
  have hsz_T0 := sizeof_T0_dj (ge := globalenvC p) hag
  have hge_p : (AnyClient.Ctx.ofClient S hS p hp).ge.genvCenv = (globalenvC p).genvCenv := rfl
  have hbv_h : bh < m.nextblock := LibMem.validBlock_iff.1 hat.validh
  have hbv_k : bk < m.nextblock := LibMem.validBlock_iff.1 hat.validk
  have hbv_v : bv < m.nextblock := LibMem.validBlock_iff.1 hat.validv
  have h0len : 0 < ks.length := Nat.lt_of_lt_of_le hsz0 hat.szle
  have h0lenV : 0 < vs.length := by rw [hat.lenv]; exact h0len
  have hszlt : sz - 1 < sz := by omega
  have hszSlen : sz - 1 < ks.length := Nat.lt_of_lt_of_le hszlt hat.szle
  have hszSlenV : sz - 1 < vs.length := by rw [hat.lenv]; exact hszSlen
  have hcap2 : ks.length ≤ 2147483647 := (lenBound_dj hat.capB).1
  have hsz_int : sz ≤ 2147483647 := Nat.le_trans hat.szle hcap2
  have hszm1_int : sz - 1 ≤ 2147483647 := by omega
  have hszlen0 : (ks.set 0 (ks.getD (sz - 1) 0)).length = ks.length := List.length_set
  have hszm1 : (sz : Int) - 1 = ((sz - 1 : Nat) : Int) := by omega
  have hva0 := heapSizeWritable_pp hat

  have hout_fp : ∀ x, Ptrofs.unsigned ou ≤ x → x < Ptrofs.unsigned ou + 4 →
      ¬ heapFP bh oh bk ok bv ov (ks.set 0 (ks.getD (sz - 1) 0)).length bu x := by
    intro x h1 h2 hfp
    have hdk' : RangesDisjoint bk (Ptrofs.unsigned ok)
        (4 * (ks.set 0 (ks.getD (sz - 1) 0)).length) bu (Ptrofs.unsigned ou) 4 := by
      rw [hszlen0]; exact hout_dk
    have hdv' : RangesDisjoint bv (Ptrofs.unsigned ov)
        (4 * (ks.set 0 (ks.getD (sz - 1) 0)).length) bu (Ptrofs.unsigned ou) 4 := by
      rw [hszlen0, ← hat.lenv]; exact hout_dv
    rcases hfp with hh | hk | hv
    · exact rangesDisjoint_locRange hout_dh.1 hh ⟨rfl, h1, h2⟩
    · exact rangesDisjoint_locRange hdk' hk ⟨rfl, h1, h2⟩
    · exact rangesDisjoint_locRange hdv' hv ⟨rfl, h1, h2⟩
  unfold fdC_pop
  refine wp_entry_loc_client (f := fn_pop) entry0_pop frame0_pop
    (agree_of_hag (ge := globalenvC p) hag (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    rfl hflat.1 fun e m₂ hL => ?_
  have hat₂ : HeapAt m₂ bh oh bk ok bv ov ks vs sz := heapAt_entry_dj hL hat
  have hpk₀ : PermsGe (fun _ _ => True) m m₂ := hL.pk_entry
  have hldkey₂ : Mem.loadv .Mptr m₂ (fldPtr bh oh 0) = some (.Vptr bk ok) := hat₂.ldkey

  csp_steps
  csp_set'
  intro m₃ hL₃ hs₃
  have hpk₃ : PermsGe (fun _ _ => True) m m₃ := pk_store hpk₀ hs₃
  have hat₃ : HeapAt m₃ bh oh bk ok bv ov ks vs sz := heapAt_entry_dj hL₃ hat
  have hldvert₃ : Mem.loadv .Mptr m₃ (fldPtr bh oh 8) = some (.Vptr bv ov) := hat₃.ldvert

  csp_steps
  csp_set'
  intro m₄ hL₄ hs₄
  have hpk₄ : PermsGe (fun _ _ => True) m m₄ := pk_store hpk₃ hs₄
  have hat₄ : HeapAt m₄ bh oh bk ok bv ov ks vs sz := heapAt_entry_dj hL₄ hat
  have hldsize₄ : Mem.loadv .Mint32 m₄ (fldPtr bh oh 16) =
      some (.Vint (Wrd.repr 32 (sz : Int))) := hat₄.ldsize

  csp_steps
  csp_set'
  intro m₅ hL₅ hs₅
  have hpk₅ : PermsGe (fun _ _ => True) m m₅ := pk_store hpk₄ hs₅
  have hat₅ : HeapAt m₅ bh oh bk ok bv ov ks vs sz := heapAt_entry_dj hL₅ hat
  have hlk0 : Mem.loadv .Mint32 m₅ (.Vptr bk (Ptrofs.add ok
      (Ptrofs.mul (Ptrofs.repr (sizeof (globalenvC p).genvCenv T0))
        (ptrofsOfInt .Signed (Wrd.repr 32 0))))) =
      some (.Vint (Wrd.repr 32 (ks.getD 0 0))) := by
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl]
    show Mem.load .Mint32 m₅ bk _ = _
    rw [idx_unsigned_sz_dj ok h0len (by omega) hsz_T0 hat₅.bndk]
    exact arrCap_load_cell hat₅.keyA hsz0

  csp_steps
  csp_set'
  intro m₆ hL₆ hs₆
  have hpk₆ : PermsGe (fun _ _ => True) m m₆ := pk_store hpk₅ hs₆
  have hat₆ : HeapAt m₆ bh oh bk ok bv ov ks vs sz := heapAt_entry_dj hL₆ hat
  have hlv0 : Mem.loadv .Mint32 m₆ (.Vptr bv (Ptrofs.add ov
      (Ptrofs.mul (Ptrofs.repr (sizeof (globalenvC p).genvCenv T0))
        (ptrofsOfInt .Signed (Wrd.repr 32 0))))) =
      some (.Vint (Wrd.repr 32 (vs.getD 0 0))) := by
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl]
    show Mem.load .Mint32 m₆ bv _ = _
    rw [idx_unsigned_sz_dj ov h0lenV (by omega) hsz_T0 hat₆.bndv]
    exact arrCap_load_cell hat₆.vertA hsz0
  have hva₆ : Mem.validAccess m₆ .Mint32 bu (Ptrofs.unsigned ou) .Writable = true :=
    WP.validAccess_pk hpk₆ (fun _ _ _ => trivial) hout_va

  csp_steps
  csp_store
  · intro m₇ hs₇
    have hL₇ := loc_store_caller hL₆ hs₇ hbu_pos hbu_lt
    have hpk₇ : PermsGe (fun _ _ => True) m m₇ := pk_store hpk₆ hs₇
    have hat₇ : HeapAt m₇ bh oh bk ok bv ov ks vs sz :=
      heapAt_store_cell_pp hat₆ hout_dh hout_dk hout_dv hbu_pos hs₇
    have hload₇ : Mem.load .Mint32 m₇ bu (Ptrofs.unsigned ou) =
        some (.Vint (Wrd.repr 32 (vs.getD 0 0))) := by
      rw [Mem.load_store_same hbu_pos hs₇]; rfl
    have hva₇ : Mem.validAccess m₇ .Mint32 bh (Ptrofs.unsigned oh + 16) .Writable = true :=
      WP.validAccess_pk hpk₇ (fun _ _ _ => trivial) hva0

    have hlkS₇ : Mem.load .Mint32 m₇ bk (Ptrofs.unsigned ok + 4 * ((sz - 1 : Nat) : Int)) =
        some (.Vint (Wrd.repr 32 (ks.getD (sz - 1) 0))) :=
      arrCap_load_cell hat₇.keyA hszlt
    have hlvS₇ : Mem.load .Mint32 m₇ bv (Ptrofs.unsigned ov + 4 * ((sz - 1 : Nat) : Int)) =
        some (.Vint (Wrd.repr 32 (vs.getD (sz - 1) 0))) :=
      arrCap_load_cell hat₇.vertA hszlt

    csp_steps
    csp_store
    · rw [fldPtr_unsigned (by omega) (by have := hat.bndh; omega)]
      exact hva₇
    · intro m₈ hs₈
      rw [fldPtr_unsigned (by omega) (by have := hat.bndh; omega)] at hs₈
      have hs₈' : Mem.store .Mint32 m₇ bh (Ptrofs.unsigned oh + 16)
          (.Vint (Wrd.repr 32 ((sz - 1 : Nat) : Int))) = some m₈ := by
        rw [← hszm1]; exact hs₈
      have hL₈ := loc_store_caller hL₇ hs₈' hat.posh hbv_h
      have hpk₈ : PermsGe (fun _ _ => True) m m₈ := pk_store hpk₇ hs₈'
      have hat₈ : HeapAt m₈ bh oh bk ok bv ov ks vs (sz - 1) :=
        heapAt_store_size_shrink hat₇ (by omega) hs₈'

      have hpsk : Mem.store .Mint32 m₇ bh (Ptrofs.unsigned oh + 16)
          (.Vint (Wrd.repr 32 ((sz - 1 : Nat) : Int))) = some m₈ := hs₈'
      have hlkS₈ : Mem.load .Mint32 m₈ bk (Ptrofs.unsigned ok + 4 * ((sz - 1 : Nat) : Int)) =
          some (.Vint (Wrd.repr 32 (ks.getD (sz - 1) 0))) := by
        apply Mem.load_store_other hat.posh hpsk hlkS₇
        rcases hat₇.disj_hk.1 with hb | hb | hb
        · exact .inl (Ne.symm hb)
        · exact .inr (.inr (by simp only [MemoryChunk.size]; omega))
        · exact .inr (.inl (by simp only [MemoryChunk.size]; omega))
      have hlvS₈ : Mem.load .Mint32 m₈ bv (Ptrofs.unsigned ov + 4 * ((sz - 1 : Nat) : Int)) =
          some (.Vint (Wrd.repr 32 (vs.getD (sz - 1) 0))) := by
        apply Mem.load_store_other hat.posh hpsk hlvS₇
        rcases hat₇.disj_hv.1 with hb | hb | hb
        · exact .inl (Ne.symm hb)
        · exact .inr (.inr (by simp only [MemoryChunk.size]; omega))
        · exact .inr (.inl (by simp only [MemoryChunk.size]; omega))
      have hload₈ : Mem.load .Mint32 m₈ bu (Ptrofs.unsigned ou) =
          some (.Vint (Wrd.repr 32 (vs.getD 0 0))) := by
        apply Mem.load_store_other hat.posh hpsk hload₇
        rcases hout_dh.1 with hb | hb | hb
        · exact .inl (Ne.symm hb)
        · exact .inr (.inr (by simp only [MemoryChunk.size]; omega))
        · exact .inr (.inl (by simp only [MemoryChunk.size]; omega))
      have hlkS₈v : Mem.loadv .Mint32 m₈ (.Vptr bk (Ptrofs.add ok
          (Ptrofs.mul (Ptrofs.repr (sizeof (globalenvC p).genvCenv T0))
            (ptrofsOfInt .Signed (Wrd.repr 32 ((sz : Int) - 1)))))) =
          some (.Vint (Wrd.repr 32 (ks.getD (sz - 1) 0))) := by
        rw [hszm1]
        show Mem.load .Mint32 m₈ bk _ = _
        rw [idx_unsigned_sz_dj ok hszSlen hszm1_int hsz_T0 hat₈.bndk]
        exact hlkS₈

      csp_steps
      csp_store
      · show Mem.validAccess m₈ .Mint32 bk
            (Ptrofs.unsigned (Ptrofs.add ok (Ptrofs.mul
              (Ptrofs.repr (sizeof (globalenvC p).genvCenv T0))
              (ptrofsOfInt .Signed (Wrd.repr 32 ((0 : Nat) : Int)))))) .Writable = true
        rw [idx_unsigned_sz_dj ok h0len (by omega) hsz_T0 hat₈.bndk]
        exact hat₈.keyA.writable 0 h0len
      · intro m₉ hs₉
        have hs₉' : Mem.store .Mint32 m₈ bk
            (Ptrofs.unsigned (Ptrofs.add ok (Ptrofs.mul
              (Ptrofs.repr (sizeof (globalenvC p).genvCenv T0))
              (ptrofsOfInt .Signed (Wrd.repr 32 ((0 : Nat) : Int))))))
            (.Vint (Wrd.repr 32 (ks.getD (sz - 1) 0))) = some m₉ := hs₉
        rw [idx_unsigned_sz_dj ok h0len (by omega) hsz_T0 hat₈.bndk] at hs₉'
        have hat₉ : HeapAt m₉ bh oh bk ok bv ov (ks.set 0 (ks.getD (sz - 1) 0)) vs (sz - 1) :=
          heapAt_store_key hat₈ h0len (hat.keyA.ints (sz - 1) hszlt) hs₉'
        have hL₉ := loc_store_caller hL₈ hs₉' hat.posk hbv_k
        have hpk₉ : PermsGe (fun _ _ => True) m m₉ := pk_store hpk₈ hs₉'
        have hlvS₉ : Mem.load .Mint32 m₉ bv (Ptrofs.unsigned ov + 4 * ((sz - 1 : Nat) : Int)) =
            some (.Vint (Wrd.repr 32 (vs.getD (sz - 1) 0))) := by
          apply Mem.load_store_other hat.posk hs₉' hlvS₈
          rcases hat₈.disj_kv with hb | hb | hb
          · exact .inl (Ne.symm hb)
          · exact .inr (.inr (by simp only [MemoryChunk.size]; omega))
          · exact .inr (.inl (by simp only [MemoryChunk.size]; omega))
        have hload₉ : Mem.load .Mint32 m₉ bu (Ptrofs.unsigned ou) =
            some (.Vint (Wrd.repr 32 (vs.getD 0 0))) := by
          apply Mem.load_store_other hat.posk hs₉' hload₈
          rcases hout_dk with hb | hb | hb
          · exact .inl (Ne.symm hb)
          · exact .inr (.inr (by simp only [MemoryChunk.size]; omega))
          · exact .inr (.inl (by simp only [MemoryChunk.size]; omega))
        have hlvS₉v : Mem.loadv .Mint32 m₉ (.Vptr bv (Ptrofs.add ov
            (Ptrofs.mul (Ptrofs.repr (sizeof (globalenvC p).genvCenv T0))
              (ptrofsOfInt .Signed (Wrd.repr 32 ((sz : Int) - 1)))))) =
            some (.Vint (Wrd.repr 32 (vs.getD (sz - 1) 0))) := by
          rw [hszm1]
          show Mem.load .Mint32 m₉ bv _ = _
          rw [idx_unsigned_sz_dj ov (by rw [hat.lenv]; exact hszSlen) hszm1_int hsz_T0 hat₉.bndv]
          exact hlvS₉

        csp_steps
        csp_store
        · show Mem.validAccess m₉ .Mint32 bv
              (Ptrofs.unsigned (Ptrofs.add ov (Ptrofs.mul
                (Ptrofs.repr (sizeof (globalenvC p).genvCenv T0))
                (ptrofsOfInt .Signed (Wrd.repr 32 ((0 : Nat) : Int)))))) .Writable = true
          rw [idx_unsigned_sz_dj ov h0lenV (by omega) hsz_T0 hat₉.bndv]
          exact hat₉.vertA.writable 0 h0lenV
        · intro m₁₀ hs₁₀
          have hs₁₀' : Mem.store .Mint32 m₉ bv
              (Ptrofs.unsigned (Ptrofs.add ov (Ptrofs.mul
                (Ptrofs.repr (sizeof (globalenvC p).genvCenv T0))
                (ptrofsOfInt .Signed (Wrd.repr 32 ((0 : Nat) : Int))))))
              (.Vint (Wrd.repr 32 (vs.getD (sz - 1) 0))) = some m₁₀ := hs₁₀
          rw [idx_unsigned_sz_dj ov h0lenV (by omega) hsz_T0 hat₉.bndv] at hs₁₀'
          have hat₁₀ : HeapAt m₁₀ bh oh bk ok bv ov (ks.set 0 (ks.getD (sz - 1) 0))
              (vs.set 0 (vs.getD (sz - 1) 0)) (sz - 1) :=
            heapAt_store_vert hat₉ h0lenV (hat.vertA.ints (sz - 1) hszlt) hs₁₀'
          have hL₁₀ := loc_store_caller hL₉ hs₁₀' hat.posv hbv_v
          have hpk₁₀ : PermsGe (fun _ _ => True) m m₁₀ := pk_store hpk₉ hs₁₀'
          have hload₁₀ : Mem.load .Mint32 m₁₀ bu (Ptrofs.unsigned ou) =
              some (.Vint (Wrd.repr 32 (vs.getD 0 0))) := by
            apply Mem.load_store_other hat.posv hs₁₀' hload₉
            rcases hout_dv with hb | hb | hb
            · exact .inl (Ne.symm hb)
            · exact .inr (.inr (by simp only [MemoryChunk.size]; omega))
            · exact .inr (.inl (by simp only [MemoryChunk.size]; omega))

          csp_steps
          csp_call hdown_ok
          refine ⟨⟨⟨bh, oh, bk, ok, bv, ov, ks.set 0 (ks.getD (sz - 1) 0),
              vs.set 0 (vs.getD (sz - 1) 0), sz - 1⟩, 0⟩,
            ⟨rfl, hat₁₀, by rw [hszlen0]; exact h0len,
              by show DownInv (ks.set 0 (ks.getD (sz - 1) 0)) (sz - 1) 0
                 exact heapOrd_set0_downInv (ks.getD (sz - 1) 0) hord0 (by omega)⟩, ?_⟩
          rintro t₁ v m₁₁ ⟨rfl, rfl, ks', vs', hat₁₁, hkl', hvl', hord', hiff', hmod₁₁, hpg₁₁⟩ hu₁₁
          have hL₁₁ := loc_modifies hL₁₀ hmod₁₁.unchanged (fun j _ o' hf => by
            rcases hf with ⟨hbh, _, _⟩ | ⟨hbk, _, _⟩ | ⟨hbv, _, _⟩
            · have hbh' : m.nextblock + j = bh := hbh
              exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbh' ▸ hbv_h)
            · have hbk' : m.nextblock + j = bk := hbk
              exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbk' ▸ hbv_k)
            · have hbv' : m.nextblock + j = bv := hbv
              exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbv' ▸ hbv_v))
          have hpk₁₁ : PermsGe (fun _ _ => True) m m₁₁ :=
            hL₁₀.pk_call hpk₁₀ hmod₁₁.unchanged hpg₁₁
          have hvbu₁₀ : Mem.validBlock m₁₀ bu = true := by
            simp only [Mem.validBlock, decide_eq_true_eq]
            exact Nat.lt_of_lt_of_le hbu_lt
              (Nat.le_trans (Nat.le_add_right _ _) hL₁₀.next)
          have hload₁₁ : Mem.load .Mint32 m₁₁ bu (Ptrofs.unsigned ou) =
              some (.Vint (Wrd.repr 32 (vs.getD 0 0))) :=
            Mem.load_unchangedOn hmod₁₁.unchanged hvbu₁₀
              (fun x h1 h2 => hout_fp x h1 (by simp only [MemoryChunk.size] at h2; omega)) hload₁₀
          have hL₁₁' := hL₁₁.mono
              (W' := fpOr (heapFP bh oh bk ok bv ov ks.length) (cellFP bu ou)) (by
            intro b o hW
            rcases hW with ((((hf | ⟨rfl, h1, h2⟩) | ⟨rfl, h1, h2⟩) | ⟨rfl, h1, h2⟩) | ⟨rfl, h1, h2⟩) | hf
            · exact hf.elim
            · exact .inr ⟨rfl, by omega, by simp only [MemoryChunk.size] at h2; omega⟩
            · exact .inl (Or.inl ⟨rfl, by omega, by simp only [MemoryChunk.size] at h2; omega⟩)
            · exact .inl (Or.inr (Or.inl ⟨rfl, by omega,
                by simp only [MemoryChunk.size] at h2; omega⟩))
            · exact .inl (Or.inr (Or.inr ⟨rfl, by omega,
                by simp only [MemoryChunk.size] at h2; omega⟩))
            · rcases hf with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
              · exact .inl (Or.inl ⟨rfl, h1, h2⟩)
              · exact .inl (Or.inr (Or.inl ⟨rfl, h1, by dsimp only [] at h2; omega⟩))
              · exact .inl (Or.inr (Or.inr ⟨rfl, h1, by dsimp only [] at h2; omega⟩)))

          csp_steps
          csp_ret
          intro m' hu hu'
          have hvbu₁₁ : Mem.validBlock m₁₁ bu = true := by
            simp only [Mem.validBlock, decide_eq_true_eq]
            exact Nat.lt_of_lt_of_le hbu_lt
              (Nat.le_trans (Nat.le_add_right _ _) hL₁₁.next)
          have hload' : Mem.load .Mint32 m' bu (Ptrofs.unsigned ou) =
              some (.Vint (Wrd.repr 32 (vs.getD 0 0))) :=
            Mem.load_unchangedOn hu' hvbu₁₁ (fun _ _ _ => hbu_lt) hload₁₁
          have hat' : HeapAt m' bh oh bk ok bv ov ks' vs' (sz - 1) :=
            heapAt_unchanged hat₁₁ hu' (fun b o hFP => by
              rcases hFP with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
              · exact hbv_h
              · exact hbv_k
              · exact hbv_v)
          have hpk' : PermsGe (fun _ _ => True) m m' := hL₁₁'.pk_ret hpk₁₁ hu'
          refine ⟨rfl, rfl, hload', ks', vs', hat', ?_, ?_, hord', ?_, ⟨hu⟩,
            fun b' o' kk q _ hq => hpk' b' o' kk q trivial hq⟩
          · rw [hszlen0] at hkl'; exact hkl'
          · rw [List.length_set] at hvl'; exact hvl'
          · intro k w
            constructor
            · intro h
              rcases (inHeap_root_replace_pp hsz0 h0len h0lenV k w).1 h with hmid | hroot
              · exact .inl ((hiff' k w).2 hmid)
              · exact .inr hroot
            · rintro (h | h)
              · exact (inHeap_root_replace_pp hsz0 h0len h0lenV k w).2 (.inl ((hiff' k w).1 h))
              · exact (inHeap_root_replace_pp hsz0 h0len h0lenV k w).2 (.inr h)

theorem pop_ok_lib (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true)
    (h_swap : AnyClient.LibCallee p "swap" fdC_swap)
    (h_sift_up : AnyClient.LibCallee p "sift_up" fdC_sift_up)
    (h_sift_down : AnyClient.LibCallee p "sift_down" fdC_sift_down)
    (h_push : AnyClient.LibCallee p "push" fdC_push)
    (h_relax : AnyClient.LibCallee p "relax" fdC_relax)
    (h_dijkstra : AnyClient.LibCallee p "dijkstra" fdC_dijkstra)
    (hag : AnyClient.CeAgree (globalenvC p).genvCenv ceDijk tagsDijk) :
    Transport.SpecOK S p fdC_pop (popSpec.full (globalenvC p) fdC_pop) :=
  pop_body_pp S hS hp h_swap h_sift_down hag

end CDDijk
end Pilot
end CsemDirect
end SafeCompCert
