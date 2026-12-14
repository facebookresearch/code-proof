import SafeCompCert.CsemDirect.Pilot.CDDijkSwap
import SafeCompCert.CsemDirect.WP.Div
import SafeCompCert.CsemDirect.AnyClient.Fields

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

variable {m m' : Mem}

theorem rangesDisj_sub_rl {b₁ : Block} {o₁ : Int} {n₁ : Nat} {b₂ : Block} {o₂ : Int}
    {n₂ : Nat} {o₂' : Int} {n₂' : Nat} (h : RangesDisjoint b₁ o₁ n₁ b₂ o₂ n₂)
    (h1 : o₂ ≤ o₂') (h2 : o₂' + (n₂' : Int) ≤ o₂ + (n₂ : Int)) :
    RangesDisjoint b₁ o₁ n₁ b₂ o₂' n₂' := by
  rcases h with hb | hb | hb
  · exact .inl hb
  · exact .inr (.inl (by omega))
  · exact .inr (.inr (by omega))

theorem fldLoad_store_arr_rl {chunk chunk' : MemoryChunk} {bh : Block} {oh : Ptrofs}
    {b' : Block} {o₂ : Int} {n : Nat} {o' : Int} {v w : Val} {c : Int}
    (hdisj : RangesDisjoint bh (Ptrofs.unsigned oh) 24 b' o₂ n)
    (hbndh : Ptrofs.unsigned oh + 24 ≤ Ptrofs.maxUnsigned + 1)
    (hin1 : o₂ ≤ o') (hin2 : o' + chunk'.size ≤ o₂ + n)
    (hpos : 1 ≤ b') (hs : Mem.store chunk' m b' o' v = some m')
    (hc0 : 0 ≤ c) (hcb : c + chunk.size ≤ 24)
    (hl : Mem.loadv chunk m (fldPtr bh oh c) = some w) :
    Mem.loadv chunk m' (fldPtr bh oh c) = some w := by
  have hpos' : 0 < chunk.size := by cases chunk <;> decide
  rw [load_fldPtr _ _ _ _ hc0 (by omega)] at hl ⊢
  apply Mem.load_store_other hpos hs hl
  rcases hdisj with hb | h1 | h1
  · exact .inl hb
  · exact .inr (.inl (by omega))
  · exact .inr (.inr (by omega))

theorem sift_up_callee_facts_rl {p : CsyntaxProgram}
    (h_su : AnyClient.LibCallee p "sift_up" fdC_sift_up) :
    ∃ bsu, Genv.findSymbol (globalenvC p).genvGenv 6149293536412 = some bsu ∧
      Genv.findFunct (globalenvC p).genvGenv (.Vptr bsu Ptrofs.zero) = some fdC_sift_up := by
  obtain ⟨b, hb, hf⟩ := h_su
  refine ⟨b, ?_, AnyClient.findFunct_of_ptr hf⟩
  have hname : NameIdent.ofString "sift_up" = 6149293536412 := rfl
  rw [hname] at hb; exact hb

theorem push_callee_facts_rl {p : CsyntaxProgram}
    (h_pu : AnyClient.LibCallee p "push" fdC_push) :
    ∃ bpu, Genv.findSymbol (globalenvC p).genvGenv 21350297 = some bpu ∧
      Genv.findFunct (globalenvC p).genvGenv (.Vptr bpu Ptrofs.zero) = some fdC_push := by
  obtain ⟨b, hb, hf⟩ := h_pu
  refine ⟨b, ?_, AnyClient.findFunct_of_ptr hf⟩
  have hname : NameIdent.ofString "push" = 21350297 := rfl
  rw [hname] at hb; exact hb

theorem heapSizeWritable_rl {bh bk bv : Block} {oh ok ov : Ptrofs} {ks vs : List Int} {sz : Nat}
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

theorem cell_getD_rl (l : List Int) (i : Int) : cell l i = l.getD i.toNat 0 := rfl

theorem relaxGo_cell_le_after_set_rl {G : WCSR} {ds : List Int} {src u d : Int}
    (hds : ds.length = G.n) (hG : DGraphOk G src) (hu : 0 ≤ u) (hun : u < (G.n : Int))
    (hd : 0 ≤ d) {k j : Nat} (hkj : k + 1 ≤ j)
    (hkb : (j : Int) ≤ cell G.off (u + 1) - cell G.off u)
    {w : Int} (hw0 : 0 ≤ w) (hwn : w < (G.n : Int))
    (hwk : w = cell G.dst (cell G.off u + (k : Int)))
    (hset : relaxGo G ds u d (k + 1) =
      (relaxGo G ds u d k).set w.toNat (d + cell G.wt (cell G.off u + (k : Int)))) :
    cell (relaxGo G ds u d j) w ≤ d + cell G.wt (cell G.off u + (k : Int)) ∧
      cell (relaxGo G ds u d j) w ≠ -1 := by
  have aux : ∀ t : Nat, k + 1 + t ≤ j →
      cell (relaxGo G ds u d (k + 1 + t)) w ≤ d + cell G.wt (cell G.off u + (k : Int)) ∧
        cell (relaxGo G ds u d (k + 1 + t)) w ≠ -1 := by
    intro t
    induction t with
    | zero =>
      intro _
      have hlen : w.toNat < (relaxGo G ds u d k).length := by
        rw [relaxGo_length, hds]
        have h1 : (w.toNat : Int) < (G.n : Int) := by
          rw [Int.toNat_of_nonneg hw0]; exact hwn
        omega
      have hek : cell G.off u + (k : Int) < cell G.off (u + 1) := by
        have hk1 : ((k + 1 : Nat) : Int) ≤ (j : Int) := by exact_mod_cast hkj
        omega
      obtain ⟨he0, hem⟩ := wedge_e_range hG hu hun (by omega) hek
      have hwt0 : 0 ≤ cell G.wt (cell G.off u + (k : Int)) :=
        (hG.2.2.2.2.2 _ he0 hem).2.2
      have hcell : cell (relaxGo G ds u d (k + 1 + 0)) w =
          d + cell G.wt (cell G.off u + (k : Int)) := by
        rw [Nat.add_zero, hset, cell_set_eq hw0 hlen]
      refine ⟨?_, ?_⟩ <;> rw [hcell] <;> omega
    | succ t ih =>
      intro htj
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hs : (k + 1 + t : Int) < cell G.off (u + 1) - cell G.off u := by
        have h1 : ((k + 1 + (t + 1) : Nat) : Int) ≤ (j : Int) := by exact_mod_cast htj
        have h2 : ((k + 1 + t : Nat) : Int) = ((k + 1 + (t + 1) : Nat) : Int) - 1 := by omega
        omega
      have he2 : cell G.off u + ((k + 1 + t : Nat) : Int) < cell G.off (u + 1) := by omega
      obtain ⟨he0, hem⟩ := wedge_e_range hG hu hun (by omega) he2
      obtain ⟨hd1, hd2, hwt0⟩ := hG.2.2.2.2.2 _ he0 hem
      have hstep : k + 1 + (t + 1) = (k + 1 + t) + 1 := by omega
      rw [hstep, relaxGo_succ]
      by_cases hcond : cell (relaxGo G ds u d (k + 1 + t))
            (cell G.dst (cell G.off u + ((k + 1 + t : Nat) : Int))) = -1 ∨
          d + cell G.wt (cell G.off u + ((k + 1 + t : Nat) : Int)) <
            cell (relaxGo G ds u d (k + 1 + t))
              (cell G.dst (cell G.off u + ((k + 1 + t : Nat) : Int)))
      · rw [if_pos hcond]
        by_cases hvv : w = cell G.dst (cell G.off u + ((k + 1 + t : Nat) : Int))
        · have hlen : w.toNat < (relaxGo G ds u d (k + 1 + t)).length := by
            rw [relaxGo_length, hds]
            have h1 : (w.toNat : Int) < (G.n : Int) := by
              rw [Int.toNat_of_nonneg hw0]; exact hwn
            omega
          rw [← hvv]
          rw [cell_set_eq hw0 hlen]
          rcases hcond with hc | hc
          · rw [← hvv] at hc
            exact absurd hc ih2
          · rw [← hvv] at hc
            exact ⟨by omega, fun h => by omega⟩
        · rw [cell_set_ne hw0 hd1 hvv]
          exact ⟨ih1, ih2⟩
      · rw [if_neg hcond]
        exact ⟨ih1, ih2⟩
  have hfin := aux (j - (k + 1)) (by omega)
  rwa [show k + 1 + (j - (k + 1)) = j by omega] at hfin

theorem sift_up_core_rl (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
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
  · intro hgt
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
    · intro hlt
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
    · intro hge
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
  · intro hge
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

theorem push_core_rl (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true)
    (h_swap : AnyClient.LibCallee p "swap" fdC_swap)
    (h_sift_up : AnyClient.LibCallee p "sift_up" fdC_sift_up)
    (hag : AnyClient.CeAgree (globalenvC p).genvCenv ceDijk tagsDijk) :
    Transport.SpecOK S p fdC_push (pushSpec.full (globalenvC p) fdC_push) := by
  have hup_ok := sift_up_core_rl S hS hp h_swap hag
  obtain ⟨bsu, hsym_su, hfun_su⟩ := sift_up_callee_facts_rl h_sift_up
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
  have hva0 := heapSizeWritable_rl hat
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
          rangesDisj_sub_rl hdkv' (by omega) (by omega)
        exact arrCap_store_other_range hkeyA₆ (by rw [hszlen]; omega) hs₇ hat.posv
          hdk (by omega) (by simp only [MemoryChunk.size]; omega)
      have hL₇ := loc_store_caller hL₆ hs₇ hat.posv hbv_v
      have hpk₇ : PermsGe (fun _ _ => True) m m₇ := pk_store hpk₆ hs₇
      have hat₇ : HeapAt m₇ bh oh bk ok bv ov (ks.set sz kv) (vs.set sz vv) sz := by
        have hsep : ∀ {chunk : MemoryChunk} {c : Int} {w : Val},
            0 ≤ c → c + chunk.size ≤ 24 → Mem.loadv chunk m₆ (fldPtr bh oh c) = some w →
            Mem.loadv chunk m₇ (fldPtr bh oh c) = some w := fun hc0 hc hl =>
          fldLoad_store_arr_rl hat₅.disj_hv.1 hat₅.bndh (by omega)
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
              rangesDisj_sub_rl (rangesDisjoint_symm hat₇.disj_hk.1) (by omega) (by omega)
            exact arrCap_store_other_range hkeyA₇ (by rw [hszlen]; omega) hs₈' hat.posh
              hdk (by omega) (by simp only [MemoryChunk.size]; omega)
          · have hdv : RangesDisjoint bv (Ptrofs.unsigned ov) (4 * (vs.set sz vv).length) bh
                (Ptrofs.unsigned oh + 16) 4 :=
              rangesDisj_sub_rl (rangesDisjoint_symm hat₇.disj_hv.1) (by omega) (by omega)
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

variable {bg bo bd bw bdi : Block} {og oo od ow odi : Ptrofs} {G : WCSR}

theorem graph_avoids_fp_rl {x : RelaxVars} (hg : x.gv.at m)
    (hlenv : x.hx.vs.length = x.hx.ks.length)
    (hdi : x.gv.disjArr x.bdi x.odi x.gv.G.n) (hdh : x.gv.disjHeap x.hx) :
    (∀ z, Ptrofs.unsigned x.gv.og ≤ z → z < Ptrofs.unsigned x.gv.og + 32 → ¬ x.fp x.gv.bg z) ∧
      (∀ z, Ptrofs.unsigned x.gv.og - (Ptrofs.maxUnsigned + 1) ≤ z →
        z < Ptrofs.unsigned x.gv.og - (Ptrofs.maxUnsigned + 1) + 32 → ¬ x.fp x.gv.bg z) ∧
      (∀ z, Ptrofs.unsigned x.gv.oo ≤ z → z < Ptrofs.unsigned x.gv.oo + 4 * x.gv.G.off.length →
        ¬ x.fp x.gv.bo z) ∧
      (∀ z, Ptrofs.unsigned x.gv.od ≤ z → z < Ptrofs.unsigned x.gv.od + 4 * x.gv.G.dst.length →
        ¬ x.fp x.gv.bd z) ∧
      (∀ z, Ptrofs.unsigned x.gv.ow ≤ z → z < Ptrofs.unsigned x.gv.ow + 4 * x.gv.G.wt.length →
        ¬ x.fp x.gv.bw z) := by
  obtain ⟨hd_g, hd_o, hd_d, hd_w⟩ := hdi
  obtain ⟨hh_g, hh_o, hh_d, hh_w, hk_dj, hv_dj⟩ := hdh
  obtain ⟨hk_g, hk_o, hk_d, hk_w⟩ := hk_dj
  rw [hlenv] at hv_dj
  obtain ⟨hv_g, hv_o, hv_d, hv_w⟩ := hv_dj
  have hlen_o : x.gv.G.off.length = x.gv.G.n + 1 := hg.g.offLen
  have hlen_d : x.gv.G.dst.length = x.gv.G.m := hg.g.dstLen
  have hlen_w : x.gv.G.wt.length = x.gv.G.m := hg.wtLen
  have hnot : ∀ {b₁ : Block} {o₁ : Int} {n₁ : Nat},
      RangesDisjoint b₁ o₁ n₁ x.bdi (Ptrofs.unsigned x.odi) (4 * x.gv.G.n) →
      RangesDisjoint b₁ o₁ n₁ x.hx.bh (Ptrofs.unsigned x.hx.oh) 24 →
      RangesDisjoint b₁ o₁ n₁ x.hx.bk (Ptrofs.unsigned x.hx.ok) (4 * x.hx.ks.length) →
      RangesDisjoint b₁ o₁ n₁ x.hx.bv (Ptrofs.unsigned x.hx.ov) (4 * x.hx.ks.length) →
      ∀ z, o₁ ≤ z → z < o₁ + n₁ → ¬ x.fp b₁ z := by
    intro b₁ o₁ n₁ hd₁ hd₂ hd₃ hd₄ z h1 h2 hfp
    rcases hfp with hc | hc
    · exact rangesDisjoint_locRange hd₁ ⟨rfl, h1, h2⟩ hc
    · rcases hc with hc | hc | hc
      · exact rangesDisjoint_locRange hd₂ ⟨rfl, h1, h2⟩ hc
      · exact rangesDisjoint_locRange hd₃ ⟨rfl, h1, h2⟩ hc
      · exact rangesDisjoint_locRange hd₄ ⟨rfl, h1, h2⟩ hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hnot hd_g.1 hh_g.1 hk_g.1 hv_g.1
  · exact hnot hd_g.2 hh_g.2 hk_g.2 hv_g.2
  · rw [hlen_o]; exact hnot hd_o hh_o hk_o hv_o
  · rw [hlen_d]; exact hnot hd_d hh_d hk_d hv_d
  · rw [hlen_w]; exact hnot hd_w hh_w hk_w hv_w

theorem wgraphAt_entry_rl {ge : CGenv} {f : Function} {e : CEnv} {m₀ mi : Mem}
    {vs : List (Option Val)} (hL : Loc ge f e m₀ (fun _ _ => False) mi vs)
    (hg : WGraphAt m₀ bg og G bo oo bd od bw ow) :
    WGraphAt mi bg og G bo oo bd od bw ow := by
  have hnext : m₀.nextblock ≤ mi.nextblock := Nat.le_trans (Nat.le_add_right _ _) hL.next
  have hu : ∀ {P : Mem.LocPred}, Mem.UnchangedOn P m₀ mi := by
    intro P
    refine ⟨hnext, ?_, ?_⟩
    · intro b o k q _ hv
      have hb : b < m₀.nextblock := by simpa [Mem.validBlock] using hv
      exact hL.perm hb (fun hw => hw)
    · intro b o _ hv hp
      have hb : b < m₀.nextblock := by simpa [Mem.validBlock] using hv
      exact hL.fr.contents b o ⟨hb, fun hw => hw⟩ hv hp
  have hmod : WP.Modifies (fun _ _ => False) m₀ mi := ⟨hu⟩
  exact wgraphAt_modifies hg hmod (fun _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)

theorem wgraphAt_heap_modifies_rl {x : RelaxVars} (hg : x.gv.at m)
    (hlenv : x.hx.vs.length = x.hx.ks.length)
    (hdi : x.gv.disjArr x.bdi x.odi x.gv.G.n) (hdh : x.gv.disjHeap x.hx)
    (hmod : WP.Modifies x.hx.fp m m') : x.gv.at m' := by
  have hsub : ∀ b z, x.hx.fp b z → x.fp b z := fun b z h => Or.inr h
  have hmodf : WP.Modifies x.fp m m' :=
    ⟨Mem.unchangedOn_mono hmod.unchanged (fun b z h _ hf => h (hsub b z hf))⟩
  have hav := graph_avoids_fp_rl hg hlenv hdi hdh
  exact wgraphAt_modifies hg hmodf hav.1 hav.2.1 hav.2.2.1 hav.2.2.2.1 hav.2.2.2.2

theorem arrayAt_heap_modifies_rl {x : RelaxVars} {ds : List Int}
    (hA : WP.ArrayAt m x.bdi (Ptrofs.unsigned x.odi) ds) (hds : ds.length = x.gv.G.n)
    (hbdi : ValidBlk m x.bdi) (hlenv : x.hx.vs.length = x.hx.ks.length) (hdh : x.disjDH)
    (hmod : WP.Modifies x.hx.fp m m') :
    WP.ArrayAt m' x.bdi (Ptrofs.unsigned x.odi) ds := by
  obtain ⟨hd1, hd2, hd3⟩ := hdh
  rw [hlenv] at hd3
  refine arrayAt_modifies hA hmod ?_ ?_
  · simp only [Mem.validBlock, decide_eq_true_eq]; exact hbdi.2
  · intro z h1 h2 hfp
    have hloc : WP.locRange x.bdi (Ptrofs.unsigned x.odi)
        (Ptrofs.unsigned x.odi + 4 * x.gv.G.n) x.bdi z := ⟨rfl, h1, by rw [← hds]; exact h2⟩
    rcases hfp with hc | hc | hc
    · exact rangesDisjoint_locRange hd1.1 hc hloc
    · exact rangesDisjoint_locRange (rangesDisjoint_symm hd2) hc hloc
    · exact rangesDisjoint_locRange (rangesDisjoint_symm hd3) hc hloc

theorem heapAt_dist_store_rl {bh bk bv : Block} {oh ok ov odi : Ptrofs}
    {ks vs : List Int} {sz : Nat} {n : Nat} {i : Nat} {v : Val}
    (hat : HeapAt m bh oh bk ok bv ov ks vs sz)
    (hd1 : StructDisjoint bh oh 24 bdi (Ptrofs.unsigned odi) (4 * n))
    (hd2 : RangesDisjoint bdi (Ptrofs.unsigned odi) (4 * n) bk
      (Ptrofs.unsigned ok) (4 * ks.length))
    (hd3 : RangesDisjoint bdi (Ptrofs.unsigned odi) (4 * n) bv
      (Ptrofs.unsigned ov) (4 * vs.length))
    (hbdi1 : 1 ≤ bdi) (hi : i < n)
    (hs : Mem.store .Mint32 m bdi (Ptrofs.unsigned odi + 4 * (i : Int)) v = some m') :
    HeapAt m' bh oh bk ok bv ov ks vs sz := by
  have hsep : ∀ {chunk : MemoryChunk} {c : Int} {w : Val},
      0 ≤ c → c + chunk.size ≤ 24 → Mem.loadv chunk m (fldPtr bh oh c) = some w →
      Mem.loadv chunk m' (fldPtr bh oh c) = some w := by
    intro chunk c w hc0 hc hl
    have hdisj : RangesDisjoint bh (Ptrofs.unsigned oh) 24 bdi
        (Ptrofs.unsigned odi + 4 * (i : Int)) 4 :=
      rangesDisj_sub_rl hd1.1 (by omega) (by omega)
    exact fldLoad_store_arr_rl hdisj hat.bndh (Int.le_refl _)
      (by simp only [MemoryChunk.size]; omega) hbdi1 hs hc0 hc hl
  refine ⟨hsep (by omega) (by simp only [MemoryChunk.size]; omega) hat.ldkey,
    hsep (by omega) (by simp only [MemoryChunk.size]; omega) hat.ldvert,
    hsep (by omega) (by simp only [MemoryChunk.size]; omega) hat.ldsize,
    by rw [Mem.rangePerm_store hs]; exact hat.rangeW,
    ?_, ?_, hat.lenv, hat.szle, hat.capB, hat.bndh, hat.bndk, hat.bndv,
    hat.disj_hk, hat.disj_hv, hat.disj_kv, hat.posh, hat.posk, hat.posv,
    by rw [Mem.validBlock_store hs]; exact hat.validh,
    by rw [Mem.validBlock_store hs]; exact hat.validk,
    by rw [Mem.validBlock_store hs]; exact hat.validv⟩
  · have hdk : RangesDisjoint bk (Ptrofs.unsigned ok) (4 * ks.length) bdi
        (Ptrofs.unsigned odi + 4 * (i : Int)) 4 :=
      rangesDisj_sub_rl (rangesDisjoint_symm hd2) (by omega) (by omega)
    exact arrCap_store_other_range hat.keyA hat.szle hs hbdi1 hdk
      (Int.le_refl _) (by simp only [MemoryChunk.size]; omega)
  · have hdv : RangesDisjoint bv (Ptrofs.unsigned ov) (4 * vs.length) bdi
        (Ptrofs.unsigned odi + 4 * (i : Int)) 4 :=
      rangesDisj_sub_rl (rangesDisjoint_symm hd3) (by omega) (by omega)
    exact arrCap_store_other_range hat.vertA (by rw [hat.lenv]; exact hat.szle) hs hbdi1 hdv
      (Int.le_refl _) (by simp only [MemoryChunk.size]; omega)

theorem wgraphAt_dist_store_rl {x : RelaxVars} {i : Nat} {v : Val}
    (hg : x.gv.at m) (hlenv : x.hx.vs.length = x.hx.ks.length)
    (hdi : x.gv.disjArr x.bdi x.odi x.gv.G.n) (hdh : x.gv.disjHeap x.hx)
    (hbdi1 : 1 ≤ x.bdi) (hi : i < x.gv.G.n)
    (hs : Mem.store .Mint32 m x.bdi (Ptrofs.unsigned x.odi + 4 * (i : Int)) v = some m') :
    x.gv.at m' := by
  have hmod : WP.Modifies x.fp m m' :=
    ⟨storeUnchangedOn hbdi1 hs (fun o h1 h2 hnotfp => hnotfp
      (Or.inl ⟨rfl, by omega, by simp only [MemoryChunk.size] at h2; omega⟩))⟩
  have hav := graph_avoids_fp_rl hg hlenv hdi hdh
  exact wgraphAt_modifies hg hmod hav.1 hav.2.1 hav.2.2.1 hav.2.2.2.1 hav.2.2.2.2

theorem storeUnchangedOn_local_rl {m₀ mi mi' : Mem} {j : Nat} {chunk : MemoryChunk}
    {o : Int} {v : Val} {P : Mem.LocPred}
    (hs : Mem.store chunk mi (m₀.nextblock + j) o v = some mi')
    (hpos : 1 ≤ m₀.nextblock + j)
    (hP : ∀ b z, P b z → b < m₀.nextblock) :
    Mem.UnchangedOn P mi mi' :=
  storeUnchangedOn hpos hs (fun _ _ _ hPb =>
    Nat.not_lt_of_le (Nat.le_add_right _ _) (hP _ _ hPb))

set_option maxHeartbeats 1000000 in
theorem relax_body_rl (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true)
    (h_swap : AnyClient.LibCallee p "swap" fdC_swap)
    (h_sift_up : AnyClient.LibCallee p "sift_up" fdC_sift_up)
    (h_push : AnyClient.LibCallee p "push" fdC_push)
    (hag : AnyClient.CeAgree (globalenvC p).genvCenv ceDijk tagsDijk) :
    ∀ m args x, relaxSpec.Pre m args x → Flat (globalenvC p) fdC_relax m args → ∀ n,
      Wp (AnyClient.Ctx.ofClient S hS p hp) (relaxSpec.Post x args m) n E0
        (.Callstate fdC_relax args .Kstop m) := by
  have hpush_ok := push_core_rl S hS hp h_swap h_sift_up hag
  obtain ⟨bpu, hsym_pu, hfun_pu⟩ := push_callee_facts_rl h_push
  rintro m args ⟨⟨bg, og, G, bo, oo, bd, od, bw, ow⟩, src, bdi, odi, ds0,
    ⟨bh, oh, bk, ok, bv, ov, ks0, vs0, sz0⟩, u, d⟩ hpre hflat N
  obtain ⟨rfl, hg0, hGok, hdsA0, hdslen, hdsbnd, hbdi, hat0, hord0, hcap, hu0, hun,
    hdiI, hd0, hov, hdisjArr, hdisjHeap, hdisjDH⟩ := hpre
  dsimp only [DgVars.at, HeapX.at, HeapX.fp, RelaxVars.fp, DgVars.disjArr,
    DgVars.disjHeap, RelaxVars.disjDH] at hg0 hat0 hdisjArr hdisjHeap hdisjDH ⊢
  obtain ⟨hd_g, hd_o, hd_d, hd_w⟩ := hdisjArr
  obtain ⟨hh_g, hh_o, hh_d, hh_w, hk_dj, hv_dj⟩ := hdisjHeap
  obtain ⟨hk_g, hk_o, hk_d, hk_w⟩ := hk_dj
  obtain ⟨hv_g, hv_o, hv_d, hv_w⟩ := hv_dj
  obtain ⟨hdh1, hdh2, hdh3⟩ := hdisjDH
  dsimp only [] at hu0 hun hdiI hd0 hov hcap hdslen hdsbnd hbdi hGok ⊢

  have hbdi1 : 1 ≤ bdi := hbdi.1
  have hbdi_lt : bdi < m.nextblock := hbdi.2
  have hbdi_vb : Mem.validBlock m bdi = true := by
    simp only [Mem.validBlock, decide_eq_true_eq]; exact hbdi.2
  have hbg_lt : bg < m.nextblock := hg0.g.vg.2
  have hbo_lt : bo < m.nextblock := hg0.g.vo.2
  have hbd_lt : bd < m.nextblock := hg0.g.vd.2
  have hbw_lt : bw < m.nextblock := hg0.vw.2
  have hbh_lt : bh < m.nextblock := LibMem.validBlock_iff.1 hat0.validh
  have hbk_lt : bk < m.nextblock := LibMem.validBlock_iff.1 hat0.validk
  have hbv_lt : bv < m.nextblock := LibMem.validBlock_iff.1 hat0.validv
  have hlenv0 : vs0.length = ks0.length := hat0.lenv
  have hnI : G.n ≤ 2147483647 := hg0.g.nI
  have hmI : G.m ≤ 2147483647 := hg0.g.mI
  have hoffLen : G.off.length = G.n + 1 := hg0.g.offLen
  have hdstLen : G.dst.length = G.m := hg0.g.dstLen
  have hwtLen : G.wt.length = G.m := hg0.wtLen
  have hoffu0 : 0 ≤ cell G.off u := off_nonneg hGok hu0 (Int.le_of_lt hun)
  have hoffu1 : cell G.off u ≤ cell G.off (u + 1) := dgraphOk_off_mono_step hGok hu0 hun
  have hszT0 : sizeof (globalenvC p).genvCenv T0 = 4 := sizeof_T0_dj hag
  have hszT0c : sizeof (AnyClient.Ctx.ofClient S hS p hp).ge.genvCenv T0 = 4 := hszT0
  have hu0b : 0 ≤ u := hu0
  have hunb : u < (G.n : Int) := hun
  have hoffu1m : cell G.off (u + 1) ≤ (G.m : Int) := off_le_m hGok (by omega) (by omega)
  have hdegI : ((degOf G u : Nat) : Int) = cell G.off (u + 1) - cell G.off u :=
    (degOf_eq hGok hu0 hun).2
  have hoffuI : cell G.off u ≤ 2147483647 := by omega
  have huI : u ≤ 2147483647 := by omega
  have hu1I : u + 1 ≤ 2147483647 := by omega
  have hutn : u.toNat < G.off.length := by rw [hoffLen]; omega
  have hu1tn : (u + 1).toNat < G.off.length := by rw [hoffLen]; omega

  unfold fdC_relax
  refine wp_entry_loc_client (f := fn_relax) entry0_relax frame0_relax
    (agree_of_hag (ge := globalenvC p) hag
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) rfl hflat.1
    fun e m₂ hL => ?_
  have hg₂ : WGraphAt m₂ bg og G bo oo bd od bw ow := wgraphAt_entry_rl hL hg0
  have hat₂ : HeapAt m₂ bh oh bk ok bv ov ks0 vs0 sz0 := heapAt_entry_dj hL hat0
  have hds₂ : WP.ArrayAt m₂ bdi (Ptrofs.unsigned odi) ds0 :=
    WP.arrayAt_loc hL hdsA0 (fun _ _ _ h => h.elim)
  have hpk₀ : PermsGe (fun _ _ => True) m m₂ := hL.pk_entry
  have hf_off : Mem.loadv .Mint64 m₂ (fldPtr bg og 8) = some (.Vptr bo oo) := hg₂.g.ldoff
  csp_steps
  csp_set'
  intro m₃ hL₃ hs₃
  have hpk₃ : PermsGe (fun _ _ => True) m m₃ := pk_store hpk₀ hs₃
  have hg₃ : WGraphAt m₃ bg og G bo oo bd od bw ow := wgraphAt_entry_rl hL₃ hg0
  have hf_dst : Mem.loadv .Mint64 m₃ (fldPtr bg og 16) = some (.Vptr bd od) := hg₃.g.lddst
  csp_steps
  csp_set'
  intro m₄ hL₄ hs₄
  have hpk₄ : PermsGe (fun _ _ => True) m m₄ := pk_store hpk₃ hs₄
  have hg₄ : WGraphAt m₄ bg og G bo oo bd od bw ow := wgraphAt_entry_rl hL₄ hg0
  have hf_wt : Mem.loadv .Mint64 m₄ (fldPtr bg og 24) = some (.Vptr bw ow) := hg₄.ldwt
  csp_steps
  csp_set'
  intro m₅ hL₅ hs₅
  have hpk₅ : PermsGe (fun _ _ => True) m m₅ := pk_store hpk₄ hs₅
  have hg₅ : WGraphAt m₅ bg og G bo oo bd od bw ow := wgraphAt_entry_rl hL₅ hg0
  have hld_e0 : Mem.loadv .Mint32 m₅ (.Vptr bo (Ptrofs.add oo (Ptrofs.mul (Ptrofs.repr 4)
        (Ptrofs.ofInts (Wrd.repr 32 u))))) =
      some (.Vint (Wrd.repr 32 (cell G.off u))) := by
    rw [WP.arrayRO_loadv' hg₅.g.offA hg₅.g.offB hu0 huI hutn]
    rfl
  csp_steps
  csp_set'
  intro m₆ hL₆ hs₆
  have hpk₆ : PermsGe (fun _ _ => True) m m₆ := pk_store hpk₅ hs₆
  have hav0 := graph_avoids_fp_rl
    (x := ⟨⟨bg, og, G, bo, oo, bd, od, bw, ow⟩, src, bdi, odi, ds0,
      ⟨bh, oh, bk, ok, bv, ov, ks0, vs0, sz0⟩, u, d⟩) hg0 hat0.lenv
    ⟨hd_g, hd_o, hd_d, hd_w⟩ ⟨hh_g, hh_o, hh_d, hh_w, ⟨hk_g, hk_o, hk_d, hk_w⟩,
      ⟨hv_g, hv_o, hv_d, hv_w⟩⟩
  have hg_at : ∀ {mj : Mem} {vsj : List (Option Val)},
      Loc (globalenvC p) fn_relax e m
        (fpOr (arrFP bdi odi G.n) (heapFP bh oh bk ok bv ov ks0.length)) mj vsj →
      WGraphAt mj bg og G bo oo bd od bw ow := fun hLj =>
    wgraphAt_modifies hg0
      ⟨Mem.unchangedOn_mono hLj.fr (fun b z hP hv =>
        ⟨by simpa [Mem.validBlock] using hv, hP⟩)⟩
      hav0.1 hav0.2.1 hav0.2.2.1 hav0.2.2.2.1 hav0.2.2.2.2
  csp_steps
  refine wp_loop (m₀ := m₆)
    (Inv := fun t mi => t = E0 ∧ ∃ k : Nat, ∃ ks vs : List Int, ∃ szk : Nat,
      ∃ vop ndop : Option Val,
      (k : Int) ≤ cell G.off (u + 1) - cell G.off u ∧
      ks.length = ks0.length ∧ vs.length = vs0.length ∧
      sz0 ≤ szk ∧ szk ≤ sz0 + k ∧ szk + (degOf G u - k) ≤ ks0.length ∧
      HeapOrd ks szk ∧
      HeapAt mi bh oh bk ok bv ov ks vs szk ∧
      WP.ArrayAt mi bdi (Ptrofs.unsigned odi) (relaxGo G ds0 u d k) ∧
      (∀ kw w, InHeap ks0 vs0 sz0 kw w → InHeap ks vs szk kw w) ∧
      (∀ kw w, InHeap ks vs szk kw w → InHeap ks0 vs0 sz0 kw w ∨
        ∃ e : Int, cell G.off u ≤ e ∧ e < cell G.off u + (k : Int) ∧
          w = cell G.dst e ∧ kw = d + cell G.wt e ∧
          cell (relaxL G ds0 u d) w ≤ kw ∧ cell (relaxL G ds0 u d) w ≠ -1) ∧
      (∀ w : Int, 0 ≤ w → cell (relaxGo G ds0 u d k) w ≠ cell ds0 w →
        InHeap ks vs szk (cell (relaxGo G ds0 u d k) w) w) ∧
      PermsGe (fun _ _ => True) m mi ∧
      Loc (globalenvC p) fn_relax e m
        (fpOr (arrFP bdi odi G.n) (heapFP bh oh bk ok bv ov ks0.length)) mi
        [some (.Vptr bg og), some (.Vptr bdi odi), some (.Vptr bh oh),
          some (.Vint (Wrd.repr 32 u)), some (.Vint (Wrd.repr 32 d)),
          some (.Vptr bo oo), some (.Vptr bd od), some (.Vptr bw ow),
          some (.Vint (Wrd.repr 32 (cell G.off u + (k : Int)))), vop, ndop])
    ?_ ⟨rfl, 0, ks0, vs0, sz0, none, none, by omega, rfl, rfl,
      Nat.le_refl _, Nat.le_add_right _ _, by simpa using hcap, hord0,
      heapAt_entry_dj hL₆ hat0, WP.arrayAt_loc hL₆ hdsA0 (fun _ _ _ h => h.elim),
      fun _ _ h => h, fun _ _ h => Or.inl h,
      fun _ _ h => absurd rfl h, hpk₆,
      by
        simp only [show ((0 : Nat) : Int) = 0 from rfl, Int.add_zero]
        exact hL₆.mono (W' := fpOr (arrFP bdi odi G.n)
          (heapFP bh oh bk ok bv ov ks0.length)) (fun b o h => h.elim)⟩
  rintro n ih t mi ⟨rfl, k, ks, vs, szk, vop, ndop, hk, hkl, hvl, hszlo, hszhi, hszcap,
    hordk, hatk, hAk, hOld, hNew, hCh, hpki, hLi⟩

  have hlenv : vs.length = ks.length := hatk.lenv
  have hbdi_mi : ValidBlk mi bdi := ⟨hbdi1, Nat.lt_of_lt_of_le hbdi_lt (Nat.le_trans (Nat.le_add_right _ _) hLi.next)⟩
  have hgmi : WGraphAt mi bg og G bo oo bd od bw ow := hg_at hLi
  have hek0 : 0 ≤ cell G.off u + (k : Int) := by omega
  have hekI : cell G.off u + (k : Int) ≤ 2147483647 := by omega
  have hld_offu1 : Mem.loadv .Mint32 mi (.Vptr bo (Ptrofs.add oo (Ptrofs.mul (Ptrofs.repr 4)
        (Ptrofs.ofInts (Wrd.add (Wrd.repr 32 u) (Wrd.repr 32 1)))))) =
      some (.Vint (Wrd.repr 32 (cell G.off (u + 1)))) := by
    rw [WP.add_repr]
    rw [WP.arrayRO_loadv' hgmi.g.offA hgmi.g.offB (by omega) hu1I hu1tn]
    rfl
  apply wp_det_later det_while
  csp_simple
  csp_int
  apply wp_val_while (boolVal_ofBool _ _ _ _)
  · intro hlt
    simp only [decide_eq_true_eq] at hlt

    have he1 : cell G.off u ≤ cell G.off u + (k : Int) := by omega
    obtain ⟨he0, hem⟩ := wedge_e_range hGok hu0 hun he1 hlt
    obtain ⟨hdv0, hdvn, hwt0⟩ := hGok.2.2.2.2.2 (cell G.off u + (k : Int)) he0 hem
    have hwed : G.WEdge u (cell G.dst (cell G.off u + (k : Int)))
        (cell G.wt (cell G.off u + (k : Int))) :=
      ⟨hu0, hun, cell G.off u + (k : Int), he1, hlt, rfl, rfl⟩
    have hnd_le : d + cell G.wt (cell G.off u + (k : Int)) ≤ 2147483647 :=
      hov _ _ hwed
    have hwtI : WP.IsInt (cell G.wt (cell G.off u + (k : Int))) := by
      have hmem : cell G.wt (cell G.off u + (k : Int)) ∈ G.wt := by
        have hidx : (cell G.off u + (k : Int)).toNat < G.wt.length := by
          rw [hwtLen]; omega
        have hce : cell G.wt (cell G.off u + (k : Int)) =
            G.wt[(cell G.off u + (k : Int)).toNat] := by
          rw [cell_getD_rl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
          rfl
        rw [hce]; exact List.getElem_mem _
      exact hgmi.wtA.ints _ hmem
    have hndI : WP.IsInt (d + cell G.wt (cell G.off u + (k : Int))) := ⟨by omega, hnd_le⟩
    have hvI : WP.IsInt (cell G.dst (cell G.off u + (k : Int))) := ⟨by omega, by omega⟩
    have hvtn : (cell G.dst (cell G.off u + (k : Int))).toNat <
        (relaxGo G ds0 u d k).length := by
      rw [relaxGo_length, hdslen]; omega
    have hcellkI : WP.IsInt (cell (relaxGo G ds0 u d k)
        (cell G.dst (cell G.off u + (k : Int)))) := by
      have h := WP.arrayRO_getD_int hAk.toRO hvtn
      exact h
    have hdsbndR : Ptrofs.unsigned odi + 4 * ((relaxGo G ds0 u d k).length : Int) ≤
        Ptrofs.maxUnsigned + 1 := by
      rw [relaxGo_length, hdslen]; exact hdsbnd
    have hld_dst : Mem.loadv .Mint32 mi (.Vptr bd (Ptrofs.add od (Ptrofs.mul (Ptrofs.repr 4)
          (Ptrofs.ofInts (Wrd.repr 32 (cell G.off u + (k : Int))))))) =
        some (.Vint (Wrd.repr 32 (cell G.dst (cell G.off u + (k : Int))))) := by
      rw [WP.arrayRO_loadv' hgmi.g.dstA hgmi.g.dstB he0 (by omega) (by rw [hdstLen]; omega)]
      rfl

    csp_steps
    csp_set'
    intro mi₁ hLi₁ hs₁
    have hpk₁ : PermsGe (fun _ _ => True) m mi₁ := pk_store hpki hs₁
    have hu₁ : Mem.UnchangedOn (heapFP bh oh bk ok bv ov ks.length) mi mi₁ :=
      storeUnchangedOn_local_rl hs₁ (hLi₁.local_pos _)
        (fun b z hFP => by
          rcases hFP with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
          · exact hbh_lt
          · exact hbk_lt
          · exact hbv_lt)
    have hat₁ : HeapAt mi₁ bh oh bk ok bv ov ks vs szk :=
      heapAt_unchanged hatk hu₁ (fun _ _ hP => hP)
    have hA₁ : WP.ArrayAt mi₁ bdi (Ptrofs.unsigned odi) (relaxGo G ds0 u d k) :=
      WP.arrayAt_store_other hAk hs₁ (hLi₁.local_pos _)
        (fun h => Nat.not_lt_of_le (Nat.le_add_right _ _) (h ▸ hbdi_lt))
    have hg₁ : WGraphAt mi₁ bg og G bo oo bd od bw ow := hg_at hLi₁
    have hld_wt : Mem.loadv .Mint32 mi₁ (.Vptr bw (Ptrofs.add ow (Ptrofs.mul (Ptrofs.repr 4)
          (Ptrofs.ofInts (Wrd.repr 32 (cell G.off u + (k : Int))))))) =
        some (.Vint (Wrd.repr 32 (cell G.wt (cell G.off u + (k : Int))))) := by
      rw [WP.arrayRO_loadv' hg₁.wtA hg₁.wtB he0 (by omega) (by rw [hwtLen]; omega)]
      rfl

    csp_steps
    csp_set'
    intro mi₂ hLi₂ hs₂
    try simp only [WP.add_repr] at hLi₂
    have hpk₂ : PermsGe (fun _ _ => True) m mi₂ := pk_store hpk₁ hs₂
    have hu₂ : Mem.UnchangedOn (heapFP bh oh bk ok bv ov ks.length) mi₁ mi₂ :=
      storeUnchangedOn_local_rl hs₂ (hLi₂.local_pos _)
        (fun b z hFP => by
          rcases hFP with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
          · exact hbh_lt
          · exact hbk_lt
          · exact hbv_lt)
    have hat₂ : HeapAt mi₂ bh oh bk ok bv ov ks vs szk :=
      heapAt_unchanged hat₁ hu₂ (fun _ _ hP => hP)
    have hA₂ : WP.ArrayAt mi₂ bdi (Ptrofs.unsigned odi) (relaxGo G ds0 u d k) :=
      WP.arrayAt_store_other hA₁ hs₂ (hLi₂.local_pos _)
        (fun h => Nat.not_lt_of_le (Nat.le_add_right _ _) (h ▸ hbdi_lt))
    have hld_dv : Mem.loadv .Mint32 mi₂ (.Vptr bdi (Ptrofs.add odi (Ptrofs.mul (Ptrofs.repr 4)
          (Ptrofs.ofInts (Wrd.repr 32 (cell G.dst (cell G.off u + (k : Int)))))))) =
        some (.Vint (Wrd.repr 32 (cell (relaxGo G ds0 u d k)
          (cell G.dst (cell G.off u + (k : Int)))))) := by
      have h1 := WP.arrayAt_loadv hA₂ hdsbndR hdv0 (by omega) hvtn
      have hce : cell (relaxGo G ds0 u d k) (cell G.dst (cell G.off u + (k : Int))) =
          (relaxGo G ds0 u d k)[(cell G.dst (cell G.off u + (k : Int))).toNat] := by
        rw [cell_getD_rl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvtn]
        rfl
      rw [hce]; exact h1

    csp_steps
    csp_seqor
    by_cases hcond : cell (relaxGo G ds0 u d k) (cell G.dst (cell G.off u + (k : Int))) = -1 ∨
        d + cell G.wt (cell G.off u + (k : Int)) <
          cell (relaxGo G ds0 u d k) (cell G.dst (cell G.off u + (k : Int)))
    · have hb1 : decide (cell (relaxGo G ds0 u d k)
            (cell G.dst (cell G.off u + (k : Int))) = -1 ∨
          d + cell G.wt (cell G.off u + (k : Int)) <
            cell (relaxGo G ds0 u d k) (cell G.dst (cell G.off u + (k : Int)))) = true :=
        decide_eq_true hcond
      rcases hcond with hceq | hclt
      · rw [show (Wrd.repr 32 (cell (relaxGo G ds0 u d k)
              (cell G.dst (cell G.off u + (k : Int))))).eq (Wrd.repr 32 (-1)) = true from by
            rw [eq_repr32 hcellkI ⟨by decide, by decide⟩]; exact decide_eq_true hceq]
        simp only [if_true]
        csp_steps
        · have hk1le : k + 1 ≤ degOf G u := by
            have h1 : ((k + 1 : Nat) : Int) ≤ ((degOf G u : Nat) : Int) := by
              rw [hdegI]; omega
            omega
          have hset : relaxGo G ds0 u d (k + 1) =
              (relaxGo G ds0 u d k).set (cell G.dst (cell G.off u + (k : Int))).toNat
                (d + cell G.wt (cell G.off u + (k : Int))) := by
            rw [relaxGo_succ, if_pos (Or.inl hceq)]
          have hleK := relaxGo_cell_le_after_set_rl hdslen hGok hu0 hun hd0 hk1le
            (by omega) hdv0 hdvn rfl hset
          have hiofs := WP.index_offset_sz odi hszT0c hdv0 (by omega) (len := G.n)
            (by omega) hdsbnd
          have hbv : ∀ w : Int, 0 ≤ w → cell (relaxGo G ds0 u d (k + 1)) w ≠ cell ds0 w →
              w = cell G.dst (cell G.off u + (k : Int)) ∨
                cell (relaxGo G ds0 u d k) w ≠ cell ds0 w := by
            intro w hw0 hwne
            by_cases hwv : w = cell G.dst (cell G.off u + (k : Int))
            · exact Or.inl hwv
            · refine Or.inr ?_
              intro hce
              apply hwne
              rw [hset, cell_set_ne hw0 hdv0 hwv, hce]
          csp_steps
          csp_store
          · rw [hiofs]; exact hA₂.writable _ hvtn
          · intro mi₃ hs₃
            rw [hiofs] at hs₃
            have hA₃ : WP.ArrayAt mi₃ bdi (Ptrofs.unsigned odi) (relaxGo G ds0 u d (k + 1)) := by
              rw [hset]; exact WP.arrayAt_store hA₂ hvtn hndI hbdi1 hs₃
            have hat₃ : HeapAt mi₃ bh oh bk ok bv ov ks vs szk :=
              heapAt_dist_store_rl hat₂ hdh1 (by rw [hkl]; exact hdh2)
                (by rw [hvl]; exact hdh3) hbdi1 (by omega) hs₃
            have hL₃ := (loc_store_caller hLi₂ hs₃ hbdi1 hbdi_lt).mono (fun b o hrc => by
              rcases hrc with h | ⟨rfl, h1, h2⟩
              · exact h
              · exact Or.inl ⟨rfl, by omega, by simp only [MemoryChunk.size] at h2; omega⟩)
            have hpk₃ : PermsGe (fun _ _ => True) m mi₃ := pk_store hpk₂ hs₃
            have hszlt : szk < ks.length := by
              have h1 : k < degOf G u := by omega
              rw [hkl]; omega
            csp_steps
            csp_call hpush_ok
            refine ⟨⟨⟨bh, oh, bk, ok, bv, ov, ks, vs, szk⟩,
              d + cell G.wt (cell G.off u + (k : Int)),
              cell G.dst (cell G.off u + (k : Int))⟩,
              ⟨rfl, hat₃, hordk, hszlt, hndI, hvI⟩, ?_⟩
            rintro t₁ v mi₄ ⟨rfl, rfl, ks', vs', hat₄, hkl', hvl', hord', hiff', hmod₄, hpg₄⟩ hu₄
            have hL₄ := loc_modifies hL₃ hmod₄.unchanged (fun j _ o' hf => by
              rcases hf with ⟨hbh, _, _⟩ | ⟨hbk2, _, _⟩ | ⟨hbv2, _, _⟩
              · have hbh' : m.nextblock + j = bh := hbh
                exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbh' ▸ hbh_lt)
              · have hbk' : m.nextblock + j = bk := hbk2
                exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbk' ▸ hbk_lt)
              · have hbv' : m.nextblock + j = bv := hbv2
                exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbv' ▸ hbv_lt))
            have hpk₄ : PermsGe (fun _ _ => True) m mi₄ :=
              hL₃.pk_call hpk₃ hmod₄.unchanged hpg₄
            have hA₄ : WP.ArrayAt mi₄ bdi (Ptrofs.unsigned odi) (relaxGo G ds0 u d (k + 1)) :=
              arrayAt_heap_modifies_rl (x := ⟨⟨bg, og, G, bo, oo, bd, od, bw, ow⟩, src,
                  bdi, odi, ds0, ⟨bh, oh, bk, ok, bv, ov, ks, vs, szk⟩, u, d⟩) hA₃
                (by rw [relaxGo_length]; exact hdslen)
                ⟨hbdi1, Nat.lt_of_lt_of_le hbdi_lt (Nat.le_trans (Nat.le_add_right _ _) hL₃.next)⟩ hat₃.lenv
                ⟨hdh1, by rw [hkl]; exact hdh2, by rw [hvl]; exact hdh3⟩ hmod₄
            csp_steps
            csp_set'
            intro mi₅ hLi₅ hs₅
            try simp only [WP.add_repr] at hLi₅
            have hpk₅ : PermsGe (fun _ _ => True) m mi₅ := pk_store hpk₄ hs₅
            have hat₅ : HeapAt mi₅ bh oh bk ok bv ov ks' vs' (szk + 1) :=
              heapAt_unchanged hat₄
                (storeUnchangedOn_local_rl hs₅ (hLi₅.local_pos _)
                  (fun b z hFP => by
                    rcases hFP with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
                    · exact hbh_lt
                    · exact hbk_lt
                    · exact hbv_lt))
                (fun _ _ hP => hP)
            have hA₅ : WP.ArrayAt mi₅ bdi (Ptrofs.unsigned odi) (relaxGo G ds0 u d (k + 1)) :=
              WP.arrayAt_store_other hA₄ hs₅ (hLi₅.local_pos _)
                (fun h => Nat.not_lt_of_le (Nat.le_add_right _ _) (h ▸ hbdi_lt))
            have hL₅ : Loc (globalenvC p) fn_relax e m
                (fpOr (arrFP bdi odi G.n) (heapFP bh oh bk ok bv ov ks0.length)) mi₅
                [some (.Vptr bg og), some (.Vptr bdi odi), some (.Vptr bh oh),
                  some (.Vint (Wrd.repr 32 u)), some (.Vint (Wrd.repr 32 d)),
                  some (.Vptr bo oo), some (.Vptr bd od), some (.Vptr bw ow),
                  some (.Vint (Wrd.repr 32 (cell G.off u + ((k + 1 : Nat) : Int)))),
                  some (.Vint (Wrd.repr 32 (cell G.dst (cell G.off u + (k : Int))))),
                  some (.Vint (Wrd.repr 32 (d + cell G.wt (cell G.off u + (k : Int)))))] := by
              have hW : ∀ b o, fpOr (arrFP bdi odi G.n)
                    (heapFP bh oh bk ok bv ov ks0.length) b o ∨
                  HeapX.fp ⟨bh, oh, bk, ok, bv, ov, ks, vs, szk⟩ b o →
                  fpOr (arrFP bdi odi G.n) (heapFP bh oh bk ok bv ov ks0.length) b o := by
                intro b o h
                rcases h with h | h
                · exact h
                · rcases h with h | h | h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr (Or.inl (by rwa [hkl] at h)))
                  · exact Or.inr (Or.inr (Or.inr (by rwa [hkl] at h)))
              have hLm := hLi₅.mono hW
              have ek1 : cell G.off u + ((k + 1 : Nat) : Int) = cell G.off u + (k : Int) + 1 := by omega
              rw [ek1]
              exact hLm
            csp_steps
            refine ih E0 mi₅ ⟨rfl, k + 1, ks', vs', szk + 1, _, _, by omega,
              hkl'.trans hkl, hvl'.trans hvl,
              by omega, by omega, by omega, hord', hat₅, hA₅,
              fun kw w hw => (hiff' kw w).2 (Or.inl (hOld kw w hw)),
              ?_, ?_, hpk₅, hL₅⟩
            · intro kw w hw
              rcases (hiff' kw w).1 hw with h | ⟨rfl, rfl⟩
              · rcases hNew kw w h with h0 | ⟨e2, he21, he22, hw2, hk2, hle2, hne2⟩
                · exact Or.inl h0
                · exact Or.inr ⟨e2, he21, by omega, hw2, hk2, hle2, hne2⟩
              · refine Or.inr ⟨cell G.off u + (k : Int), he1, by omega, rfl, rfl, ?_, ?_⟩
                · have hL : relaxL G ds0 u d = relaxGo G ds0 u d (degOf G u) := rfl
                  rw [hL]; exact hleK.1
                · have hL : relaxL G ds0 u d = relaxGo G ds0 u d (degOf G u) := rfl
                  rw [hL]; exact hleK.2
            · intro w hw0 hwne
              by_cases hwv : w = cell G.dst (cell G.off u + (k : Int))
              · rw [hwv]
                have hcell : cell (relaxGo G ds0 u d (k + 1))
                    (cell G.dst (cell G.off u + (k : Int))) =
                    d + cell G.wt (cell G.off u + (k : Int)) := by
                  rw [hset, cell_set_eq hdv0 hvtn]
                rw [hcell]
                exact (hiff' _ _).2 (Or.inr ⟨rfl, rfl⟩)
              · have hprev : cell (relaxGo G ds0 u d k) w ≠ cell ds0 w := by
                  intro hce
                  apply hwne
                  rw [hset, cell_set_ne hw0 hdv0 hwv, hce]
                have hcellw : cell (relaxGo G ds0 u d (k + 1)) w =
                    cell (relaxGo G ds0 u d k) w := by
                  rw [hset, cell_set_ne hw0 hdv0 hwv]
                rw [hcellw]
                exact (hiff' _ _).2 (Or.inl (hCh w hw0 hprev))
      · rw [show (Wrd.repr 32 (cell (relaxGo G ds0 u d k)
              (cell G.dst (cell G.off u + (k : Int))))).eq (Wrd.repr 32 (-1)) = false from by
            rw [eq_repr32 hcellkI ⟨by decide, by decide⟩]
            exact decide_eq_false (fun hh => by omega)]
        simp only [Bool.false_eq_true, if_false]
        csp_paren
        have hb2 : (Wrd.repr 32 (d + cell G.wt (cell G.off u + (k : Int)))).lt
            (Wrd.repr 32 (cell (relaxGo G ds0 u d k) (cell G.dst (cell G.off u + (k : Int))))) = true := by
          rw [lt_repr32 hndI hcellkI]; exact decide_eq_true hclt
        rw [hb2]
        csp_steps
        · intro _
          have hk1le : k + 1 ≤ degOf G u := by
            have h1 : ((k + 1 : Nat) : Int) ≤ ((degOf G u : Nat) : Int) := by
              rw [hdegI]; omega
            omega
          have hset : relaxGo G ds0 u d (k + 1) =
              (relaxGo G ds0 u d k).set (cell G.dst (cell G.off u + (k : Int))).toNat
                (d + cell G.wt (cell G.off u + (k : Int))) := by
            rw [relaxGo_succ, if_pos (Or.inr hclt)]
          have hleK := relaxGo_cell_le_after_set_rl hdslen hGok hu0 hun hd0 hk1le
            (by omega) hdv0 hdvn rfl hset
          have hiofs := WP.index_offset_sz odi hszT0c hdv0 (by omega) (len := G.n)
            (by omega) hdsbnd
          have hbv : ∀ w : Int, 0 ≤ w → cell (relaxGo G ds0 u d (k + 1)) w ≠ cell ds0 w →
              w = cell G.dst (cell G.off u + (k : Int)) ∨
                cell (relaxGo G ds0 u d k) w ≠ cell ds0 w := by
            intro w hw0 hwne
            by_cases hwv : w = cell G.dst (cell G.off u + (k : Int))
            · exact Or.inl hwv
            · refine Or.inr ?_
              intro hce
              apply hwne
              rw [hset, cell_set_ne hw0 hdv0 hwv, hce]
          csp_steps
          csp_store
          · rw [hiofs]; exact hA₂.writable _ hvtn
          · intro mi₃ hs₃
            rw [hiofs] at hs₃
            have hA₃ : WP.ArrayAt mi₃ bdi (Ptrofs.unsigned odi) (relaxGo G ds0 u d (k + 1)) := by
              rw [hset]; exact WP.arrayAt_store hA₂ hvtn hndI hbdi1 hs₃
            have hat₃ : HeapAt mi₃ bh oh bk ok bv ov ks vs szk :=
              heapAt_dist_store_rl hat₂ hdh1 (by rw [hkl]; exact hdh2)
                (by rw [hvl]; exact hdh3) hbdi1 (by omega) hs₃
            have hL₃ := (loc_store_caller hLi₂ hs₃ hbdi1 hbdi_lt).mono (fun b o hrc => by
              rcases hrc with h | ⟨rfl, h1, h2⟩
              · exact h
              · exact Or.inl ⟨rfl, by omega, by simp only [MemoryChunk.size] at h2; omega⟩)
            have hpk₃ : PermsGe (fun _ _ => True) m mi₃ := pk_store hpk₂ hs₃
            have hszlt : szk < ks.length := by
              have h1 : k < degOf G u := by omega
              rw [hkl]; omega
            csp_steps
            csp_call hpush_ok
            refine ⟨⟨⟨bh, oh, bk, ok, bv, ov, ks, vs, szk⟩,
              d + cell G.wt (cell G.off u + (k : Int)),
              cell G.dst (cell G.off u + (k : Int))⟩,
              ⟨rfl, hat₃, hordk, hszlt, hndI, hvI⟩, ?_⟩
            rintro t₁ v mi₄ ⟨rfl, rfl, ks', vs', hat₄, hkl', hvl', hord', hiff', hmod₄, hpg₄⟩ hu₄
            have hL₄ := loc_modifies hL₃ hmod₄.unchanged (fun j _ o' hf => by
              rcases hf with ⟨hbh, _, _⟩ | ⟨hbk2, _, _⟩ | ⟨hbv2, _, _⟩
              · have hbh' : m.nextblock + j = bh := hbh
                exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbh' ▸ hbh_lt)
              · have hbk' : m.nextblock + j = bk := hbk2
                exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbk' ▸ hbk_lt)
              · have hbv' : m.nextblock + j = bv := hbv2
                exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbv' ▸ hbv_lt))
            have hpk₄ : PermsGe (fun _ _ => True) m mi₄ :=
              hL₃.pk_call hpk₃ hmod₄.unchanged hpg₄
            have hA₄ : WP.ArrayAt mi₄ bdi (Ptrofs.unsigned odi) (relaxGo G ds0 u d (k + 1)) :=
              arrayAt_heap_modifies_rl (x := ⟨⟨bg, og, G, bo, oo, bd, od, bw, ow⟩, src,
                  bdi, odi, ds0, ⟨bh, oh, bk, ok, bv, ov, ks, vs, szk⟩, u, d⟩) hA₃
                (by rw [relaxGo_length]; exact hdslen)
                ⟨hbdi1, Nat.lt_of_lt_of_le hbdi_lt (Nat.le_trans (Nat.le_add_right _ _) hL₃.next)⟩ hat₃.lenv
                ⟨hdh1, by rw [hkl]; exact hdh2, by rw [hvl]; exact hdh3⟩ hmod₄
            csp_steps
            csp_set'
            intro mi₅ hLi₅ hs₅
            try simp only [WP.add_repr] at hLi₅
            have hpk₅ : PermsGe (fun _ _ => True) m mi₅ := pk_store hpk₄ hs₅
            have hat₅ : HeapAt mi₅ bh oh bk ok bv ov ks' vs' (szk + 1) :=
              heapAt_unchanged hat₄
                (storeUnchangedOn_local_rl hs₅ (hLi₅.local_pos _)
                  (fun b z hFP => by
                    rcases hFP with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
                    · exact hbh_lt
                    · exact hbk_lt
                    · exact hbv_lt))
                (fun _ _ hP => hP)
            have hA₅ : WP.ArrayAt mi₅ bdi (Ptrofs.unsigned odi) (relaxGo G ds0 u d (k + 1)) :=
              WP.arrayAt_store_other hA₄ hs₅ (hLi₅.local_pos _)
                (fun h => Nat.not_lt_of_le (Nat.le_add_right _ _) (h ▸ hbdi_lt))
            have hL₅ : Loc (globalenvC p) fn_relax e m
                (fpOr (arrFP bdi odi G.n) (heapFP bh oh bk ok bv ov ks0.length)) mi₅
                [some (.Vptr bg og), some (.Vptr bdi odi), some (.Vptr bh oh),
                  some (.Vint (Wrd.repr 32 u)), some (.Vint (Wrd.repr 32 d)),
                  some (.Vptr bo oo), some (.Vptr bd od), some (.Vptr bw ow),
                  some (.Vint (Wrd.repr 32 (cell G.off u + ((k + 1 : Nat) : Int)))),
                  some (.Vint (Wrd.repr 32 (cell G.dst (cell G.off u + (k : Int))))),
                  some (.Vint (Wrd.repr 32 (d + cell G.wt (cell G.off u + (k : Int)))))] := by
              have hW : ∀ b o, fpOr (arrFP bdi odi G.n)
                    (heapFP bh oh bk ok bv ov ks0.length) b o ∨
                  HeapX.fp ⟨bh, oh, bk, ok, bv, ov, ks, vs, szk⟩ b o →
                  fpOr (arrFP bdi odi G.n) (heapFP bh oh bk ok bv ov ks0.length) b o := by
                intro b o h
                rcases h with h | h
                · exact h
                · rcases h with h | h | h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr (Or.inl (by rwa [hkl] at h)))
                  · exact Or.inr (Or.inr (Or.inr (by rwa [hkl] at h)))
              have hLm := hLi₅.mono hW
              have ek1 : cell G.off u + ((k + 1 : Nat) : Int) = cell G.off u + (k : Int) + 1 := by omega
              rw [ek1]
              exact hLm
            csp_steps
            refine ih E0 mi₅ ⟨rfl, k + 1, ks', vs', szk + 1, _, _, by omega,
              hkl'.trans hkl, hvl'.trans hvl,
              by omega, by omega, by omega, hord', hat₅, hA₅,
              fun kw w hw => (hiff' kw w).2 (Or.inl (hOld kw w hw)),
              ?_, ?_, hpk₅, hL₅⟩
            · intro kw w hw
              rcases (hiff' kw w).1 hw with h | ⟨rfl, rfl⟩
              · rcases hNew kw w h with h0 | ⟨e2, he21, he22, hw2, hk2, hle2, hne2⟩
                · exact Or.inl h0
                · exact Or.inr ⟨e2, he21, by omega, hw2, hk2, hle2, hne2⟩
              · refine Or.inr ⟨cell G.off u + (k : Int), he1, by omega, rfl, rfl, ?_, ?_⟩
                · have hL : relaxL G ds0 u d = relaxGo G ds0 u d (degOf G u) := rfl
                  rw [hL]; exact hleK.1
                · have hL : relaxL G ds0 u d = relaxGo G ds0 u d (degOf G u) := rfl
                  rw [hL]; exact hleK.2
            · intro w hw0 hwne
              by_cases hwv : w = cell G.dst (cell G.off u + (k : Int))
              · rw [hwv]
                have hcell : cell (relaxGo G ds0 u d (k + 1))
                    (cell G.dst (cell G.off u + (k : Int))) =
                    d + cell G.wt (cell G.off u + (k : Int)) := by
                  rw [hset, cell_set_eq hdv0 hvtn]
                rw [hcell]
                exact (hiff' _ _).2 (Or.inr ⟨rfl, rfl⟩)
              · have hprev : cell (relaxGo G ds0 u d k) w ≠ cell ds0 w := by
                  intro hce
                  apply hwne
                  rw [hset, cell_set_ne hw0 hdv0 hwv, hce]
                have hcellw : cell (relaxGo G ds0 u d (k + 1)) w =
                    cell (relaxGo G ds0 u d k) w := by
                  rw [hset, cell_set_ne hw0 hdv0 hwv]
                rw [hcellw]
                exact (hiff' _ _).2 (Or.inl (hCh w hw0 hprev))
        · intro hfb
          cases hfb
    · have hb1 : (Wrd.repr 32 (cell (relaxGo G ds0 u d k)
            (cell G.dst (cell G.off u + (k : Int))))).eq (Wrd.repr 32 (-1)) = false := by
          rw [eq_repr32 hcellkI ⟨by decide, by decide⟩]
          exact decide_eq_false (fun hh => hcond (Or.inl hh))
      rw [hb1]
      simp only [Bool.false_eq_true, if_false]
      csp_paren
      have hb2 : (Wrd.repr 32 (d + cell G.wt (cell G.off u + (k : Int)))).lt
          (Wrd.repr 32 (cell (relaxGo G ds0 u d k) (cell G.dst (cell G.off u + (k : Int))))) = false := by
        rw [lt_repr32 hndI hcellkI]; exact decide_eq_false (fun hh => hcond (Or.inr hh))
      rw [hb2]
      csp_steps
      · intro hfb
        cases hfb
      · intro _
        have hA₂' : WP.ArrayAt mi₂ bdi (Ptrofs.unsigned odi) (relaxGo G ds0 u d (k + 1)) := by
          rw [relaxGo_succ, if_neg hcond]; exact hA₂
        csp_steps
        csp_set'
        intro mi₃ hLi₃ hs₃
        try simp only [WP.add_repr] at hLi₃
        have hpk₃ : PermsGe (fun _ _ => True) m mi₃ := pk_store hpk₂ hs₃
        have hat₃ : HeapAt mi₃ bh oh bk ok bv ov ks vs szk :=
          heapAt_unchanged hat₂
            (storeUnchangedOn_local_rl hs₃ (hLi₃.local_pos _)
              (fun b z hFP => by
                rcases hFP with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
                · exact hbh_lt
                · exact hbk_lt
                · exact hbv_lt))
            (fun _ _ hP => hP)
        have hA₃ : WP.ArrayAt mi₃ bdi (Ptrofs.unsigned odi) (relaxGo G ds0 u d (k + 1)) :=
          WP.arrayAt_store_other hA₂' hs₃ (hLi₃.local_pos _)
            (fun h => Nat.not_lt_of_le (Nat.le_add_right _ _) (h ▸ hbdi_lt))
        csp_steps
        refine ih E0 mi₃ ⟨rfl, k + 1, ks, vs, szk,
          some (.Vint (Wrd.repr 32 (cell G.dst (cell G.off u + (k : Int))))),
          some (.Vint (Wrd.repr 32 (d + cell G.wt (cell G.off u + (k : Int))))),
          by omega, hkl, hvl,
          hszlo, by omega, by omega, hordk, hat₃, hA₃, hOld,
          fun kw w hw => by
            rcases hNew kw w hw with h0 | ⟨e2, he21, he22, hw2, hk2, hle2, hne2⟩
            · exact Or.inl h0
            · exact Or.inr ⟨e2, he21, by omega, hw2, hk2, hle2, hne2⟩,
          fun w hw0 hwne => by
            have heq : relaxGo G ds0 u d (k + 1) = relaxGo G ds0 u d k := by
              rw [relaxGo_succ, if_neg hcond]
            rw [heq] at hwne ⊢
            exact hCh w hw0 hwne,
          hpk₃, ?_⟩
        have ek1 : cell G.off u + ((k + 1 : Nat) : Int) = cell G.off u + (k : Int) + 1 := by omega
        rw [ek1]
        exact hLi₃
  · intro hge
    simp only [decide_eq_false_iff_not] at hge
    have hkK : (k : Int) = cell G.off (u + 1) - cell G.off u := by omega
    have hkdeg : k = degOf G u := by
      have h1 : ((k : Nat) : Int) = ((degOf G u : Nat) : Int) := by rw [hkK, hdegI]
      omega
    csp_steps
    refine wp_skip_ret_loc hLi fun m' hu hu' => ?_
    have hat' : HeapAt m' bh oh bk ok bv ov ks vs szk :=
      heapAt_unchanged hatk hu' (fun b o hFP => by
        rcases hFP with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
        · exact hbh_lt
        · exact hbk_lt
        · exact hbv_lt)
    have hA' : WP.ArrayAt m' bdi (Ptrofs.unsigned odi) (relaxL G ds0 u d) := by
      have h1 : WP.ArrayAt m' bdi (Ptrofs.unsigned odi) (relaxGo G ds0 u d k) :=
        WP.arrayAt_unchanged hAk hu'
          (by simp only [Mem.validBlock, decide_eq_true_eq]; exact hbdi_mi.2)
          (fun _ _ _ => hbdi_lt)
      have hL : relaxL G ds0 u d = relaxGo G ds0 u d k := by
        show relaxGo G ds0 u d (degOf G u) = relaxGo G ds0 u d k
        rw [hkdeg]
      rw [hL]; exact h1
    have hg' : WGraphAt m' bg og G bo oo bd od bw ow :=
      wgraphAt_modifies hg0 ⟨hu⟩ hav0.1 hav0.2.1 hav0.2.2.1 hav0.2.2.2.1 hav0.2.2.2.2
    have hpk' : PermsGe (fun _ _ => True) m m' := hLi.pk_ret hpki hu'
    have hsz' : szk ≤ sz0 + degOf G u := by omega
    refine ⟨rfl, rfl, hg', hA', ks, vs, szk, hat', hkl, hvl, hordk, hszlo,
      hsz', hOld, ?_, ?_, ⟨hu⟩,
      fun b' o' kk q _ hq => hpk' b' o' kk q trivial hq⟩
    · intro kw w hw
      rcases hNew kw w hw with h0 | ⟨e2, he21, he22, hw2, hk2, hle2, hne2⟩
      · exact Or.inl h0
      · have he2b : e2 < cell G.off (u + 1) := by omega
        exact Or.inr ⟨e2, he21, he2b, hw2, hle2, hne2, hk2⟩
    · intro w hw0 hwne
      have hL : relaxL G ds0 u d = relaxGo G ds0 u d k := by
        show relaxGo G ds0 u d (degOf G u) = relaxGo G ds0 u d k
        rw [hkdeg]
      rw [hL] at hwne ⊢
      exact hCh w hw0 hwne

theorem relax_core_rl (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true)
    (h_swap : AnyClient.LibCallee p "swap" fdC_swap)
    (h_sift_up : AnyClient.LibCallee p "sift_up" fdC_sift_up)
    (h_push : AnyClient.LibCallee p "push" fdC_push)
    (hag : AnyClient.CeAgree (globalenvC p).genvCenv ceDijk tagsDijk) :
    Transport.SpecOK S p fdC_relax (relaxSpec.full (globalenvC p) fdC_relax) :=
  specOK_client (relax_body_rl S hS hp h_swap h_sift_up h_push hag)

theorem relax_ok_lib (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true)
    (h_swap : AnyClient.LibCallee p "swap" fdC_swap)
    (h_sift_up : AnyClient.LibCallee p "sift_up" fdC_sift_up)
    (h_sift_down : AnyClient.LibCallee p "sift_down" fdC_sift_down)
    (h_push : AnyClient.LibCallee p "push" fdC_push)
    (h_pop : AnyClient.LibCallee p "pop" fdC_pop)
    (h_dijkstra : AnyClient.LibCallee p "dijkstra" fdC_dijkstra)
    (hag : AnyClient.CeAgree (globalenvC p).genvCenv ceDijk tagsDijk) :
    Transport.SpecOK S p fdC_relax (relaxSpec.full (globalenvC p) fdC_relax) :=
  relax_core_rl S hS hp h_swap h_sift_up h_push hag

end CDDijk
end Pilot
end CsemDirect
end SafeCompCert
