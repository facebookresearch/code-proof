import SafeCompCert.CsemDirect.Pilot.CDDijkMem
import SafeCompCert.CsemDirect.WP.Div
import SafeCompCert.CsemDirect.AnyClient.Fields
import SafeCompCert.CsemDirect.LibMem.Frame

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

theorem getD_eq_getElem_dj {l : List Int} {i : Nat} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem idx_unsigned_dj (ofs : Ptrofs) {n len : Nat} (hn : n < len)
    (h1 : n ≤ 2147483647) (hb : Ptrofs.unsigned ofs + 4 * len ≤ Ptrofs.maxUnsigned + 1) :
    Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr 4)
      (Ptrofs.ofInts (Wrd.repr 32 (n : Int))))) = Ptrofs.unsigned ofs + 4 * (n : Int) := by
  have h := index_offset ofs (i := (n : Int)) (by omega) (by omega)
    (by simpa using hn) hb
  simpa using h

theorem idx_unsigned_sz_dj {ce : CompositeEnv} (ofs : Ptrofs) {n len : Nat} (hn : n < len)
    (h1 : n ≤ 2147483647) (hsz : sizeof ce T0 = 4)
    (hb : Ptrofs.unsigned ofs + 4 * len ≤ Ptrofs.maxUnsigned + 1) :
    Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr (sizeof ce T0))
      (ptrofsOfInt .Signed (Wrd.repr 32 (n : Int))))) =
      Ptrofs.unsigned ofs + 4 * (n : Int) := by
  rw [hsz, ptrofsOfInt_signed]
  exact idx_unsigned_dj ofs hn h1 hb

theorem sizeof_T0_dj {ge : CGenv} (hag : AnyClient.CeAgree ge.genvCenv ceDijk tagsDijk) :
    sizeof ge.genvCenv T0 = 4 := by
  have h := sizeof_agree (ty := T0) (AnyClient.CeAgree.mono hag (fun id hid => absurd hid (by simp [topTags, T0])))
  show sizeof ge.genvCenv T0 = 4
  rw [h]
  decide +kernel

theorem heapAt_entry_dj {ge : CGenv} {f : Function} {e : CEnv} {m₀ m : Mem} {vs : List (Option Val)}
    (hL : Loc ge f e m₀ (fun _ _ => False) m vs)
    {bh bk bv : Block} {oh ok ov : Ptrofs} {ks vs₂ : List Int} {sz : Nat}
    (h : HeapAt m₀ bh oh bk ok bv ov ks vs₂ sz) :
    HeapAt m bh oh bk ok bv ov ks vs₂ sz := by
  have hnext : m₀.nextblock ≤ m.nextblock :=
    Nat.le_trans (Nat.le_add_right _ _) hL.next
  have hu : Mem.UnchangedOn (heapFP bh oh bk ok bv ov ks.length) m₀ m := by
    refine ⟨hnext, ?_, ?_⟩
    · intro b o k q hPb hv
      have hb : b < m₀.nextblock := by simpa [Mem.validBlock] using hv
      exact hL.perm hb (fun hw => hw)
    · intro b o hPb hv hp
      have hb : b < m₀.nextblock := by simpa [Mem.validBlock] using hv
      exact hL.fr.contents b o ⟨hb, fun hw => hw⟩ hv hp
  exact heapAt_unchanged h hu (fun _ _ hP => hP)

theorem lenBound_dj {n : Nat} (h : 2 * n ≤ 2147483648) : n ≤ 2147483647 ∧ n < 2147483648 := by
  have h2 : n + n ≤ 2147483648 := Nat.two_mul n ▸ h
  have h3 : n + 1 ≤ 2147483648 := by
    cases n with
    | zero => exact Nat.succ_le_succ (Nat.zero_le _)
    | succ n' =>
      have hlt : n' + 1 + (n' + 1) ≤ 2147483648 := h2
      have hle : n' + 1 + 1 ≤ n' + 1 + (n' + 1) :=
        Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _
      exact Nat.le_trans hle hlt
  exact ⟨Nat.lt_succ_iff.1 (Nat.lt_of_succ_le h3), Nat.lt_of_succ_le h3⟩

theorem swap_body_dj (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true)
    (hag : AnyClient.CeAgree (globalenvC p).genvCenv ceDijk tagsDijk) :
    ∀ m args x, swapSpec.Pre m args x → Flat (globalenvC p) fdC_swap m args → ∀ n,
      Wp (AnyClient.Ctx.ofClient S hS p hp) (swapSpec.Post x args m) n E0
        (.Callstate fdC_swap args .Kstop m) := by
  rintro m args ⟨hx, hi_, hj_⟩ ⟨rfl, hat, hi_sz, hj_sz⟩ hflat n

  obtain ⟨bh, oh, bk, ok, bv, ov, ks, vs, sz⟩ := hx
  dsimp only [HeapX.at, HeapX.fp] at hat ⊢
  have hsz_T0 := sizeof_T0_dj (ge := globalenvC p) hag
  have hge_p : (AnyClient.Ctx.ofClient S hS p hp).ge.genvCenv = (globalenvC p).genvCenv := rfl
  have hbv_h : bh < m.nextblock := LibMem.validBlock_iff.1 hat.validh
  have hbv_k : bk < m.nextblock := LibMem.validBlock_iff.1 hat.validk
  have hbv_v : bv < m.nextblock := LibMem.validBlock_iff.1 hat.validv
  have hi_len : hi_ < ks.length := Nat.lt_of_lt_of_le hi_sz hat.szle
  have hj_len : hj_ < ks.length := Nat.lt_of_lt_of_le hj_sz hat.szle
  have hi_lenV : hi_ < vs.length := by rw [hat.lenv]; exact hi_len
  have hj_lenV : hj_ < vs.length := by rw [hat.lenv]; exact hj_len
  have hcap2 : ks.length ≤ 2147483647 := (lenBound_dj hat.capB).1
  have hi_int : hi_ ≤ 2147483647 := Nat.le_trans (Nat.le_of_lt hi_len) hcap2
  have hj_int : hj_ ≤ 2147483647 := Nat.le_trans (Nat.le_of_lt hj_len) hcap2

  unfold fdC_swap
  refine wp_entry_loc_client (f := fn_swap) entry0_swap frame0_swap
    (agree_of_hag (ge := globalenvC p) hag (Or.inl rfl)) rfl hflat.1 fun e m₂ hL => ?_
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
  have hlki₄ : Mem.loadv .Mint32 m₄ (.Vptr bk (Ptrofs.add ok
      (Ptrofs.mul (Ptrofs.repr (sizeof (globalenvC p).genvCenv T0))
        (ptrofsOfInt .Signed (Wrd.repr 32 (hi_ : Int)))))) =
      some (.Vint (Wrd.repr 32 (ks.getD hi_ 0))) := by
    show Mem.load .Mint32 m₄ bk _ = _
    rw [idx_unsigned_sz_dj ok hi_len hi_int hsz_T0 hat₄.bndk]
    exact arrCap_load_cell hat₄.keyA hi_sz

  csp_steps
  csp_set'
  intro m₅ hL₅ hs₅
  have hpk₅ : PermsGe (fun _ _ => True) m m₅ := pk_store hpk₄ hs₅
  have hat₅ : HeapAt m₅ bh oh bk ok bv ov ks vs sz := heapAt_entry_dj hL₅ hat
  have hlkj₅ : Mem.loadv .Mint32 m₅ (.Vptr bk (Ptrofs.add ok
      (Ptrofs.mul (Ptrofs.repr (sizeof (globalenvC p).genvCenv T0))
        (ptrofsOfInt .Signed (Wrd.repr 32 (hj_ : Int)))))) =
      some (.Vint (Wrd.repr 32 (ks.getD hj_ 0))) := by
    show Mem.load .Mint32 m₅ bk _ = _
    rw [idx_unsigned_sz_dj ok hj_len hj_int hsz_T0 hat₅.bndk]
    exact arrCap_load_cell hat₅.keyA hj_sz

  csp_steps
  csp_store
  · rw [hge_p, idx_unsigned_sz_dj ok hi_len hi_int hsz_T0 hat₅.bndk]
    exact hat₅.keyA.writable hi_ hi_len
  · intro m₆ hs₆
    rw [hge_p, idx_unsigned_sz_dj ok hi_len hi_int hsz_T0 hat₅.bndk] at hs₆
    have hvkj : WP.IsInt (ks.getD hj_ 0) := hat₅.keyA.ints hj_ hj_sz
    have hat₆ : HeapAt m₆ bh oh bk ok bv ov (ks.set hi_ (ks.getD hj_ 0)) vs sz :=
      heapAt_store_key hat₅ hi_len hvkj hs₆
    have hL₆ := loc_store_caller hL₅ hs₆ hat.posk hbv_k
    have hpk₆ : PermsGe (fun _ _ => True) m m₆ := pk_store hpk₅ hs₆

    csp_steps
    csp_store
    · rw [hge_p, idx_unsigned_sz_dj ok hj_len hj_int hsz_T0 (by simpa using hat₆.bndk)]
      exact hat₆.keyA.writable hj_ (by rwa [List.length_set])
    · intro m₇ hs₇
      rw [hge_p, idx_unsigned_sz_dj ok hj_len hj_int hsz_T0 (by simpa using hat₆.bndk)] at hs₇
      have hvki : WP.IsInt (ks.getD hi_ 0) := hat₅.keyA.ints hi_ hi_sz
      have hat₇ : HeapAt m₇ bh oh bk ok bv ov
          ((ks.set hi_ (ks.getD hj_ 0)).set hj_ (ks.getD hi_ 0)) vs sz :=
        heapAt_store_key hat₆ (by rwa [List.length_set]) hvki hs₇
      have hL₇ := hL₆.mono (W' := fun b o => (fun b' o' => False ∨ (b' = bk ∧
          Ptrofs.unsigned ok + 4 * (hi_ : Int) ≤ o' ∧ o' < Ptrofs.unsigned ok + 4 * (hi_ : Int) + 4)) b o ∨
          (b = bk ∧ Ptrofs.unsigned ok + 4 * (hj_ : Int) ≤ o ∧
            o < Ptrofs.unsigned ok + 4 * (hj_ : Int) + 4))
        (fun b o h => Or.inl h)
      have hL₇' := loc_store_caller hL₇ hs₇ hat.posk hbv_k
      have hpk₇ : PermsGe (fun _ _ => True) m m₇ := pk_store hpk₆ hs₇
      have hlvi₇ : Mem.loadv .Mint32 m₇ (.Vptr bv (Ptrofs.add ov
          (Ptrofs.mul (Ptrofs.repr (sizeof (globalenvC p).genvCenv T0))
            (ptrofsOfInt .Signed (Wrd.repr 32 (hi_ : Int)))))) =
          some (.Vint (Wrd.repr 32 (vs.getD hi_ 0))) := by
        show Mem.load .Mint32 m₇ bv _ = _
        rw [idx_unsigned_sz_dj ov hi_lenV hi_int hsz_T0 hat₇.bndv]
        exact arrCap_load_cell hat₇.vertA hi_sz

      csp_steps
      csp_set'
      intro m₈ hL₈ hs₈
      have hpk₈ : PermsGe (fun _ _ => True) m m₈ := pk_store hpk₇ hs₈
      have hat₈ : HeapAt m₈ bh oh bk ok bv ov
          ((ks.set hi_ (ks.getD hj_ 0)).set hj_ (ks.getD hi_ 0)) vs sz := by
        have hpos8 : 1 ≤ m.nextblock + idx fn_swap 93 := hL₈.local_pos _
        have hu₈ : Mem.UnchangedOn
            (heapFP bh oh bk ok bv ov ((ks.set hi_ (ks.getD hj_ 0)).set hj_ (ks.getD hi_ 0)).length)
            m₇ m₈ :=
          storeUnchangedOn hpos8 hs₈ (fun o _ _ hFP => by
            rcases hFP with ⟨hbh, _, _⟩ | ⟨hbk, _, _⟩ | ⟨hbv, _, _⟩
            · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbh ▸ hbv_h)
            · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbk ▸ hbv_k)
            · exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) (hbv ▸ hbv_v))
        exact heapAt_unchanged hat₇ hu₈ (fun _ _ hP => hP)
      have hlvj₈ : Mem.loadv .Mint32 m₈ (.Vptr bv (Ptrofs.add ov
          (Ptrofs.mul (Ptrofs.repr (sizeof (globalenvC p).genvCenv T0))
            (ptrofsOfInt .Signed (Wrd.repr 32 (hj_ : Int)))))) =
          some (.Vint (Wrd.repr 32 (vs.getD hj_ 0))) := by
        show Mem.load .Mint32 m₈ bv _ = _
        rw [idx_unsigned_sz_dj ov hj_lenV hj_int hsz_T0 hat₈.bndv]
        exact arrCap_load_cell hat₈.vertA hj_sz

      csp_steps
      csp_store
      · rw [hge_p, idx_unsigned_sz_dj ov hi_lenV hi_int hsz_T0 hat₈.bndv]
        exact hat₈.vertA.writable hi_ hi_lenV
      · intro m₉ hs₉
        rw [hge_p, idx_unsigned_sz_dj ov hi_lenV hi_int hsz_T0 hat₈.bndv] at hs₉
        have hvvj : WP.IsInt (vs.getD hj_ 0) := hat₂.vertA.ints hj_ hj_sz
        have hat₉ : HeapAt m₉ bh oh bk ok bv ov
            ((ks.set hi_ (ks.getD hj_ 0)).set hj_ (ks.getD hi_ 0))
            (vs.set hi_ (vs.getD hj_ 0)) sz :=
          heapAt_store_vert hat₈ hi_lenV hvvj hs₉
        have hL₉ := hL₈.mono (W' := fun b o =>
            (((False ∨ (b = bk ∧ Ptrofs.unsigned ok + 4 * (hi_ : Int) ≤ o ∧
                o < Ptrofs.unsigned ok + 4 * (hi_ : Int) + 4)) ∨
              (b = bk ∧ Ptrofs.unsigned ok + 4 * (hj_ : Int) ≤ o ∧
                o < Ptrofs.unsigned ok + 4 * (hj_ : Int) + 4)) ∨
            (b = bk ∧ Ptrofs.unsigned ok + 4 * (hj_ : Int) ≤ o ∧
              o < Ptrofs.unsigned ok + 4 * (hj_ : Int) + MemoryChunk.Mint32.size)) ∨
            (b = bv ∧ Ptrofs.unsigned ov + 4 * (hi_ : Int) ≤ o ∧
              o < Ptrofs.unsigned ov + 4 * (hi_ : Int) + 4))
          (fun b o h => Or.inl h)
        have hL₉' := loc_store_caller hL₉ hs₉ hat.posv hbv_v
        have hpk₉ : PermsGe (fun _ _ => True) m m₉ := pk_store hpk₈ hs₉

        csp_steps
        csp_store
        · rw [hge_p, idx_unsigned_sz_dj ov hj_lenV hj_int hsz_T0 (by simpa using hat₉.bndv)]
          exact hat₉.vertA.writable hj_ (by rwa [List.length_set])
        · intro m₁₀ hs₁₀
          rw [hge_p, idx_unsigned_sz_dj ov hj_lenV hj_int hsz_T0 (by simpa using hat₉.bndv)] at hs₁₀
          have hvvi : WP.IsInt (vs.getD hi_ 0) := hat₂.vertA.ints hi_ hi_sz
          have hat₁₀ : HeapAt m₁₀ bh oh bk ok bv ov
              ((ks.set hi_ (ks.getD hj_ 0)).set hj_ (ks.getD hi_ 0))
              ((vs.set hi_ (vs.getD hj_ 0)).set hj_ (vs.getD hi_ 0)) sz :=
            heapAt_store_vert hat₉ (by rwa [List.length_set]) hvvi hs₁₀
          have hL₁₀ := hL₉'.mono (W' := heapFP bh oh bk ok bv ov ks.length) (by
            intro b o hW
            rcases hW with ((((h | ⟨rfl, h1, h2⟩) | ⟨rfl, h1, h2⟩) | ⟨rfl, h1, h2⟩) | ⟨rfl, h1, h2⟩) | ⟨rfl, h1, h2⟩
            · exact h.elim
            · exact heapFP_key b o ⟨rfl, by omega, by omega⟩
            · exact heapFP_key b o ⟨rfl, by omega, by omega⟩
            · exact heapFP_key b o ⟨rfl, by omega, by simp only [MemoryChunk.size] at h2; omega⟩
            · exact Or.inr (Or.inr ⟨rfl, by omega, by omega⟩)
            · exact Or.inr (Or.inr ⟨rfl, by omega,
                by simp only [MemoryChunk.size] at h2; omega⟩))
          have hL₁₀' := loc_store_caller hL₁₀ hs₁₀ hat.posv hbv_v
          have hpk₁₀ : PermsGe (fun _ _ => True) m m₁₀ := pk_store hpk₉ hs₁₀
          csp_steps
          apply wp_skip_ret_loc hL₁₀'
          intro m' hu hu'
          have hat' : HeapAt m' bh oh bk ok bv ov
              ((ks.set hi_ (ks.getD hj_ 0)).set hj_ (ks.getD hi_ 0))
              ((vs.set hi_ (vs.getD hj_ 0)).set hj_ (vs.getD hi_ 0)) sz :=
            heapAt_unchanged hat₁₀ hu' (fun b o hFP => by
              rcases hFP with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
              · exact hbv_h
              · exact hbv_k
              · exact hbv_v)
          have hpk' : PermsGe (fun _ _ => True) m m' := hL₁₀'.pk_ret hpk₁₀ hu'
          refine ⟨rfl, rfl, ?_, ?_, fun b' o' k q _ hq => hpk' b' o' k q trivial hq⟩
          · show HeapAt m' bh oh bk ok bv ov (swapL ks hi_ hj_) (swapL vs hi_ hj_) sz
            unfold swapL
            exact hat'
          · show WP.Modifies _ m m'
            refine ⟨Mem.unchangedOn_mono hu (fun b o hq _ hf => hq ?_)⟩
            have hf' : heapFP bh oh bk ok bv ov ks.length b o ∨
                (b = bv ∧ Ptrofs.unsigned ov + 4 * (hj_ : Int) ≤ o ∧
                  o < Ptrofs.unsigned ov + 4 * (hj_ : Int) + MemoryChunk.Mint32.size) := hf
            rcases hf' with h | ⟨rfl, h1, h2⟩
            · exact h
            · exact Or.inr (Or.inr ⟨rfl,
                (by show Ptrofs.unsigned ov ≤ o; omega),
                (by show o < Ptrofs.unsigned ov + 4 * (ks.length : Int)
                    simp only [MemoryChunk.size] at h2
                    have hlen : hj_ < ks.length := hj_len
                    omega)⟩)

theorem swap_core_dj (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true)
    (hag : AnyClient.CeAgree (globalenvC p).genvCenv ceDijk tagsDijk) :
    Transport.SpecOK S p fdC_swap (swapSpec.full (globalenvC p) fdC_swap) :=
  specOK_client (swap_body_dj S hS hp hag)

theorem swap_callee_facts_dj {p : CsyntaxProgram} (h_swap : AnyClient.LibCallee p "swap" fdC_swap) :
    ∃ bsw, Genv.findSymbol (globalenvC p).genvGenv 23373852 = some bsw ∧
      Genv.findFunct (globalenvC p).genvGenv (.Vptr bsw Ptrofs.zero) = some fdC_swap := by
  obtain ⟨b, hb, hf⟩ := h_swap
  refine ⟨b, ?_, AnyClient.findFunct_of_ptr hf⟩
  have hname : NameIdent.ofString "swap" = 23373852 := rfl
  rw [hname] at hb; exact hb

theorem siftPost_exit_dj {m m' : Mem} {x : SiftVars} {ks vs : List Int}
    (hord : HeapOrd ks x.hx.sz)
    (hiff : ∀ k w, InHeap ks vs x.hx.sz k w ↔ InHeap x.hx.ks x.hx.vs x.hx.sz k w)
    (hkl : ks.length = x.hx.ks.length) (hvl : vs.length = x.hx.vs.length)
    (hat' : HeapAt m' x.hx.bh x.hx.oh x.hx.bk x.hx.ok x.hx.bv x.hx.ov ks vs x.hx.sz)
    (hmod : WP.Modifies x.hx.fp m m') (hpg : WP.PermsGe x.hx.fp m m') :
    siftPost x m E0 .Vundef m' :=
  ⟨rfl, rfl, ks, vs, hat', hkl, hvl, hord, hiff, hmod, hpg⟩

theorem sift_up_body_dj (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true)
    (h_swap : AnyClient.LibCallee p "swap" fdC_swap)
    (_h_sift_down : AnyClient.LibCallee p "sift_down" fdC_sift_down)
    (h_push : AnyClient.LibCallee p "push" fdC_push)
    (h_pop : AnyClient.LibCallee p "pop" fdC_pop)
    (h_relax : AnyClient.LibCallee p "relax" fdC_relax)
    (h_dijkstra : AnyClient.LibCallee p "dijkstra" fdC_dijkstra)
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

theorem sift_up_ok_lib (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true)
    (h_swap : AnyClient.LibCallee p "swap" fdC_swap)
    (h_sift_down : AnyClient.LibCallee p "sift_down" fdC_sift_down)
    (h_push : AnyClient.LibCallee p "push" fdC_push)
    (h_pop : AnyClient.LibCallee p "pop" fdC_pop)
    (h_relax : AnyClient.LibCallee p "relax" fdC_relax)
    (h_dijkstra : AnyClient.LibCallee p "dijkstra" fdC_dijkstra)
    (hag : AnyClient.CeAgree (globalenvC p).genvCenv ceDijk tagsDijk) :
    Transport.SpecOK S p fdC_sift_up (siftUpSpec.full (globalenvC p) fdC_sift_up) :=
  sift_up_body_dj S hS hp h_swap h_sift_down h_push h_pop h_relax h_dijkstra hag

theorem childL_int_dj {i : Nat} (h : 2 * i + 1 ≤ 2147483647) :
    (2 : Int) * (i : Int) + 1 = ((2 * i + 1 : Nat) : Int) := by omega

theorem sift_down_body_dj (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true)
    (h_swap : AnyClient.LibCallee p "swap" fdC_swap)
    (_h_sift_up : AnyClient.LibCallee p "sift_up" fdC_sift_up)
    (h_push : AnyClient.LibCallee p "push" fdC_push)
    (h_pop : AnyClient.LibCallee p "pop" fdC_pop)
    (h_relax : AnyClient.LibCallee p "relax" fdC_relax)
    (h_dijkstra : AnyClient.LibCallee p "dijkstra" fdC_dijkstra)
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

theorem sift_down_ok_lib (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true)
    (h_swap : AnyClient.LibCallee p "swap" fdC_swap)
    (h_sift_up : AnyClient.LibCallee p "sift_up" fdC_sift_up)
    (h_push : AnyClient.LibCallee p "push" fdC_push)
    (h_pop : AnyClient.LibCallee p "pop" fdC_pop)
    (h_relax : AnyClient.LibCallee p "relax" fdC_relax)
    (h_dijkstra : AnyClient.LibCallee p "dijkstra" fdC_dijkstra)
    (hag : AnyClient.CeAgree (globalenvC p).genvCenv ceDijk tagsDijk) :
    Transport.SpecOK S p fdC_sift_down (siftDownSpec.full (globalenvC p) fdC_sift_down) :=
  sift_down_body_dj S hS hp h_swap h_sift_up h_push h_pop h_relax h_dijkstra hag

theorem swap_ok_lib (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true)
    (h_sift_up : AnyClient.LibCallee p "sift_up" fdC_sift_up)
    (h_sift_down : AnyClient.LibCallee p "sift_down" fdC_sift_down)
    (h_push : AnyClient.LibCallee p "push" fdC_push)
    (h_pop : AnyClient.LibCallee p "pop" fdC_pop)
    (h_relax : AnyClient.LibCallee p "relax" fdC_relax)
    (h_dijkstra : AnyClient.LibCallee p "dijkstra" fdC_dijkstra)
    (hag : AnyClient.CeAgree (globalenvC p).genvCenv ceDijk tagsDijk) :
    Transport.SpecOK S p fdC_swap (swapSpec.full (globalenvC p) fdC_swap) :=
  swap_core_dj S hS hp hag

end CDDijk
end Pilot
end CsemDirect
end SafeCompCert
