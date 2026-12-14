import SafeCompCert.CsemDirect.Pilot.CDDijkSwap
import SafeCompCert.CsemDirect.Pilot.CDDijkMem
import SafeCompCert.CsemDirect.WP.SpecImp

namespace SafeCompCert
namespace CsemDirect
namespace Pilot
namespace CDDijk

open CompCert SafeCompCert.Testing.CDDijkstraSrc
open SafeCompCert.Testing.CDGraph SafeCompCert.Testing.CDGraph2
open SafeCompCert.Testing.CDSupport (fldPtr ValidBlk RangesDisjoint StructDisjoint)
open SafeCompCert.Testing.CDDijkstraInv (Walk DGraphOk NoOverflow DijkPost)
open SafeCompCert.Testing.CDDijkstraCsem

structure DijkInv (G : WCSR) (src : Int) (ds dn ks vs : List Int) (sz : Nat) :
    Prop where

  hA : ∀ v : Int, 0 ≤ v → v < (G.n : Int) → cell ds v = -1 ∨ Walk G src v (cell ds v)

  hB : ∀ v : Int, 0 ≤ v → v < (G.n : Int) → cell dn v ≠ 0 →
    Walk G src v (cell ds v) ∧ ∀ d', Walk G src v d' → cell ds v ≤ d'

  hC : ∀ k w : Int, InHeap ks vs sz k w →
    0 ≤ w ∧ w < (G.n : Int) ∧ Walk G src w k ∧ cell ds w ≠ -1 ∧ cell ds w ≤ k

  hD : ∀ v : Int, 0 ≤ v → v < (G.n : Int) → cell dn v = 0 → cell ds v ≠ -1 →
    InHeap ks vs sz (cell ds v) v

  hH : ∀ u v w : Int, cell dn u ≠ 0 → G.WEdge u v w →
    cell ds v ≠ -1 ∧ cell ds v ≤ cell ds u + w

  hF : sz ≤ 1 + degSum G dn

  hord : HeapOrd ks sz

  hsrc : cell ds src = 0

  hnn : ∀ v : Int, 0 ≤ v → v < (G.n : Int) → cell ds v = -1 ∨ 0 ≤ cell ds v

  hlds : ds.length = G.n

  hldn : dn.length = G.n

  hlks : vs.length = ks.length

  hsz : sz ≤ ks.length

  hcap : ks.length = G.m + 1

theorem cell_set_toNat_db {l : List Int} {v : Int} (hv : v.toNat < l.length) (z : Int) :
    cell (l.set v.toNat z) v = z :=
  getD_set_eq hv z

theorem cell_set_ne_db {l : List Int} {u v : Int} (h : (u : Int).toNat ≠ (v : Int).toNat)
    (z : Int) : cell (l.set u.toNat z) v = cell l v :=
  getD_set_ne h z

theorem cell_replicate_db {n : Nat} {z : Int} {v : Int} (hv0 : 0 ≤ v) (hv : v < (n : Int)) :
    cell (List.replicate n z) v = z := by
  have hlt : v.toNat < (List.replicate n z).length := by
    rw [List.length_replicate]
    have h1 : (v.toNat : Int) < (n : Int) := by rw [Int.toNat_of_nonneg hv0]; exact hv
    omega
  unfold cell
  rw [getD_eq_getElem_dj hlt, List.getElem_replicate]

theorem heapOrd_zero_db (ks : List Int) : HeapOrd ks 0 := fun _ d _ hd => by omega

theorem inHeap_zero_db {ks vs : List Int} {k w : Int} (h : InHeap ks vs 0 k w) : False := by
  obtain ⟨i, hi, _, _⟩ := h
  omega

theorem degSum_replicate_zero_db (G : WCSR) : degSum G (List.replicate G.n 0) = 0 := by
  rw [degSum_eq_sum]
  have h0 : ∀ v : Nat, v ∈ List.range G.n →
      (if cell (List.replicate G.n 0) (v : Int) = 0 then 0 else degOf G (v : Int)) = 0 := by
    intro v hv
    have hvn : v < G.n := List.mem_range.1 hv
    have hcell : cell (List.replicate G.n 0) (v : Int) = 0 := by
      apply cell_replicate_db (by omega)
      omega
    rw [if_pos hcell]
  have hmap : ((List.range G.n).map (fun v : Nat =>
      if cell (List.replicate G.n 0) (v : Int) = 0 then 0 else degOf G (v : Int))).sum = 0 := by
    have hlist : (List.range G.n).map (fun v : Nat =>
        if cell (List.replicate G.n 0) (v : Int) = 0 then 0 else degOf G (v : Int)) =
        (List.range G.n).map (fun _ : Nat => 0) := by
      apply List.map_inj_left.2
      intro v hv
      exact h0 v hv
    rw [hlist]
    rw [List.map_const', List.sum_replicate_nat, Nat.mul_zero]
  exact hmap

theorem inv_init_db {G : WCSR} {src : Int} (hG : DGraphOk G src) {ds dn ks vs : List Int}
    (hds : ds = (List.replicate G.n (-1)).set src.toNat 0)
    (hdn : dn = List.replicate G.n 0)
    (hheap : ∀ k w : Int, InHeap ks vs 1 k w ↔ (k = (0 : Int) ∧ w = src))
    (hord : HeapOrd ks 1)
    (hlks : vs.length = ks.length) (hsz : 1 ≤ ks.length) (hcap : ks.length = G.m + 1) :
    DijkInv G src ds dn ks vs 1 := by
  have hsrc0 : 0 ≤ src := hG.1
  have hsrcn : src < (G.n : Int) := hG.2.1
  have hsrc_lt : src.toNat < G.n := by
    have h1 : (src.toNat : Int) < (G.n : Int) := by
      rw [Int.toNat_of_nonneg hsrc0]; exact hsrcn
    omega
  have hds_len : ds.length = G.n := by rw [hds, List.length_set, List.length_replicate]
  have hcell_ds : ∀ v : Int, 0 ≤ v → v < (G.n : Int) →
      cell ds v = if v = src then 0 else -1 := by
    intro v hv0 hv
    by_cases hvs : v = src
    · rw [if_pos hvs, hds]
      show cell ((List.replicate G.n (-1)).set src.toNat 0) v = 0
      rw [hvs]
      exact getD_set_eq (by rw [List.length_replicate]; exact hsrc_lt) 0
    · rw [if_neg hvs, hds]
      have hne : src.toNat ≠ v.toNat := by
        intro hh
        apply hvs
        have h1 : (src.toNat : Int) = (v.toNat : Int) := by exact_mod_cast hh
        rw [Int.toNat_of_nonneg hsrc0, Int.toNat_of_nonneg hv0] at h1
        exact h1.symm
      show cell ((List.replicate G.n (-1)).set src.toNat 0) v = -1
      unfold cell
      rw [getD_set_ne hne]
      exact cell_replicate_db hv0 hv
  have hcell_dn : ∀ v : Int, 0 ≤ v → v < (G.n : Int) → cell dn v = 0 := by
    intro v hv0 hv
    rw [hdn]
    exact cell_replicate_db hv0 hv
  refine ⟨fun v hv0 hv => ?_, fun v hv0 hv hne => ?_, fun k w hk => ?_,
    fun v hv0 hv _ hne => ?_, fun u v w hne he => ?_, ?_, hord, ?_, fun v hv0 hv => ?_,
    hds_len, by rw [hdn, List.length_replicate], hlks, hsz, hcap⟩
  · by_cases hvs : v = src
    · refine Or.inr ?_
      have h1 : cell ds v = 0 := by rw [hcell_ds v hv0 hv, if_pos hvs]
      rw [h1, hvs]
      exact Walk.nil
    · exact Or.inl (by rw [hcell_ds v hv0 hv, if_neg hvs])
  · rw [hcell_dn v hv0 hv] at hne
    exact (hne rfl).elim
  · obtain ⟨hkk, hww⟩ := (hheap k w).1 hk
    rw [hkk, hww]
    have h1 : cell ds src = 0 := by rw [hcell_ds src hsrc0 hsrcn, if_pos rfl]
    refine ⟨hsrc0, hsrcn, Walk.nil, by rw [h1]; omega, by rw [h1]; exact Int.le_refl 0⟩
  · have h1 : cell ds v = 0 := by
      by_cases hvs : v = src
      · rw [hcell_ds v hv0 hv, if_pos hvs]
      · rw [hcell_ds v hv0 hv, if_neg hvs] at hne
        exact absurd rfl hne
    have hvs : v = src := by
      by_cases hvs : v = src
      · exact hvs
      · rw [hcell_ds v hv0 hv, if_neg hvs] at h1
        omega
    rw [h1, hvs]
    exact (hheap 0 src).2 ⟨rfl, rfl⟩
  · obtain ⟨hu0, hun, e, _he1, _he2, _hdst, _hwt⟩ := he
    rw [hcell_dn u hu0 hun] at hne
    exact (hne rfl).elim
  · rw [hdn, degSum_replicate_zero_db]
    omega
  · rw [hcell_ds src hsrc0 hsrcn, if_pos rfl]
  · by_cases hvs : v = src
    · refine Or.inr ?_
      rw [hcell_ds v hv0 hv, if_pos hvs]
      omega
    · exact Or.inl (by rw [hcell_ds v hv0 hv, if_neg hvs])

theorem popped_shortest_db {G : WCSR} {src : Int} (hG : DGraphOk G src)
    {ds dn ks vs : List Int} {sz : Nat} (hinv : DijkInv G src ds dn ks vs sz)
    (hsz : 0 < sz) {d u : Int} (hd : d = ks.getD 0 0) (hu : u = vs.getD 0 0)
    (hnotdone : cell dn u = 0) :
    0 ≤ u ∧ u < (G.n : Int) ∧ d = cell ds u ∧ Walk G src u d ∧
      ∀ d', Walk G src u d' → d ≤ d' := by
  have hroot : InHeap ks vs sz d u := ⟨0, hsz, hd.symm, hu.symm⟩
  obtain ⟨hu0, hun, hwalk, hds_ne, hds_le⟩ := hinv.hC d u hroot
  have hmin : ks.getD 0 0 ≤ cell ds u :=
    heapOrd_inHeap_min hinv.hord (hinv.hD u hu0 hun hnotdone hds_ne)
  have hdeq : d = cell ds u := by omega
  refine ⟨hu0, hun, hdeq, hwalk, fun d' hw => ?_⟩

  have hfd : ∀ {y dd : Int}, Walk G src y dd → cell dn y = 0 →
      ∃ x, 0 ≤ x ∧ x < (G.n : Int) ∧ cell dn x = 0 ∧ cell ds x ≠ -1 ∧ cell ds x ≤ dd := by
    intro y dd hw'
    induction hw' with
    | nil =>
      intro hdn
      have hsrc0 : 0 ≤ (src : Int) := hG.1
      refine ⟨src, hsrc0, hG.2.1, hdn, by rw [hinv.hsrc]; omega, ?_⟩
      rw [hinv.hsrc]
      exact Int.le_refl 0
    | cons hwu he ih =>
      rename_i u vv dd w
      intro hdn
      by_cases hdu : cell dn u = 0
      · obtain ⟨x, hx0, hxn, hdx, hdsx, hlex⟩ := ih hdu
        have hw0 : 0 ≤ w := (wedge_dst_range hG he).2.2
        exact ⟨x, hx0, hxn, hdx, hdsx, by omega⟩
      · obtain ⟨hu0', hun'⟩ := walk_vertex hG hwu
        obtain ⟨hdv1, hdv2⟩ := hinv.hH u vv w hdu he
        have hle : cell ds u ≤ dd := (hinv.hB u hu0' hun' hdu).2 dd hwu
        have hvr := wedge_dst_range hG he
        exact ⟨vv, hvr.1, hvr.2.1, hdn, hdv1, by omega⟩
  obtain ⟨x, hx0, hxn, hdx, hdsx, hlex⟩ := hfd hw hnotdone
  have hmin' : ks.getD 0 0 ≤ cell ds x :=
    heapOrd_inHeap_min hinv.hord (hinv.hD x hx0 hxn hdx hdsx)
  omega

theorem relax_overflow_db {G : WCSR} {src : Int} (hNO : NoOverflow G src) {u d : Int}
    (hw : Walk G src u d) (hmin : ∀ d', Walk G src u d' → d ≤ d') :
    ∀ v w : Int, G.WEdge u v w → d + w ≤ 2147483647 :=
  fun v w he => hNO u v w d hw hmin he

theorem inv_step_pop_db {G : WCSR} {src : Int} (hG : DGraphOk G src)
    {ds dn ks vs ks' vs' : List Int} {sz : Nat}
    (hinv : DijkInv G src ds dn ks vs sz) (hsz : 0 < sz)
    (hlk' : ks'.length = ks.length) (hlv' : vs'.length = vs.length)
    (hord' : HeapOrd ks' (sz - 1))
    (hmem : ∀ k w : Int, InHeap ks vs sz k w ↔
      InHeap ks' vs' (sz - 1) k w ∨ (k = ks.getD 0 0 ∧ w = vs.getD 0 0))
    (hdone : cell dn (vs.getD 0 0) ≠ 0) :
    DijkInv G src ds dn ks' vs' (sz - 1) := by
  have hsub : ∀ k w : Int, InHeap ks' vs' (sz - 1) k w → InHeap ks vs sz k w :=
    fun k w h => (hmem k w).2 (Or.inl h)
  have hksz : sz - 1 ≤ ks'.length := by rw [hlk']; have := hinv.hsz; omega
  refine ⟨hinv.hA, hinv.hB, fun k w h => hinv.hC k w (hsub k w h), fun v hv0 hv hdn hds => ?_,
    hinv.hH, by have := hinv.hF; omega, hord', hinv.hsrc, hinv.hnn, hinv.hlds, hinv.hldn,
    by rw [hlv', hlk']; exact hinv.hlks, hksz, by rw [hlk']; exact hinv.hcap⟩
  have hmem_old := hinv.hD v hv0 hv hdn hds
  rcases (hmem (cell ds v) v).1 hmem_old with h | ⟨hk, hw⟩
  · exact h
  · have hthis : cell dn v ≠ 0 := by rw [hw]; exact hdone
    rw [hdn] at hthis
    exact (hthis rfl).elim

theorem inv_step_relax_db {G : WCSR} {src : Int} (hG : DGraphOk G src)
    {ds dn ks vs kp vp ks'' vs'' : List Int} {sz sz'' : Nat} {u d : Int}
    (hinv : DijkInv G src ds dn ks vs sz) (hsz : 0 < sz)
    (hdp : d = ks.getD 0 0) (hup : u = vs.getD 0 0)
    (hlkp : kp.length = ks.length) (hlvp : vp.length = vs.length)
    (hmemp : ∀ k w : Int, InHeap ks vs sz k w ↔
      InHeap kp vp (sz - 1) k w ∨ (k = ks.getD 0 0 ∧ w = vs.getD 0 0))
    (hnotdone : cell dn u = 0)
    (hlk'' : ks''.length = kp.length) (hlv'' : vs''.length = vp.length)
    (hord'' : HeapOrd ks'' sz'')
    (hszlo : sz - 1 ≤ sz'') (hszhi : sz'' ≤ sz - 1 + degOf G u)
    (hmemlo : ∀ k w : Int, InHeap kp vp (sz - 1) k w → InHeap ks'' vs'' sz'' k w)
    (hmemhi : ∀ k w : Int, InHeap ks'' vs'' sz'' k w → InHeap kp vp (sz - 1) k w ∨
      ∃ e : Int, cell G.off u ≤ e ∧ e < cell G.off (u + 1) ∧
        w = cell G.dst e ∧ cell (relaxL G ds u d) w ≤ k ∧
          cell (relaxL G ds u d) w ≠ -1 ∧ k = d + cell G.wt e)
    (hchg : ∀ w : Int, 0 ≤ w → cell (relaxL G ds u d) w ≠ cell ds w →
      InHeap ks'' vs'' sz'' (cell (relaxL G ds u d) w) w) :
    DijkInv G src (relaxL G ds u d) (dn.set u.toNat 1) ks'' vs'' sz'' := by
  obtain ⟨hu0, hun, hdeq, hdwalk, hdmin⟩ := popped_shortest_db hG hinv hsz hdp hup hnotdone
  have hdn_lt : u.toNat < dn.length := by
    rw [hinv.hldn]
    have h1 : (u.toNat : Int) < (G.n : Int) := by rw [Int.toNat_of_nonneg hu0]; exact hun
    omega
  have hdd : d = cell ds u := hdeq
  have hd0 : 0 ≤ d := walk_nonneg hG hdwalk
  have hdeg : degSum G (dn.set u.toNat 1) = degSum G dn + degOf G u :=
    degSum_set_done hu0 hun hdn_lt hnotdone
  have hcell_ne : ∀ (l : List Int) (v : Int) (z : Int), 0 ≤ v → v ≠ u →
      cell (l.set u.toNat z) v = cell l v := by
    intro l v z hv0 hvu
    have hne : u.toNat ≠ v.toNat := by
      intro hh
      apply hvu
      have h1 : (u.toNat : Int) = (v.toNat : Int) := by exact_mod_cast hh
      rw [Int.toNat_of_nonneg hu0, Int.toNat_of_nonneg hv0] at h1
      exact h1.symm
    unfold cell
    exact getD_set_ne hne z
  have hcell_u : ∀ (l : List Int) (z : Int), u.toNat < l.length →
      cell (l.set u.toNat z) u = z := fun l z hl => cell_set_toNat_db hl z
  have hnn_of_walk : ∀ v : Int, 0 ≤ v → v < (G.n : Int) →
      cell ds v = -1 ∨ 0 ≤ cell ds v := hinv.hnn
  have hflip : ∀ v : Int, 0 ≤ v → v < (G.n : Int) → 0 ≤ cell ds v ∨ cell ds v = -1 :=
    fun v hv0 hv => (hinv.hnn v hv0 hv).symm
  have hwalk_of_cell : ∀ v : Int, cell (relaxL G ds u d) v ≠ -1 → 0 ≤ v → v < (G.n : Int) →
      Walk G src v (cell (relaxL G ds u d) v) := by
    intro v hne hv0 hv
    rcases relaxL_cell_cases hinv.hlds hG hu0 hun hv0 with h0 | ⟨e, he1, he2, hveq, hval⟩
    · rw [h0]
      rcases (hinv.hA v hv0 hv) with hA | hA
      · have hne' : cell ds v ≠ -1 := by rw [← h0]; exact hne
        rw [hA] at hne'; exact absurd rfl hne'
      · exact hA
    · have hedi : G.WEdge u v (cell G.wt e) := ⟨hu0, hun, e, he1, he2, hveq.symm, rfl⟩
      have hw : Walk G src v (d + cell G.wt e) := Walk.cons hdwalk hedi
      rw [hval]
      exact hw
  have hocc : sz'' ≤ ks''.length := by
    have h1 : sz'' ≤ G.m + 1 := by
      have hF0 := hinv.hF
      have hdm := degSum_le_m hG (dn.set u.toNat 1)
      rw [hdeg] at hdm
      omega
    rw [hlk'', hlkp, hinv.hcap]
    exact h1
  refine ⟨fun v hv0 hv => ?_, fun v hv0 hv hnd => ?_, fun k w hk => ?_,
    fun v hv0 hv hnd hds => ?_, fun a v w hand he => ?_, ?_, hord'', ?_,
    fun v hv0 hv => ?_, relaxL_length G ds u d ▸ hinv.hlds,
    by rw [List.length_set]; exact hinv.hldn,
    by rw [hlv'', hlvp, hlk'', hlkp]; exact hinv.hlks,
    hocc,
    by rw [hlk'', hlkp]; exact hinv.hcap⟩
  ·
    by_cases hne : cell (relaxL G ds u d) v = -1
    · exact Or.inl hne
    · exact Or.inr (hwalk_of_cell v hne hv0 hv)
  ·

    by_cases hvu : v = u
    ·
      have hmon := relaxL_cell_mono hinv.hlds hG hu0 hun hd0 hu0
        (by intro hm; rw [← hdd] at hm; omega)
        (hflip u hu0 hun)
      have hleHu : cell ds u ≤ cell (relaxL G ds u d) u := by
        rcases relaxL_cell_cases hinv.hlds hG hu0 hun hu0 with h0 | ⟨e, he1, he2, hveq, hval⟩
        · rw [h0]; exact Int.le_refl _
        · have hedi : G.WEdge u u (cell G.wt e) := ⟨hu0, hun, e, he1, he2, hveq.symm, rfl⟩
          have hw0 : 0 ≤ cell G.wt e := (wedge_dst_range hG hedi).2.2
          rw [hval, hdd]; omega
      have heq : cell (relaxL G ds u d) u = cell ds u := by omega
      rw [hvu, heq]
      refine ⟨?_, fun d' hw => ?_⟩
      · rw [← hdd]; exact hdwalk
      · rw [← hdd]; exact hdmin d' hw
    · have hnd_old : cell dn v ≠ 0 := by
        rw [hcell_ne dn v 1 hv0 hvu] at hnd; exact hnd
      obtain ⟨hwB, hminB⟩ := hinv.hB v hv0 hv hnd_old
      have hwr := walk_vertex hG hwB
      have hmon := relaxL_cell_mono hinv.hlds hG hu0 hun hd0 hv0
        (fun hm => by rw [hm] at hwB; have := walk_nonneg hG hwB; omega) (hflip v hv0 hv)
      have hleH : cell ds v ≤ cell (relaxL G ds u d) v := by
        rcases relaxL_cell_cases hinv.hlds hG hu0 hun hv0 with h0 | ⟨e, he1, he2, hveq, hval⟩
        · rw [h0]; exact Int.le_refl _
        · have hedi : G.WEdge u v (cell G.wt e) := ⟨hu0, hun, e, he1, he2, hveq.symm, rfl⟩
          have hw : Walk G src v (d + cell G.wt e) := Walk.cons hdwalk hedi
          rw [hval]
          exact hminB (d + cell G.wt e) hw
      have heq : cell (relaxL G ds u d) v = cell ds v := by omega
      rw [heq]
      exact ⟨hwB, hminB⟩
  ·

    rcases hmemhi k w hk with hold | ⟨e, he1, he2, hweq, hkeq1, _hne1, hkeq2⟩
    · have hold_sz : InHeap ks vs sz k w := (hmemp k w).2 (Or.inl hold)
      obtain ⟨hw0, hwn, hwalk, hdsne, hdsle⟩ := hinv.hC k w hold_sz
      have hmon := relaxL_cell_mono hinv.hlds hG hu0 hun hd0 hw0 hdsne (hflip w hw0 hwn)
      refine ⟨hw0, hwn, hwalk, hmon.2, by omega⟩
    · have hedi : G.WEdge u w (cell G.wt e) := ⟨hu0, hun, e, he1, he2, hweq.symm, rfl⟩
      obtain ⟨hw0, hwn, hwge⟩ := wedge_dst_range hG hedi
      have hw : Walk G src w (d + cell G.wt e) := Walk.cons hdwalk hedi
      have hk2 : cell (relaxL G ds u d) w ≤ k := hkeq1
      have hk0 : Walk G src w k := by rw [hkeq2]; exact hw
      have hne : cell (relaxL G ds u d) w ≠ -1 := by
        have h1 := (relaxL_edge_bound (fun x hx0 hxn => hinv.hnn x hx0 hxn) hinv.hlds
          hG hd0 hedi).1
        exact h1
      exact ⟨hw0, hwn, hk0, hne, hk2⟩
  ·

    have hvu_ne : v ≠ u := by
      intro hvv
      rw [hvv, hcell_u dn 1 hdn_lt] at hnd
      omega
    have hdn_old : cell dn v = 0 := by
      rw [hcell_ne dn v 1 hv0 hvu_ne] at hnd
      exact hnd
    by_cases hchg' : cell (relaxL G ds u d) v = cell ds v
    · rw [hchg']
      have hds_old : cell ds v ≠ -1 := by rw [← hchg']; exact hds
      have hmem_old := hinv.hD v hv0 hv hdn_old hds_old
      rcases (hmemp (cell ds v) v).1 hmem_old with h | ⟨hk, hw⟩
      · exact hmemlo _ _ h
      ·
        have hvu : v = u := by rw [hw, ← hup]
        exact absurd hvu hvu_ne
    · exact hchg v hv0 hchg'
  ·

    by_cases hau : a = u
    ·
      have he_u : G.WEdge u v w := by rw [← hau]; exact he
      have hb := relaxL_edge_bound (fun x hx0 hxn => hinv.hnn x hx0 hxn) hinv.hlds
        hG hd0 he_u
      have hmon := relaxL_cell_mono hinv.hlds hG hu0 hun hd0 hu0
        (by intro hm; rw [← hdd] at hm; omega) (hflip u hu0 hun)
      have hleHu : cell ds u ≤ cell (relaxL G ds u d) u := by
        rcases relaxL_cell_cases hinv.hlds hG hu0 hun hu0 with h0 | ⟨e, he1, he2, hveq, hval⟩
        · rw [h0]; exact Int.le_refl _
        · have hedi : G.WEdge u u (cell G.wt e) := ⟨hu0, hun, e, he1, he2, hveq.symm, rfl⟩
          have hw0 : 0 ≤ cell G.wt e := (wedge_dst_range hG hedi).2.2
          rw [hval, hdd]; omega
      have heq : cell (relaxL G ds u d) u = cell ds u := by omega
      refine ⟨hb.1, by rw [hau, heq, ← hdd]; exact hb.2⟩
    · have ha_old : cell dn a ≠ 0 := by
        have h1 : cell (dn.set u.toNat 1) a = cell dn a := hcell_ne dn a 1 he.1 hau
        rw [← h1]; exact hand
      obtain ⟨h1old, h2old⟩ := hinv.hH a v w ha_old he
      have ha_range : 0 ≤ a ∧ a < (G.n : Int) := ⟨he.1, he.2.1⟩
      obtain ⟨hwBa, hminBa⟩ := hinv.hB a ha_range.1 ha_range.2 ha_old
      obtain ⟨hv0', hvn', hwge⟩ := wedge_dst_range hG he
      have hmon_v := relaxL_cell_mono hinv.hlds hG hu0 hun hd0 hv0' h1old
        (hflip v hv0' hvn')
      have ha_le : cell ds a ≤ cell (relaxL G ds u d) a := by
        rcases relaxL_cell_cases hinv.hlds hG hu0 hun ha_range.1 with h0 |
          ⟨e, he1, he2, hveq, hval⟩
        · rw [h0]; exact Int.le_refl _
        · have hedi : G.WEdge u a (cell G.wt e) := ⟨hu0, hun, e, he1, he2, hveq.symm, rfl⟩
          have hw : Walk G src a (d + cell G.wt e) := Walk.cons hdwalk hedi
          rw [hval]
          exact hminBa (d + cell G.wt e) hw
      exact ⟨hmon_v.2, by omega⟩
  ·
    have hF := hinv.hF
    rw [hdeg]
    omega
  ·
    have h1 := hinv.hsrc
    have hsrc0 : 0 ≤ src := hG.1
    have hsrcn : src < (G.n : Int) := hG.2.1
    have hmon := relaxL_cell_mono hinv.hlds hG hu0 hun hd0 hsrc0
      (fun hm => by rw [h1] at hm; omega) (hflip src hsrc0 hsrcn)
    have hle : cell ds src ≤ cell (relaxL G ds u d) src := by
      rcases relaxL_cell_cases hinv.hlds hG hu0 hun hsrc0 with h0 | ⟨e, he1, he2, hveq, hval⟩
      · rw [h0]; exact Int.le_refl _
      · have hedi : G.WEdge u src (cell G.wt e) := ⟨hu0, hun, e, he1, he2, hveq.symm, rfl⟩
        have hw0 : 0 ≤ cell G.wt e := (wedge_dst_range hG hedi).2.2
        rw [hval, h1]; omega
    omega
  ·
    by_cases hne : cell (relaxL G ds u d) v = -1
    · exact Or.inl hne
    · have hw := hwalk_of_cell v hne hv0 hv
      exact Or.inr (walk_nonneg hG hw)

theorem inv_capacity_db {G : WCSR} {src : Int} (hG : DGraphOk G src)
    {ds dn ks vs : List Int} {sz : Nat} (hinv : DijkInv G src ds dn ks vs sz) :
    sz ≤ G.m + 1 := by
  have h1 := degSum_le_m hG dn
  have h2 := hinv.hF
  omega

theorem inv_exit_db {G : WCSR} {src : Int} (hG : DGraphOk G src)
    {ds dn ks vs : List Int} (hinv : DijkInv G src ds dn ks vs 0) :
    DijkPost G src ds := by
  intro v hv0 hv
  by_cases hm : cell ds v = -1
  · refine Or.inl ⟨hm, fun d hw => ?_⟩
    by_cases hdn : cell dn v = 0
    · have hfd : ∀ {y dd : Int}, Walk G src y dd → cell dn y = 0 →
          ∃ x, 0 ≤ x ∧ x < (G.n : Int) ∧ cell dn x = 0 ∧ cell ds x ≠ -1 ∧ cell ds x ≤ dd := by
        intro y dd hw'
        induction hw' with
        | nil =>
          intro hd
          exact ⟨src, hG.1, hG.2.1, hd, by rw [hinv.hsrc]; omega, by rw [hinv.hsrc]; exact Int.le_refl 0⟩
        | cons hwu he ih =>
          rename_i u vv dd w
          intro hd
          by_cases hdu : cell dn u = 0
          · obtain ⟨x, hx0, hxn, hdx, hdsx, hlex⟩ := ih hdu
            exact ⟨x, hx0, hxn, hdx, hdsx, by
              have hw0 : 0 ≤ w := (wedge_dst_range hG he).2.2; omega⟩
          · obtain ⟨hu0', hun'⟩ := walk_vertex hG hwu
            obtain ⟨hdv1, hdv2⟩ := hinv.hH u vv w hdu he
            have hle : cell ds u ≤ dd := (hinv.hB u hu0' hun' hdu).2 dd hwu
            have hvr := wedge_dst_range hG he
            exact ⟨vv, hvr.1, hvr.2.1, hd, hdv1, by omega⟩
      obtain ⟨x, hx0, hxn, hdx, hdsx, _⟩ := hfd hw hdn
      exact inHeap_zero_db (hinv.hD x hx0 hxn hdx hdsx)
    · obtain ⟨hwB, _⟩ := hinv.hB v hv0 hv hdn
      rw [hm] at hwB
      have := walk_nonneg hG hwB
      omega
  · refine Or.inr ?_
    by_cases hdn : cell dn v = 0
    · exact (inHeap_zero_db (hinv.hD v hv0 hv hdn hm)).elim
    · exact hinv.hB v hv0 hv hdn

theorem wgraphAt_entry_db {ge : CGenv} {f : Function} {e : CEnv} {m₀ m : Mem}
    {vs : List (Option Val)} (hL : WP.Loc ge f e m₀ (fun _ _ => False) m vs)
    {bg : Block} {og : Ptrofs} {G : WCSR} {bo : Block} {oo : Ptrofs} {bd : Block}
    {od : Ptrofs} {bw : Block} {ow : Ptrofs}
    (h : WGraphAt m₀ bg og G bo oo bd od bw ow) :
    WGraphAt m bg og G bo oo bd od bw ow := by
  have hload := fun {chunk : MemoryChunk} {b : Block} {o : Ptrofs} {v : Val}
      (hl : Mem.loadv chunk m₀ (.Vptr b o) = some v) =>
    WP.loc_loadv hL hl (fun _ _ _ hh => hh)
  have harro : ∀ {b : Block} {o : Int} {l : List Int}, WP.ArrayRO m₀ b o l →
      WP.ArrayRO m b o l := fun ha =>
    ⟨ha.ints, fun i hi => WP.loc_load hL (ha.load i hi) (fun _ _ _ hh => hh)⟩
  have hvb : ∀ {b : Block}, ValidBlk m₀ b → ValidBlk m b := fun hb =>
    ⟨hb.1, Nat.lt_of_lt_of_le hb.2 (Nat.le_trans (Nat.le_add_right _ _) hL.next)⟩
  obtain ⟨⟨ldn, ldm, ldoff, lddst, offA, dstA, offLen, dstLen, offB, dstB, nI, mI,
    vg, vo, vd⟩, ldwt, wtA, wtLen, wtB, vw⟩ := h
  exact ⟨⟨hload ldn, hload ldm, hload ldoff, hload lddst, harro offA, harro dstA,
    offLen, dstLen, offB, dstB, nI, mI, hvb vg, hvb vo, hvb vd⟩,
    hload ldwt, harro wtA, wtLen, wtB, hvb vw⟩

theorem wbuf_entry_db {ge : CGenv} {f : Function} {e : CEnv} {m₀ m : Mem}
    {vs : List (Option Val)} (hL : WP.Loc ge f e m₀ (fun _ _ => False) m vs)
    {b : Block} {o : Ptrofs} {n : Nat} (h : WBuf m₀ b o n) : WBuf m b o n :=
  ⟨fun i hi => hL.validAccess (h.wr i hi) (fun _ _ _ hh => hh), h.bnd,
    ⟨h.vb.1, Nat.lt_of_lt_of_le h.vb.2 (Nat.le_trans (Nat.le_add_right _ _) hL.next)⟩⟩

theorem push_callee_facts_db {q : CsyntaxProgram}
    (h : AnyClient.LibCallee q "push" fdC_push) :
    ∃ b, Genv.findSymbol (globalenvC q).genvGenv 21350297 = some b ∧
      Genv.findFunct (globalenvC q).genvGenv (.Vptr b Ptrofs.zero) = some fdC_push := by
  obtain ⟨b, hb, hf⟩ := h
  refine ⟨b, ?_, AnyClient.findFunct_of_ptr hf⟩
  have hname : NameIdent.ofString "push" = 21350297 := rfl
  rw [hname] at hb; exact hb

theorem pop_callee_facts_db {q : CsyntaxProgram}
    (h : AnyClient.LibCallee q "pop" fdC_pop) :
    ∃ b, Genv.findSymbol (globalenvC q).genvGenv 366105 = some b ∧
      Genv.findFunct (globalenvC q).genvGenv (.Vptr b Ptrofs.zero) = some fdC_pop := by
  obtain ⟨b, hb, hf⟩ := h
  refine ⟨b, ?_, AnyClient.findFunct_of_ptr hf⟩
  have hname : NameIdent.ofString "pop" = 366105 := rfl
  rw [hname] at hb; exact hb

theorem relax_callee_facts_db {q : CsyntaxProgram}
    (h : AnyClient.LibCallee q "relax" fdC_relax) :
    ∃ b, Genv.findSymbol (globalenvC q).genvGenv 1630098331 = some b ∧
      Genv.findFunct (globalenvC q).genvGenv (.Vptr b Ptrofs.zero) = some fdC_relax := by
  obtain ⟨b, hb, hf⟩ := h
  refine ⟨b, ?_, AnyClient.findFunct_of_ptr hf⟩
  have hname : NameIdent.ofString "relax" = 1630098331 := rfl
  rw [hname] at hb; exact hb

open WP AnyClient

def dijkFp_db (x : DijkVarsC) : Mem.LocPred := fun b z =>
  WP.locRange x.bdi (Ptrofs.unsigned x.odi) (Ptrofs.unsigned x.odi + 4 * x.G.n) b z ∨
    WP.locRange x.bdn (Ptrofs.unsigned x.odn) (Ptrofs.unsigned x.odn + 4 * x.G.n) b z ∨
    WP.locRange x.bk (Ptrofs.unsigned x.ok) (Ptrofs.unsigned x.ok + 4 * (x.G.m + 1)) b z ∨
    WP.locRange x.bv (Ptrofs.unsigned x.ov) (Ptrofs.unsigned x.ov + 4 * (x.G.m + 1)) b z

theorem dijkFp_db_mk (bg : Block) (og : Ptrofs) (G : WCSR) (src : Int)
    (bo : Block) (oo : Ptrofs) (bd : Block) (od : Ptrofs) (bw : Block)
    (ow : Ptrofs) (bdi : Block) (odi : Ptrofs) (bdn : Block) (odn : Ptrofs)
    (bk : Block) (ok : Ptrofs) (bv : Block) (ov : Ptrofs) (b : Block) (z : Int) :
    dijkFp_db ⟨bg, og, G, src, bo, oo, bd, od, bw, ow, bdi, odi, bdn, odn, bk,
      ok, bv, ov⟩ b z ↔
    WP.locRange bdi (Ptrofs.unsigned odi) (Ptrofs.unsigned odi + 4 * G.n) b z ∨
      WP.locRange bdn (Ptrofs.unsigned odn) (Ptrofs.unsigned odn + 4 * G.n) b z ∨
      WP.locRange bk (Ptrofs.unsigned ok) (Ptrofs.unsigned ok + 4 * (G.m + 1)) b z ∨
      WP.locRange bv (Ptrofs.unsigned ov) (Ptrofs.unsigned ov + 4 * (G.m + 1)) b z :=
  Iff.rfl

theorem repSet_db {n k : Nat} {z : Int} (hk : k < n) :
    (List.replicate n z).set k z = List.replicate n z := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · rw [List.getElem?_set]
    by_cases hik : k = i
    · subst hik
      rw [if_pos rfl, if_pos (by rw [List.length_replicate]; exact hi),
        List.getElem?_eq_getElem (by rw [List.length_replicate]; exact hi),
        List.getElem_replicate]
    · rw [if_neg hik]
  · have h1 : ((List.replicate n z).set k z).length ≤ i := by
      rw [List.length_set, List.length_replicate]; omega
    have h2 : (List.replicate n z).length ≤ i := by
      rw [List.length_replicate]; omega
    rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

theorem arrCap_rep0_db {m : Mem} {b : Block} {o : Ptrofs} {n : Nat} {z : Int}
    (h : WBuf m b o n) : ArrCap m b (Ptrofs.unsigned o) (List.replicate n z) 0 :=
  ⟨fun i hi => h.wr i (by rwa [List.length_replicate] at hi), fun i hi => by omega,
    fun i hi => by omega⟩

theorem arrCap_rep_extend_db {m m' : Mem} {b : Block} {o : Int} {n k : Nat} {z : Int}
    (h : ArrCap m b o (List.replicate n z) k) (hk : k < n) (hz : WP.IsInt z)
    (hpos : 1 ≤ b)
    (hs : Mem.store .Mint32 m b (o + 4 * (k : Int)) (.Vint (Wrd.repr 32 z)) = some m') :
    ArrCap m' b o (List.replicate n z) (k + 1) := by
  have h1 := arrCap_store_extend h (by rw [List.length_replicate]; exact hk) hz hpos hs
  rwa [repSet_db hk] at h1

theorem not_locRange_of_buffers_db {b₁ : Block} {o₁ : Ptrofs} {b₂ : Block}
    {o₂ : Ptrofs} {n : Nat}
    (hdis : RangesDisjoint b₁ (Ptrofs.unsigned o₁) (4 * n) b₂
      (Ptrofs.unsigned o₂) (4 * n))
    {b : Block} {z : Int}
    (h₂ : WP.locRange b₂ (Ptrofs.unsigned o₂)
      (Ptrofs.unsigned o₂ + 4 * (List.replicate n (0 : Int)).length) b z) :
    ¬ WP.locRange b₁ (Ptrofs.unsigned o₁)
      (Ptrofs.unsigned o₁ + 4 * (List.replicate n (-1)).length) b z := by
  have hℓ₂ : (List.replicate n (0 : Int)).length = n := List.length_replicate
  have hℓ₁ : (List.replicate n (-1)).length = n := List.length_replicate
  have h2 : WP.locRange b₂ (Ptrofs.unsigned o₂)
      (Ptrofs.unsigned o₂ + (4 * n : Int)) b z := by
    rw [hℓ₂] at h₂
    exact h₂
  intro h1
  have h1' : WP.locRange b₁ (Ptrofs.unsigned o₁)
      (Ptrofs.unsigned o₁ + (4 * n : Int)) b z := by
    rw [hℓ₁] at h1
    exact h1
  exact locRange_not_of_rangesDisjoint hdis h2 h1'

theorem dijkFp_db_cell_di (bg : Block) (og : Ptrofs) (G : WCSR) (src : Int)
    (bo : Block) (oo : Ptrofs) (bd : Block) (od : Ptrofs) (bw : Block)
    (ow : Ptrofs) (bdi : Block) (odi : Ptrofs) (bdn : Block) (odn : Ptrofs)
    (bk : Block) (ok : Ptrofs) (bv : Block) (ov : Ptrofs) {z : Int}
    (hz : bdi = bdi ∧ Ptrofs.unsigned odi ≤ z ∧ z < Ptrofs.unsigned odi + 4 * G.n) :
    dijkFp_db ⟨bg, og, G, src, bo, oo, bd, od, bw, ow, bdi, odi, bdn, odn, bk,
      ok, bv, ov⟩ bdi z :=
  Or.inl hz

theorem dijkFp_db_cell_dn (bg : Block) (og : Ptrofs) (G : WCSR) (src : Int)
    (bo : Block) (oo : Ptrofs) (bd : Block) (od : Ptrofs) (bw : Block)
    (ow : Ptrofs) (bdi : Block) (odi : Ptrofs) (bdn : Block) (odn : Ptrofs)
    (bk : Block) (ok : Ptrofs) (bv : Block) (ov : Ptrofs) {z : Int}
    (hz : bdn = bdn ∧ Ptrofs.unsigned odn ≤ z ∧ z < Ptrofs.unsigned odn + 4 * G.n) :
    dijkFp_db ⟨bg, og, G, src, bo, oo, bd, od, bw, ow, bdi, odi, bdn, odn, bk,
      ok, bv, ov⟩ bdn z :=
  Or.inr (Or.inl hz)

theorem wgraphAt_step_db {x : DijkVarsC} {ma mb : Mem} {P : Mem.LocPred}
    (hblocks : SafeCompCert.Testing.CDDijkstraWP2.DjRanges x.G.n x.G.m x.bg x.og x.bo x.oo
      x.bd x.od x.bw x.ow x.bdi x.odi x.bdn x.odn x.bk x.ok x.bv x.ov)
    (hg : WGraphAt ma x.bg x.og x.G x.bo x.oo x.bd x.od x.bw x.ow)
    (hm : WP.Modifies P ma mb)
    (hP : ∀ b z, P b z → dijkFp_db x b z) :
    WGraphAt mb x.bg x.og x.G x.bo x.oo x.bd x.od x.bw x.ow := by
  have hnot : ∀ {b₁ : Block} {o₁ : Int} {n₁ : Nat},
      RangesDisjoint b₁ o₁ n₁ x.bdi (Ptrofs.unsigned x.odi) (4 * x.G.n) →
      RangesDisjoint b₁ o₁ n₁ x.bdn (Ptrofs.unsigned x.odn) (4 * x.G.n) →
      RangesDisjoint b₁ o₁ n₁ x.bk (Ptrofs.unsigned x.ok) (4 * (x.G.m + 1)) →
      RangesDisjoint b₁ o₁ n₁ x.bv (Ptrofs.unsigned x.ov) (4 * (x.G.m + 1)) →
      ∀ z, o₁ ≤ z → z < o₁ + n₁ → ¬ P b₁ z := by
    intro b₁ o₁ n₁ hd₁ hd₂ hd₃ hd₄ z h1 h2 hPz
    rcases hP _ _ hPz with hc | hc | hc | hc
    · exact rangesDisjoint_locRange hd₁ ⟨rfl, h1, h2⟩ hc
    · exact rangesDisjoint_locRange hd₂ ⟨rfl, h1, h2⟩ hc
    · exact rangesDisjoint_locRange hd₃ ⟨rfl, h1, h2⟩ hc
    · exact rangesDisjoint_locRange hd₄ ⟨rfl, h1, h2⟩ hc
  refine wgraphAt_modifies hg hm ?_ ?_ ?_ ?_ ?_
  · exact hnot hblocks.g_di.1 hblocks.g_dn.1 hblocks.g_k.1 hblocks.g_v.1
  · exact hnot hblocks.g_di.2 hblocks.g_dn.2 hblocks.g_k.2 hblocks.g_v.2
  · rw [hg.g.offLen]
    exact hnot hblocks.o_di hblocks.o_dn hblocks.o_k hblocks.o_v
  · rw [hg.g.dstLen]
    exact hnot hblocks.d_di hblocks.d_dn hblocks.d_k hblocks.d_v
  · rw [hg.wtLen]
    exact hnot hblocks.w_di hblocks.w_dn hblocks.w_k hblocks.w_v

theorem heapAt_store_other_db {m m' : Mem} {bh : Block} {oh : Ptrofs}
    {bk : Block} {ok : Ptrofs} {bv : Block} {ov : Ptrofs} {ks vs : List Int}
    {sz : Nat} (h : HeapAt m bh oh bk ok bv ov ks vs sz)
    {b' : Block} {o' : Int} {v : Val} {n : Nat} {o₂ : Int}
    (hs : Mem.store .Mint32 m b' o' v = some m') (hpos : 1 ≤ b')
    (hdisj_h : RangesDisjoint bh (Ptrofs.unsigned oh) 24 b' o' 4)
    (hdisj_k : RangesDisjoint b' o₂ (4 * n) bk (Ptrofs.unsigned ok)
      (4 * ks.length))
    (hdisj_v : RangesDisjoint b' o₂ (4 * n) bv (Ptrofs.unsigned ov)
      (4 * vs.length))
    (hin1 : o₂ ≤ o') (hin2 : o' + 4 ≤ o₂ + (4 * n : Int)) :
    HeapAt m' bh oh bk ok bv ov ks vs sz := by
  have hsep : ∀ {c : Int}, 0 ≤ c → c + 8 ≤ 24 →
      ∀ {w : Val} {chunk : MemoryChunk}, chunk.size ≤ 8 →
      Mem.loadv chunk m (fldPtr bh oh c) = some w →
      Mem.loadv chunk m' (fldPtr bh oh c) = some w := by
    intro c hc0 hc w chunk hck hl
    have hbnd := h.bndh
    rw [load_fldPtr _ _ _ _ hc0 (by omega)] at hl ⊢
    apply Mem.load_store_other hpos hs hl
    have hck' : c + chunk.size ≤ 24 := by omega
    rcases hdisj_h with hb | h1 | h1
    · exact .inl hb
    · exact .inr (.inl (by omega))
    · exact .inr (.inr (by simp only [MemoryChunk.size]; omega))
  refine ⟨hsep (by omega) (by omega) (by simp only [MemoryChunk.size]; omega) h.ldkey,
    hsep (by omega) (by omega) (by simp only [MemoryChunk.size]; omega) h.ldvert,
    hsep (by omega) (by omega) (by simp only [MemoryChunk.size]; omega) h.ldsize,
    by rw [Mem.rangePerm_store hs]; exact h.rangeW,
    arrCap_store_other_range h.keyA h.szle hs hpos (rangesDisjoint_symm hdisj_k)
      hin1 (by simp only [MemoryChunk.size]; omega),
    arrCap_store_other_range h.vertA (by rw [h.lenv]; exact h.szle) hs hpos
      (rangesDisjoint_symm hdisj_v) hin1 (by simp only [MemoryChunk.size]; omega),
    h.lenv, h.szle, h.capB, h.bndh, h.bndk, h.bndv, h.disj_hk, h.disj_hv,
    h.disj_kv, h.posh, h.posk, h.posv,
    by rw [Mem.validBlock_store hs]; exact h.validh,
    by rw [Mem.validBlock_store hs]; exact h.validk,
    by rw [Mem.validBlock_store hs]; exact h.validv⟩

theorem wgraphAt_heapFP_db {x : DijkVarsC} {ma mb : Mem} {nb : Block}
    {P : Mem.LocPred}
    (hblocks : SafeCompCert.Testing.CDDijkstraWP2.DjRanges x.G.n x.G.m x.bg x.og x.bo x.oo
      x.bd x.od x.bw x.ow x.bdi x.odi x.bdn x.odn x.bk x.ok x.bv x.ov)
    (hg : WGraphAt ma x.bg x.og x.G x.bo x.oo x.bd x.od x.bw x.ow)
    (hm : WP.Modifies P ma mb)
    (hP : ∀ b z, P b z → heapFP nb Ptrofs.zero x.bk x.ok x.bv x.ov (x.G.m + 1) b z)
    (hbg : x.bg < nb) (hbo : x.bo < nb) (hbd : x.bd < nb) (hbw : x.bw < nb) :
    WGraphAt mb x.bg x.og x.G x.bo x.oo x.bd x.od x.bw x.ow := by
  have hnot : ∀ {b₁ : Block} {o₁ : Int} {n₁ : Nat},
      b₁ < nb →
      RangesDisjoint b₁ o₁ n₁ x.bk (Ptrofs.unsigned x.ok) (4 * (x.G.m + 1)) →
      RangesDisjoint b₁ o₁ n₁ x.bv (Ptrofs.unsigned x.ov) (4 * (x.G.m + 1)) →
      ∀ z, o₁ ≤ z → z < o₁ + n₁ → ¬ P b₁ z := by
    intro b₁ o₁ n₁ hb₁ hd₃ hd₄ z h1 h2 hPz
    have hPz' := hP b₁ z hPz
    simp only [heapFP] at hPz'
    rcases hPz' with hc | hc | hc
    · have : b₁ = nb := hc.1
      bomega
    · exact rangesDisjoint_locRange hd₃ ⟨rfl, h1, h2⟩ hc
    · exact rangesDisjoint_locRange hd₄ ⟨rfl, h1, h2⟩ hc
  refine wgraphAt_modifies hg hm ?_ ?_ ?_ ?_ ?_
  · exact hnot hbg hblocks.g_k.1 hblocks.g_v.1
  · exact hnot hbg hblocks.g_k.2 hblocks.g_v.2
  · rw [hg.g.offLen]
    exact hnot hbo hblocks.o_k hblocks.o_v
  · rw [hg.g.dstLen]
    exact hnot hbd hblocks.d_k hblocks.d_v
  · rw [hg.wtLen]
    exact hnot hbw hblocks.w_k hblocks.w_v

theorem loc_mono_lt_db {ge : CGenv} {f : Function} {e : CEnv} {m₀ : Mem}
    {W W' : Mem.LocPred} {m : Mem} {vs : List (Option Val)}
    (h : Loc ge f e m₀ W m vs)
    (hW : ∀ b o, b < m₀.nextblock → W b o → W' b o) :
    Loc ge f e m₀ W' m vs :=
  ⟨h.frame, Mem.unchangedOn_mono h.fr
    (fun b o hP _ => ⟨hP.1, fun hw => hP.2 (hW b o hP.1 hw)⟩),
    h.wf₀, h.next, h.ent⟩

set_option maxHeartbeats 3200000 in

theorem dijkstra_body_dbC (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true)
    (hpush : Transport.SpecOK S p fdC_push (pushSpec.full (globalenvC p) fdC_push))
    (hpop : Transport.SpecOK S p fdC_pop (popSpec.full (globalenvC p) fdC_pop))
    (hrelax : Transport.SpecOK S p fdC_relax (relaxSpec.full (globalenvC p) fdC_relax))
    (h_push : AnyClient.LibCallee p "push" fdC_push)
    (h_pop : AnyClient.LibCallee p "pop" fdC_pop)
    (h_relax : AnyClient.LibCallee p "relax" fdC_relax)
    (hag : AnyClient.CeAgree (globalenvC p).genvCenv ceDijk tagsDijk) :
    Transport.SpecOK S p fdC_dijkstra (dijkstraSpecI.full (globalenvC p) fdC_dijkstra) := by
  obtain ⟨bpush, hsym_push, hfun_push⟩ := push_callee_facts_db h_push
  obtain ⟨bpop, hsym_pop, hfun_pop⟩ := pop_callee_facts_db h_pop
  obtain ⟨brelax, hsym_relax, hfun_relax⟩ := relax_callee_facts_db h_relax
  refine AnyClient.specOK_client (hS := hS) (hp := hp) ?_
  rintro m args x hpre hflat n
  have hpreC := hpre
  obtain ⟨hargs, hgraph, hGok, hNO, hheapcap, hdist_b, hdone_b, hk_b, hv_b, hblocks⟩ := hpre
  obtain ⟨bg, og, G, src, bo, oo, bd, od, bw, ow, bdi, odi, bdn, odn, bk, ok, bv, ov⟩ := x
  dsimp only [] at hargs hgraph hdist_b hdone_b hk_b hv_b hblocks hpreC ⊢
  have hargs' : args = [.Vptr bg og, .Vint (Wrd.repr 32 src), .Vptr bdi odi,
      .Vptr bdn odn, .Vptr bk ok, .Vptr bv ov] := hargs

  have hsz_T0 := sizeof_T0_dj (ge := globalenvC p) hag
  have hge_p : (AnyClient.Ctx.ofClient S hS p hp).ge.genvCenv = (globalenvC p).genvCenv := rfl
  have hnI : G.n ≤ 2147483647 := hgraph.g.nI
  have hmI : G.m ≤ 2147483647 := hgraph.g.mI
  have hsrc0 : 0 ≤ src := hGok.1
  have hsrcn : src < (G.n : Int) := hGok.2.1
  have hsrc_lt : src.toNat < G.n := by
    have h1 : (src.toNat : Int) < (G.n : Int) := by rw [Int.toNat_of_nonneg hsrc0]; exact hsrcn
    omega
  have hbg_lt : bg < m.nextblock := hgraph.g.vg.2
  have hbo_lt : bo < m.nextblock := hgraph.g.vo.2
  have hbd_lt : bd < m.nextblock := hgraph.g.vd.2
  have hbw_lt : bw < m.nextblock := hgraph.vw.2
  have hbdi_lt : bdi < m.nextblock := hdist_b.vb.2
  have hbdn_lt : bdn < m.nextblock := hdone_b.vb.2
  have hbk_lt : bk < m.nextblock := hk_b.vb.2
  have hbv_lt : bv < m.nextblock := hv_b.vb.2
  have hbdi1 : 1 ≤ bdi := hdist_b.vb.1
  have hbdn1 : 1 ≤ bdn := hdone_b.vb.1
  have hbk1 : 1 ≤ bk := hk_b.vb.1
  have hbv1 : 1 ≤ bv := hv_b.vb.1
  have hbdi_vb : Mem.validBlock m bdi = true := by
    simp only [Mem.validBlock, decide_eq_true_eq]; exact hbdi_lt
  have hbdn_vb : Mem.validBlock m bdn = true := by
    simp only [Mem.validBlock, decide_eq_true_eq]; exact hbdn_lt
  have hbk_vb : Mem.validBlock m bk = true := by
    simp only [Mem.validBlock, decide_eq_true_eq]; exact hbk_lt
  have hbv_vb : Mem.validBlock m bv = true := by
    simp only [Mem.validBlock, decide_eq_true_eq]; exact hbv_lt

  have hidx81 : WP.idx fn_dijkstra 81 = 6 := by decide +kernel
  have hidx87 : WP.idx fn_dijkstra 87 = 7 := by decide +kernel
  have hidx82 : WP.idx fn_dijkstra 82 = 8 := by decide +kernel
  have hidx94 : WP.idx fn_dijkstra 94 = 9 := by decide +kernel
  have hidx77 : WP.idx fn_dijkstra 77 = 10 := by decide +kernel
  have hdecls : (WP.decls fn_dijkstra).length = 11 := by decide +kernel
  have hty6 : (WP.decls fn_dijkstra)[6].2 = T15 := rfl
  have hszH : sizeof (globalenvC p).genvCenv (WP.decls fn_dijkstra)[6].2 = 24 := by
    rw [hty6]
    have hag6 : AnyClient.CeAgree (globalenvC p).genvCenv ceDijk
        (AnyClient.topTags T15) := hag.mono (by decide +kernel)
    have h := AnyClient.sizeof_agree (ty := T15) hag6
    rw [h]
    decide +kernel

  unfold fdC_dijkstra
  refine wp_entry_locA_client (f := fn_dijkstra) entry0_dijkstra
    (agree_of_hag (ge := globalenvC p) hag
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
    (by rw [hargs]; rfl) hflat.1 fun e m₂ hL _hU => ?_
  rw [hargs] at hL
  change WP.Loc (globalenvC p) fn_dijkstra e m (fun _ _ => False) m₂
    [some (.Vptr bg og), some (.Vint (Wrd.repr 32 src)), some (.Vptr bdi odi),
      some (.Vptr bdn odn), some (.Vptr bk ok), some (.Vptr bv ov),
      none, none, none, none, none] at hL
  have hgraph₂ : WGraphAt m₂ bg og G bo oo bd od bw ow := wgraphAt_entry_db hL hgraph
  have hdist₂ : WBuf m₂ bdi odi G.n := wbuf_entry_db hL hdist_b
  have hdone₂ : WBuf m₂ bdn odn G.n := wbuf_entry_db hL hdone_b
  have hk₂ : WBuf m₂ bk ok (G.m + 1) := wbuf_entry_db hL hk_b
  have hv₂ : WBuf m₂ bv ov (G.m + 1) := wbuf_entry_db hL hv_b
  have hpk₀ : PermsGe (fun _ _ => True) m m₂ := hL.pk_entry
  have hldn₂ : Mem.loadv .Mint32 m₂ (fldPtr bg og 0) =
      some (.Vint (Wrd.repr 32 (G.n : Int))) := hgraph₂.g.ldn

  csp_steps
  csp_set'
  intro m₃ hL₃ hs₃
  have hpk₃ : PermsGe (fun _ _ => True) m m₃ := pk_store hpk₀ hs₃
  have hgraph₃ : WGraphAt m₃ bg og G bo oo bd od bw ow := wgraphAt_entry_db hL₃ hgraph
  have hdist₃ : WBuf m₃ bdi odi G.n := wbuf_entry_db hL₃ hdist_b
  have hdone₃ : WBuf m₃ bdn odn G.n := wbuf_entry_db hL₃ hdone_b
  have hk₃ : WBuf m₃ bk ok (G.m + 1) := wbuf_entry_db hL₃ hk_b
  have hv₃ : WBuf m₃ bv ov (G.m + 1) := wbuf_entry_db hL₃ hv_b

  csp_steps
  csp_steps
  csp_set'
  intro m₄ hL₄ hs₄
  have hpk₄ : PermsGe (fun _ _ => True) m m₄ := pk_store hpk₃ hs₄
  have hgraph₄ : WGraphAt m₄ bg og G bo oo bd od bw ow := wgraphAt_entry_db hL₄ hgraph
  have hdi₄ : ArrCap m₄ bdi (Ptrofs.unsigned odi) (List.replicate G.n (-1)) 0 :=
    arrCap_rep0_db (wbuf_entry_db hL₄ hdist_b)
  have hdn₄ : ArrCap m₄ bdn (Ptrofs.unsigned odn) (List.replicate G.n 0) 0 :=
    arrCap_rep0_db (wbuf_entry_db hL₄ hdone_b)
  have hk₄ : WBuf m₄ bk ok (G.m + 1) := wbuf_entry_db hL₄ hk_b
  have hv₄ : WBuf m₄ bv ov (G.m + 1) := wbuf_entry_db hL₄ hv_b
  csp_steps
  refine wp_loop (m₀ := m₄) (Inv := fun t mi => t = E0 ∧ ∃ k : Nat,
      k ≤ G.n ∧
      Loc (globalenvC p) fn_dijkstra e m
          (dijkFp_db ⟨bg, og, G, src, bo, oo, bd, od, bw, ow, bdi, odi, bdn, odn, bk, ok, bv, ov⟩)
          mi
        [some (.Vptr bg og), some (.Vint (Wrd.repr 32 src)), some (.Vptr bdi odi),
          some (.Vptr bdn odn), some (.Vptr bk ok), some (.Vptr bv ov), none,
          some (.Vint (Wrd.repr 32 (G.n : Int))),
          some (.Vint (Wrd.repr 32 (k : Int))), none, none] ∧
      WGraphAt mi bg og G bo oo bd od bw ow ∧
      ArrCap mi bdi (Ptrofs.unsigned odi) (List.replicate G.n (-1)) k ∧
      ArrCap mi bdn (Ptrofs.unsigned odn) (List.replicate G.n 0) k ∧
      WBuf mi bk ok (G.m + 1) ∧ WBuf mi bv ov (G.m + 1) ∧
      PermsGe (fun _ _ => True) m mi) ?_
    ⟨rfl, 0, Nat.zero_le _, hL₄.mono (fun b o h => h.elim), hgraph₄, hdi₄, hdn₄, hk₄, hv₄, hpk₄⟩
  rintro n ih t mi ⟨rfl, k, hkn, hLi, hgi, hdii, hdni, hki, hvi, hpki⟩
  have hkint : k ≤ 2147483647 := by omega
  apply wp_det_later det_for
  csp_simple
  csp_int
  apply wp_val_for (boolVal_ofBool _ _ _ _)
  · intro hlt
    simp only [decide_eq_true_eq] at hlt
    have hklt : k < G.n := by omega

    csp_steps
    csp_store
    · rw [hge_p, idx_unsigned_sz_dj (len := G.n) odi hklt hkint
        hsz_T0 hdist_b.bnd]
      exact hdii.writable k (by rw [List.length_replicate]; exact hklt)
    · intro m₅ hs₅
      rw [hge_p, idx_unsigned_sz_dj (len := G.n) odi hklt hkint
        hsz_T0 hdist_b.bnd] at hs₅
      have hdi₅ : ArrCap m₅ bdi (Ptrofs.unsigned odi) (List.replicate G.n (-1)) (k + 1) :=
        arrCap_rep_extend_db hdii hklt (by unfold WP.IsInt; omega) hbdi1 hs₅
      have hmod₅ : WP.Modifies (fun b z => b = bdi ∧ Ptrofs.unsigned odi + 4 * (k : Int) ≤ z ∧
          z < Ptrofs.unsigned odi + 4 * (k : Int) + 4) mi m₅ :=
        ⟨storeUnchangedOn hbdi1 hs₅ (fun o h1 h2 hP => hP ⟨rfl, h1, h2⟩)⟩
      have hdn₅ : ArrCap m₅ bdn (Ptrofs.unsigned odn) (List.replicate G.n 0) k :=
        arrCap_modifies hdni (by rw [List.length_replicate]; omega) hmod₅
          (by simp only [Mem.validBlock, decide_eq_true_eq];
              exact Nat.lt_of_lt_of_le hbdn_lt (Nat.le_trans (Nat.le_add_right _ _) hLi.next))
          (fun z h1 h2 hf => by
            obtain ⟨hfb, hf1, hf2⟩ := hf
            have hz₂ : WP.locRange bdi (Ptrofs.unsigned odi)
                (Ptrofs.unsigned odi + (4 * (G.n : Int))) bdn z :=
              ⟨hfb, by omega, by omega⟩
            have hz₁ : WP.locRange bdn (Ptrofs.unsigned odn)
                (Ptrofs.unsigned odn + (4 * (G.n : Int))) bdn z := by
              have hℓ : (List.replicate G.n (0 : Int)).length = G.n :=
                List.length_replicate
              exact ⟨rfl, h1, by omega⟩
            exact locRange_not_of_rangesDisjoint (rangesDisjoint_symm hblocks.di_dn)
              hz₂ hz₁)
      have hg₅ : WGraphAt m₅ bg og G bo oo bd od bw ow :=
        wgraphAt_step_db (x := ⟨bg, og, G, src, bo, oo, bd, od, bw, ow, bdi, odi,
          bdn, odn, bk, ok, bv, ov⟩) hblocks hgi hmod₅
          (fun b z hz => by
            have hbz : b = bdi := hz.1
            subst hbz
            have h₁ : Ptrofs.unsigned odi ≤ z := by omega
            have h₂ : z < Ptrofs.unsigned odi + 4 * G.n := by omega
            rw [dijkFp_db_mk]
            exact Or.inl ⟨rfl, h₁, h₂⟩)
      have hk₅ : WBuf m₅ bk ok (G.m + 1) := wbuf_modifies hki hmod₅
        (fun z h1 h2 hf => by
          obtain ⟨hfb, hf1, hf2⟩ := hf
          exact locRange_not_of_rangesDisjoint hblocks.di_k ⟨rfl, h1, h2⟩
            ⟨hfb, by omega, by omega⟩)
      have hv₅ : WBuf m₅ bv ov (G.m + 1) := wbuf_modifies hvi hmod₅
        (fun z h1 h2 hf => by
          obtain ⟨hfb, hf1, hf2⟩ := hf
          exact locRange_not_of_rangesDisjoint hblocks.di_v ⟨rfl, h1, h2⟩
            ⟨hfb, by omega, by omega⟩)
      have hL₅ : Loc (globalenvC p) fn_dijkstra e m
          (dijkFp_db ⟨bg, og, G, src, bo, oo, bd, od, bw, ow, bdi, odi, bdn, odn, bk, ok, bv, ov⟩)
          m₅
          [some (.Vptr bg og), some (.Vint (Wrd.repr 32 src)), some (.Vptr bdi odi),
            some (.Vptr bdn odn), some (.Vptr bk ok), some (.Vptr bv ov), none,
            some (.Vint (Wrd.repr 32 (G.n : Int))),
            some (.Vint (Wrd.repr 32 (k : Int))), none, none] := by
        have h1 := loc_store_caller hLi hs₅ hbdi1 hbdi_lt
        refine h1.mono (fun b z hz => ?_)
        rcases hz with hz | ⟨rfl, h1, h2⟩
        · exact hz
        · have h1' : Ptrofs.unsigned odi ≤ z := by omega
          have h2' : z < Ptrofs.unsigned odi + 4 * G.n := by
            simp only [MemoryChunk.size] at h2
            omega
          rw [dijkFp_db_mk]
          exact Or.inl ⟨rfl, h1', h2'⟩
      have hpk₅ : PermsGe (fun _ _ => True) m m₅ := pk_store hpki hs₅

      csp_steps
      csp_store
      · rw [hge_p, idx_unsigned_sz_dj (len := G.n) odn hklt hkint
          hsz_T0 hdone_b.bnd]
        exact hdn₅.writable k (by rw [List.length_replicate]; exact hklt)
      · intro m₆ hs₆
        rw [hge_p, idx_unsigned_sz_dj (len := G.n) odn hklt hkint
          hsz_T0 hdone_b.bnd] at hs₆
        have hdn₆ : ArrCap m₆ bdn (Ptrofs.unsigned odn) (List.replicate G.n 0) (k + 1) :=
          arrCap_rep_extend_db hdn₅ hklt (by unfold WP.IsInt; omega) hbdn1 hs₆
        have hmod₆ : WP.Modifies (fun b z => b = bdn ∧ Ptrofs.unsigned odn + 4 * (k : Int) ≤ z ∧
            z < Ptrofs.unsigned odn + 4 * (k : Int) + 4) m₅ m₆ :=
          ⟨storeUnchangedOn hbdn1 hs₆ (fun o h1 h2 hP => hP ⟨rfl, h1, h2⟩)⟩
        have hdi₆ : ArrCap m₆ bdi (Ptrofs.unsigned odi) (List.replicate G.n (-1)) (k + 1) :=
          arrCap_modifies hdi₅ (by have hℓ : (List.replicate G.n (-1)).length = G.n :=
                  List.length_replicate; omega) hmod₆
            (by simp only [Mem.validBlock, decide_eq_true_eq];
                have h5 : m₅.nextblock = mi.nextblock := Mem.nextblock_store hs₅;
                have hlt5 : bdi < mi.nextblock :=
                  Nat.lt_of_lt_of_le hbdi_lt (Nat.le_trans (Nat.le_add_right _ _) hLi.next);
                show bdi < m₅.nextblock; bomega)
            (fun z h1 h2 hf => by
              obtain ⟨hfb, hf1, hf2⟩ := hf
              have hz₂ : WP.locRange bdn (Ptrofs.unsigned odn)
                  (Ptrofs.unsigned odn + (4 * (G.n : Int))) bdi z :=
                ⟨hfb, by omega, by omega⟩
              have hz₁ : WP.locRange bdi (Ptrofs.unsigned odi)
                  (Ptrofs.unsigned odi + (4 * (G.n : Int))) bdi z := by
                have hℓ : (List.replicate G.n (-1)).length = G.n :=
                  List.length_replicate
                exact ⟨rfl, h1, by omega⟩
              exact locRange_not_of_rangesDisjoint hblocks.di_dn hz₂ hz₁)
        have hg₆ : WGraphAt m₆ bg og G bo oo bd od bw ow :=
          wgraphAt_step_db (x := ⟨bg, og, G, src, bo, oo, bd, od, bw, ow, bdi, odi,
            bdn, odn, bk, ok, bv, ov⟩) hblocks hg₅ hmod₆
            (fun b z hz => by
              have hbz : b = bdn := hz.1
              subst hbz
              have h₁ : Ptrofs.unsigned odn ≤ z := by omega
              have h₂ : z < Ptrofs.unsigned odn + 4 * G.n := by omega
              rw [dijkFp_db_mk]
              exact Or.inr (Or.inl ⟨rfl, h₁, h₂⟩))
        have hk₆ : WBuf m₆ bk ok (G.m + 1) := wbuf_modifies hk₅ hmod₆
          (fun z h1 h2 hf => by
            obtain ⟨hfb, hf1, hf2⟩ := hf
            exact locRange_not_of_rangesDisjoint hblocks.dn_k ⟨rfl, h1, h2⟩
              ⟨hfb, by omega, by omega⟩)
        have hv₆ : WBuf m₆ bv ov (G.m + 1) := wbuf_modifies hv₅ hmod₆
          (fun z h1 h2 hf => by
            obtain ⟨hfb, hf1, hf2⟩ := hf
            exact locRange_not_of_rangesDisjoint hblocks.dn_v ⟨rfl, h1, h2⟩
              ⟨hfb, by omega, by omega⟩)
        have hL₆ : Loc (globalenvC p) fn_dijkstra e m
            (dijkFp_db ⟨bg, og, G, src, bo, oo, bd, od, bw, ow, bdi, odi, bdn, odn, bk, ok, bv, ov⟩)
            m₆
            [some (.Vptr bg og), some (.Vint (Wrd.repr 32 src)), some (.Vptr bdi odi),
              some (.Vptr bdn odn), some (.Vptr bk ok), some (.Vptr bv ov), none,
              some (.Vint (Wrd.repr 32 (G.n : Int))),
              some (.Vint (Wrd.repr 32 (k : Int))), none, none] := by
          have h1 := loc_store_caller hL₅ hs₆ hbdn1 hbdn_lt
          refine h1.mono (fun b z hz => ?_)
          rcases hz with hz | ⟨rfl, h1, h2⟩
          · exact hz
          · have h1' : Ptrofs.unsigned odn ≤ z := by omega
            have h2' : z < Ptrofs.unsigned odn + 4 * G.n := by
              simp only [MemoryChunk.size] at h2
              omega
            rw [dijkFp_db_mk]
            exact Or.inr (Or.inl ⟨rfl, h1', h2'⟩)
        have hpk₆ : PermsGe (fun _ _ => True) m m₆ := pk_store hpk₅ hs₆

        csp_steps
        csp_incr'
        · intro m₇ hL₇ hs₇
          have hpk₇ : PermsGe (fun _ _ => True) m m₇ := pk_store hpk₆ hs₇
          have hL₇' : Loc (globalenvC p) fn_dijkstra e m
              (dijkFp_db ⟨bg, og, G, src, bo, oo, bd, od, bw, ow, bdi, odi, bdn, odn, bk,
                ok, bv, ov⟩)
              m₇
              [some (.Vptr bg og), some (.Vint (Wrd.repr 32 src)), some (.Vptr bdi odi),
                some (.Vptr bdn odn), some (.Vptr bk ok), some (.Vptr bv ov), none,
                some (.Vint (Wrd.repr 32 (G.n : Int))),
                some (.Vint (Wrd.repr 32 ((k : Int) + 1))), none, none] := hL₇
          have hu : Mem.UnchangedOn (fun b _ => b ≠ m.nextblock + 8) m₆ m₇ :=
            storeUnchangedOn (hL₇.local_pos _) hs₇ (fun o _ _ hne => hne rfl)
          have hgi₇ : WGraphAt m₇ bg og G bo oo bd od bw ow :=
            wgraphAt_modifies hg₆ ⟨hu⟩
              (fun _ _ _ hne => by bomega) (fun _ _ _ hne => by bomega)
              (fun _ _ _ hne => by bomega) (fun _ _ _ hne => by bomega)
              (fun _ _ _ hne => by bomega)
          have hdi₇ : ArrCap m₇ bdi (Ptrofs.unsigned odi) (List.replicate G.n (-1)) (k + 1) :=
            arrCap_store_other hdi₆ hs₇ (hL₇.local_pos _)
              (fun i _ => .inl (by bomega))
          have hdn₇ : ArrCap m₇ bdn (Ptrofs.unsigned odn) (List.replicate G.n 0) (k + 1) :=
            arrCap_store_other hdn₆ hs₇ (hL₇.local_pos _)
              (fun i _ => .inl (by bomega))
          have hk₇ : WBuf m₇ bk ok (G.m + 1) :=
            wbuf_unchanged hk₆ hu (fun _ _ _ => by bomega)
          have hv₇ : WBuf m₇ bv ov (G.m + 1) :=
            wbuf_unchanged hv₆ hu (fun _ _ _ => by bomega)
          csp_steps
          refine ih E0 m₇ ⟨rfl, k + 1, by omega, ?_, hgi₇, hdi₇, hdn₇, hk₇, hv₇, hpk₇⟩
          have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
          rw [hcast]
          exact hL₇'
  · intro hle
    simp only [decide_eq_false_iff_not] at hle
    have hkn' : k = G.n := by omega
    have hkint' : ((k : Int)) = (G.n : Int) := by exact_mod_cast hkn'
    csp_steps

    subst hkn'
    have hmax : Ptrofs.maxUnsigned = 18446744073709551615 := by decide
    have hua_heap : ∀ c : Int, 0 ≤ c → c ≤ 18446744073709551615 →
        Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr c)) = c := by
      intro c hc0 hc1
      have hz0 : Ptrofs.unsigned Ptrofs.zero = 0 := rfl
      have h := fldPtr_unsigned (o := Ptrofs.zero) (c := c) hc0
        (by rw [hz0, hmax]; omega)
      simpa [hz0] using h
    have hua0 : Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr (0 : Int))) = 0 :=
      hua_heap 0 (by decide) (by decide)
    have hua8 : Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr (8 : Int))) = 8 :=
      hua_heap 8 (by decide) (by decide)
    have hua16 : Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr (16 : Int))) = 16 :=
      hua_heap 16 (by decide) (by decide)
    have hposh : 1 ≤ m.nextblock + 6 := hLi.local_pos _
    have hvalidh : Mem.validBlock mi (m.nextblock + 6) = true := by
      simp only [Mem.validBlock, decide_eq_true_eq]
      exact hLi.local_lt (j := 6) (by rw [hdecls]; omega)
    have hrangeW : Mem.rangePerm mi (m.nextblock + 6) 0 24 .Cur .Writable = true := by
      have h := hLi.lblock (j := 6) (by rw [hdecls]; omega)
      have hsz : sizeof (globalenvC p).genvCenv (WP.decls fn_dijkstra)[6].2 = 24 := hszH
      refine (rangePerm_iff mi (m.nextblock + 6) .Cur .Writable 0 24).2 (fun x hx1 hx2 => ?_)
      exact perm_of_freeable (h.perm x (by omega) (by omega))
    have hcap2 : 2 * (G.m + 1) ≤ 2147483648 := hheapcap
    have hnonNeg0 : Ptrofs.unsigned Ptrofs.zero = 0 := rfl
    have hnotdi : m.nextblock + 6 ≠ bdi := by bomega
    have hnotdn : m.nextblock + 6 ≠ bdn := by bomega
    have hnotk : m.nextblock + 6 ≠ bk := by bomega
    have hnotv : m.nextblock + 6 ≠ bv := by bomega
    have hnotbg : m.nextblock + 6 ≠ bg := by bomega

    csp_steps
    csp_store
    · refine hLi.validAccess_local (by rw [hdecls]; omega) (unsigned_nonneg _) ?_ (by decide) .Writable
      rw [hua0]
      change 0 + MemoryChunk.Mptr.size ≤ sizeof (globalenvC p).genvCenv
        (WP.decls fn_dijkstra)[6].2
      rw [hszH]
      decide
    · intro mₐ hsₐ
      have hsₐ' : Mem.store .Mint64 mi (m.nextblock + 6) 0 (.Vptr bk ok) = some mₐ := by
        rw [hua0] at hsₐ; exact hsₐ
      have hLₐ := hLi.store_mem' hsₐ' rfl
      have hpkₐ : PermsGe (fun _ _ => True) m mₐ := pk_store hpki hsₐ'
      have huₐ : Mem.UnchangedOn (fun b _ => b ≠ m.nextblock + 6) mi mₐ :=
        storeUnchangedOn hposh hsₐ' (fun o _ _ hne => hne rfl)
      have hgraphₐ : WGraphAt mₐ bg og G bo oo bd od bw ow :=
        wgraphAt_modifies hgi ⟨huₐ⟩
          (fun _ _ _ hne => by bomega) (fun _ _ _ hne => by bomega)
          (fun _ _ _ hne => by bomega) (fun _ _ _ hne => by bomega)
          (fun _ _ _ hne => by bomega)
      have hdiₐ : ArrCap mₐ bdi (Ptrofs.unsigned odi) (List.replicate G.n (-1)) G.n :=
        arrCap_store_other hdii hsₐ' hposh (fun i _ => .inl (by bomega))
      have hdnₐ : ArrCap mₐ bdn (Ptrofs.unsigned odn) (List.replicate G.n 0) G.n :=
        arrCap_store_other hdni hsₐ' hposh (fun i _ => .inl (by bomega))
      have hkₐ : WBuf mₐ bk ok (G.m + 1) :=
        wbuf_unchanged hki huₐ
          (fun _ _ _ => by bomega)
      have hvₐ : WBuf mₐ bv ov (G.m + 1) :=
        wbuf_unchanged hvi huₐ
          (fun _ _ _ => by bomega)

      csp_steps
      csp_store
      · refine hLₐ.validAccess_local (by rw [hdecls]; omega) (unsigned_nonneg _) ?_ (by decide) .Writable
        rw [hua8]
        change 8 + MemoryChunk.Mptr.size ≤ sizeof (globalenvC p).genvCenv
          (WP.decls fn_dijkstra)[6].2
        rw [hszH]
        decide
      · intro mᵦ hsᵦ
        have hsᵦ' : Mem.store .Mint64 mₐ (m.nextblock + 6) 8 (.Vptr bv ov) = some mᵦ := by
          rw [hua8] at hsᵦ; exact hsᵦ
        have hLᵦ := hLₐ.store_mem' hsᵦ' rfl
        have hpkᵦ : PermsGe (fun _ _ => True) m mᵦ := pk_store hpkₐ hsᵦ'
        have huᵦ : Mem.UnchangedOn (fun b _ => b ≠ m.nextblock + 6) mₐ mᵦ :=
          storeUnchangedOn hposh hsᵦ' (fun o _ _ hne => hne rfl)
        have hgraphᵦ : WGraphAt mᵦ bg og G bo oo bd od bw ow :=
          wgraphAt_modifies hgraphₐ ⟨huᵦ⟩
            (fun _ _ _ hne => by bomega) (fun _ _ _ hne => by bomega)
            (fun _ _ _ hne => by bomega) (fun _ _ _ hne => by bomega)
            (fun _ _ _ hne => by bomega)
        have hdiᵦ : ArrCap mᵦ bdi (Ptrofs.unsigned odi) (List.replicate G.n (-1)) G.n :=
          arrCap_store_other hdiₐ hsᵦ' hposh (fun i _ => .inl (by bomega))
        have hdnᵦ : ArrCap mᵦ bdn (Ptrofs.unsigned odn) (List.replicate G.n 0) G.n :=
          arrCap_store_other hdnₐ hsᵦ' hposh (fun i _ => .inl (by bomega))
        have hkᵦ : WBuf mᵦ bk ok (G.m + 1) :=
          wbuf_unchanged hkₐ huᵦ
            (fun _ _ _ => by bomega)
        have hvᵦ : WBuf mᵦ bv ov (G.m + 1) :=
          wbuf_unchanged hvₐ huᵦ
            (fun _ _ _ => by bomega)

        csp_steps
        csp_store
        · refine hLᵦ.validAccess_local (by rw [hdecls]; omega) (unsigned_nonneg _) ?_ (by decide) .Writable
          rw [hua16]
          change 16 + MemoryChunk.Mint32.size ≤ sizeof (globalenvC p).genvCenv
            (WP.decls fn_dijkstra)[6].2
          rw [hszH]
          decide
        · intro mᵧ hsᵧ
          have hsᵧ' : Mem.store .Mint32 mᵦ (m.nextblock + 6) 16 (.Vint (Wrd.repr 32 0)) = some mᵧ := by
            rw [hua16] at hsᵧ; exact hsᵧ
          have hLᵧ := hLᵦ.store_mem' hsᵧ' rfl
          have hpkᵧ : PermsGe (fun _ _ => True) m mᵧ := pk_store hpkᵦ hsᵧ'
          have huᵧ : Mem.UnchangedOn (fun b _ => b ≠ m.nextblock + 6) mᵦ mᵧ :=
            storeUnchangedOn hposh hsᵧ' (fun o _ _ hne => hne rfl)
          have hgraphᵧ : WGraphAt mᵧ bg og G bo oo bd od bw ow :=
            wgraphAt_modifies hgraphᵦ ⟨huᵧ⟩
              (fun _ _ _ hne => by bomega) (fun _ _ _ hne => by bomega)
              (fun _ _ _ hne => by bomega) (fun _ _ _ hne => by bomega)
              (fun _ _ _ hne => by bomega)
          have hdiᵧ : ArrCap mᵧ bdi (Ptrofs.unsigned odi) (List.replicate G.n (-1)) G.n :=
            arrCap_store_other hdiᵦ hsᵧ' hposh (fun i _ => .inl (by bomega))
          have hdnᵧ : ArrCap mᵧ bdn (Ptrofs.unsigned odn) (List.replicate G.n 0) G.n :=
            arrCap_store_other hdnᵦ hsᵧ' hposh (fun i _ => .inl (by bomega))
          have hkᵧ : WBuf mᵧ bk ok (G.m + 1) :=
            wbuf_unchanged hkᵦ huᵧ
              (fun _ _ _ => by bomega)
          have hvᵧ : WBuf mᵧ bv ov (G.m + 1) :=
            wbuf_unchanged hvᵦ huᵧ
              (fun _ _ _ => by bomega)

          have hldkey : Mem.loadv .Mint64 mᵧ (fldPtr (m.nextblock + 6) Ptrofs.zero 0) =
              some (.Vptr bk ok) := by
            show Mem.load .Mint64 mᵧ (m.nextblock + 6) 0 = _
            refine Mem.load_store_other hposh hsᵧ' ?_ (.inr (.inl (by simp only [MemoryChunk.size]; omega)))
            refine Mem.load_store_other hposh hsᵦ' ?_ (.inr (.inl (by simp only [MemoryChunk.size]; omega)))
            exact Mem.load_store_same hposh hsₐ'
          have hldvert : Mem.loadv .Mint64 mᵧ (fldPtr (m.nextblock + 6) Ptrofs.zero 8) =
              some (.Vptr bv ov) := by
            show Mem.load .Mint64 mᵧ (m.nextblock + 6) 8 = _
            refine Mem.load_store_other hposh hsᵧ' ?_ (.inr (.inl (by simp only [MemoryChunk.size]; omega)))
            exact Mem.load_store_same hposh hsᵦ'
          have hldsize : Mem.loadv .Mint32 mᵧ (fldPtr (m.nextblock + 6) Ptrofs.zero 16) =
              some (.Vint (Wrd.repr 32 0)) := by
            show Mem.load .Mint32 mᵧ (m.nextblock + 6) 16 = _
            exact Mem.load_store_same hposh hsᵧ'
          have hbndᵧ : Ptrofs.unsigned Ptrofs.zero + 24 ≤ Ptrofs.maxUnsigned + 1 := by
            rw [hmax]; decide
          have hdisj_hk : StructDisjoint (m.nextblock + 6) Ptrofs.zero 24 bk
              (Ptrofs.unsigned ok) (4 * (G.m + 1)) :=
            ⟨.inl (by bomega), .inl (by bomega)⟩
          have hdisj_hv : StructDisjoint (m.nextblock + 6) Ptrofs.zero 24 bv
              (Ptrofs.unsigned ov) (4 * (G.m + 1)) :=
            ⟨.inl (by bomega), .inl (by bomega)⟩
          have hvalidhᵧ : Mem.validBlock mᵧ (m.nextblock + 6) = true := by
            rw [Mem.validBlock_store hsᵧ', Mem.validBlock_store hsᵦ',
              Mem.validBlock_store hsₐ']
            exact hvalidh
          have hrangeWᵧ : Mem.rangePerm mᵧ (m.nextblock + 6) (Ptrofs.unsigned Ptrofs.zero)
              (Ptrofs.unsigned Ptrofs.zero + 24) .Cur .Writable = true := by
            have h1 : Mem.rangePerm mᵧ (m.nextblock + 6) 0 24 .Cur .Writable = true := by
              have h := hLᵧ.lblock (j := 6) (by rw [hdecls]; omega)
              refine (rangePerm_iff mᵧ (m.nextblock + 6) .Cur .Writable 0 24).2
                (fun x hx1 hx2 => ?_)
              exact perm_of_freeable (h.perm x (by omega) (by omega))
            rw [show Ptrofs.unsigned Ptrofs.zero = 0 from rfl]
            exact h1
          have hheapᵧ : HeapAt mᵧ (m.nextblock + 6) Ptrofs.zero bk ok bv ov
              (List.replicate (G.m + 1) 0) (List.replicate (G.m + 1) 0) 0 :=
            heapAt_of_wbufs hcap2 hldkey hldvert hldsize hrangeWᵧ hkᵧ hvᵧ hbndᵧ
              hdisj_hk hdisj_hv hblocks.k_v hposh hbk1 hbv1 hvalidhᵧ

          have hsrc_int : src.toNat ≤ 2147483647 := by omega
          have hsrc_idx : src.toNat < (List.replicate G.n (-1)).length := by
            rw [List.length_replicate]; exact hsrc_lt
          csp_steps
          csp_store
          · have hsrcI : (src.toNat : Int) = src := Int.toNat_of_nonneg hsrc0
            rw [← hsrcI, hge_p, idx_unsigned_sz_dj odi hsrc_lt hsrc_int hsz_T0 hdist_b.bnd]
            exact hdiᵧ.writable src.toNat hsrc_idx
          · intro mδ hsδ
            have hsrcI : (src.toNat : Int) = src := Int.toNat_of_nonneg hsrc0
            rw [← hsrcI, hge_p, idx_unsigned_sz_dj odi hsrc_lt hsrc_int hsz_T0 hdist_b.bnd] at hsδ
            have hdiδ : ArrCap mδ bdi (Ptrofs.unsigned odi)
                ((List.replicate G.n (-1)).set src.toNat 0) G.n :=
              arrCap_store hdiᵧ hsrc_idx (by unfold WP.IsInt; omega) hbdi1 hsδ
            have hmodδ : WP.Modifies (fun b z => b = bdi ∧
                Ptrofs.unsigned odi + 4 * (src.toNat : Int) ≤ z ∧
                z < Ptrofs.unsigned odi + 4 * (src.toNat : Int) + 4) mᵧ mδ :=
              ⟨storeUnchangedOn hbdi1 hsδ (fun o h1 h2 hP => hP ⟨rfl, h1, h2⟩)⟩
            have hdisjhδ : RangesDisjoint (m.nextblock + 6)
                (Ptrofs.unsigned Ptrofs.zero) 24 bdi
                (Ptrofs.unsigned odi + 4 * (src.toNat : Int)) 4 :=
              .inl (by bomega)
            have hdisjkδ : RangesDisjoint bdi (Ptrofs.unsigned odi) (4 * G.n) bk
                (Ptrofs.unsigned ok)
                (4 * (List.replicate (G.m + 1) (0 : Int)).length) := by
              rw [List.length_replicate]; exact hblocks.di_k
            have hdisjvδ : RangesDisjoint bdi (Ptrofs.unsigned odi) (4 * G.n) bv
                (Ptrofs.unsigned ov)
                (4 * (List.replicate (G.m + 1) (0 : Int)).length) := by
              rw [List.length_replicate]; exact hblocks.di_v
            have hheapδ : HeapAt mδ (m.nextblock + 6) Ptrofs.zero bk ok bv ov
                (List.replicate (G.m + 1) 0) (List.replicate (G.m + 1) 0) 0 :=
              heapAt_store_other_db (n := G.n) (o₂ := Ptrofs.unsigned odi)
                hheapᵧ hsδ hbdi1 hdisjhδ hdisjkδ hdisjvδ (by omega)
                (by have hlt : src.toNat < G.n := hsrc_lt; omega)
            have hdisjδ : RangesDisjoint bdn (Ptrofs.unsigned odn)
                (4 * (List.replicate G.n (0 : Int)).length) bdi
                (Ptrofs.unsigned odi) (4 * G.n) := by
              rw [List.length_replicate]
              exact rangesDisjoint_symm hblocks.di_dn
            have hdnδ : ArrCap mδ bdn (Ptrofs.unsigned odn) (List.replicate G.n 0) G.n :=
              arrCap_store_other_range hdnᵧ (by have hℓ :
                  (List.replicate G.n (0 : Int)).length = G.n := List.length_replicate; omega)
                hsδ hbdi1
                hdisjδ (by omega)
                (by simp only [MemoryChunk.size]; omega)
            have hgraphδ : WGraphAt mδ bg og G bo oo bd od bw ow :=
              wgraphAt_step_db (x := ⟨bg, og, G, src, bo, oo, bd, od, bw, ow, bdi, odi,
                bdn, odn, bk, ok, bv, ov⟩) hblocks hgraphᵧ hmodδ
                (fun b z hz => by
                  have hbz : b = bdi := hz.1
                  subst hbz
                  rw [dijkFp_db_mk]
                  refine Or.inl ⟨rfl, by omega, ?_⟩
                  have hlt : src.toNat < G.n := hsrc_lt
                  omega)
            have hLδ : Loc (globalenvC p) fn_dijkstra e m
                (dijkFp_db ⟨bg, og, G, src, bo, oo, bd, od, bw, ow, bdi, odi, bdn, odn,
                  bk, ok, bv, ov⟩)
                mδ
                [some (.Vptr bg og), some (.Vint (Wrd.repr 32 src)), some (.Vptr bdi odi),
                  some (.Vptr bdn odn), some (.Vptr bk ok), some (.Vptr bv ov), none,
                  some (.Vint (Wrd.repr 32 (G.n : Int))),
                  some (.Vint (Wrd.repr 32 ((G.n : Nat) : Int))), none, none] := by
              have h1 := loc_store_caller hLᵧ hsδ hbdi1 hbdi_lt
              refine h1.mono (fun b z hz => ?_)
              rcases hz with hz | ⟨rfl, h1, h2⟩
              · exact hz
              · have h1' : Ptrofs.unsigned odi ≤ z := by omega
                have h2' : z < Ptrofs.unsigned odi + 4 * G.n := by
                  simp only [MemoryChunk.size] at h2
                  have hlt : src.toNat < G.n := hsrc_lt
                  omega
                rw [dijkFp_db_mk]
                exact Or.inl ⟨rfl, h1', h2'⟩
            have hpkδ : PermsGe (fun _ _ => True) m mδ := pk_store hpkᵧ hsδ

            csp_steps
            csp_call hpush
            refine ⟨⟨⟨m.nextblock + 6, Ptrofs.zero, bk, ok, bv, ov,
                List.replicate (G.m + 1) 0, List.replicate (G.m + 1) 0, 0⟩, 0, src⟩,
              ⟨rfl, hheapδ, heapOrd_zero_db _,
                by change 0 < (List.replicate (G.m + 1) (0 : Int)).length
                   rw [List.length_replicate]; omega,
                by change -2147483648 ≤ (0 : Int) ∧ (0 : Int) ≤ 2147483647
                   constructor <;> omega,
                by change -2147483648 ≤ src ∧ src ≤ 2147483647
                   constructor <;> omega⟩, ?_⟩
            rintro t₁ v₁ mε hpostε huε
            obtain ⟨rfl, rfl, ks₁, vs₁, hheapε, hklε, hvlε, hordε, hmemε, hmodε, hpgε⟩ :=
              hpostε
            have hℓ₁ : (⟨⟨m.nextblock + 6, Ptrofs.zero, bk, ok, bv, ov,
                List.replicate (G.m + 1) 0, List.replicate (G.m + 1) 0, 0⟩, 0, src⟩ :
                PushVars).hx.ks.length = G.m + 1 := List.length_replicate
            have hℓ₂ : (⟨⟨m.nextblock + 6, Ptrofs.zero, bk, ok, bv, ov,
                List.replicate (G.m + 1) 0, List.replicate (G.m + 1) 0, 0⟩, 0, src⟩ :
                PushVars).hx.vs.length = G.m + 1 := List.length_replicate
            have hℓ₃ : (List.replicate (G.m + 1) (0 : Int)).length = G.m + 1 :=
              List.length_replicate
            have hfpε : ∀ i, i < (WP.decls fn_dijkstra).length → ∀ o,
                HeapX.fp ⟨m.nextblock + 6, Ptrofs.zero, bk, ok, bv, ov,
                    List.replicate (G.m + 1) 0, List.replicate (G.m + 1) 0, 0⟩
                    (m.nextblock + i) o →
                  ([some (.Vptr bg og), some (.Vint (Wrd.repr 32 src)), some (.Vptr bdi odi),
                    some (.Vptr bdn odn), some (.Vptr bk ok), some (.Vptr bv ov), none,
                    some (.Vint (Wrd.repr 32 (G.n : Int))),
                    some (.Vint (Wrd.repr 32 ((G.n : Nat) : Int))), none, none] :
                    List (Option Val))[i]? =
                    some none := by
              intro i _ o hfpo
              simp only [HeapX.fp, heapFP] at hfpo
              rcases hfpo with ⟨hb, -, -⟩ | ⟨hb, -, -⟩ | ⟨hb, -, -⟩
              · have : i = 6 := by bomega
                subst this; rfl
              · exact absurd hb (by bomega)
              · exact absurd hb (by bomega)
            have hLε : Loc (globalenvC p) fn_dijkstra e m
                (fun b z => b = m.nextblock + 6 ∨
                  dijkFp_db ⟨bg, og, G, src, bo, oo, bd, od, bw, ow, bdi, odi, bdn, odn,
                    bk, ok, bv, ov⟩ b z)
                mε
                [some (.Vptr bg og), some (.Vint (Wrd.repr 32 src)), some (.Vptr bdi odi),
                  some (.Vptr bdn odn), some (.Vptr bk ok), some (.Vptr bv ov), none,
                  some (.Vint (Wrd.repr 32 (G.n : Int))),
                  some (.Vint (Wrd.repr 32 ((G.n : Nat) : Int))), none, none] := by
              have h1 := loc_modifies_mem hLδ hmodε.unchanged hpgε hfpε
              refine h1.mono (fun b z hz => ?_)
              rcases hz with hz | hz
              · exact Or.inr hz
              · simp only [HeapX.fp, heapFP] at hz
                rcases hz with ⟨hb, h1z, h2z⟩ | ⟨hb, h1z, h2z⟩ | ⟨hb, h1z, h2z⟩
                · exact Or.inl hb
                · refine Or.inr ?_
                  rw [dijkFp_db_mk]
                  refine Or.inr (Or.inr (Or.inl ⟨hb, h1z, ?_⟩))
                  omega
                · refine Or.inr ?_
                  rw [dijkFp_db_mk]
                  refine Or.inr (Or.inr (Or.inr ⟨hb, h1z, ?_⟩))
                  omega
            have hpkε : PermsGe (fun _ _ => True) m mε :=
              hLδ.pk_call hpkδ hmodε.unchanged hpgε
            have hdiε : ArrCap mε bdi (Ptrofs.unsigned odi)
                ((List.replicate G.n (-1)).set src.toNat 0) G.n :=
              arrCap_modifies hdiδ (Nat.le_of_eq (by
                  rw [List.length_set, List.length_replicate]))
                hmodε (by
                  have h1 : Mem.validBlock mᵧ bdi = true := by
                    rw [Mem.validBlock_store hsᵧ', Mem.validBlock_store hsᵦ',
                      Mem.validBlock_store hsₐ']
                    simp only [Mem.validBlock, decide_eq_true_eq]
                    exact Nat.lt_of_lt_of_le hbdi_lt
                      (Nat.le_trans (Nat.le_add_right _ _) hLi.next)
                  exact validBlock_modifies hmodδ h1)
                (fun z h1z h2z hf => by
                  simp only [HeapX.fp, heapFP] at hf
                  rcases hf with ⟨hb, -, -⟩ | ⟨hb, h3, h4⟩ | ⟨hb, h3, h4⟩
                  · bomega
                  · have hz₂ : WP.locRange bk (Ptrofs.unsigned ok)
                        (Ptrofs.unsigned ok + (4 * ((G.m : Int) + 1))) bdi z := by
                      exact ⟨hb, h3, by omega⟩
                    have hz₁ : WP.locRange bdi (Ptrofs.unsigned odi)
                        (Ptrofs.unsigned odi + (4 * (G.n : Int))) bdi z := by
                      have hℓ : ((List.replicate G.n (-1)).set src.toNat 0).length = G.n := by
                        rw [List.length_set, List.length_replicate]
                      exact ⟨rfl, h1z, by omega⟩
                    exact locRange_not_of_rangesDisjoint hblocks.di_k hz₂ hz₁
                  · have hz₂ : WP.locRange bv (Ptrofs.unsigned ov)
                        (Ptrofs.unsigned ov + (4 * ((G.m : Int) + 1))) bdi z := by
                      exact ⟨hb, h3, by omega⟩
                    have hz₁ : WP.locRange bdi (Ptrofs.unsigned odi)
                        (Ptrofs.unsigned odi + (4 * (G.n : Int))) bdi z := by
                      have hℓ : ((List.replicate G.n (-1)).set src.toNat 0).length = G.n := by
                        rw [List.length_set, List.length_replicate]
                      exact ⟨rfl, h1z, by omega⟩
                    exact locRange_not_of_rangesDisjoint hblocks.di_v hz₂ hz₁)
            have hdnε : ArrCap mε bdn (Ptrofs.unsigned odn) (List.replicate G.n 0) G.n :=
              arrCap_modifies hdnδ (by have hℓ : (List.replicate G.n (0 : Int)).length =
                    G.n := List.length_replicate; omega) hmodε
                (validBlock_modifies hmodδ (by
                  have h1 : Mem.validBlock mᵧ bdn = true := by
                    rw [Mem.validBlock_store hsᵧ', Mem.validBlock_store hsᵦ',
                      Mem.validBlock_store hsₐ']
                    simp only [Mem.validBlock, decide_eq_true_eq]
                    exact Nat.lt_of_lt_of_le hbdn_lt
                      (Nat.le_trans (Nat.le_add_right _ _) hLi.next)
                  exact h1))
                (fun z h1z h2z hf => by
                  simp only [HeapX.fp, heapFP] at hf
                  rcases hf with ⟨hb, -, -⟩ | ⟨hb, h3, h4⟩ | ⟨hb, h3, h4⟩
                  · bomega
                  · have hz₂ : WP.locRange bk (Ptrofs.unsigned ok)
                        (Ptrofs.unsigned ok + (4 * ((G.m : Int) + 1))) bdn z := by
                      exact ⟨hb, h3, by omega⟩
                    have hz₁ : WP.locRange bdn (Ptrofs.unsigned odn)
                        (Ptrofs.unsigned odn + (4 * (G.n : Int))) bdn z := by
                      have hℓ : (List.replicate G.n (0 : Int)).length = G.n :=
                        List.length_replicate
                      exact ⟨rfl, h1z, by omega⟩
                    exact locRange_not_of_rangesDisjoint hblocks.dn_k hz₂ hz₁
                  · have hz₂ : WP.locRange bv (Ptrofs.unsigned ov)
                        (Ptrofs.unsigned ov + (4 * ((G.m : Int) + 1))) bdn z := by
                      exact ⟨hb, h3, by omega⟩
                    have hz₁ : WP.locRange bdn (Ptrofs.unsigned odn)
                        (Ptrofs.unsigned odn + (4 * (G.n : Int))) bdn z := by
                      have hℓ : (List.replicate G.n (0 : Int)).length = G.n :=
                        List.length_replicate
                      exact ⟨rfl, h1z, by omega⟩
                    exact locRange_not_of_rangesDisjoint hblocks.dn_v hz₂ hz₁)
            have hGp : (⟨bg, og, G, src, bo, oo, bd, od, bw, ow, bdi, odi, bdn, odn,
                bk, ok, bv, ov⟩ : DijkVarsC).G = G := rfl
            have hGm : (⟨bg, og, G, src, bo, oo, bd, od, bw, ow, bdi, odi, bdn, odn,
                bk, ok, bv, ov⟩ : DijkVarsC).G.m = G.m := rfl
            have hGn : (⟨bg, og, G, src, bo, oo, bd, od, bw, ow, bdi, odi, bdn, odn,
                bk, ok, bv, ov⟩ : DijkVarsC).G.n = G.n := rfl
            have hgraphε : WGraphAt mε bg og G bo oo bd od bw ow :=
              wgraphAt_heapFP_db (x := ⟨bg, og, G, src, bo, oo, bd, od, bw, ow, bdi, odi,
                bdn, odn, bk, ok, bv, ov⟩) (nb := m.nextblock + 6) hblocks hgraphδ
                hmodε (fun b z hz => by
                  simp only [HeapX.fp, heapFP] at hz ⊢
                  rcases hz with hc | hc | hc
                  · exact Or.inl hc
                  · exact Or.inr (Or.inl ⟨hc.1, hc.2.1, by have h2 := hc.2.2; omega⟩)
                  · exact Or.inr (Or.inr ⟨hc.1, hc.2.1, by have h2 := hc.2.2; omega⟩))
                (by show bg < m.nextblock + 6; bomega)
                (by show bo < m.nextblock + 6; bomega)
                (by show bd < m.nextblock + 6; bomega)
                (by show bw < m.nextblock + 6; bomega)
            have hinvε : DijkInv G src ((List.replicate G.n (-1)).set src.toNat 0)
                (List.replicate G.n 0) ks₁ vs₁ 1 := by
              apply inv_init_db hGok rfl rfl _ hordε hheapε.lenv _ _
              · intro kk ww
                constructor
                · intro hkw
                  rcases (hmemε kk ww).1 hkw with h0 | heq
                  · exact (inHeap_zero_db h0).elim
                  · exact heq
                · intro heq
                  exact (hmemε kk ww).2 (Or.inr heq)
              · rw [hklε, List.length_replicate]; omega
              · rw [hklε, List.length_replicate]

            have hdiεA : ArrCap mε bdi (Ptrofs.unsigned odi)
                ((List.replicate G.n (-1)).set src.toNat 0)
                (((List.replicate G.n (-1)).set src.toNat 0).length) := by
              have hℓ : ((List.replicate G.n (-1)).set src.toNat 0).length = G.n := by
                rw [List.length_set, List.length_replicate]
              rw [hℓ]; exact hdiε
            have hdnεA : ArrCap mε bdn (Ptrofs.unsigned odn) (List.replicate G.n 0)
                ((List.replicate G.n (0 : Int)).length) := by
              have hℓ : (List.replicate G.n (0 : Int)).length = G.n :=
                List.length_replicate
              rw [hℓ]; exact hdnε
            csp_steps
            refine wp_loop (m₀ := mε) (Inv := fun t mj => t = E0 ∧
                ∃ ds dn ks vs : List Int, ∃ sz : Nat,
                  Loc (globalenvC p) fn_dijkstra e m
                    (fun b z => b = m.nextblock + 6 ∨
                      dijkFp_db ⟨bg, og, G, src, bo, oo, bd, od, bw, ow, bdi, odi, bdn,
                        odn, bk, ok, bv, ov⟩ b z)
                    mj
                    [some (.Vptr bg og), some (.Vint (Wrd.repr 32 src)),
                      some (.Vptr bdi odi), some (.Vptr bdn odn), some (.Vptr bk ok),
                      some (.Vptr bv ov), none, some (.Vint (Wrd.repr 32 (G.n : Int))),
                      some (.Vint (Wrd.repr 32 ((G.n : Nat) : Int))), none, none] ∧
                  WGraphAt mj bg og G bo oo bd od bw ow ∧
                  ArrCap mj bdi (Ptrofs.unsigned odi) ds ds.length ∧
                  ArrCap mj bdn (Ptrofs.unsigned odn) dn dn.length ∧
                  HeapAt mj (m.nextblock + 6) Ptrofs.zero bk ok bv ov ks vs sz ∧
                  DijkInv G src ds dn ks vs sz ∧
                  PermsGe (fun _ _ => True) m mj) ?_
              ⟨rfl, _, _, ks₁, vs₁, 1, hLε, hgraphε, hdiεA, hdnεA, hheapε, hinvε, hpkε⟩
            rintro n ih t mj ⟨rfl, ds, dn, ks, vs, sz, hLj, hgj, hdij, hdnj, hheapj,
              hinvj, hpkj⟩
            csp_steps
            apply wp_det_later det_while
            have hldszj : Mem.loadv .Mint32 mj (fldPtr (m.nextblock + 6) Ptrofs.zero 16) =
                some (.Vint (Wrd.repr 32 (sz : Int))) := hheapj.ldsize
            have hszle : sz ≤ 2147483647 := by
              have h1 := hinvj.hsz
              have h2 := hinvj.hcap
              omega
            csp_simple
            csp_int
            apply wp_val_while (boolVal_ofBool _ _ _ _)
            · intro hgt
              have hszpos : 0 < sz := by
                have h := hgt
                simp only [decide_eq_true_eq] at h
                omega

              have houtOk : (PopVars.mk (HeapX.mk (m.nextblock + 6) Ptrofs.zero bk ok bv ov
                  ks vs sz) (m.nextblock + 9) Ptrofs.zero).outOk mj := by
                refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
                · refine hLj.validAccess_local (by rw [hdecls]; omega)
                    (unsigned_nonneg _) ?_ (by
                      show zdivides MemoryChunk.Mint32.align
                        (Ptrofs.unsigned Ptrofs.zero) = true
                      decide) .Writable
                  have h9 : (WP.decls fn_dijkstra)[9].2 = T0 := rfl
                  rw [h9, hsz_T0]
                  simp only [MemoryChunk.size]
                  omega
                · show Ptrofs.unsigned Ptrofs.zero + 4 ≤ Ptrofs.maxUnsigned + 1
                  rw [hmax]; decide
                · exact ⟨hLj.local_pos _, hLj.local_lt (by rw [hdecls]; omega)⟩
                · exact ⟨.inl (by bomega), .inl (by bomega)⟩
                · exact .inl (by bomega)
                · exact .inl (by bomega)
              csp_steps
              csp_call hpop
              refine ⟨⟨⟨m.nextblock + 6, Ptrofs.zero, bk, ok, bv, ov, ks, vs, sz⟩,
                  m.nextblock + 9, Ptrofs.zero⟩,
                ⟨rfl, hheapj, hinvj.hord, hszpos, houtOk⟩, ?_⟩
              rintro t₂ v₂ mp hpostp hup
              obtain ⟨rfl, hv2, hldout, kp, vp, hheapp, hklp, hvlp, hordp, hmemp, hmodp,
                hpgp⟩ := hpostp
              have hksP2 : (⟨⟨m.nextblock + 6, Ptrofs.zero, bk, ok, bv, ov, ks, vs, sz⟩,
                  m.nextblock + 9, Ptrofs.zero⟩ : PopVars).hx.ks.length = ks.length :=
                rfl
              have hvsP2 : (⟨⟨m.nextblock + 6, Ptrofs.zero, bk, ok, bv, ov, ks, vs, sz⟩,
                  m.nextblock + 9, Ptrofs.zero⟩ : PopVars).hx.vs.length = vs.length :=
                rfl
              have hfpp : ∀ i, i < (WP.decls fn_dijkstra).length → ∀ o,
                  PopVars.fp ⟨⟨m.nextblock + 6, Ptrofs.zero, bk, ok, bv, ov, ks, vs, sz⟩,
                      m.nextblock + 9, Ptrofs.zero⟩ (m.nextblock + i) o →
                  ([some (.Vptr bg og), some (.Vint (Wrd.repr 32 src)),
                    some (.Vptr bdi odi), some (.Vptr bdn odn), some (.Vptr bk ok),
                    some (.Vptr bv ov), none, some (.Vint (Wrd.repr 32 (G.n : Int))),
                    some (.Vint (Wrd.repr 32 ((G.n : Nat) : Int))), none, none] :
                    List (Option Val))[i]? = some none := by
                intro i _ o hfpo
                rcases hfpo with hfpo | hfpo
                · simp only [HeapX.fp, heapFP] at hfpo
                  rcases hfpo with ⟨hb, -, -⟩ | ⟨hb, -, -⟩ | ⟨hb, -, -⟩
                  · have : i = 6 := by bomega
                    subst this; rfl
                  · exact absurd hb (by bomega)
                  · exact absurd hb (by bomega)
                · have : i = 9 := by
                    have h1 : m.nextblock + i = m.nextblock + 9 := hfpo.1
                    bomega
                  subst this; rfl
              have h1a := loc_modifies_mem hLj hmodp.unchanged hpgp hfpp
              have hLq1 : Loc (globalenvC p) fn_dijkstra e m
                  (fun b o => (b = m.nextblock + 6 ∨
                    dijkFp_db ⟨bg, og, G, src, bo, oo, bd, od, bw, ow, bdi, odi, bdn,
                      odn, bk, ok, bv, ov⟩ b o) ∨
                    PopVars.fp ⟨⟨m.nextblock + 6, Ptrofs.zero, bk, ok, bv, ov, ks, vs,
                      sz⟩, m.nextblock + 9, Ptrofs.zero⟩ b o)
                  mp
                  [some (.Vptr bg og), some (.Vint (Wrd.repr 32 src)),
                    some (.Vptr bdi odi), some (.Vptr bdn odn), some (.Vptr bk ok),
                    some (.Vptr bv ov), none, some (.Vint (Wrd.repr 32 (G.n : Int))),
                    some (.Vint (Wrd.repr 32 ((G.n : Nat) : Int))),
                    some (.Vint (Wrd.repr 32 (vs.getD 0 0))), none] :=
                loc_cell (j := 9) h1a (by rw [hdecls]; omega)
                  (by unfold declChunk; rfl) (Mem.unchangedOn_refl _ _)
                  (fun b o _ => trivial) (fun o k p hp => hp) hldout
              refine wp_set_loc_at' (v := v₂) (v1 := v₂) rfl hLq1 (by omega)
                rfl rfl
                (by unfold declChunk; rfl) (by decide) ?_ ?_ rfl ?_
              · first
                  | exact ev_val _ _
                  | (have hI : WP.IsInt (ks.getD 0 0) := hheapj.keyA.ints 0 hszpos
                     have hSR : SR 32 (ks.getD 0 0) := by
                       have hI1 := hI.1
                       have hI2 := hI.2
                       constructor <;> simp only [Nat.reduceSub, Int.reducePow] <;> omega
                     rw [hv2]
                     simp only [Expr.typeof, semCast, classifyCast, castIntInt, signed_repr]
                     rfl)
              · first
                  | exact ev_val _ _
                  | (have hI : WP.IsInt (ks.getD 0 0) := hheapj.keyA.ints 0 hszpos
                     have hSR : SR 32 (ks.getD 0 0) := by
                       have hI1 := hI.1
                       have hI2 := hI.2
                       constructor <;> simp only [Nat.reduceSub, Int.reducePow] <;> omega
                     rw [hv2]
                     simp only [Expr.typeof, semCast, classifyCast, castIntInt, signed_repr]
                     rfl)
              intro mq hLq hsq
              have hpkq : PermsGe (fun _ _ => True) m mq := pk_store
                (hLj.pk_call hpkj hmodp.unchanged hpgp) hsq
              have hLq2 : Loc (globalenvC p) fn_dijkstra e m
                  (fun b z => b = m.nextblock + 6 ∨
                    dijkFp_db ⟨bg, og, G, src, bo, oo, bd, od, bw, ow, bdi, odi, bdn,
                      odn, bk, ok, bv, ov⟩ b z)
                  mq
                  [some (.Vptr bg og), some (.Vint (Wrd.repr 32 src)),
                    some (.Vptr bdi odi), some (.Vptr bdn odn), some (.Vptr bk ok),
                    some (.Vptr bv ov), none, some (.Vint (Wrd.repr 32 (G.n : Int))),
                    some (.Vint (Wrd.repr 32 ((G.n : Nat) : Int))),
                    some (.Vint (Wrd.repr 32 (vs.getD 0 0))),
                    some (.Vint (Wrd.repr 32 (ks.getD 0 0)))] := by
                have h2 : Loc (globalenvC p) fn_dijkstra e m
                    (fun b o => (b = m.nextblock + 6 ∨
                      dijkFp_db ⟨bg, og, G, src, bo, oo, bd, od, bw, ow, bdi, odi, bdn,
                        odn, bk, ok, bv, ov⟩ b o) ∨
                      PopVars.fp ⟨⟨m.nextblock + 6, Ptrofs.zero, bk, ok, bv, ov, ks, vs,
                        sz⟩, m.nextblock + 9, Ptrofs.zero⟩ b o)
                    mq
                    [some (.Vptr bg og), some (.Vint (Wrd.repr 32 src)),
                      some (.Vptr bdi odi), some (.Vptr bdn odn), some (.Vptr bk ok),
                      some (.Vptr bv ov), none, some (.Vint (Wrd.repr 32 (G.n : Int))),
                      some (.Vint (Wrd.repr 32 ((G.n : Nat) : Int))),
                      some (.Vint (Wrd.repr 32 (vs.getD 0 0))),
                      some (.Vint (Wrd.repr 32 (ks.getD 0 0)))] := by
                  rw [hv2] at hLq
                  exact hLq
                exact loc_mono_lt_db h2 (fun b z hb hz => by
                  rcases hz with hz | hz
                  · exact hz
                  · rcases hz with hz | hz
                    · simp only [HeapX.fp, heapFP] at hz
                      rcases hz with ⟨hb2, -, -⟩ | ⟨hb2, h1z, h2z⟩ | ⟨hb2, h1z, h2z⟩
                      · exact Or.inl hb2
                      · refine Or.inr ?_
                        rw [dijkFp_db_mk]
                        exact Or.inr (Or.inr (Or.inl ⟨hb2, h1z, by rw [hinvj.hcap] at h2z; exact h2z⟩))
                      · refine Or.inr ?_
                        rw [dijkFp_db_mk]
                        exact Or.inr (Or.inr (Or.inr ⟨hb2, h1z, by rw [hinvj.hcap] at h2z; exact h2z⟩))
                    · have hb2 : b = m.nextblock + 9 := hz.1
                      bomega)

              have hroot : InHeap ks vs sz (ks.getD 0 0) (vs.getD 0 0) :=
                ⟨0, hszpos, rfl, rfl⟩
              obtain ⟨hu0, hun, huwalk, hdsne, hdsle⟩ := hinvj.hC _ _ hroot
              have hutoNat : (vs.getD 0 0).toNat < dn.length := by
                rw [hinvj.hldn]
                have h1 : ((vs.getD 0 0).toNat : Int) < (G.n : Int) := by
                  rw [Int.toNat_of_nonneg hu0]; exact hun
                omega
              have huint : (vs.getD 0 0).toNat ≤ 2147483647 := by omega
              have hksP : (⟨m.nextblock + 6, Ptrofs.zero, bk, ok, bv, ov, ks, vs, sz⟩ :
                  HeapX).ks.length = ks.length := rfl
              have hvsP : (⟨m.nextblock + 6, Ptrofs.zero, bk, ok, bv, ov, ks, vs, sz⟩ :
                  HeapX).vs.length = vs.length := rfl
              have hdiq : ArrCap mq bdi (Ptrofs.unsigned odi) ds ds.length :=
                arrCap_store_other (arrCap_modifies hdij (Nat.le_refl _) hmodp
                  (by simp only [Mem.validBlock, decide_eq_true_eq]
                      exact Nat.lt_of_lt_of_le hbdi_lt
                        (Nat.le_trans (Nat.le_add_right _ _) hLj.next))
                  (fun z h1z h2z hf => by
                    rcases hf with hf | hf
                    · simp only [HeapX.fp, heapFP] at hf
                      rcases hf with ⟨hb, -, -⟩ | ⟨hb, h3, h4⟩ | ⟨hb, h3, h4⟩
                      · bomega
                      · have hz₂ : WP.locRange bk (Ptrofs.unsigned ok)
                            (Ptrofs.unsigned ok + (4 * ((G.m : Int) + 1))) bdi z := by
                          refine ⟨hb, h3, ?_⟩
                          have h4' := h4
                          rw [hinvj.hcap] at h4'
                          exact h4'
                        have hz₁ : WP.locRange bdi (Ptrofs.unsigned odi)
                            (Ptrofs.unsigned odi + (4 * (G.n : Int))) bdi z := by
                          refine ⟨rfl, h1z, ?_⟩
                          have h2' := h2z
                          rw [hinvj.hlds] at h2'
                          exact h2'
                        exact locRange_not_of_rangesDisjoint hblocks.di_k hz₂ hz₁
                      · have hz₂ : WP.locRange bv (Ptrofs.unsigned ov)
                            (Ptrofs.unsigned ov + (4 * ((G.m : Int) + 1))) bdi z := by
                          refine ⟨hb, h3, ?_⟩
                          have h4' := h4
                          rw [hinvj.hcap] at h4'
                          exact h4'
                        have hz₁ : WP.locRange bdi (Ptrofs.unsigned odi)
                            (Ptrofs.unsigned odi + (4 * (G.n : Int))) bdi z := by
                          refine ⟨rfl, h1z, ?_⟩
                          have h2' := h2z
                          rw [hinvj.hlds] at h2'
                          exact h2'
                        exact locRange_not_of_rangesDisjoint hblocks.di_v hz₂ hz₁
                    · have hb2 : bdi = m.nextblock + 9 := hf.1
                      bomega)) hsq (hLq2.local_pos _) (fun i _ => .inl (by bomega))
              have hdnq : ArrCap mq bdn (Ptrofs.unsigned odn) dn dn.length :=
                arrCap_store_other (arrCap_modifies hdnj (Nat.le_refl _) hmodp
                  (by simp only [Mem.validBlock, decide_eq_true_eq]
                      exact Nat.lt_of_lt_of_le hbdn_lt
                        (Nat.le_trans (Nat.le_add_right _ _) hLj.next))
                  (fun z h1z h2z hf => by
                    rcases hf with hf | hf
                    · simp only [HeapX.fp, heapFP] at hf
                      rcases hf with ⟨hb, -, -⟩ | ⟨hb, h3, h4⟩ | ⟨hb, h3, h4⟩
                      · bomega
                      · have hz₂ : WP.locRange bk (Ptrofs.unsigned ok)
                            (Ptrofs.unsigned ok + (4 * ((G.m : Int) + 1))) bdn z := by
                          refine ⟨hb, h3, ?_⟩
                          have h4' := h4
                          rw [hinvj.hcap] at h4'
                          exact h4'
                        have hz₁ : WP.locRange bdn (Ptrofs.unsigned odn)
                            (Ptrofs.unsigned odn + (4 * (G.n : Int))) bdn z := by
                          refine ⟨rfl, h1z, ?_⟩
                          have h2' := h2z
                          rw [hinvj.hldn] at h2'
                          exact h2'
                        exact locRange_not_of_rangesDisjoint hblocks.dn_k hz₂ hz₁
                      · have hz₂ : WP.locRange bv (Ptrofs.unsigned ov)
                            (Ptrofs.unsigned ov + (4 * ((G.m : Int) + 1))) bdn z := by
                          refine ⟨hb, h3, ?_⟩
                          have h4' := h4
                          rw [hinvj.hcap] at h4'
                          exact h4'
                        have hz₁ : WP.locRange bdn (Ptrofs.unsigned odn)
                            (Ptrofs.unsigned odn + (4 * (G.n : Int))) bdn z := by
                          refine ⟨rfl, h1z, ?_⟩
                          have h2' := h2z
                          rw [hinvj.hldn] at h2'
                          exact h2'
                        exact locRange_not_of_rangesDisjoint hblocks.dn_v hz₂ hz₁
                    · have hb2 : bdn = m.nextblock + 9 := hf.1
                      bomega)) hsq (hLq2.local_pos _) (fun i _ => .inl (by bomega))
              have hgraphq : WGraphAt mq bg og G bo oo bd od bw ow := by
                have hnot : ∀ {b₁ : Block} {o₁ : Int} {n₁ : Nat},
                    b₁ < m.nextblock →
                    RangesDisjoint b₁ o₁ n₁ bk (Ptrofs.unsigned ok) (4 * (G.m + 1)) →
                    RangesDisjoint b₁ o₁ n₁ bv (Ptrofs.unsigned ov) (4 * (G.m + 1)) →
                    ∀ z, o₁ ≤ z → z < o₁ + n₁ →
                      ¬ PopVars.fp ⟨⟨m.nextblock + 6, Ptrofs.zero, bk, ok, bv, ov, ks,
                        vs, sz⟩, m.nextblock + 9, Ptrofs.zero⟩ b₁ z := by
                  intro b₁ o₁ n₁ hb₁ hd₃ hd₄ z h1 h2 hPz
                  rcases hPz with hPz | hPz
                  · simp only [HeapX.fp, heapFP] at hPz
                    rcases hPz with hc | hc | hc
                    · have : b₁ = m.nextblock + 6 := hc.1
                      bomega
                    · refine rangesDisjoint_locRange hd₃ ⟨rfl, h1, h2⟩ ⟨hc.1, hc.2.1, ?_⟩
                      have h2 := hc.2.2
                      rw [hinvj.hcap] at h2
                      exact h2
                    · refine rangesDisjoint_locRange hd₄ ⟨rfl, h1, h2⟩ ⟨hc.1, hc.2.1, ?_⟩
                      have h2 := hc.2.2
                      rw [hinvj.hcap] at h2
                      exact h2
                  · have : b₁ = m.nextblock + 9 := hPz.1
                    bomega
                have hg1 : WGraphAt mp bg og G bo oo bd od bw ow := by
                  refine wgraphAt_modifies hgj hmodp ?_ ?_ ?_ ?_ ?_
                  · exact hnot hbg_lt hblocks.g_k.1 hblocks.g_v.1
                  · exact hnot hbg_lt hblocks.g_k.2 hblocks.g_v.2
                  · rw [hgj.g.offLen]
                    exact hnot hbo_lt hblocks.o_k hblocks.o_v
                  · rw [hgj.g.dstLen]
                    exact hnot hbd_lt hblocks.d_k hblocks.d_v
                  · rw [hgj.wtLen]
                    exact hnot hbw_lt hblocks.w_k hblocks.w_v
                exact wgraphAt_modifies hg1
                  (⟨storeUnchangedOn (hLq2.local_pos _) hsq (fun o _ _ hne => hne rfl)⟩ :
                    WP.Modifies (fun b _ => b = m.nextblock + 10) mp mq)
                  (fun _ _ _ hne => by bomega) (fun _ _ _ hne => by bomega)
                  (fun _ _ _ hne => by bomega) (fun _ _ _ hne => by bomega)
                  (fun _ _ _ hne => by bomega)
              have hheapq : HeapAt mq (m.nextblock + 6) Ptrofs.zero bk ok bv ov kp vp
                  (sz - 1) :=
                heapAt_store_other_db (n := 1) (o₂ := 0) hheapp hsq (hLq2.local_pos _)
                  (.inl (by bomega))
                  (Or.inl (by bomega)) (Or.inl (by bomega))
                  (by omega) (by omega)

              have huG : (vs.getD 0 0).toNat < G.n := by
                have h1 : ((vs.getD 0 0).toNat : Int) < (G.n : Int) := by
                  rw [Int.toNat_of_nonneg hu0]; exact hun
                omega
              have hld_u : Mem.loadv .Mint32 mq (.Vptr bdn (Ptrofs.add odn
                  (Ptrofs.mul (Ptrofs.repr
                    (sizeof (AnyClient.Ctx.ofClient S hS p hp).ge.genvCenv T0))
                    (ptrofsOfInt .Signed (Wrd.repr 32 (vs.getD 0 0)))))) =
                  some (.Vint (Wrd.repr 32 (cell dn (vs.getD 0 0)))) := by
                have hI : ((vs.getD 0 0).toNat : Int) = vs.getD 0 0 :=
                  Int.toNat_of_nonneg hu0
                have hidx := idx_unsigned_sz_dj (ce := (globalenvC p).genvCenv) odn
                  huG huint hsz_T0 hdone_b.bnd
                rw [← hI, hge_p]
                show Mem.load .Mint32 mq bdn (Ptrofs.unsigned (Ptrofs.add odn
                    (Ptrofs.mul (Ptrofs.repr (sizeof (globalenvC p).genvCenv T0))
                      (ptrofsOfInt .Signed
                        (Wrd.repr 32 ((vs.getD 0 0).toNat : Int)))))) =
                    some (.Vint (Wrd.repr 32 (cell dn (vs.getD 0 0))))
                rw [hidx]
                have hcc : cell dn (vs.getD 0 0) = dn.getD (vs.getD 0 0).toNat 0 := rfl
                rw [hcc]
                exact hdnq.load _ (by
                  have h2 := hutoNat
                  have hldn := hinvj.hldn
                  omega)
              have hIu : WP.IsInt (cell dn (vs.getD 0 0)) := by
                have hcc : cell dn (vs.getD 0 0) = dn.getD (vs.getD 0 0).toNat 0 := rfl
                rw [hcc]
                exact hdnq.ints _ (by
                  have h2 := hutoNat
                  have hldn := hinvj.hldn
                  omega)
              have hSRu : SR 32 (cell dn (vs.getD 0 0)) := by
                have hI1 := hIu.1
                have hI2 := hIu.2
                constructor <;> simp only [Nat.reduceSub, Int.reducePow] <;> omega
              csp_steps
              csp_simple
              csp_int
              apply wp_val_if (boolVal_ofBool _ _ _ _)
              · intro heq0
                have hcell0 : cell dn (vs.getD 0 0) = 0 := by
                  have h := heq0
                  simp only [decide_eq_true_eq] at h
                  omega

                csp_steps
                csp_store
                · have hI : ((vs.getD 0 0).toNat : Int) = vs.getD 0 0 :=
                    Int.toNat_of_nonneg hu0
                  rw [← hI, hge_p, idx_unsigned_sz_dj odn huG huint hsz_T0
                    hdone_b.bnd]
                  exact hdnq.writable _ hutoNat
                · intro mr hsr
                  have hI : ((vs.getD 0 0).toNat : Int) = vs.getD 0 0 :=
                    Int.toNat_of_nonneg hu0
                  rw [← hI, hge_p, idx_unsigned_sz_dj odn huG huint hsz_T0
                    hdone_b.bnd] at hsr
                  have hdnr : ArrCap mr bdn (Ptrofs.unsigned odn)
                      (dn.set (vs.getD 0 0).toNat 1) (dn.set (vs.getD 0 0).toNat 1).length := by
                    have h1 := arrCap_store hdnq hutoNat (by constructor <;> omega)
                      hbdn1 hsr
                    have hℓ : (dn.set (vs.getD 0 0).toNat 1).length = dn.length :=
                      List.length_set
                    rw [hℓ]
                    exact h1
                  have hmodr : WP.Modifies (fun b z => b = bdn ∧
                      Ptrofs.unsigned odn + 4 * ((vs.getD 0 0).toNat : Int) ≤ z ∧
                      z < Ptrofs.unsigned odn + 4 * ((vs.getD 0 0).toNat : Int) + 4)
                      mq mr :=
                    ⟨storeUnchangedOn hbdn1 hsr (fun o h1 h2 hP => hP ⟨rfl, h1, h2⟩)⟩
                  have hdir : ArrCap mr bdi (Ptrofs.unsigned odi) ds ds.length :=
                    arrCap_store_other_range hdiq (Nat.le_refl _) hsr hbdn1
                      (by
                        have hlds := hinvj.hlds
                        have hldn := hinvj.hldn
                        show RangesDisjoint bdi (Ptrofs.unsigned odi)
                            (4 * ds.length) bdn (Ptrofs.unsigned odn)
                            (4 * dn.length)
                        rw [hlds, hldn]
                        exact hblocks.di_dn)
                      (by omega) (by
                        have h2 := hutoNat
                        have hldn := hinvj.hldn
                        simp only [MemoryChunk.size]
                        omega)
                  have hheapr : HeapAt mr (m.nextblock + 6) Ptrofs.zero bk ok bv ov kp
                      vp (sz - 1) :=
                    heapAt_store_other_db (n := G.n) (o₂ := Ptrofs.unsigned odn)
                      hheapq hsr hbdn1
                      (.inl (by bomega))
                      (by have hcap : kp.length = G.m + 1 := by
                            rw [hklp]; exact hinvj.hcap
                          rw [hcap]; exact hblocks.dn_k)
                      (by have hcap : kp.length = G.m + 1 := by
                            rw [hklp]; exact hinvj.hcap
                          have hlen : vp.length = kp.length := hheapp.lenv
                          rw [hlen, hcap]; exact hblocks.dn_v)
                      (by omega) (by
                        have h2 := hutoNat
                        have hldn := hinvj.hldn
                        omega)
                  have hgraphr : WGraphAt mr bg og G bo oo bd od bw ow :=
                    wgraphAt_step_db (x := ⟨bg, og, G, src, bo, oo, bd, od, bw, ow, bdi,
                      odi, bdn, odn, bk, ok, bv, ov⟩) hblocks hgraphq hmodr
                      (fun b z hz => by
                        have hbz : b = bdn := hz.1
                        subst hbz
                        have h₁ : Ptrofs.unsigned odn ≤ z := by omega
                        have h₂ : z < Ptrofs.unsigned odn + 4 * G.n := by
                          have h3 := hz.2.2
                          have h4 := hutoNat
                          have hldn := hinvj.hldn
                          omega
                        rw [dijkFp_db_mk]
                        exact Or.inr (Or.inl ⟨rfl, h₁, h₂⟩))
                  have hLr : Loc (globalenvC p) fn_dijkstra e m
                      (fun b z => b = m.nextblock + 6 ∨
                        dijkFp_db ⟨bg, og, G, src, bo, oo, bd, od, bw, ow, bdi, odi,
                          bdn, odn, bk, ok, bv, ov⟩ b z)
                      mr
                      [some (.Vptr bg og), some (.Vint (Wrd.repr 32 src)),
                        some (.Vptr bdi odi), some (.Vptr bdn odn), some (.Vptr bk ok),
                        some (.Vptr bv ov), none, some (.Vint (Wrd.repr 32 (G.n : Int))),
                        some (.Vint (Wrd.repr 32 ((G.n : Nat) : Int))),
                        some (.Vint (Wrd.repr 32 (vs.getD 0 0))),
                        some (.Vint (Wrd.repr 32 (ks.getD 0 0)))] := by
                    have h1 := loc_store_caller hLq2 hsr hbdn1 hbdn_lt
                    refine h1.mono (fun b z hz => ?_)
                    rcases hz with hz | ⟨rfl, h1, h2⟩
                    · exact hz
                    · refine Or.inr ?_
                      have h1' : Ptrofs.unsigned odn ≤ z := by omega
                      have h2' : z < Ptrofs.unsigned odn + 4 * G.n := by
                        simp only [MemoryChunk.size] at h2
                        have h4 := hutoNat
                        have hldn := hinvj.hldn
                        omega
                      rw [dijkFp_db_mk]
                      exact Or.inr (Or.inl ⟨rfl, h1', h2'⟩)
                  have hpkr : PermsGe (fun _ _ => True) m mr := pk_store hpkq hsr

                  obtain ⟨hu0', hun', hdeq, hdwalk, hdmin⟩ :=
                    popped_shortest_db hGok hinvj hszpos rfl rfl hcell0
                  have hdnn : 0 ≤ ks.getD 0 0 := walk_nonneg hGok hdwalk
                  have hcapx : sz - 1 + degOf G (vs.getD 0 0) ≤ kp.length := by
                    have hF := hinvj.hF
                    have hdm := degSum_le_m hGok dn
                    have hdeg : degSum G (dn.set (vs.getD 0 0).toNat 1) =
                        degSum G dn + degOf G (vs.getD 0 0) :=
                      degSum_set_done hu0' hun' (by
                        rw [hinvj.hldn]
                        have h1 : ((vs.getD 0 0).toNat : Int) < (G.n : Int) := by
                          rw [Int.toNat_of_nonneg hu0']; exact hun'
                        omega) hcell0
                    have hdm2 := degSum_le_m hGok (dn.set (vs.getD 0 0).toNat 1)
                    rw [hdeg] at hdm2
                    have hcap := hinvj.hcap
                    omega
                  have hpre_r : relaxSpec.Pre mr
                      [.Vptr bg og, .Vptr bdi odi, .Vptr (m.nextblock + 6) Ptrofs.zero,
                        .Vint (Wrd.repr 32 (vs.getD 0 0)),
                        .Vint (Wrd.repr 32 (ks.getD 0 0))]
                      ⟨⟨bg, og, G, bo, oo, bd, od, bw, ow⟩, src, bdi, odi, ds,
                        ⟨m.nextblock + 6, Ptrofs.zero, bk, ok, bv, ov, kp, vp, sz - 1⟩,
                        vs.getD 0 0, ks.getD 0 0⟩ := by
                    refine ⟨rfl, hgraphr, hGok, arrayAt_of_arrCap_full hdir,
                      hinvj.hlds, hdist_b.bnd, ⟨hbdi1, ?_⟩, hheapr, hordp, hcapx, hu0',
                      hun', ?_, hdnn, relax_overflow_db hNO hdwalk hdmin, ?_, ?_, ?_⟩
                    · have h1 : Mem.validBlock mr bdi = true :=
                        validBlock_modifies hmodr (by
                          rw [Mem.validBlock_store hsq]
                          exact validBlock_modifies hmodp (by
                            simp only [Mem.validBlock, decide_eq_true_eq]
                            exact Nat.lt_of_lt_of_le hbdi_lt
                              (Nat.le_trans (Nat.le_add_right _ _) hLj.next)))
                      simpa only [Mem.validBlock, decide_eq_true_eq] using h1
                    · have h2 : ks.getD 0 0 = cell ds (vs.getD 0 0) := hdeq
                      have h3 := hdiq.ints (vs.getD 0 0).toNat (by
                        have h4 := hutoNat
                        have hlds := hinvj.hlds
                        omega)
                      have hcc : cell ds (vs.getD 0 0) =
                          ds.getD (vs.getD 0 0).toNat 0 := rfl
                      rw [h2, hcc]
                      exact h3
                    · exact djRanges_disjArr_di _ hpreC
                    · refine ⟨⟨.inl (by bomega), .inl (by bomega)⟩,
                        .inl (by bomega), .inl (by bomega), .inl (by bomega),
                        ?_, ?_⟩
                      · have hcap : kp.length = G.m + 1 := by
                          rw [hklp]; exact hinvj.hcap
                        rw [hcap]
                        exact djRanges_disjArr_k _ hpreC
                      · have hcap : kp.length = G.m + 1 := by
                          rw [hklp]; exact hinvj.hcap
                        have hlen : vp.length = kp.length := hheapp.lenv
                        rw [hlen, hcap]
                        exact djRanges_disjArr_v _ hpreC
                    · refine ⟨⟨.inl (by bomega), .inl (by bomega)⟩, ?_, ?_⟩
                      · have hcap : kp.length = G.m + 1 := by
                          rw [hklp]; exact hinvj.hcap
                        rw [hcap]
                        exact hblocks.di_k
                      · have hcap : kp.length = G.m + 1 := by
                          rw [hklp]; exact hinvj.hcap
                        have hlen : vp.length = kp.length := hheapp.lenv
                        rw [hlen, hcap]
                        exact hblocks.di_v
                  csp_steps
                  csp_call hrelax
                  refine ⟨⟨⟨bg, og, G, bo, oo, bd, od, bw, ow⟩, src, bdi, odi, ds,
                      ⟨m.nextblock + 6, Ptrofs.zero, bk, ok, bv, ov, kp, vp, sz - 1⟩,
                      vs.getD 0 0, ks.getD 0 0⟩, hpre_r, ?_⟩
                  rintro t₃ v₃ ms hposts hus
                  obtain ⟨rfl, rfl, hgs, hdis, k2, v2s, sz2, hheaps, hkls, hvls, hords,
                    hszlo, hszhi, hmemlo, hmemhi, hchg, hmods, hpgs⟩ := hposts
                  have hfpr : ∀ i, i < (WP.decls fn_dijkstra).length → ∀ o,
                      RelaxVars.fp ⟨⟨bg, og, G, bo, oo, bd, od, bw, ow⟩, src, bdi, odi,
                          ds, ⟨m.nextblock + 6, Ptrofs.zero, bk, ok, bv, ov, kp, vp,
                            sz - 1⟩, vs.getD 0 0, ks.getD 0 0⟩ (m.nextblock + i) o →
                      ([some (.Vptr bg og), some (.Vint (Wrd.repr 32 src)),
                        some (.Vptr bdi odi), some (.Vptr bdn odn), some (.Vptr bk ok),
                        some (.Vptr bv ov), none,
                        some (.Vint (Wrd.repr 32 (G.n : Int))),
                        some (.Vint (Wrd.repr 32 ((G.n : Nat) : Int))),
                        some (.Vint (Wrd.repr 32 (vs.getD 0 0))),
                        some (.Vint (Wrd.repr 32 (ks.getD 0 0)))] :
                        List (Option Val))[i]? = some none := by
                    intro i _ o hfpo
                    rcases hfpo with ⟨hb, -, -⟩ | hfpo
                    · bomega
                    · simp only [HeapX.fp, heapFP] at hfpo
                      rcases hfpo with ⟨hb, -, -⟩ | ⟨hb, -, -⟩ | ⟨hb, -, -⟩
                      · have : i = 6 := by bomega
                        subst this; rfl
                      · exact absurd hb (by bomega)
                      · exact absurd hb (by bomega)
                  have hLs : Loc (globalenvC p) fn_dijkstra e m
                      (fun b z => b = m.nextblock + 6 ∨
                        dijkFp_db ⟨bg, og, G, src, bo, oo, bd, od, bw, ow, bdi, odi,
                          bdn, odn, bk, ok, bv, ov⟩ b z)
                      ms
                      [some (.Vptr bg og), some (.Vint (Wrd.repr 32 src)),
                        some (.Vptr bdi odi), some (.Vptr bdn odn), some (.Vptr bk ok),
                        some (.Vptr bv ov), none,
                        some (.Vint (Wrd.repr 32 (G.n : Int))),
                        some (.Vint (Wrd.repr 32 ((G.n : Nat) : Int))),
                        some (.Vint (Wrd.repr 32 (vs.getD 0 0))),
                        some (.Vint (Wrd.repr 32 (ks.getD 0 0)))] := by
                    have h1 := loc_modifies_mem hLr hmods.unchanged hpgs hfpr
                    refine h1.mono (fun b z hz => ?_)
                    rcases hz with hz | hz
                    · exact hz
                    · rcases hz with ⟨hb, h1z, h2z⟩ | hz
                      · refine Or.inr ?_
                        rw [dijkFp_db_mk]
                        exact Or.inl ⟨hb, h1z, h2z⟩
                      · simp only [HeapX.fp, heapFP] at hz
                        rcases hz with ⟨hb, -, -⟩ | ⟨hb, h1z, h2z⟩ | ⟨hb, h1z, h2z⟩
                        · exact Or.inl hb
                        · refine Or.inr ?_
                          rw [dijkFp_db_mk]
                          exact Or.inr (Or.inr (Or.inl ⟨hb, h1z, by
                            have h2 := h2z
                            have hcap : kp.length = G.m + 1 := by
                              rw [hklp]; exact hinvj.hcap
                            omega⟩))
                        · refine Or.inr ?_
                          rw [dijkFp_db_mk]
                          exact Or.inr (Or.inr (Or.inr ⟨hb, h1z, by
                            have h2 := h2z
                            have hcap : kp.length = G.m + 1 := by
                              rw [hklp]; exact hinvj.hcap
                            omega⟩))
                  have hpks : PermsGe (fun _ _ => True) m ms :=
                    hLr.pk_call hpkr hmods.unchanged hpgs
                  have hdns : ArrCap ms bdn (Ptrofs.unsigned odn)
                      (dn.set (vs.getD 0 0).toNat 1)
                      (dn.set (vs.getD 0 0).toNat 1).length :=
                    arrCap_modifies hdnr (Nat.le_refl _) hmods
                      (by rw [Mem.validBlock_store hsr]
                          rw [Mem.validBlock_store hsq]
                          exact validBlock_modifies hmodp (by
                            simp only [Mem.validBlock, decide_eq_true_eq]
                            exact Nat.lt_of_lt_of_le hbdn_lt
                              (Nat.le_trans (Nat.le_add_right _ _) hLj.next)))
                      (fun z h1z h2z hf => by
                        rcases hf with ⟨hb, h3, h4⟩ | hf
                        · have hz₂ : WP.locRange bdi (Ptrofs.unsigned odi)
                              (Ptrofs.unsigned odi + (4 * (G.n : Int))) bdn z :=
                            ⟨hb, h3, h4⟩
                          have hz₁ : WP.locRange bdn (Ptrofs.unsigned odn)
                              (Ptrofs.unsigned odn + (4 * (G.n : Int))) bdn z := by
                            refine ⟨rfl, h1z, ?_⟩
                            have h2' := h2z
                            have hℓ : (dn.set (vs.getD 0 0).toNat 1).length = G.n := by
                              rw [List.length_set]; exact hinvj.hldn
                            rw [hℓ] at h2'
                            exact h2'
                          exact locRange_not_of_rangesDisjoint hblocks.di_dn hz₁ hz₂
                        · simp only [HeapX.fp, heapFP] at hf
                          rcases hf with ⟨hb, -, -⟩ | ⟨hb, h3, h4⟩ | ⟨hb, h3, h4⟩
                          · bomega
                          · have hz₂ : WP.locRange bk (Ptrofs.unsigned ok)
                                (Ptrofs.unsigned ok + (4 * ((G.m : Int) + 1)))
                                bdn z := by
                              refine ⟨hb, h3, ?_⟩
                              have h4' := h4
                              have hcap : kp.length = G.m + 1 := by
                                rw [hklp]; exact hinvj.hcap
                              omega
                            have hz₁ : WP.locRange bdn (Ptrofs.unsigned odn)
                                (Ptrofs.unsigned odn + (4 * (G.n : Int))) bdn z := by
                              refine ⟨rfl, h1z, ?_⟩
                              have h2' := h2z
                              have hℓ : (dn.set (vs.getD 0 0).toNat 1).length = G.n := by
                                rw [List.length_set]; exact hinvj.hldn
                              omega
                            exact locRange_not_of_rangesDisjoint hblocks.dn_k hz₂ hz₁
                          · have hz₂ : WP.locRange bv (Ptrofs.unsigned ov)
                                (Ptrofs.unsigned ov + (4 * ((G.m : Int) + 1)))
                                bdn z := by
                              refine ⟨hb, h3, ?_⟩
                              have h4' := h4
                              have hlen : vp.length = kp.length := hheapp.lenv
                              have hcap : kp.length = G.m + 1 := by
                                rw [hklp]; exact hinvj.hcap
                              omega
                            have hz₁ : WP.locRange bdn (Ptrofs.unsigned odn)
                                (Ptrofs.unsigned odn + (4 * (G.n : Int))) bdn z := by
                              refine ⟨rfl, h1z, ?_⟩
                              have h2' := h2z
                              have hℓ : (dn.set (vs.getD 0 0).toNat 1).length = G.n := by
                                rw [List.length_set]; exact hinvj.hldn
                              omega
                            exact locRange_not_of_rangesDisjoint hblocks.dn_v hz₂ hz₁)
                  have hinvs : DijkInv G src (relaxL G ds (vs.getD 0 0) (ks.getD 0 0))
                      (dn.set (vs.getD 0 0).toNat 1) k2 v2s sz2 :=
                    inv_step_relax_db hGok hinvj hszpos rfl rfl hklp hvlp hmemp hcell0
                      hkls hvls hords hszlo hszhi hmemlo hmemhi hchg
                  have hLs' : Loc (globalenvC p) fn_dijkstra e m
                      (fun b z => b = m.nextblock + 6 ∨
                        dijkFp_db ⟨bg, og, G, src, bo, oo, bd, od, bw, ow, bdi, odi,
                          bdn, odn, bk, ok, bv, ov⟩ b z)
                      ms
                      [some (.Vptr bg og), some (.Vint (Wrd.repr 32 src)),
                        some (.Vptr bdi odi), some (.Vptr bdn odn), some (.Vptr bk ok),
                        some (.Vptr bv ov), none,
                        some (.Vint (Wrd.repr 32 (G.n : Int))),
                        some (.Vint (Wrd.repr 32 ((G.n : Nat) : Int))), none, none] := by
                    have h1 := hLs.forget 9
                    have h2 := h1.forget 10
                    exact h2
                  csp_steps
                  refine ih E0 ms ⟨rfl, relaxL G ds (vs.getD 0 0) (ks.getD 0 0),
                    dn.set (vs.getD 0 0).toNat 1, k2, v2s, sz2, hLs', hgs,
                    arrCap_of_arrayAt hdis, hdns, hheaps, hinvs, hpks⟩
              · intro hne0
                have hcellne : cell dn (vs.getD 0 0) ≠ 0 := by
                  have h := hne0
                  simp only [decide_eq_false_iff_not] at h
                  omega
                have hinvq : DijkInv G src ds dn kp vp (sz - 1) :=
                  inv_step_pop_db hGok hinvj hszpos hklp hvlp hordp hmemp hcellne
                have hLq3 : Loc (globalenvC p) fn_dijkstra e m
                    (fun b z => b = m.nextblock + 6 ∨
                      dijkFp_db ⟨bg, og, G, src, bo, oo, bd, od, bw, ow, bdi, odi, bdn,
                        odn, bk, ok, bv, ov⟩ b z)
                    mq
                    [some (.Vptr bg og), some (.Vint (Wrd.repr 32 src)),
                      some (.Vptr bdi odi), some (.Vptr bdn odn), some (.Vptr bk ok),
                      some (.Vptr bv ov), none, some (.Vint (Wrd.repr 32 (G.n : Int))),
                      some (.Vint (Wrd.repr 32 ((G.n : Nat) : Int))), none, none] :=
                  (hLq2.forget 9).forget 10
                csp_steps
                csp_steps
                refine ih E0 mq ⟨rfl, ds, dn, kp, vp, sz - 1, hLq3, hgraphq, hdiq,
                  hdnq, hheapq, hinvq, hpkq⟩
            · intro hle2
              have hsz0 : sz = 0 := by
                have h : ¬ (0 : Int) < (sz : Int) := by
                  have h2 := hle2
                  simp only [decide_eq_false_iff_not] at h2
                  exact h2
                omega
              subst hsz0
              have hpost : DijkPost G src ds := inv_exit_db hGok hinvj
              csp_steps
              apply wp_skip_ret_loc hLj
              intro m' hu' hu''
              have hdis' : WP.ArrayAt m' bdi (Ptrofs.unsigned odi) ds := by
                have h1 := arrayAt_of_arrCap_full hdij
                refine ⟨h1.ints, fun i hi => ?_, fun i hi => ?_⟩
                · exact Mem.load_unchangedOn hu''
                    (by simp only [Mem.validBlock, decide_eq_true_eq]
                        exact Nat.lt_of_lt_of_le hbdi_lt
                          (Nat.le_trans (Nat.le_add_right _ _) hLj.next))
                    (fun x _ _ => hbdi_lt) (h1.load i hi)
                · have hw := h1.writable i hi
                  simp only [Mem.validAccess, Bool.and_eq_true] at hw ⊢
                  refine ⟨?_, hw.2⟩
                  rw [← Mem.rangePerm_unchangedOn hu''
                    (by simp only [Mem.validBlock, decide_eq_true_eq]
                        exact Nat.lt_of_lt_of_le hbdi_lt
                          (Nat.le_trans (Nat.le_add_right _ _) hLj.next))
                    _ _ .Cur _ (fun x _ _ => hbdi_lt)]
                  exact hw.1
              refine ⟨⟨rfl, rfl, ⟨ds, hdis', hinvj.hlds, hpost⟩, ?_⟩, ?_⟩
              · refine ⟨Mem.unchangedOn_mono hu' (fun b o hQ hv hW1 => ?_)⟩
                rcases hW1 with hb | hb
                · subst hb
                  simp only [Mem.validBlock, decide_eq_true_eq] at hv
                  bomega
                · rw [dijkFp_db_mk] at hb
                  exact hQ hb
              · exact hLj.pk_ret hpkj hu''

end CDDijk
end Pilot
end CsemDirect
end SafeCompCert
