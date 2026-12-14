import SafeCompCert.CsemDirect.Pilot.CDDijkMem
import SafeCompCert.CsemDirect.CDStmt.Graphs.Dijk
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
open WP

set_option maxRecDepth 100000

theorem unsigned_zero_mn : Ptrofs.unsigned Ptrofs.zero = 0 := rfl

theorem wbuf_of_arrayAt_mn {m : Mem} {b : Block} {o : Ptrofs} {l : List Int} {n : Nat}
    (h : WP.ArrayAt m b (Ptrofs.unsigned o) l) (hn : n ≤ l.length)
    (hbnd : Ptrofs.unsigned o + 4 * n ≤ Ptrofs.maxUnsigned + 1)
    (hvb : ValidBlk m b) : WBuf m b o n :=
  ⟨fun i hi => h.writable i (by omega), hbnd, hvb⟩

def mainFp_mn : Mem.LocPred := fun b z =>
  WP.locRange dist0_blk (Ptrofs.unsigned Ptrofs.zero)
      (Ptrofs.unsigned Ptrofs.zero + 4 * 5) b z ∨
    WP.locRange done0_blk (Ptrofs.unsigned Ptrofs.zero)
      (Ptrofs.unsigned Ptrofs.zero + 4 * 5) b z ∨
    WP.locRange hkey0_blk (Ptrofs.unsigned Ptrofs.zero)
      (Ptrofs.unsigned Ptrofs.zero + 4 * 7) b z ∨
    WP.locRange hvert0_blk (Ptrofs.unsigned Ptrofs.zero)
      (Ptrofs.unsigned Ptrofs.zero + 4 * 7) b z

theorem dijG_ok_mn : DGraphOk SafeCompCert.CDStmt.Graphs.dijG 0 := by
  refine ⟨by decide, by decide, rfl, ?_, rfl, ?_⟩
  · intro u hu0 hu5
    have hn : SafeCompCert.CDStmt.Graphs.dijG.n = 5 := rfl
    have hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by omega
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro e he0 he6
    have hm : SafeCompCert.CDStmt.Graphs.dijG.m = 6 := rfl
    have he : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 := by omega
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩

theorem mainPre_init {m0 : Mem} (hm : Genv.initMem p.toProgram = some m0) :
    mainSpec.Pre m0 [] () :=
  ⟨rfl, initMem_off0 hm, initMem_dst0 hm, initMem_wt0 hm,
    initMem_dist0 hm, initMem_done0 hm, initMem_hkey0 hm, initMem_hvert0 hm⟩

theorem main_body_mn (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hdijk : Transport.SpecOK S p fdC_dijkstra (dijkstraSpecI.full ge fdC_dijkstra)) :
    ∀ m args x, mainSpec.Pre m args x → Flat ge fdC_main m args → ∀ n,
      Wp (ctx S hS) (mainSpec.Post x args m) n E0
        (.Callstate fdC_main args .Kstop m) := by
  rintro m args ⟨⟩ hpre hflat n
  obtain ⟨rfl, hoff, hdst, hwt, hdi, hdn, hk, hv⟩ := hpre
  have hmax : Ptrofs.maxUnsigned = 18446744073709551615 := by decide
  have hszT0 : sizeof ge.genvCenv T0 = 4 := by decide
  have hlt_off : off0_blk < m.nextblock := WP.ArrayRO.lt_next hflat.1 hoff (by decide)
  have hlt_dst : dst0_blk < m.nextblock := WP.ArrayRO.lt_next hflat.1 hdst (by decide)
  have hlt_wt : wt0_blk < m.nextblock := WP.ArrayRO.lt_next hflat.1 hwt (by decide)
  have hlt_di : dist0_blk < m.nextblock := WP.ArrayAt.lt_next hflat.1 hdi (by decide)
  have hlt_dn : done0_blk < m.nextblock := WP.ArrayAt.lt_next hflat.1 hdn (by decide)
  have hlt_k : hkey0_blk < m.nextblock := WP.ArrayAt.lt_next hflat.1 hk (by decide)
  have hlt_v : hvert0_blk < m.nextblock := WP.ArrayAt.lt_next hflat.1 hv (by decide)
  unfold fdC_main
  refine wp_entry_locA (f := fn_main) entry_main rfl hflat.1 fun e m₂ hL _hU => ?_

  have hoff₂ : WP.ArrayRO m₂ off0_blk 0 off00 := arrayRO_loc hL hoff (fun _ _ _ h => h)
  have hdst₂ : WP.ArrayRO m₂ dst0_blk 0 dst00 := arrayRO_loc hL hdst (fun _ _ _ h => h)
  have hwt₂ : WP.ArrayRO m₂ wt0_blk 0 wt00 := arrayRO_loc hL hwt (fun _ _ _ h => h)
  have hdi₂ : WP.ArrayAt m₂ dist0_blk 0 dist00 := arrayAt_loc hL hdi (fun _ _ _ h => h)
  have hdn₂ : WP.ArrayAt m₂ done0_blk 0 done00 := arrayAt_loc hL hdn (fun _ _ _ h => h)
  have hk₂ : WP.ArrayAt m₂ hkey0_blk 0 hkey00 := arrayAt_loc hL hk (fun _ _ _ h => h)
  have hv₂ : WP.ArrayAt m₂ hvert0_blk 0 hvert00 := arrayAt_loc hL hv (fun _ _ _ h => h)
  have hszG : sizeof ge.genvCenv (decls fn_main)[idx fn_main 80].2 = 32 := by decide +kernel
  have hidx80 : idx fn_main 80 = 0 := by decide +kernel
  have hua0 : Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr (0 : Int))) = 0 := by
    have h := fldPtr_unsigned (o := Ptrofs.zero) (c := (0 : Int)) (by decide)
      (by rw [unsigned_zero_mn, hmax]; omega)
    simpa [unsigned_zero_mn] using h
  have hua4 : Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr (4 : Int))) = 4 := by
    have h := fldPtr_unsigned (o := Ptrofs.zero) (c := (4 : Int)) (by decide)
      (by rw [unsigned_zero_mn, hmax]; omega)
    simpa [unsigned_zero_mn] using h
  have hua8 : Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr (8 : Int))) = 8 := by
    have h := fldPtr_unsigned (o := Ptrofs.zero) (c := (8 : Int)) (by decide)
      (by rw [unsigned_zero_mn, hmax]; omega)
    simpa [unsigned_zero_mn] using h
  have hua16 : Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr (16 : Int))) = 16 := by
    have h := fldPtr_unsigned (o := Ptrofs.zero) (c := (16 : Int)) (by decide)
      (by rw [unsigned_zero_mn, hmax]; omega)
    simpa [unsigned_zero_mn] using h
  have hua24 : Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr (24 : Int))) = 24 := by
    have h := fldPtr_unsigned (o := Ptrofs.zero) (c := (24 : Int)) (by decide)
      (by rw [unsigned_zero_mn, hmax]; omega)
    simpa [unsigned_zero_mn] using h
  have hposbg : 1 ≤ m.nextblock + 0 := hL.local_pos 0

  csp_steps
  csp_store
  · refine hL.validAccess_local (by decide +kernel) (unsigned_nonneg _) ?_ (by decide) .Writable
    rw [show (ctx S hS).ge = ge from rfl, hua0, hszG]
    decide
  · intro m₃ hs₃
    have hs₃' : Mem.store .Mint32 m₂ (m.nextblock + 0) 0 (.Vint (Wrd.repr 32 5)) = some m₃ := hs₃
    have hL₃ := hL.store_mem' hs₃' rfl

    csp_steps
    csp_store
    · refine hL₃.validAccess_local (by decide +kernel) (unsigned_nonneg _) ?_ (by decide) .Writable
      rw [show (ctx S hS).ge = ge from rfl, hua4, hszG]
      decide
    · intro m₄ hs₄
      have hs₄' : Mem.store .Mint32 m₃ (m.nextblock + 0) 4 (.Vint (Wrd.repr 32 6)) = some m₄ := hs₄
      have hL₄ := hL₃.store_mem' hs₄' rfl

      csp_steps
      csp_store
      · refine hL₄.validAccess_local (by decide +kernel) (unsigned_nonneg _) ?_ (by decide) .Writable
        rw [show (ctx S hS).ge = ge from rfl, hua8, hszG]
        decide
      · intro m₅ hs₅
        have hs₅' : Mem.store .Mint64 m₄ (m.nextblock + 0) 8 (.Vptr off0_blk Ptrofs.zero) =
            some m₅ := hs₅
        have hL₅ := hL₄.store_mem' hs₅' rfl

        csp_steps
        csp_store
        · refine hL₅.validAccess_local (by decide +kernel) (unsigned_nonneg _) ?_ (by decide) .Writable
          rw [show (ctx S hS).ge = ge from rfl, hua16, hszG]
          decide
        · intro m₆ hs₆
          have hs₆' : Mem.store .Mint64 m₅ (m.nextblock + 0) 16 (.Vptr dst0_blk Ptrofs.zero) =
              some m₆ := hs₆
          have hL₆ := hL₅.store_mem' hs₆' rfl

          csp_steps
          csp_store
          · refine hL₆.validAccess_local (by decide +kernel) (unsigned_nonneg _) ?_ (by decide) .Writable
            rw [show (ctx S hS).ge = ge from rfl, hua24, hszG]
            decide
          · intro m₇ hs₇
            have hs₇' : Mem.store .Mint64 m₆ (m.nextblock + 0) 24 (.Vptr wt0_blk Ptrofs.zero) =
                some m₇ := hs₇
            have hL₇ := hL₆.store_mem' hs₇' rfl

            have hldn : Mem.loadv .Mint32 m₇ (fldPtr (m.nextblock + 0) Ptrofs.zero 0) =
                some (.Vint (Wrd.repr 32 5)) := by
              show Mem.load .Mint32 m₇ (m.nextblock + 0) 0 = _
              refine Mem.load_store_other hposbg hs₇' ?_ (.inr (.inl (by simp only [MemoryChunk.size]; omega)))
              refine Mem.load_store_other hposbg hs₆' ?_ (.inr (.inl (by simp only [MemoryChunk.size]; omega)))
              refine Mem.load_store_other hposbg hs₅' ?_ (.inr (.inl (by simp only [MemoryChunk.size]; omega)))
              refine Mem.load_store_other hposbg hs₄' ?_ (.inr (.inl (by simp only [MemoryChunk.size]; omega)))
              exact Mem.load_store_same hposbg hs₃'
            have hldm : Mem.loadv .Mint32 m₇ (fldPtr (m.nextblock + 0) Ptrofs.zero 4) =
                some (.Vint (Wrd.repr 32 6)) := by
              show Mem.load .Mint32 m₇ (m.nextblock + 0) 4 = _
              refine Mem.load_store_other hposbg hs₇' ?_ (.inr (.inl (by simp only [MemoryChunk.size]; omega)))
              refine Mem.load_store_other hposbg hs₆' ?_ (.inr (.inl (by simp only [MemoryChunk.size]; omega)))
              refine Mem.load_store_other hposbg hs₅' ?_ (.inr (.inl (by simp only [MemoryChunk.size]; omega)))
              exact Mem.load_store_same hposbg hs₄'
            have hldoff : Mem.loadv .Mint64 m₇ (fldPtr (m.nextblock + 0) Ptrofs.zero 8) =
                some (.Vptr off0_blk Ptrofs.zero) := by
              show Mem.load .Mint64 m₇ (m.nextblock + 0) 8 = _
              refine Mem.load_store_other hposbg hs₇' ?_ (.inr (.inl (by simp only [MemoryChunk.size]; omega)))
              refine Mem.load_store_other hposbg hs₆' ?_ (.inr (.inl (by simp only [MemoryChunk.size]; omega)))
              exact Mem.load_store_same hposbg hs₅'
            have hlddst : Mem.loadv .Mint64 m₇ (fldPtr (m.nextblock + 0) Ptrofs.zero 16) =
                some (.Vptr dst0_blk Ptrofs.zero) := by
              show Mem.load .Mint64 m₇ (m.nextblock + 0) 16 = _
              refine Mem.load_store_other hposbg hs₇' ?_ (.inr (.inl (by simp only [MemoryChunk.size]; omega)))
              exact Mem.load_store_same hposbg hs₆'
            have hldwt : Mem.loadv .Mint64 m₇ (fldPtr (m.nextblock + 0) Ptrofs.zero 24) =
                some (.Vptr wt0_blk Ptrofs.zero) := by
              show Mem.load .Mint64 m₇ (m.nextblock + 0) 24 = _
              exact Mem.load_store_same hposbg hs₇'

            have hoff₇ : WP.ArrayRO m₇ off0_blk 0 off00 :=
              arrayRO_store_other (arrayRO_store_other (arrayRO_store_other
                (arrayRO_store_other (arrayRO_store_other hoff₂ hs₃' hposbg (by bomega))
                  hs₄' hposbg (by bomega)) hs₅' hposbg (by bomega)) hs₆' hposbg (by bomega))
                hs₇' hposbg (by bomega)
            have hdst₇ : WP.ArrayRO m₇ dst0_blk 0 dst00 :=
              arrayRO_store_other (arrayRO_store_other (arrayRO_store_other
                (arrayRO_store_other (arrayRO_store_other hdst₂ hs₃' hposbg (by bomega))
                  hs₄' hposbg (by bomega)) hs₅' hposbg (by bomega)) hs₆' hposbg (by bomega))
                hs₇' hposbg (by bomega)
            have hwt₇ : WP.ArrayRO m₇ wt0_blk 0 wt00 :=
              arrayRO_store_other (arrayRO_store_other (arrayRO_store_other
                (arrayRO_store_other (arrayRO_store_other hwt₂ hs₃' hposbg (by bomega))
                  hs₄' hposbg (by bomega)) hs₅' hposbg (by bomega)) hs₆' hposbg (by bomega))
                hs₇' hposbg (by bomega)
            have hdi₇ : WP.ArrayAt m₇ dist0_blk 0 dist00 :=
              arrayAt_store_other (arrayAt_store_other (arrayAt_store_other
                (arrayAt_store_other (arrayAt_store_other hdi₂ hs₃' hposbg (by bomega))
                  hs₄' hposbg (by bomega)) hs₅' hposbg (by bomega)) hs₆' hposbg (by bomega))
                hs₇' hposbg (by bomega)
            have hdn₇ : WP.ArrayAt m₇ done0_blk 0 done00 :=
              arrayAt_store_other (arrayAt_store_other (arrayAt_store_other
                (arrayAt_store_other (arrayAt_store_other hdn₂ hs₃' hposbg (by bomega))
                  hs₄' hposbg (by bomega)) hs₅' hposbg (by bomega)) hs₆' hposbg (by bomega))
                hs₇' hposbg (by bomega)
            have hk₇ : WP.ArrayAt m₇ hkey0_blk 0 hkey00 :=
              arrayAt_store_other (arrayAt_store_other (arrayAt_store_other
                (arrayAt_store_other (arrayAt_store_other hk₂ hs₃' hposbg (by bomega))
                  hs₄' hposbg (by bomega)) hs₅' hposbg (by bomega)) hs₆' hposbg (by bomega))
                hs₇' hposbg (by bomega)
            have hv₇ : WP.ArrayAt m₇ hvert0_blk 0 hvert00 :=
              arrayAt_store_other (arrayAt_store_other (arrayAt_store_other
                (arrayAt_store_other (arrayAt_store_other hv₂ hs₃' hposbg (by bomega))
                  hs₄' hposbg (by bomega)) hs₅' hposbg (by bomega)) hs₆' hposbg (by bomega))
                hs₇' hposbg (by bomega)

            have hnb₇ : m.nextblock ≤ m₇.nextblock := by
              have h1 : m.nextblock + (decls fn_main).length ≤ m₂.nextblock := hL.next
              have h2 : m₇.nextblock = m₂.nextblock := by
                rw [Mem.nextblock_store hs₇', Mem.nextblock_store hs₆',
                  Mem.nextblock_store hs₅', Mem.nextblock_store hs₄',
                  Mem.nextblock_store hs₃']
              bomega
            have hvb_bg : ValidBlk m₇ (m.nextblock + 0) := by
              refine ⟨hposbg, ?_⟩
              have h1 : m.nextblock + 0 < m₂.nextblock := hL.local_lt (by decide)
              have h2 : m₇.nextblock = m₂.nextblock := by
                rw [Mem.nextblock_store hs₇', Mem.nextblock_store hs₆',
                  Mem.nextblock_store hs₅', Mem.nextblock_store hs₄',
                  Mem.nextblock_store hs₃']
              bomega
            have hvb_off : ValidBlk m₇ off0_blk := ⟨by decide, by bomega⟩
            have hvb_dst : ValidBlk m₇ dst0_blk := ⟨by decide, by bomega⟩
            have hvb_wt : ValidBlk m₇ wt0_blk := ⟨by decide, by bomega⟩
            have hvb_di : ValidBlk m₇ dist0_blk := ⟨by decide, by bomega⟩
            have hvb_dn : ValidBlk m₇ done0_blk := ⟨by decide, by bomega⟩
            have hvb_k : ValidBlk m₇ hkey0_blk := ⟨by decide, by bomega⟩
            have hvb_v : ValidBlk m₇ hvert0_blk := ⟨by decide, by bomega⟩

            have hgraph₇ : WGraphAt m₇ (m.nextblock + 0) Ptrofs.zero
                SafeCompCert.CDStmt.Graphs.dijG off0_blk Ptrofs.zero dst0_blk Ptrofs.zero
                wt0_blk Ptrofs.zero := by
              refine ⟨⟨hldn, hldm, hldoff, hlddst, hoff₇, hdst₇, rfl, rfl,
                by rw [hmax]; decide, by rw [hmax]; decide, by decide, by decide,
                hvb_bg, hvb_off, hvb_dst⟩, hldwt, hwt₇, rfl, by rw [hmax]; decide, hvb_wt⟩

            have hne_bg : ∀ bb : Block, bb < m.nextblock → m.nextblock + 0 ≠ bb := fun bb hb => by bomega
            have hblocks₇ : SafeCompCert.Testing.CDDijkstraWP2.DjRanges 5 6
                (m.nextblock + 0) Ptrofs.zero off0_blk Ptrofs.zero dst0_blk Ptrofs.zero
                wt0_blk Ptrofs.zero dist0_blk Ptrofs.zero done0_blk Ptrofs.zero
                hkey0_blk Ptrofs.zero hvert0_blk Ptrofs.zero := by
              refine ⟨⟨.inl (hne_bg _ hlt_di), .inl (hne_bg _ hlt_di)⟩,
                ⟨.inl (hne_bg _ hlt_dn), .inl (hne_bg _ hlt_dn)⟩,
                ⟨.inl (hne_bg _ hlt_k), .inl (hne_bg _ hlt_k)⟩,
                ⟨.inl (hne_bg _ hlt_v), .inl (hne_bg _ hlt_v)⟩,
                .inl (by decide), .inl (by decide), .inl (by decide), .inl (by decide),
                .inl (by decide), .inl (by decide), .inl (by decide), .inl (by decide),
                .inl (by decide), .inl (by decide), .inl (by decide), .inl (by decide),
                .inl (by decide), .inl (by decide), .inl (by decide), .inl (by decide),
                .inl (by decide), .inl (by decide)⟩

            have hpre₇ : SafeCompCert.Testing.CDDijkstraCsem.DijkPreC m₇
                [.Vptr (m.nextblock + 0) Ptrofs.zero, .Vint (Wrd.repr 32 0),
                  .Vptr dist0_blk Ptrofs.zero, .Vptr done0_blk Ptrofs.zero,
                  .Vptr hkey0_blk Ptrofs.zero, .Vptr hvert0_blk Ptrofs.zero]
                ⟨m.nextblock + 0, Ptrofs.zero, SafeCompCert.CDStmt.Graphs.dijG, 0,
                  off0_blk, Ptrofs.zero, dst0_blk, Ptrofs.zero, wt0_blk, Ptrofs.zero,
                  dist0_blk, Ptrofs.zero, done0_blk, Ptrofs.zero,
                  hkey0_blk, Ptrofs.zero, hvert0_blk, Ptrofs.zero⟩ := by
              refine ⟨rfl, hgraph₇, dijG_ok_mn, SafeCompCert.CDStmt.Graphs.dijG_noOverflow,
                by show 2 * (6 + 1) ≤ 2147483648; decide,
                wbuf_of_arrayAt_mn hdi₇ (by show 5 ≤ dist00.length; decide)
                  (by show Ptrofs.unsigned Ptrofs.zero + 4 * 5 ≤ Ptrofs.maxUnsigned + 1
                      rw [unsigned_zero_mn, hmax]; decide) hvb_di,
                wbuf_of_arrayAt_mn hdn₇ (by show 5 ≤ done00.length; decide)
                  (by show Ptrofs.unsigned Ptrofs.zero + 4 * 5 ≤ Ptrofs.maxUnsigned + 1
                      rw [unsigned_zero_mn, hmax]; decide) hvb_dn,
                wbuf_of_arrayAt_mn hk₇ (by show 7 ≤ hkey00.length; decide)
                  (by show Ptrofs.unsigned Ptrofs.zero + 4 * 7 ≤ Ptrofs.maxUnsigned + 1
                      rw [unsigned_zero_mn, hmax]; decide) hvb_k,
                wbuf_of_arrayAt_mn hv₇ (by show 7 ≤ hvert00.length; decide)
                  (by show Ptrofs.unsigned Ptrofs.zero + 4 * 7 ≤ Ptrofs.maxUnsigned + 1
                      rw [unsigned_zero_mn, hmax]; decide) hvb_v,
                hblocks₇⟩

            csp_steps
            csp_call hdijk
            refine ⟨⟨m.nextblock + 0, Ptrofs.zero, SafeCompCert.CDStmt.Graphs.dijG, 0,
                off0_blk, Ptrofs.zero, dst0_blk, Ptrofs.zero, wt0_blk, Ptrofs.zero,
                dist0_blk, Ptrofs.zero, done0_blk, Ptrofs.zero,
                hkey0_blk, Ptrofs.zero, hvert0_blk, Ptrofs.zero⟩, hpre₇, ?_⟩
            rintro t₁ v m₈ hpost₈ -
            obtain ⟨hpostC, hpg⟩ := hpost₈
            obtain ⟨rfl, rfl, ⟨ds, hds, hdslen, _hpost⟩, hmod⟩ := hpostC
            have hdslen5 : ds.length = 5 := hdslen
            have hb_ds : Ptrofs.unsigned Ptrofs.zero + 4 * ds.length ≤
                Ptrofs.maxUnsigned + 1 := by rw [hmax, hdslen5]; decide

            have hfp : ∀ i, i < (decls fn_main).length → ∀ o,
                mainFp_mn (m.nextblock + i) o → (entryVals fn_main [])[i]? = some none := by
              intro i _hi o hfpo
              unfold mainFp_mn at hfpo
              rcases hfpo with ⟨hb, -, -⟩ | ⟨hb, -, -⟩ | ⟨hb, -, -⟩ | ⟨hb, -, -⟩ <;> bomega
            have hpgfp : PermsGe mainFp_mn m₇ m₈ := hpg.mono fun _ _ _ => trivial
            have hmod' : WP.Modifies mainFp_mn m₇ m₈ := hmod
            have hL₈ : Loc ge fn_main e m (fun b o => False ∨ mainFp_mn b o) m₈
                (entryVals fn_main []) :=
              loc_modifies_mem hL₇ hmod'.unchanged hpgfp hfp
            have hds₈ : WP.ArrayAt m₈ dist0_blk (Ptrofs.unsigned Ptrofs.zero) ds := hds

            have hl0 : Mem.loadv .Mint32 m₈ (.Vptr dist0_blk (Ptrofs.add Ptrofs.zero
                (Ptrofs.mul (Ptrofs.repr (sizeof ge.genvCenv T0))
                  (ptrofsOfInt .Signed (Wrd.repr 32 0))))) =
                some (.Vint (Wrd.repr 32 ds[0])) := by
              rw [hszT0, ptrofsOfInt_signed]
              exact arrayAt_loadv hds₈ hb_ds (by decide) (by decide) (by rw [hdslen5]; decide)
            csp_steps
            csp_simple
            csp_int
            apply wp_val_if (boolVal_ofBool _ _ _ _)
            · intro _
              csp_steps
              csp_ret
              intro _ _ _
              exact ⟨rfl, _, rfl⟩
            · intro _

              have hl1 : Mem.loadv .Mint32 m₈ (.Vptr dist0_blk (Ptrofs.add Ptrofs.zero
                  (Ptrofs.mul (Ptrofs.repr (sizeof ge.genvCenv T0))
                    (ptrofsOfInt .Signed (Wrd.repr 32 1))))) =
                  some (.Vint (Wrd.repr 32 ds[1])) := by
                rw [hszT0, ptrofsOfInt_signed]
                exact arrayAt_loadv hds₈ hb_ds (by decide) (by decide) (by rw [hdslen5]; decide)
              csp_steps
              csp_simple
              csp_int
              apply wp_val_if (boolVal_ofBool _ _ _ _)
              · intro _
                csp_steps
                csp_ret
                intro _ _ _
                exact ⟨rfl, _, rfl⟩
              · intro _

                have hl2 : Mem.loadv .Mint32 m₈ (.Vptr dist0_blk (Ptrofs.add Ptrofs.zero
                    (Ptrofs.mul (Ptrofs.repr (sizeof ge.genvCenv T0))
                      (ptrofsOfInt .Signed (Wrd.repr 32 2))))) =
                    some (.Vint (Wrd.repr 32 ds[2])) := by
                  rw [hszT0, ptrofsOfInt_signed]
                  exact arrayAt_loadv hds₈ hb_ds (by decide) (by decide) (by rw [hdslen5]; decide)
                csp_steps
                csp_simple
                csp_int
                apply wp_val_if (boolVal_ofBool _ _ _ _)
                · intro _
                  csp_steps
                  csp_ret
                  intro _ _ _
                  exact ⟨rfl, _, rfl⟩
                · intro _

                  have hl3 : Mem.loadv .Mint32 m₈ (.Vptr dist0_blk (Ptrofs.add Ptrofs.zero
                      (Ptrofs.mul (Ptrofs.repr (sizeof ge.genvCenv T0))
                        (ptrofsOfInt .Signed (Wrd.repr 32 3))))) =
                      some (.Vint (Wrd.repr 32 ds[3])) := by
                    rw [hszT0, ptrofsOfInt_signed]
                    exact arrayAt_loadv hds₈ hb_ds (by decide) (by decide) (by rw [hdslen5]; decide)
                  csp_steps
                  csp_simple
                  csp_int
                  apply wp_val_if (boolVal_ofBool _ _ _ _)
                  · intro _
                    csp_steps
                    csp_ret
                    intro _ _ _
                    exact ⟨rfl, _, rfl⟩
                  · intro _

                    have hl4 : Mem.loadv .Mint32 m₈ (.Vptr dist0_blk (Ptrofs.add Ptrofs.zero
                        (Ptrofs.mul (Ptrofs.repr (sizeof ge.genvCenv T0))
                          (ptrofsOfInt .Signed (Wrd.repr 32 4))))) =
                        some (.Vint (Wrd.repr 32 ds[4])) := by
                      rw [hszT0, ptrofsOfInt_signed]
                      exact arrayAt_loadv hds₈ hb_ds (by decide) (by decide) (by rw [hdslen5]; decide)
                    csp_steps
                    csp_simple
                    csp_int
                    apply wp_val_if (boolVal_ofBool _ _ _ _)
                    · intro _
                      csp_steps
                      csp_ret
                      intro _ _ _
                      exact ⟨rfl, _, rfl⟩
                    · intro _

                      csp_steps
                      csp_ret
                      intro _ _ _
                      exact ⟨rfl, _, rfl⟩

theorem main_core_mn (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hdijk : Transport.SpecOK S p fdC_dijkstra (dijkstraSpecI.full ge fdC_dijkstra)) :
    Transport.SpecOK S p fdC_main (mainSpec.full ge fdC_main) :=
  specOK_of_wp (c := ctx S hS) (fun _ => trivial) (main_body_mn S hS hdijk)

end CDDijk
end Pilot
end CsemDirect
end SafeCompCert
