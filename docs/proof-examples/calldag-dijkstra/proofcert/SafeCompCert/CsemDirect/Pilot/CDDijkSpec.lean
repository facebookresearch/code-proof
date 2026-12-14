import SafeCompCert.CsemDirect.Pilot.CDDijkProg
import SafeCompCert.CsemDirect.Pilot.CDDijkMath
import SafeCompCert.CsemDirect.WP.LocalMem
import SafeCompCert.CsemDirect.WP.SpecImp
import SafeCompCert.CsemDirect.AnyClient.Ctx
import SafeCompCert.Testing.CDDijkstraCsemSpec

namespace SafeCompCert
namespace CsemDirect
namespace Pilot
namespace CDDijk

open CompCert SafeCompCert.Testing.CDDijkstraSrc
open SafeCompCert.Testing.CDGraph SafeCompCert.Testing.CDGraph2
open SafeCompCert.Testing.CDSupport (fldPtr ValidBlk RangesDisjoint StructDisjoint)
open SafeCompCert.Testing.CDDijkstraInv (Walk DGraphOk NoOverflow DijkPost)
open SafeCompCert.Testing.CDDijkstraCsem

structure ArrCap (m : Mem) (b : Block) (o : Int) (l : List Int) (sz : Nat) : Prop where
  writable : ∀ i : Nat, i < l.length →
    Mem.validAccess m .Mint32 b (o + 4 * (i : Int)) .Writable = true
  load : ∀ i : Nat, i < sz →
    Mem.load .Mint32 m b (o + 4 * (i : Int)) = some (.Vint (Wrd.repr 32 (l.getD i 0)))
  ints : ∀ i : Nat, i < sz → WP.IsInt (l.getD i 0)

def heapFP (bh : Block) (oh : Ptrofs) (bk : Block) (ok : Ptrofs) (bv : Block)
    (ov : Ptrofs) (cap : Nat) : Mem.LocPred := fun b z =>
  WP.locRange bh (Ptrofs.unsigned oh) (Ptrofs.unsigned oh + 24) b z ∨
    WP.locRange bk (Ptrofs.unsigned ok) (Ptrofs.unsigned ok + 4 * cap) b z ∨
    WP.locRange bv (Ptrofs.unsigned ov) (Ptrofs.unsigned ov + 4 * cap) b z

structure HeapAt (m : Mem) (bh : Block) (oh : Ptrofs) (bk : Block) (ok : Ptrofs)
    (bv : Block) (ov : Ptrofs) (ks vs : List Int) (sz : Nat) : Prop where
  ldkey : Mem.loadv .Mint64 m (fldPtr bh oh 0) = some (.Vptr bk ok)
  ldvert : Mem.loadv .Mint64 m (fldPtr bh oh 8) = some (.Vptr bv ov)
  ldsize : Mem.loadv .Mint32 m (fldPtr bh oh 16) = some (.Vint (Wrd.repr 32 (sz : Int)))
  rangeW : Mem.rangePerm m bh (Ptrofs.unsigned oh) (Ptrofs.unsigned oh + 24)
    .Cur .Writable = true
  keyA : ArrCap m bk (Ptrofs.unsigned ok) ks sz
  vertA : ArrCap m bv (Ptrofs.unsigned ov) vs sz
  lenv : vs.length = ks.length
  szle : sz ≤ ks.length
  capB : 2 * ks.length ≤ 2147483648
  bndh : Ptrofs.unsigned oh + 24 ≤ Ptrofs.maxUnsigned + 1
  bndk : Ptrofs.unsigned ok + 4 * ks.length ≤ Ptrofs.maxUnsigned + 1
  bndv : Ptrofs.unsigned ov + 4 * vs.length ≤ Ptrofs.maxUnsigned + 1
  disj_hk : StructDisjoint bh oh 24 bk (Ptrofs.unsigned ok) (4 * ks.length)
  disj_hv : StructDisjoint bh oh 24 bv (Ptrofs.unsigned ov) (4 * vs.length)
  disj_kv : RangesDisjoint bk (Ptrofs.unsigned ok) (4 * ks.length) bv
    (Ptrofs.unsigned ov) (4 * vs.length)
  posh : 1 ≤ bh
  posk : 1 ≤ bk
  posv : 1 ≤ bv
  validh : Mem.validBlock m bh = true
  validk : Mem.validBlock m bk = true
  validv : Mem.validBlock m bv = true

structure HeapX where
  bh : Block
  oh : Ptrofs
  bk : Block
  ok : Ptrofs
  bv : Block
  ov : Ptrofs
  ks : List Int
  vs : List Int
  sz : Nat

def HeapX.at (x : HeapX) (m : Mem) : Prop :=
  HeapAt m x.bh x.oh x.bk x.ok x.bv x.ov x.ks x.vs x.sz

def HeapX.fp (x : HeapX) : Mem.LocPred := heapFP x.bh x.oh x.bk x.ok x.bv x.ov x.ks.length

def ceDijk : CompositeEnv := SafeCompCert.Testing.CDDijkstra.p.progCompEnv

def tagsDijk : List Ident := ["graph", "heap"].map NameIdent.ofString

set_option maxRecDepth 100000 in
theorem entry0_swap : WP.entryCheck ceDijk fn_swap = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem entry0_sift_up : WP.entryCheck ceDijk fn_sift_up = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem entry0_sift_down : WP.entryCheck ceDijk fn_sift_down = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem entry0_push : WP.entryCheck ceDijk fn_push = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem entry0_pop : WP.entryCheck ceDijk fn_pop = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem entry0_relax : WP.entryCheck ceDijk fn_relax = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem entry0_dijkstra : WP.entryCheck ceDijk fn_dijkstra = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem entry0_main : WP.entryCheck ceDijk fn_main = true := by decide +kernel

theorem frame0_swap : WP.frameCheck ceDijk fn_swap = true := by decide +kernel
theorem frame0_sift_up : WP.frameCheck ceDijk fn_sift_up = true := by decide +kernel
theorem frame0_sift_down : WP.frameCheck ceDijk fn_sift_down = true := by decide +kernel
theorem frame0_push : WP.frameCheck ceDijk fn_push = true := by decide +kernel
theorem frame0_pop : WP.frameCheck ceDijk fn_pop = true := by decide +kernel
theorem frame0_relax : WP.frameCheck ceDijk fn_relax = true := by decide +kernel

theorem declTags_sub {f : Function} (hf : f = fn_swap ∨ f = fn_sift_up ∨
    f = fn_sift_down ∨ f = fn_push ∨ f = fn_pop ∨ f = fn_relax ∨ f = fn_dijkstra ∨
    f = fn_main) : ∀ id ∈ AnyClient.declTags f, id ∈ tagsDijk := by
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem agree_of_hag {ge : CGenv} {f : Function}
    (hag : AnyClient.CeAgree ge.genvCenv ceDijk tagsDijk)
    (hf : f = fn_swap ∨ f = fn_sift_up ∨ f = fn_sift_down ∨ f = fn_push ∨ f = fn_pop ∨
      f = fn_relax ∨ f = fn_dijkstra ∨ f = fn_main) :
    AnyClient.CeAgree ge.genvCenv ceDijk (AnyClient.declTags f) :=
  hag.mono (declTags_sub hf)

def arrFP (b : Block) (o : Ptrofs) (n : Nat) : Mem.LocPred :=
  WP.locRange b (Ptrofs.unsigned o) (Ptrofs.unsigned o + 4 * (n : Int))

def fpOr (P Q : Mem.LocPred) : Mem.LocPred := fun b o => P b o ∨ Q b o

def cellFP (b : Block) (o : Ptrofs) : Mem.LocPred := arrFP b o 1

structure SwapVars where
  hx : HeapX
  i : Nat
  j : Nat

def swapSpec : WP.Spec where
  X := SwapVars
  Pre := fun m args x =>
    args = [.Vptr x.hx.bh x.hx.oh, .Vint (Wrd.repr 32 (x.i : Int)),
      .Vint (Wrd.repr 32 (x.j : Int))] ∧
      x.hx.at m ∧ x.i < x.hx.sz ∧ x.j < x.hx.sz
  Post := fun x _ m t v m' =>
    t = E0 ∧ v = .Vundef ∧
      HeapAt m' x.hx.bh x.hx.oh x.hx.bk x.hx.ok x.hx.bv x.hx.ov
        (swapL x.hx.ks x.i x.j) (swapL x.hx.vs x.i x.j) x.hx.sz ∧
      WP.Modifies x.hx.fp m m' ∧ WP.PermsGe x.hx.fp m m'

structure SiftVars where
  hx : HeapX
  i : Nat

def siftPost (x : SiftVars) (m : Mem) (t : Trace) (v : Val) (m' : Mem) : Prop :=
  t = E0 ∧ v = .Vundef ∧
    ∃ ks' vs', HeapAt m' x.hx.bh x.hx.oh x.hx.bk x.hx.ok x.hx.bv x.hx.ov ks' vs' x.hx.sz ∧
      ks'.length = x.hx.ks.length ∧ vs'.length = x.hx.vs.length ∧
      HeapOrd ks' x.hx.sz ∧
      (∀ k w, InHeap ks' vs' x.hx.sz k w ↔ InHeap x.hx.ks x.hx.vs x.hx.sz k w) ∧
      WP.Modifies x.hx.fp m m' ∧ WP.PermsGe x.hx.fp m m'

def siftUpSpec : WP.Spec where
  X := SiftVars
  Pre := fun m args x =>
    args = [.Vptr x.hx.bh x.hx.oh, .Vint (Wrd.repr 32 (x.i : Int))] ∧
      x.hx.at m ∧ x.i < x.hx.sz ∧ UpInvSub x.hx.ks x.hx.sz x.i
  Post := fun x _ m t v m' => siftPost x m t v m'

def siftDownSpec : WP.Spec where
  X := SiftVars
  Pre := fun m args x =>
    args = [.Vptr x.hx.bh x.hx.oh, .Vint (Wrd.repr 32 (x.i : Int))] ∧
      x.hx.at m ∧ x.i < x.hx.ks.length ∧ DownInv x.hx.ks x.hx.sz x.i
  Post := fun x _ m t v m' => siftPost x m t v m'

structure PushVars where
  hx : HeapX
  k : Int
  v : Int

def pushSpec : WP.Spec where
  X := PushVars
  Pre := fun m args x =>
    args = [.Vptr x.hx.bh x.hx.oh, .Vint (Wrd.repr 32 x.k), .Vint (Wrd.repr 32 x.v)] ∧
      x.hx.at m ∧ HeapOrd x.hx.ks x.hx.sz ∧ x.hx.sz < x.hx.ks.length ∧
      WP.IsInt x.k ∧ WP.IsInt x.v
  Post := fun x _ m t v m' =>
    t = E0 ∧ v = .Vundef ∧
      ∃ ks' vs', HeapAt m' x.hx.bh x.hx.oh x.hx.bk x.hx.ok x.hx.bv x.hx.ov ks' vs'
          (x.hx.sz + 1) ∧
        ks'.length = x.hx.ks.length ∧ vs'.length = x.hx.vs.length ∧
        HeapOrd ks' (x.hx.sz + 1) ∧
        (∀ k w, InHeap ks' vs' (x.hx.sz + 1) k w ↔
          InHeap x.hx.ks x.hx.vs x.hx.sz k w ∨ (k = x.k ∧ w = x.v)) ∧
        WP.Modifies x.hx.fp m m' ∧ WP.PermsGe x.hx.fp m m'

structure PopVars where
  hx : HeapX
  bu : Block
  ou : Ptrofs

def PopVars.outOk (x : PopVars) (m : Mem) : Prop :=
  Mem.validAccess m .Mint32 x.bu (Ptrofs.unsigned x.ou) .Writable = true ∧
    Ptrofs.unsigned x.ou + 4 ≤ Ptrofs.maxUnsigned + 1 ∧
    ValidBlk m x.bu ∧
    StructDisjoint x.hx.bh x.hx.oh 24 x.bu (Ptrofs.unsigned x.ou) 4 ∧
    RangesDisjoint x.hx.bk (Ptrofs.unsigned x.hx.ok) (4 * x.hx.ks.length) x.bu
      (Ptrofs.unsigned x.ou) 4 ∧
    RangesDisjoint x.hx.bv (Ptrofs.unsigned x.hx.ov) (4 * x.hx.vs.length) x.bu
      (Ptrofs.unsigned x.ou) 4

def PopVars.fp (x : PopVars) : Mem.LocPred := fpOr x.hx.fp (cellFP x.bu x.ou)

def popSpec : WP.Spec where
  X := PopVars
  Pre := fun m args x =>
    args = [.Vptr x.hx.bh x.hx.oh, .Vptr x.bu x.ou] ∧
      x.hx.at m ∧ HeapOrd x.hx.ks x.hx.sz ∧ 0 < x.hx.sz ∧ x.outOk m
  Post := fun x _ m t v m' =>
    t = E0 ∧ v = .Vint (Wrd.repr 32 (x.hx.ks.getD 0 0)) ∧
      Mem.load .Mint32 m' x.bu (Ptrofs.unsigned x.ou) =
        some (.Vint (Wrd.repr 32 (x.hx.vs.getD 0 0))) ∧
      ∃ ks' vs', HeapAt m' x.hx.bh x.hx.oh x.hx.bk x.hx.ok x.hx.bv x.hx.ov ks' vs'
          (x.hx.sz - 1) ∧
        ks'.length = x.hx.ks.length ∧ vs'.length = x.hx.vs.length ∧
        HeapOrd ks' (x.hx.sz - 1) ∧
        (∀ k w, InHeap x.hx.ks x.hx.vs x.hx.sz k w ↔
          InHeap ks' vs' (x.hx.sz - 1) k w ∨ (k = x.hx.ks.getD 0 0 ∧ w = x.hx.vs.getD 0 0)) ∧
        WP.Modifies x.fp m m' ∧ WP.PermsGe x.fp m m'

structure DgVars where
  bg : Block
  og : Ptrofs
  G : WCSR
  bo : Block
  oo : Ptrofs
  bd : Block
  od : Ptrofs
  bw : Block
  ow : Ptrofs

def DgVars.at (x : DgVars) (m : Mem) : Prop :=
  SafeCompCert.Testing.CDGraph2.WGraphAt m x.bg x.og x.G x.bo x.oo x.bd x.od x.bw x.ow

def DgVars.disjArr (x : DgVars) (b : Block) (o : Ptrofs) (n : Nat) : Prop :=
  StructDisjoint x.bg x.og 32 b (Ptrofs.unsigned o) (4 * n) ∧
    RangesDisjoint x.bo (Ptrofs.unsigned x.oo) (4 * (x.G.n + 1)) b
      (Ptrofs.unsigned o) (4 * n) ∧
    RangesDisjoint x.bd (Ptrofs.unsigned x.od) (4 * x.G.m) b (Ptrofs.unsigned o) (4 * n) ∧
    RangesDisjoint x.bw (Ptrofs.unsigned x.ow) (4 * x.G.m) b (Ptrofs.unsigned o) (4 * n)

def DgVars.disjHeap (x : DgVars) (hx : HeapX) : Prop :=
  StructDisjoint x.bg x.og 32 hx.bh (Ptrofs.unsigned hx.oh) 24 ∧
    RangesDisjoint x.bo (Ptrofs.unsigned x.oo) (4 * (x.G.n + 1)) hx.bh
      (Ptrofs.unsigned hx.oh) 24 ∧
    RangesDisjoint x.bd (Ptrofs.unsigned x.od) (4 * x.G.m) hx.bh
      (Ptrofs.unsigned hx.oh) 24 ∧
    RangesDisjoint x.bw (Ptrofs.unsigned x.ow) (4 * x.G.m) hx.bh
      (Ptrofs.unsigned hx.oh) 24 ∧
    x.disjArr hx.bk hx.ok hx.ks.length ∧ x.disjArr hx.bv hx.ov hx.vs.length

structure RelaxVars where
  gv : DgVars
  src : Int
  bdi : Block
  odi : Ptrofs
  ds : List Int
  hx : HeapX
  u : Int
  d : Int

def RelaxVars.disjDH (x : RelaxVars) : Prop :=
  StructDisjoint x.hx.bh x.hx.oh 24 x.bdi (Ptrofs.unsigned x.odi) (4 * x.gv.G.n) ∧
    RangesDisjoint x.bdi (Ptrofs.unsigned x.odi) (4 * x.gv.G.n) x.hx.bk
      (Ptrofs.unsigned x.hx.ok) (4 * x.hx.ks.length) ∧
    RangesDisjoint x.bdi (Ptrofs.unsigned x.odi) (4 * x.gv.G.n) x.hx.bv
      (Ptrofs.unsigned x.hx.ov) (4 * x.hx.vs.length)

def RelaxVars.fp (x : RelaxVars) : Mem.LocPred :=
  fpOr (arrFP x.bdi x.odi x.gv.G.n) x.hx.fp

def relaxSpec : WP.Spec where
  X := RelaxVars
  Pre := fun m args x =>
    args = [.Vptr x.gv.bg x.gv.og, .Vptr x.bdi x.odi, .Vptr x.hx.bh x.hx.oh,
      .Vint (Wrd.repr 32 x.u), .Vint (Wrd.repr 32 x.d)] ∧
      x.gv.at m ∧ DGraphOk x.gv.G x.src ∧
      WP.ArrayAt m x.bdi (Ptrofs.unsigned x.odi) x.ds ∧
      x.ds.length = x.gv.G.n ∧
      Ptrofs.unsigned x.odi + 4 * x.gv.G.n ≤ Ptrofs.maxUnsigned + 1 ∧
      ValidBlk m x.bdi ∧
      x.hx.at m ∧ HeapOrd x.hx.ks x.hx.sz ∧
      x.hx.sz + degOf x.gv.G x.u ≤ x.hx.ks.length ∧
      0 ≤ x.u ∧ x.u < (x.gv.G.n : Int) ∧ WP.IsInt x.d ∧ 0 ≤ x.d ∧
      (∀ v w, x.gv.G.WEdge x.u v w → x.d + w ≤ 2147483647) ∧
      x.gv.disjArr x.bdi x.odi x.gv.G.n ∧ x.gv.disjHeap x.hx ∧ x.disjDH
  Post := fun x _ m t v m' =>
    t = E0 ∧ v = .Vundef ∧ x.gv.at m' ∧
      WP.ArrayAt m' x.bdi (Ptrofs.unsigned x.odi) (relaxL x.gv.G x.ds x.u x.d) ∧
      ∃ ks' vs' sz', HeapAt m' x.hx.bh x.hx.oh x.hx.bk x.hx.ok x.hx.bv x.hx.ov ks' vs' sz' ∧
        ks'.length = x.hx.ks.length ∧ vs'.length = x.hx.vs.length ∧
        HeapOrd ks' sz' ∧ x.hx.sz ≤ sz' ∧ sz' ≤ x.hx.sz + degOf x.gv.G x.u ∧
        (∀ k w, InHeap x.hx.ks x.hx.vs x.hx.sz k w → InHeap ks' vs' sz' k w) ∧
        (∀ k w, InHeap ks' vs' sz' k w → InHeap x.hx.ks x.hx.vs x.hx.sz k w ∨
          ∃ e : Int, cell x.gv.G.off x.u ≤ e ∧ e < cell x.gv.G.off (x.u + 1) ∧
            w = cell x.gv.G.dst e ∧ cell (relaxL x.gv.G x.ds x.u x.d) w ≤ k ∧
            cell (relaxL x.gv.G x.ds x.u x.d) w ≠ -1 ∧
            k = x.d + cell x.gv.G.wt e) ∧
        (∀ w : Int, 0 ≤ w → cell (relaxL x.gv.G x.ds x.u x.d) w ≠ cell x.ds w →
          InHeap ks' vs' sz' (cell (relaxL x.gv.G x.ds x.u x.d) w) w) ∧
        WP.Modifies x.fp m m' ∧ WP.PermsGe x.fp m m'

def dijkstraSpec : WP.Spec where
  X := SafeCompCert.Testing.CDDijkstraCsem.DijkVarsC
  Pre := SafeCompCert.Testing.CDDijkstraCsem.DijkPreC
  Post := SafeCompCert.Testing.CDDijkstraCsem.DijkPostC

def dijkstraSpecI : WP.Spec where
  X := SafeCompCert.Testing.CDDijkstraCsem.DijkVarsC
  Pre := SafeCompCert.Testing.CDDijkstraCsem.DijkPreC
  Post := fun x args m t v m' =>
    SafeCompCert.Testing.CDDijkstraCsem.DijkPostC x args m t v m' ∧
      WP.PermsGe (fun _ _ => True) m m'

def mainSpec : WP.Spec where
  X := Unit
  Pre := fun m args _ =>
    args = [] ∧
      WP.ArrayRO m off0_blk 0 off00 ∧ WP.ArrayRO m dst0_blk 0 dst00 ∧
      WP.ArrayRO m wt0_blk 0 wt00 ∧
      WP.ArrayAt m dist0_blk 0 dist00 ∧ WP.ArrayAt m done0_blk 0 done00 ∧
      WP.ArrayAt m hkey0_blk 0 hkey00 ∧ WP.ArrayAt m hvert0_blk 0 hvert00
  Post := fun _ _ _ t v _ => t = E0 ∧ ∃ r, v = .Vint r

end CDDijk
end Pilot
end CsemDirect
end SafeCompCert
