import SafeCompCert.Testing.CDDijkstraCsemSpec
import SafeCompCert.CsemDirect.CDStmt.DecGen
import SafeCompCert.CsemDirect.CDStmt.Graphs.Dijk

namespace SafeCompCert.Testing.CDDijkstraCsemRun

open CompCert SafeCompCert SafeCompCert.CsemTCB
open SafeCompCert.Testing.CDGraph2 (WCSR WGraphAt WBuf)
open SafeCompCert.Testing.CDDijkstraWP2 (DjRanges)
open SafeCompCert.Testing.CDDijkstraInv (DGraphOk NoOverflow DijkPost)
open SafeCompCert.Testing.CDDijkstra (p)
open SafeCompCert.Testing.CDDijkstraCsem
open SafeCompCert.CDStmt (argBlk argOfs argNat argInt readInts ldInt ldPtr readCSR readWCSR readEList)

set_option maxRecDepth 100000

set_option linter.unusedVariables false in

def dijkstraX (m : Mem) (args : List Val) : DijkVarsC :=
  ⟨argBlk args 0, argOfs args 0, SafeCompCert.CDStmt.Graphs.dijG, 0, (ldPtr m (argBlk args 0) (argOfs args 0) 8).1, (ldPtr m (argBlk args 0) (argOfs args 0) 8).2, (ldPtr m (argBlk args 0) (argOfs args 0) 16).1, (ldPtr m (argBlk args 0) (argOfs args 0) 16).2, (ldPtr m (argBlk args 0) (argOfs args 0) 24).1, (ldPtr m (argBlk args 0) (argOfs args 0) 24).2, argBlk args 2, argOfs args 2, argBlk args 3, argOfs args 3, argBlk args 4, argOfs args 4, argBlk args 5, argOfs args 5⟩

def dijkstraChk (m : Mem) (args : List Val) : Bool :=
  decide (args = [.Vptr (dijkstraX m args).bg (dijkstraX m args).og, .Vint (Wrd.repr 32 (dijkstraX m args).src), .Vptr (dijkstraX m args).bdi (dijkstraX m args).odi, .Vptr (dijkstraX m args).bdn (dijkstraX m args).odn, .Vptr (dijkstraX m args).bk (dijkstraX m args).ok, .Vptr (dijkstraX m args).bv (dijkstraX m args).ov]) &&
    decide (WGraphAt m (dijkstraX m args).bg (dijkstraX m args).og (dijkstraX m args).G (dijkstraX m args).bo (dijkstraX m args).oo (dijkstraX m args).bd (dijkstraX m args).od (dijkstraX m args).bw (dijkstraX m args).ow) &&
    decide (DGraphOk (dijkstraX m args).G (dijkstraX m args).src) &&
    decide (2 * ((dijkstraX m args).G.m + 1) ≤ 2147483648) &&
    decide (WBuf m (dijkstraX m args).bdi (dijkstraX m args).odi (dijkstraX m args).G.n) &&
    decide (WBuf m (dijkstraX m args).bdn (dijkstraX m args).odn (dijkstraX m args).G.n) &&
    decide (WBuf m (dijkstraX m args).bk (dijkstraX m args).ok ((dijkstraX m args).G.m + 1)) &&
    decide (WBuf m (dijkstraX m args).bv (dijkstraX m args).ov ((dijkstraX m args).G.m + 1)) &&
    decide (DjRanges (dijkstraX m args).G.n (dijkstraX m args).G.m (dijkstraX m args).bg (dijkstraX m args).og (dijkstraX m args).bo (dijkstraX m args).oo (dijkstraX m args).bd (dijkstraX m args).od (dijkstraX m args).bw (dijkstraX m args).ow (dijkstraX m args).bdi (dijkstraX m args).odi (dijkstraX m args).bdn (dijkstraX m args).odn (dijkstraX m args).bk (dijkstraX m args).ok (dijkstraX m args).bv (dijkstraX m args).ov)

theorem dijkstraChk_sound (m : Mem) (args : List Val) (h : dijkstraChk m args = true) :
    ∃ x, DijkPreC m args x := by
  simp only [dijkstraChk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨dijkstraX m args, of_decide_eq_true h0,
    of_decide_eq_true h1,
    of_decide_eq_true h2,
    (SafeCompCert.CDStmt.Graphs.dijG_noOverflow),
    of_decide_eq_true h3,
    of_decide_eq_true h4,
    of_decide_eq_true h5,
    of_decide_eq_true h6,
    of_decide_eq_true h7,
    of_decide_eq_true h8⟩

theorem dijkstra_pre_reached :
    CSem_fun_pre_reached LibcSpecMay.libcMay p "dijkstra" DijkPreC :=
  CDStmt.pre_reached_of_check dijkstraChk_sound
    (by decide +kernel :
      CsemDirect.Exec.checkPreReachedId CsemDirect.Exec.noExt p (NameIdent.ofString "dijkstra") dijkstraChk
        80 2890 = true)

end SafeCompCert.Testing.CDDijkstraCsemRun
