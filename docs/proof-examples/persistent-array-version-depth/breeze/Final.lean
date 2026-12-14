import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Sound
import LHL.Interp.Entry

namespace PersistentArrayIter

open LHL LHL.Interp

/-! ## Encoding

A concrete public-client family: t = of_list xs; u = set t j replacement
when nonempty; iter callback t. The callback records its argument and, in
mode 1 on its first call, observes get u 0. The one shared physical array
is a; root identifies its current version; saved is the other version's
single Diff value. Both directions of the real reroot swap are retained.
This specializes the source's ref/variant graph to two versions, not to
independent value arrays. -/

def reroot : Proc where
  params := ["wanted"]
  locals := ["tmp"]
  body := WHEN (G "root" !=? V "wanted")
    ("tmp" ::= A "a" (G "j") ;;
     "a" ⟦G "j"⟧ ::= G "saved" ;;
     G "saved" ::= V "tmp" ;;
     G "root" ::= V "wanted")

def setVersion : Proc where
  params := []
  locals := []
  body := CALL "reroot" [0] ;;
    G "saved" ::= A "a" (G "j") ;;
    "a" ⟦G "j"⟧ ::= G "replacement" ;;
    G "root" ::= 1

def getAlias : Proc where
  params := []
  locals := []
  body := CALL "reroot" [1] ;;
    G "ret_get" ::= A "a" 0

def callback : Proc where
  params := ["x"]
  locals := []
  body := "seen" ⟦G "count"⟧ ::= V "x" ;;
    WHEN (G "count" ==? 0 &&? G "mode" ==? 1)
      (CALL "getAlias" []) ;;
    G "count" ::= G "count" + 1

def iter : Proc where
  params := []
  locals := ["i", "value"]
  body := CALL "reroot" [0] ;;
    "i" ::= 0 ;;
    WHILE (V "i" <? G "len")
      ("value" ::= A "a" (V "i") ;;
       CALL "callback" [V "value"] ;;
       "i" ::= V "i" + 1)

def main : Proc where
  params := []
  locals := []
  body := G "root" ::= 0 ;;
    G "count" ::= 0 ;;
    WHEN (G "len" >? 0) (CALL "setVersion" []) ;;
    CALL "iter" []

def prog : Program where
  ints := ["len", "j", "replacement", "mode", "root", "saved", "count", "ret_get"]
  arrays := [("a", G "len"), ("seen", G "len")]
  procs := [("main", main), ("reroot", reroot), ("setVersion", setVersion),
    ("getAlias", getAlias), ("callback", callback), ("iter", iter)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

The interface requires applications to all logical elements of t in index
order. For this recording callback and immutable integer elements, that is
exactly count = length and seen = the original logical contents of t.
The callback family and length bound are declared under-approximations. -/

def int63 (x : Int) : Prop := -4611686018427387904 ≤ x ∧ x ≤ 4611686018427387903

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "len" ∧ σ.gv "len" ≤ 4096 ∧
    (σ.gv "len" = 0 ∧ σ.gv "j" = 0 ∨
      0 < σ.gv "len" ∧ 0 ≤ σ.gv "j" ∧ σ.gv "j" < σ.gv "len") ∧
    (σ.gv "mode" = 0 ∨ σ.gv "mode" = 1) ∧
    int63 (σ.gv "replacement") ∧ (∀ x ∈ σ.arr "a", int63 x)
  post := fun σ e => e.state.gv "count" = σ.gv "len" ∧
    e.state.arr "seen" = σ.arr "a"

/-! ## Checks -/

/-- The entry state with `len`, `j`, `replacement`, `mode` and the contents
    of `a` (every other global `0`, `seen` all zeros). -/
def entry (len j replacement mode : Int) (xs : List Int) : State :=
  mkEntry prog (vals [("len", len), ("j", j), ("replacement", replacement), ("mode", mode)])
    (arrs [("a", xs)])

/-- `p` holds of the final state of a run of `main` from `entry …`. -/
def execSat (n : Nat) (len j replacement mode : Int) (xs : List Int) (p : State → Bool) :
    Bool :=
  match runMain prog n (entry len j replacement mode xs) [] with
  | .done (.ok e, _) => p e.state
  | _ => false

example : execSat 1000 0 0 0 0 []
    (fun σ => σ.gv "count" == 0 && σ.arr "seen" == []) = true := by decide
example : execSat 1000 1 0 9 1 [7]
    (fun σ => σ.gv "count" == 1 && σ.arr "seen" == [7]) = true := by decide
example : execSat 1000 3 1 9 0 [1, 2, 3]
    (fun σ => σ.gv "count" == 3 && σ.arr "seen" == [1, 2, 3]) = true := by decide
example : execSat 1000 3 1 9 1 [1, 2, 3]
    (fun σ => σ.gv "count" == 3 && σ.arr "seen" == [1, 9, 3]) = true := by decide

def input (xs : List Int) : State :=
  { glob := { vars := fun x => if x = "len" then xs.length else 0,
              arrs := fun x => if x = "a" then xs else [] },
    loc := fun _ => 0 }
def output (xs : List Int) (n : Int) : Exit :=
  .ok { glob := { vars := fun x => if x = "count" then n else 0,
                  arrs := fun x => if x = "seen" then xs else [] },
        loc := fun _ => 0 }
example : spec.post (input []) (output [] 0) := by simp only [spec]; decide
example : ¬ spec.post (input []) (output [0] 0) := by simp only [spec]; decide
example : spec.post (input [7]) (output [7] 1) := by simp only [spec]; decide
example : ¬ spec.post (input [7]) (output [9] 1) := by simp only [spec]; decide
example : spec.post (input [1, 2, 3]) (output [1, 2, 3] 3) := by simp only [spec]; decide
example : ¬ spec.post (input [1, 2, 3]) (output [1, 9, 3] 3) := by simp only [spec]; decide
example : ¬ spec.post (input [1, 2, 3]) (output [3, 2, 1] 3) := by simp only [spec]; decide

/-! ## Refutation

The retained public client t = of_list [10;20], u = set t 1 99,
iter (record argument; on first call ignore (get u 0)) t observes [10;99]. -/

theorem iter_not_ok : ¬ Holds spec prog :=
  not_holds_of_runMain (n := 1000) (hs := [])
    (gv := vals [("len", 2), ("j", 1), ("replacement", 99), ("mode", 1)])
    (contents := arrs [("a", [10, 20])])
    (bad := fun e => e.state.arr "seen" == [10, 99])
    rfl (by simp only [spec, int63]; decide)
    (by
      intro e h hpost
      have hs : e.state.arr "seen" = [10, 99] := by simpa using h
      have ht : e.state.arr "seen" = [10, 20] := hpost.2
      have he : ([10, 99] : List Int) = [10, 20] := hs.symm.trans ht
      have hn : ([10, 99] : List Int) ≠ [10, 20] := by decide
      exact hn he)
    (by decide)

end PersistentArrayIter
