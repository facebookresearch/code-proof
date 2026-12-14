import CallerGenerated3
open OCaml
namespace FlightPA3.Checked

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 4096

abbrev subject : Program := FlightPA3.Caller.program
/-- Sufficient concrete budgets, not universal bounds. -/
def fuel : Nat := 128
def steps : Nat := 600

def values : Except Abrupt Val → Option (Int × Int × Int × Int × Int)
  | .ok (.tuple [.int a,.int b,.int c,.int d,.int e]) => some (a,b,c,d,e)
  | _ => none

theorem values_sound {v : Except Abrupt Val} {a b c d e : Int}
    (h : values v = some (a,b,c,d,e)) :
    v = .ok (.tuple [.int a,.int b,.int c,.int d,.int e]) := by
  unfold values at h
  split at h
  · cases h; rfl
  · contradiction

/-- Invoke the existing interpreter with all generated initializers, retaining state. -/
def execution (reentrant : Bool) : Except Abrupt Val × State :=
  ((do initGlobals subject fuel subject.inits
       callFunc subject fuel 0 "run_case" [.bool reentrant]) : M Val).run.run
    { steps := steps }

theorem execution_result (b : Bool) :
    (execution b).1 = run subject fuel steps "run_case" [.bool b] := rfl

theorem initializer_list : subject.inits = [] := rfl
theorem depth_policy : subject.depthLimit = none ∧ subject.limit = 256 := by
  constructor <;> rfl

theorem complete_named_definitions : subject.funcs.map Func.name =
  ["run_case", "CCPersistentArray.get", "CCPersistentArray.iter",
   "CCPersistentArray.make", "CCPersistentArray.set", "CCPersistentArray.reroot",
   "Array.iter", "CCPersistentArray._reroot", "run_case.lambda1",
   "CCPersistentArray.reroot.lambda1", "CCPersistentArray._reroot.lambda1"] := rfl

theorem control_execution :
    run subject fuel steps "run_case" [.bool false] =
      .ok (.tuple [.int 0,.int 1,.int 2,.int 1,.int 2]) := by
  apply values_sound
  decide +kernel

theorem reentrant_execution :
    run subject fuel steps "run_case" [.bool true] =
      .ok (.tuple [.int 0,.int 0,.int 0,.int 1,.int 2]) := by
  apply values_sound
  decide +kernel

theorem reentrant_not_expected :
    run subject fuel steps "run_case" [.bool true] ≠
      .ok (.tuple [.int 0,.int 1,.int 2,.int 1,.int 2]) := by
  rw [reentrant_execution]
  intro h
  cases h

abbrev Graph3 := (Int × Int × Int) × (String × Int × Int × Nat) ×
  (String × Int × Int × Nat) × (String × Nat) × (Int × Int × Int)

/-- Lossless destructor of the actual five-block final heap shape; no execution code. -/
def heapView : Heap → Option Graph3
  | [[.int a,.int b,.int c], [.tuple [.ctor d1,.int i1,.int v1,.loc n1]],
      [.tuple [.ctor d2,.int i2,.int v2,.loc n2]], [.tuple [.ctor ar,.loc backing]],
      [.list [.int z,.int y,.int x]]] =>
      some ((a,b,c),(d1,i1,v1,n1),(d2,i2,v2,n2),(ar,backing),(z,y,x))
  | _ => none

theorem heapView_sound {h : Heap} {a b c i1 v1 i2 v2 z y x : Int}
    {d1 d2 ar : String} {n1 n2 backing : Nat}
    (eq : heapView h = some ((a,b,c),(d1,i1,v1,n1),(d2,i2,v2,n2),(ar,backing),(z,y,x))) :
    h = [[.int a,.int b,.int c], [.tuple [.ctor d1,.int i1,.int v1,.loc n1]],
      [.tuple [.ctor d2,.int i2,.int v2,.loc n2]], [.tuple [.ctor ar,.loc backing]],
      [.list [.int z,.int y,.int x]]] := by
  unfold heapView at eq
  split at eq
  · cases eq; rfl
  · contradiction

theorem reentrant_final_heap :
    (execution true).2.heap =
      [[.int 0,.int 1,.int 2], [.tuple [.ctor "Diff",.int 1,.int 0,.loc 2]],
       [.tuple [.ctor "Diff",.int 2,.int 0,.loc 3]], [.tuple [.ctor "Array",.loc 0]],
       [.list [.int 0,.int 0,.int 0]]] := by
  apply heapView_sound
  decide +kernel

theorem control_final_heap :
    (execution false).2.heap =
      [[.int 0,.int 1,.int 2], [.tuple [.ctor "Diff",.int 1,.int 0,.loc 2]],
       [.tuple [.ctor "Diff",.int 2,.int 0,.loc 3]], [.tuple [.ctor "Array",.loc 0]],
       [.list [.int 2,.int 1,.int 0]]] := by
  apply heapView_sound
  decide +kernel

theorem concrete_remaining_steps :
    (execution false).2.steps = 374 ∧ (execution true).2.steps = 110 := by
  decide +kernel

#print control_execution
#print reentrant_execution
#print reentrant_not_expected
#print reentrant_final_heap
#print control_final_heap
#print concrete_remaining_steps
#print axioms values_sound
#print axioms heapView_sound
#print axioms execution_result
#print axioms initializer_list
#print axioms depth_policy
#print axioms complete_named_definitions
#print axioms control_execution
#print axioms reentrant_execution
#print axioms reentrant_not_expected
#print axioms reentrant_final_heap
#print axioms control_final_heap
#print axioms concrete_remaining_steps
end FlightPA3.Checked
