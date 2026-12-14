import Final

open LHL LHL.Interp
open PersistentArrayIter

namespace PersistentArrayScopeAudit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-! ## The normal program entry -/

/-- The entry state of `prog` with `len = 3`, `j`, `replacement = r`, `mode`
    and `a = [0,1,2]` (every other global `0`, `seen` all zeros). -/
def initial (j r mode : Int) : State := entry 3 j r mode [0,1,2]

/-- `main` is the procedure `prog` runs. -/
theorem prog_main : findProc prog.procs prog.main = some main := rfl

/-- `Runs j r mode o`: running `main` from `initial j r mode` can end in `o`. -/
def Runs (j r mode : Int) (o : Except Fault Exit) : Prop :=
  BigStep prog.table main.body (initial j r mode) o

theorem entry_exact (j r mode : Int) : IsEntryState prog (initial j r mode) :=
  isEntryState_mkEntry rfl _ _

theorem entry_arrays (j r mode : Int) :
    (initial j r mode).arr "a" = [0,1,2] ∧
    (initial j r mode).arr "seen" = [0,0,0] ∧
    (initial j r mode).gv "len" = 3 ∧
    (initial j r mode).gv "j" = j ∧
    (initial j r mode).gv "replacement" = r ∧
    (initial j r mode).gv "mode" = mode := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem legal_entry (j r mode : Int) (hj : 0 ≤ j ∧ j < 3)
    (hr : int63 r) (hm : mode = 0 ∨ mode = 1) :
    spec.pre (initial j r mode) := by
  change 0 ≤ (3 : Int) ∧ 3 ≤ 4096 ∧
    (3 = 0 ∧ j = 0 ∨ 0 < 3 ∧ 0 ≤ j ∧ j < 3) ∧
    (mode = 0 ∨ mode = 1) ∧ int63 r ∧
    (∀ x ∈ ([0,1,2] : List Int), int63 x)
  refine ⟨by decide, by decide, Or.inr ⟨by decide, hj⟩, hm, hr, ?_⟩
  simp [int63]

/-! ## Symbolic runs -/

def observe : Res → Option (Int × List Int)
  | .done (.ok e, _) => some (e.state.gv "count", e.state.arr "seen")
  | _ => none

theorem observed_j0_m0 (r : Int) :
    observe (runMain prog 1000 (initial 0 r 0) []) = some (3,[0,1,2]) := by rfl

theorem observed_j1_m0 (r : Int) :
    observe (runMain prog 1000 (initial 1 r 0) []) = some (3,[0,1,2]) := by rfl

theorem observed_j2_m0 (r : Int) :
    observe (runMain prog 1000 (initial 2 r 0) []) = some (3,[0,1,2]) := by rfl

theorem observed_j0_m1 (r : Int) :
    observe (runMain prog 1000 (initial 0 r 1) []) = some (3,[0,1,2]) := by rfl

theorem observed_j1_m1 (r : Int) :
    observe (runMain prog 1000 (initial 1 r 1) []) = some (3,[0,r,2]) := by rfl

theorem observed_j2_m1 (r : Int) :
    observe (runMain prog 1000 (initial 2 r 1) []) = some (3,[0,1,r]) := by rfl

def expected (j r mode : Int) : List Int :=
  if mode = 0 then [0,1,2]
  else if j = 1 then [0,r,2]
  else if j = 2 then [0,1,r]
  else [0,1,2]

theorem observed_all (j r mode : Int) (hj : 0 ≤ j ∧ j < 3)
    (hm : mode = 0 ∨ mode = 1) :
    observe (runMain prog 1000 (initial j r mode) []) = some (3,expected j r mode) := by
  have cases_j : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases cases_j with rfl | rfl | rfl <;> rcases hm with rfl | rfl
  · simpa [expected] using observed_j0_m0 r
  · simpa [expected] using observed_j0_m1 r
  · simpa [expected] using observed_j1_m0 r
  · simpa [expected] using observed_j1_m1 r
  · simpa [expected] using observed_j2_m0 r
  · simpa [expected] using observed_j2_m1 r

theorem observe_sound {j r mode : Int} {xs : List Int}
    (h : observe (runMain prog 1000 (initial j r mode) []) = some (3,xs)) :
    ∃ e, Runs j r mode (.ok e) ∧ e.state.gv "count" = 3 ∧ e.state.arr "seen" = xs := by
  have hr : runMain prog 1000 (initial j r mode) [] =
      run 1000 prog.table main.body (initial j r mode) [] := rfl
  rw [hr] at h
  match he : run 1000 prog.table main.body (initial j r mode) [] with
  | .done (.ok e, hs') =>
    rw [he] at h
    refine ⟨e, run_sound he, ?_⟩
    simpa only [observe, Option.some.injEq, Prod.mk.injEq] using h
  | .done (.error _, _) => rw [he] at h; simp [observe] at h
  | .blocked => rw [he] at h; simp [observe] at h
  | .outOfFuel => rw [he] at h; simp [observe] at h

/-! ## Determinism of havoc-free programs -/

/-- A command that executes no `HAVOC`. -/
def havocFree : Cmd → Bool
  | .havocL _ | .havocG _ => false
  | .seq c₁ c₂ | .ite _ c₁ c₂ => havocFree c₁ && havocFree c₂
  | .whileDo _ c => havocFree c
  | _ => true

/-- Every procedure body of `F` is havoc-free. -/
def TableHavocFree (F : ProcTable) : Prop :=
  ∀ p proc, F p = some proc → havocFree proc.body = true

theorem tableHavocFree_of {procs : List (PName × Proc)}
    (h : procs.all (fun q => havocFree q.2.body) = true) : TableHavocFree (tableOf procs) := by
  intro p proc hp
  induction procs with
  | nil => simp [tableOf, findProc] at hp
  | cons hd t ih =>
    obtain ⟨p', proc'⟩ := hd
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [tableOf, findProc] at hp
    split at hp
    · cases hp; exact h.1
    · exact ih h.2 hp

/-- A havoc-free command has at most one outcome from a given state, when
    every procedure it can call is havoc-free too. -/
theorem bigStep_det {F : ProcTable} (hF : TableHavocFree F) {c : Cmd} {σ : State}
    {o₁ : Except Fault Exit} (h₁ : BigStep F c σ o₁) :
    havocFree c = true → ∀ {o₂}, BigStep F c σ o₂ → o₁ = o₂ := by
  induction h₁ with
  | havocL => intro hc; simp [havocFree] at hc
  | havocG => intro hc; simp [havocFree] at hc
  | call_err_body ha hp _ ih =>
    intro _ o₂ h₂
    cases h₂ with
    | call_err_args ha' => rw [ha] at ha'; cases ha'
    | call_undef _ hp' => rw [hp] at hp'; cases hp'
    | call_err_body ha' hp' hb' =>
      rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'; cases ih (hF _ _ hp) hb'; rfl
    | call_ok ha' hp' hb' =>
      rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'; cases ih (hF _ _ hp) hb'
  | call_ok ha hp _ ih =>
    intro _ o₂ h₂
    cases h₂ with
    | call_err_args ha' => rw [ha] at ha'; cases ha'
    | call_undef _ hp' => rw [hp] at hp'; cases hp'
    | call_err_body ha' hp' hb' =>
      rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'; cases ih (hF _ _ hp) hb'
    | call_ok ha' hp' hb' =>
      rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'; cases ih (hF _ _ hp) hb'; rfl
  | lcall_err_body ha hp _ ih =>
    intro _ o₂ h₂
    cases h₂ with
    | lcall_err_args ha' => rw [ha] at ha'; cases ha'
    | lcall_undef _ hp' => rw [hp] at hp'; cases hp'
    | lcall_err_body ha' hp' hb' =>
      rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'; cases ih (hF _ _ hp) hb'; rfl
    | lcall_ok ha' hp' hb' =>
      rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'; cases ih (hF _ _ hp) hb'
    | lcall_noval ha' hp' hb' _ =>
      rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'; cases ih (hF _ _ hp) hb'
  | lcall_ok ha hp _ ih =>
    intro _ o₂ h₂
    cases h₂ with
    | lcall_err_args ha' => rw [ha] at ha'; cases ha'
    | lcall_undef _ hp' => rw [hp] at hp'; cases hp'
    | lcall_err_body ha' hp' hb' =>
      rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'; cases ih (hF _ _ hp) hb'
    | lcall_ok ha' hp' hb' =>
      rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'; cases ih (hF _ _ hp) hb'; rfl
    | lcall_noval ha' hp' hb' hnv =>
      rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'; cases ih (hF _ _ hp) hb'
      simp [Exit.retVal] at hnv
  | lcall_noval ha hp _ hnv ih =>
    intro _ o₂ h₂
    cases h₂ with
    | lcall_err_args ha' => rw [ha] at ha'; cases ha'
    | lcall_undef _ hp' => rw [hp] at hp'; cases hp'
    | lcall_err_body ha' hp' hb' =>
      rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'; cases ih (hF _ _ hp) hb'
    | lcall_ok ha' hp' hb' =>
      rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'; cases ih (hF _ _ hp) hb'
      simp [Exit.retVal] at hnv
    | lcall_noval => rfl
  | seq_err _ ih =>
    intro hc o₂ h₂
    simp only [havocFree, Bool.and_eq_true] at hc
    cases h₂ with
    | seq_err h' => cases ih hc.1 h'; rfl
    | seq_ret h' => cases ih hc.1 h'
    | seq_ok h' _ => cases ih hc.1 h'
  | seq_ret _ ih =>
    intro hc o₂ h₂
    simp only [havocFree, Bool.and_eq_true] at hc
    cases h₂ with
    | seq_err h' => cases ih hc.1 h'
    | seq_ret h' => cases ih hc.1 h'; rfl
    | seq_ok h' _ => cases ih hc.1 h'
  | seq_ok _ _ ih₁ ih₂ =>
    intro hc o₂ h₂
    simp only [havocFree, Bool.and_eq_true] at hc
    cases h₂ with
    | seq_err h' => cases ih₁ hc.1 h'
    | seq_ret h' => cases ih₁ hc.1 h'
    | seq_ok h₁' h₂' => cases ih₁ hc.1 h₁'; exact ih₂ hc.2 h₂'
  | ite_true hb _ ih =>
    intro hc o₂ h₂
    simp only [havocFree, Bool.and_eq_true] at hc
    cases h₂ with
    | ite_err hb' => rw [hb] at hb'; cases hb'
    | ite_true _ h' => exact ih hc.1 h'
    | ite_false hb' _ => rw [hb] at hb'; cases hb'
  | ite_false hb _ ih =>
    intro hc o₂ h₂
    simp only [havocFree, Bool.and_eq_true] at hc
    cases h₂ with
    | ite_err hb' => rw [hb] at hb'; cases hb'
    | ite_true hb' _ => rw [hb] at hb'; cases hb'
    | ite_false _ h' => exact ih hc.2 h'
  | while_true_ok hb _ _ ih₁ ih₂ =>
    intro hc o₂ h₂
    have hc' := hc
    simp only [havocFree] at hc'
    cases h₂ with
    | while_err hb' => rw [hb] at hb'; cases hb'
    | while_false hb' => rw [hb] at hb'; cases hb'
    | while_true_ok _ h' hw' => cases ih₁ hc' h'; exact ih₂ hc hw'
    | while_true_ret _ h' => cases ih₁ hc' h'
    | while_true_err _ h' => cases ih₁ hc' h'
  | while_true_ret hb _ ih =>
    intro hc o₂ h₂
    simp only [havocFree] at hc
    cases h₂ with
    | while_err hb' => rw [hb] at hb'; cases hb'
    | while_false hb' => rw [hb] at hb'; cases hb'
    | while_true_ok _ h' _ => cases ih hc h'
    | while_true_ret _ h' => cases ih hc h'; rfl
    | while_true_err _ h' => cases ih hc h'
  | while_true_err hb _ ih =>
    intro hc o₂ h₂
    simp only [havocFree] at hc
    cases h₂ with
    | while_err hb' => rw [hb] at hb'; cases hb'
    | while_false hb' => rw [hb] at hb'; cases hb'
    | while_true_ok _ h' _ => cases ih hc h'
    | while_true_ret _ h' => cases ih hc h'
    | while_true_err _ h' => cases ih hc h'; rfl
  | store_oob hi _ hb =>
    intro _ o₂ h₂
    cases h₂ with
    | store_ok hi' _ h0 hl => rw [hi] at hi'; cases hi'; exact absurd ⟨h0, hl⟩ hb
    | _ => simp_all
  | _ => intro _ o₂ h₂; cases h₂ <;> simp_all

theorem prog_havocFree : prog.procs.all (fun q => havocFree q.2.body) = true := by decide

/-! ## The exclusion -/

/-- Every allowed run has the exact same terminating observation. Replacement is
    arbitrary Int: the result is stronger than the declared int63 restriction. -/
theorem all_runs_exact (j r mode : Int) (hj : 0 ≤ j ∧ j < 3)
    (hm : mode = 0 ∨ mode = 1) {o : Except Fault Exit} (ho : Runs j r mode o) :
    ∃ e, o = .ok e ∧ e.state.gv "count" = 3 ∧ e.state.arr "seen" = expected j r mode := by
  obtain ⟨e, he, hc, ha⟩ := observe_sound (observed_all j r mode hj hm)
  have hdet := bigStep_det (tableHavocFree_of prog_havocFree) he rfl ho
  exact ⟨e, hdet.symm, hc, ha⟩

theorem expected_ne_zeros (j r mode : Int) :
    expected j r mode ≠ [0,0,0] := by
  unfold expected
  split <;> try decide
  split <;> try simp
  split <;> simp

/-- Relational exclusion, not just failure of a bounded search. -/
theorem no_zero_trace (j r mode : Int) (hj : 0 ≤ j ∧ j < 3)
    (hm : mode = 0 ∨ mode = 1) (e : Exit)
    (he : Runs j r mode (.ok e)) :
    e.state.arr "seen" ≠ [0,0,0] := by
  obtain ⟨t, ht, _, ha⟩ := all_runs_exact j r mode hj hm he
  have he' : e = t := by injection ht
  subst t
  rw [ha]
  exact expected_ne_zeros j r mode

/-- Exactly the requested declared domain, all legal replacements quantified. -/
theorem declared_family_excludes_zero_trace :
    ∀ (j r mode : Int), 0 ≤ j ∧ j < 3 → int63 r → mode = 0 ∨ mode = 1 →
      ∀ e : Exit, Runs j r mode (.ok e) →
        e.state.arr "seen" ≠ [0,0,0] := by
  intro j r mode hj _hr hm e he
  exact no_zero_trace j r mode hj hm e he

#print axioms observed_all
#print axioms all_runs_exact
#print axioms declared_family_excludes_zero_trace
#check entry_exact
#check legal_entry
#check all_runs_exact
#check declared_family_excludes_zero_trace

end PersistentArrayScopeAudit
