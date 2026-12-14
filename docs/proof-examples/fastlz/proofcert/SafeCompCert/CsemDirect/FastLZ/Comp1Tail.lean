import SafeCompCert.CsemDirect.FastLZ.Comp1Inv
import SafeCompCert.CsemDirect.FastLZ.CompLiteral
import SafeCompCert.CsemDirect.FastLZ.CompPatch
namespace SafeCompCert.CsemDirect.FastLZ
open CompCert WP
open SafeCompCert.FastLZRef SafeCompCert.FastLZ.RefEncode
open SafeCompCert.FastLZ.RefComp SafeCompCert.FastLZ.RefStep1
open SafeCompCert.FastLZ.RefLoop1
open SafeCompCert.Testing.FastLZSrc (fn_fastlz1_compress)
set_option maxRecDepth 100000

def c1TailWhile : Statement := compHead (compSeqTail c1TailStmt)

def c1TailFinal : Statement := compSeqTail (compSeqTail c1TailStmt)

theorem c1TailWhile_eq : ∃ a b, c1TailWhile = .Swhile a b := ⟨_, _, rfl⟩

private theorem c1_tail_post {ge : CGenv} {e : CEnv} {m₀ m m' : Mem} {x : CompX}
    {s : CompS} {vs : List (Option Val)} {v : Val}
    (h13 : 13 ≤ x.input.length) (hbi : x.bi < m₀.nextblock)
    (hbo : x.bo < m₀.nextblock) (hstate : compress1State x.input = s)
    (hv : v = .Vint (Wrd.repr 32 (finalBytes s).length))
    (hB : CompMem x m₀ (finalWritten s) s.htab m)
    (hL : Loc ge fn_fastlz1_compress e m₀ (compFp x (physLen s)) m vs)
    (hu : Mem.UnchangedOn (fun b o => ¬ compFp x (physLen s) b o) m₀ m')
    (hu' : Mem.UnchangedOn (fun b _ => b < m₀.nextblock) m m') :
    CompBufPost (compress1 x.input) (compress1Written x.input) x m₀ E0 v m' := by
  have h1 : compress1 x.input = finalBytes s := by
    unfold compress1
    simp only [show x.input.length ≠ 0 by omega,
      show ¬ x.input.length < 4 by omega, ↓reduceIte, hstate]
  have h2 : compress1Written x.input = finalWritten s := by
    unfold compress1Written
    simp only [show ¬ x.input.length < 4 by omega, ↓reduceIte, hstate]
  rw [h1, h2]
  refine ⟨rfl, hv, nBytesIn_unchanged_lt hB.out_in hu' hbo (validBlock_of_loc hL hbo),
    nBytesIn_unchanged_lt hB.input_in hu' hbi (validBlock_of_loc hL hbi), ⟨?_⟩,
    pk_ret hB.pk hu', writable_unchanged_entry hB.wr hu' (validBlock_of_loc hL hbo) hbo⟩
  rwa [finalWritten_length]

private theorem c1_tail_final {c : Ctx} {N : Nat} {e : CEnv} {m₀ : Mem}
    {args : List Val} {x : CompX} (P : CompFixed m₀ args x) {s : CompS} {m : Mem}
    (hstate : compress1State x.input = s)
    (hP : C1State c.ge e m₀ x (x.input.length - 1) s m) :
    WpA c (fun t v m' => CompBufPost (compress1 x.input)
      (compress1Written x.input) x m₀ t v m') N E0
      (.State fn_fastlz1_compress c1TailFinal .Kstop e m) := by
  obtain ⟨hinv, hB, hL⟩ := hP
  have hcap : physLen s ≤ x.cap := comp_physLen_le_cap P hinv
  intro j hj
  show Wp c _ j E0 (.State fn_fastlz1_compress
    (.Ssequence compPatchStmt (compDrop 3 c1TailStmt)) .Kstop e m)
  refine wp_det det_seq ?_
  refine comp_patch (Or.inl rfl) P hinv.pending_lt hcap (Nat.le_refl _) hB hL
    (fun m hM hout hL => ?_) j hj
  intro i hi
  refine wp_det det_skip_seq ?_
  have hB : CompMem x m₀ (finalWritten s) s.htab m :=
    ⟨hM.input_in, hout, hM.wr, hM.tab, hM.pk⟩
  comp_stmt
  csp_steps
  csp_simple
  csp_int
  refine wp_ret_loc hL rfl semCast_long_i32 ?_
  intro m' hu hu'
  exact c1_tail_post P.len13 P.bi_lt P.bo_lt hstate rfl hB hL hu hu'

private theorem c1_tail_loop {c : Ctx} {N : Nat} {e : CEnv} {m₀ : Mem}
    {args : List Val} {x : CompX} (P : CompFixed m₀ args x) {f : Nat} {s : CompS} {m : Mem}
    (hres : compress1State x.input
      = leftoverAux x.input x.input.length f s)
    (hfuel : x.input.length - s.ip < f)
    (hP : C1State c.ge e m₀ x (x.input.length - 1) s m) :
    WpA c (fun t v m' => CompBufPost (compress1 x.input)
      (compress1Written x.input) x m₀ t v m') N E0
      (.State fn_fastlz1_compress c1TailWhile (.Kseq c1TailFinal .Kstop) e m) := by
  obtain ⟨hinv, hB, hL⟩ := hP
  show WpA c _ N E0 (.State fn_fastlz1_compress compLeftoverWhile
    (.Kseq c1TailFinal .Kstop) e m)
  refine comp_leftover (R := fun _ => True) (Or.inl rfl) P (fun _ _ => trivial)
    hinv trivial hB hL hres (by have := hinv.ip_le; omega)
    fun m hinv _ hB hL _ => ?_
  exact wpA_det det_skip_seq (c1_tail_final P rfl ⟨hinv, hB, hL⟩)

theorem c1_tail {c : Ctx} {N : Nat} {e : CEnv} {m₀ : Mem} {args : List Val}
    {x : CompX} (P : CompFixed m₀ args x) {s : CompS} {m : Mem}
    (hres : compress1State x.input = leftoverAux x.input x.input.length
      (x.input.length + 1) s)
    (hP : C1State c.ge e m₀ x (x.input.length - 2) s m) :
    WpA c (fun t v m' => CompBufPost (compress1 x.input)
      (compress1Written x.input) x m₀ t v m') N E0
      (.State fn_fastlz1_compress c1TailStmt .Kstop e m) := by
  obtain ⟨hinv, hB, hL⟩ := hP
  have h13 := P.len13
  intro j hj
  unfold c1TailStmt c1M comp1Main comp1Rest
  c1_expose
  csp_steps
  csp_incr'
  intro m hL hs
  have hB := hB.store_local P (by decide) hs
  c1_vs at hL
  rw [show x.input.length - 2 + 1 = x.input.length - 1 by omega] at hL
  csp_steps
  exact c1_tail_loop P hres (by omega) ⟨hinv, hB, hL⟩ j hj

end SafeCompCert.CsemDirect.FastLZ
