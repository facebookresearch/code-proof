import SafeCompCert.CsemDirect.FastLZ.Hash
import SafeCompCert.CsemDirect.WP.LocalMem
import SafeCompCert.CsemDirect.WP.Triple
import SafeCompCert.Testing.FastLZSrc

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP SafeCompCert.FastLZRef

variable {m m' : Mem} {bh bi : Block} {oi : Ptrofs} {t : Htab}

structure TabAt (m : Mem) (bh bi : Block) (oi : Ptrofs) (t : Htab) : Prop where
  load : ∀ k, k < 8192 → Mem.load .Mptr m bh (8 * k : Nat) = some (ptrAt bi oi (t k))
  writable : ∀ k, k < 8192 → Mem.validAccess m .Mptr bh (8 * k : Nat) .Writable = true

structure TabInit (m : Mem) (bh bi : Block) (oi : Ptrofs) (n : Nat) : Prop where
  load : ∀ k, k < n → Mem.load .Mptr m bh (8 * k : Nat) = some (ptrAt bi oi 0)
  writable : ∀ k, k < 8192 → Mem.validAccess m .Mptr bh (8 * k : Nat) .Writable = true

theorem unsigned_tabOffset {k : Nat} (hk : k < 8192) :
    Ptrofs.unsigned (Ptrofs.repr (8 * k : Nat)) = (8 * k : Nat) :=
  unsigned_repr ⟨by omega, by omega⟩

private theorem tab_disjoint {j k : Nat} (h : j ≠ k) :
    bh ≠ bh ∨ (8 * j : Nat) + MemoryChunk.Mptr.size ≤ (8 * k : Nat) ∨
      (8 * k : Nat) + MemoryChunk.Mptr.size ≤ (8 * j : Nat) := by
  show _ ∨ ((8 * j : Nat) : Int) + 8 ≤ ((8 * k : Nat) : Int) ∨
      ((8 * k : Nat) : Int) + 8 ≤ ((8 * j : Nat) : Int)
  omega

theorem semAdd_htab {ce : CompositeEnv} {ty : CType} {a a' ai : Attr} {k : Nat}
    (hk : k < 8192) :
    semBinaryOperation ce .Oadd (.Vptr bh Ptrofs.zero) (.Tarray (.Tpointer ty a) 8192 a')
      (.Vint (Wrd.repr 32 k)) (.Tint .I32 .Unsigned ai) m =
      some (.Vptr bh (Ptrofs.repr (8 * k : Nat))) := by
  show some (Val.Vptr bh (Ptrofs.add Ptrofs.zero
    (Ptrofs.mul (Ptrofs.repr 8) (ptrofsOfInt .Unsigned (Wrd.repr 32 k))))) = _
  rw [ptrofsOfInt_unsigned, ofIntu_repr ⟨by omega, by omega⟩, ptrofs_mul_repr]
  congr 3
  show Ptrofs.add Ptrofs.zero (Ptrofs.repr (8 * (k : Int))) = _
  rw [show Ptrofs.zero = Ptrofs.repr 0 from rfl, ptrofs_add_repr]
  congr 1
  omega

theorem semLt_u32_nat {ce : CompositeEnv} {a a' : Attr} {k n : Nat}
    (hk : k < 4294967296) (hn : n < 4294967296) :
    semBinaryOperation ce .Olt (.Vint (Wrd.repr 32 k)) (.Tint .I32 .Unsigned a)
      (.Vint (Wrd.repr 32 n)) (.Tint .I32 .Signed a') m =
      some (Val.ofBool (decide (k < n))) := by
  show some (Val.ofBool (Wrd.cmpu .Clt (Wrd.repr 32 k) (Wrd.repr 32 n))) = _
  rw [show Wrd.cmpu .Clt (Wrd.repr 32 (k : Int)) (Wrd.repr 32 (n : Int))
      = decide ((k : Int) < n) from
    ltu_repr ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
  by_cases h : k < n <;> simp [h] <;> omega

theorem semLt_u32_8192 {ce : CompositeEnv} {a a' : Attr} {k : Nat} (hk : k < 4294967296) :
    semBinaryOperation ce .Olt (.Vint (Wrd.repr 32 k)) (.Tint .I32 .Unsigned a)
      (.Vint (Wrd.repr 32 8192)) (.Tint .I32 .Signed a') m =
      some (Val.ofBool (decide (k < 8192))) :=
  semLt_u32_nat (n := 8192) hk (by omega)

theorem semLt_u32_7 {ce : CompositeEnv} {a a' : Attr} {k : Nat} (hk : k < 4294967296) :
    semBinaryOperation ce .Olt (.Vint (Wrd.repr 32 k)) (.Tint .I32 .Unsigned a)
      (.Vint (Wrd.repr 32 7)) (.Tint .I32 .Signed a') m =
      some (Val.ofBool (decide (k < 7))) :=
  semLt_u32_nat (n := 7) hk (by omega)

theorem semLt_u32_8 {ce : CompositeEnv} {a a' : Attr} {k : Nat} (hk : k < 4294967296) :
    semBinaryOperation ce .Olt (.Vint (Wrd.repr 32 k)) (.Tint .I32 .Unsigned a)
      (.Vint (Wrd.repr 32 8)) (.Tint .I32 .Signed a') m =
      some (Val.ofBool (decide (k < 8))) :=
  semLt_u32_nat (n := 8) hk (by omega)

theorem semAdd_u32_1 {ce : CompositeEnv} {a a' : Attr} {k : Nat} :
    semBinaryOperation ce .Oadd (.Vint (Wrd.repr 32 k)) (.Tint .I32 .Unsigned a)
      (.Vint (Wrd.repr 32 1)) (.Tint .I32 .Signed a') m =
      some (.Vint (Wrd.repr 32 (k + 1))) := by
  show some (Val.Vint (Wrd.add (Wrd.repr 32 k) (Wrd.repr 32 1))) = _
  rw [add_repr]

section MetaCode
open Lean Meta Elab Tactic

elab "csp_htab_goal" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (_, lhs, _) := t.eq? | throwError "csp_htab_goal: not an equation"
  unless lhs.isAppOfArity ``semBinaryOperation 7 &&
      (lhs.getArg! 1).constName? == some ``BinaryOperation.Oadd do
    throwError "csp_htab_goal: not an addition"
  let v ← whnfR (lhs.getArg! 2)
  unless v.isAppOfArity ``Val.Vptr 2 && (v.getArg! 1).isConstOf ``Ptrofs.zero do
    throwError "csp_htab_goal: not a block at offset zero"

elab "csp_ptrAt_goal" op:ident : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (_, lhs, _) := t.eq? | throwError "csp_ptrAt_goal: not an equation"
  unless lhs.isAppOfArity ``semBinaryOperation 7 &&
      (lhs.getArg! 1).constName? == some ((``BinaryOperation).append op.getId.eraseMacroScopes) do
    throwError "csp_ptrAt_goal: not this binary operation"
  let v ← whnfR (lhs.getArg! 2)
  unless v.isAppOfArity ``Val.Vptr 2 do
    throwError "csp_ptrAt_goal: not a pointer"
  let off ← whnfR (v.getArg! 1)
  unless off.isAppOfArity ``Ptrofs.add 2 do
    throwError "csp_ptrAt_goal: not a canonical pointer"

end MetaCode

macro_rules | `(tactic| csp_fact) => `(tactic| first
  | (csp_htab_goal; refine semAdd_htab ?_ <;> omega)
  | (csp_binop_goal Olt; refine semLt_u32_8192 ?_ <;> omega)
  | exact semAdd_u32_1)

theorem TabAt.loadv (h : TabAt m bh bi oi t) {k : Nat} (hk : k < 8192) :
    Mem.loadv .Mptr m (.Vptr bh (Ptrofs.repr (8 * k : Nat))) = some (ptrAt bi oi (t k)) := by
  simp only [Mem.loadv, unsigned_tabOffset hk]
  exact h.load k hk

theorem TabAt.writable_at (h : TabAt m bh bi oi t) {k : Nat} (hk : k < 8192) :
    Mem.validAccess m .Mptr bh (Ptrofs.unsigned (Ptrofs.repr (8 * k : Nat))) .Writable =
      true := by
  rw [unsigned_tabOffset hk]
  exact h.writable k hk

theorem TabInit.writable_at {n : Nat} (h : TabInit m bh bi oi n) {k : Nat} (hk : k < 8192) :
    Mem.validAccess m .Mptr bh (Ptrofs.unsigned (Ptrofs.repr (8 * k : Nat))) .Writable =
      true := by
  rw [unsigned_tabOffset hk]
  exact h.writable k hk

theorem TabAt.store (h : TabAt m bh bi oi t) {k p : Nat} (hk : k < 8192) (hpos : 1 ≤ bh)
    (hs : Mem.store .Mptr m bh (Ptrofs.unsigned (Ptrofs.repr (8 * k : Nat)))
      (ptrAt bi oi p) = some m') :
    TabAt m' bh bi oi (htabUpdate t k p) := by
  rw [unsigned_tabOffset hk] at hs
  refine ⟨fun j hj => ?_, fun j hj => validAccess_store hs (h.writable j hj)⟩
  by_cases hjk : j = k
  · subst hjk
    have := Mem.load_store_same hpos hs
    simpa [htabUpdate, loadResult_ptr] using this
  · rw [show htabUpdate t k p j = t j by simp [htabUpdate, hjk]]
    exact Mem.load_store_other hpos hs (h.load j hj) (tab_disjoint hjk)

theorem TabInit.store_succ {n : Nat} (h : TabInit m bh bi oi n) (hn : n < 8192)
    (hpos : 1 ≤ bh)
    (hs : Mem.store .Mptr m bh (Ptrofs.unsigned (Ptrofs.repr (8 * n : Nat)))
      (ptrAt bi oi 0) = some m') :
    TabInit m' bh bi oi (n + 1) := by
  rw [unsigned_tabOffset hn] at hs
  refine ⟨fun j hj => ?_, fun j hj => validAccess_store hs (h.writable j hj)⟩
  by_cases hjn : j = n
  · subst hjn
    have := Mem.load_store_same hpos hs
    rwa [loadResult_ptr] at this
  · exact Mem.load_store_other hpos hs (h.load j (by omega)) (tab_disjoint hjn)

theorem TabInit.tabAt (h : TabInit m bh bi oi 8192) : TabAt m bh bi oi (fun _ => 0) :=
  ⟨h.load, h.writable⟩

theorem TabAt.store_other {chunk : MemoryChunk} {b' : Block} {o' : Int} {v : Val}
    (h : TabAt m bh bi oi t) (hpos : 1 ≤ b') (hs : Mem.store chunk m b' o' v = some m')
    (hne : bh ≠ b') : TabAt m' bh bi oi t :=
  ⟨fun j hj => Mem.load_store_other hpos hs (h.load j hj) (.inl hne),
    fun j hj => validAccess_store hs (h.writable j hj)⟩

theorem TabInit.store_other {n : Nat} {chunk : MemoryChunk} {b' : Block} {o' : Int}
    {v : Val} (h : TabInit m bh bi oi n) (hpos : 1 ≤ b')
    (hs : Mem.store chunk m b' o' v = some m') (hne : bh ≠ b') : TabInit m' bh bi oi n :=
  ⟨fun j hj => Mem.load_store_other hpos hs (h.load j hj) (.inl hne),
    fun j hj => validAccess_store hs (h.writable j hj)⟩

theorem tabInit_local {ge : CGenv} {f : Function} {e : CEnv} {m₀ : Mem}
    {W : Mem.LocPred} {vs : List (Option Val)} {j : Nat}
    (hL : Loc ge f e m₀ W m vs) (hj : j < (decls f).length)
    (hsz : 65536 ≤ sizeof ge.genvCenv (decls f)[j].2) :
    TabInit m (m₀.nextblock + j) bi oi 0 := by
  refine ⟨fun k hk => absurd hk (by omega), fun k hk => ?_⟩
  have h := hL.cellsWritable_local (chunk := .Mptr) (n := 8192) hj
    (by show (8 : Int) * 8192 ≤ _; omega) (by decide) hk
  have e : ((8 * k : Nat) : Int) = 0 + MemoryChunk.Mptr.size * k := by
    show _ = 0 + (8 : Int) * k; omega
  rw [e]
  exact h

section Init

open SafeCompCert.Testing.FastLZSrc

set_option maxRecDepth 100000

theorem decls_compressors : decls fn_fastlz1_compress = decls fn_fastlz2_compress := rfl

abbrev htabInitStmt : Statement :=
  .Sfor
    (.Sdo (.Eassign (.Evar 22325201 T2) (.Eval (.Vint (Wrd.repr 32 0)) T7) T2))
    (.Ebinop .Olt (.Evalof (.Evar 22325201 T2) T2)
      (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T7)
        (.Eval (.Vint (Wrd.repr 32 13)) T7) T7) T7)
    (.Sdo (.Eassignop .Oadd (.Evar 22325201 T2) (.Eval (.Vint (Wrd.repr 32 1)) T7) T2 T2))
    (.Sdo (.Eassign (.Ederef (.Ebinop .Oadd (.Evalof (.Evar 19703633 T16) T16)
      (.Evalof (.Evar 22325201 T2) T2) T17) T15) (.Evalof (.Evar 5714 T15) T15) T15))

variable {c : Ctx} {Q : Trace → Val → Mem → Prop} {f : Function} {e : CEnv} {m₀ : Mem}
  {W : Mem.LocPred} {x0 x1 x2 x4 x5 x6 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 : Option Val}

theorem htabInit_triple (hf : f = fn_fastlz1_compress ∨ f = fn_fastlz2_compress)
    {Qb Qc : Trace → Mem → Prop} :
    Triple c Q f e
      (fun t m => t = E0 ∧ Loc c.ge f e m₀ W m
        [x0, x1, x2, some (ptrAt bi oi 0), x4, x5, x6, none, x8, x9, x10, x11, x12, x13,
          x14, x15, x16, x17])
      htabInitStmt
      (fun t m => t = E0 ∧ Loc c.ge f e m₀ W m
          [x0, x1, x2, some (ptrAt bi oi 0), x4, x5, x6, none,
            some (.Vint (Wrd.repr 32 (8192 : Nat))), x9, x10, x11, x12, x13, x14, x15, x16,
            x17] ∧
        TabAt m (m₀.nextblock + 7) bi oi (fun _ => 0))
      Qb Qc := by
  let Vs : Nat → List (Option Val) := fun k =>
    [x0, x1, x2, some (ptrAt bi oi 0), x4, x5, x6, none, some (.Vint (Wrd.repr 32 k)),
      x9, x10, x11, x12, x13, x14, x15, x16, x17]
  let I : Trace → Mem → Prop := fun t m => t = E0 ∧ ∃ k, k ≤ 8192 ∧
    Loc c.ge f e m₀ W m (Vs k) ∧ TabInit m (m₀.nextblock + 7) bi oi k
  let Pb : Trace → Mem → Prop := fun t m => t = E0 ∧ ∃ k, k < 8192 ∧
    Loc c.ge f e m₀ W m (Vs k) ∧ TabInit m (m₀.nextblock + 7) bi oi k
  let J : Trace → Mem → Prop := fun t m => t = E0 ∧ ∃ k, k < 8192 ∧
    Loc c.ge f e m₀ W m (Vs k) ∧ TabInit m (m₀.nextblock + 7) bi oi (k + 1)
  let Qv : Val → Trace → Mem → Prop := fun v t m => t = E0 ∧ ∃ k, k ≤ 8192 ∧
    Loc c.ge f e m₀ W m (Vs k) ∧ TabInit m (m₀.nextblock + 7) bi oi k ∧
    v = Val.ofBool (decide (k < 8192))
  rcases hf with rfl | rfl <;> {
    refine triple_for (I := I) (by intro h; cases h) ?_
      (triple_for_loop (Pb := Pb) (J := J) (Qv := Qv) ?_ ?_ ?_ ?_)
    ·
      apply triple_do
      rintro k' N hcont t mi ⟨rfl, hL⟩ j hj
      csp_set'
      intro m' hL' _
      exact hcont _ _ _ ⟨rfl, 0, by omega, hL',
        tabInit_local hL' (by decide) (Int.le_refl _)⟩ j hj
    ·
      rintro k' N hcont t mi ⟨rfl, k, hk, hL, hT⟩ j hj
      csp_simple
      exact hcont _ _ _ ⟨rfl, k, hk, hL, hT, rfl⟩ j hj
    · rintro v t mi ⟨rfl, k, hk, hL, hT, rfl⟩
      refine ⟨decide (k < 8192), boolVal_ofBool _ _ _ _, fun h => ?_, fun h => ?_⟩
      · exact ⟨rfl, k, by simpa using h, hL, hT⟩
      · have : k = 8192 := by simp at h; omega
        subst this
        exact ⟨rfl, hL, hT.tabAt⟩
    ·
      apply triple_do
      rintro k' N hcont t mi ⟨rfl, k, hk, hL, hT⟩ j hj
      csp_store
      · exact hT.writable_at hk
      · intro m' hs
        exact hcont _ _ _ ⟨rfl, k, hk, hL.store_mem' hs rfl,
          hT.store_succ hk (hL.local_pos 7) hs⟩ j hj
    ·
      apply triple_do
      rintro k' N hcont t mi ⟨rfl, k, hk, hL, hT⟩ j hj
      csp_assignop'
      intro m' hL' hs
      exact hcont _ _ _ ⟨rfl, k + 1, by omega, hL',
        hT.store_other (hL.local_pos 8) hs
          (by show m₀.nextblock + 7 ≠ m₀.nextblock + 8; bomega)⟩ j hj }

end Init

end SafeCompCert.CsemDirect.FastLZ
