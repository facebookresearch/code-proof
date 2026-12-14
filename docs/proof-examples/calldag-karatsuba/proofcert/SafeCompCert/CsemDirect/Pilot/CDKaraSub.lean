import SafeCompCert.CsemDirect.Pilot.CDKaraSpec
import SafeCompCert.CsemDirect.WP.ArrayExtra

namespace SafeCompCert
namespace CsemDirect
namespace Pilot

open CompCert
open SafeCompCert.Testing.CDBigNumSpec (val Digits)

namespace CDKaraSubAux

theorem val_cons (B : Int) (x : Int) (l : List Int) :
    val B (x :: l) = x + B * val B l := rfl

theorem val_nil (B : Int) : val B [] = 0 := rfl

theorem val_append (B : Int) (l₁ l₂ : List Int) :
    val B (l₁ ++ l₂) = val B l₁ + B ^ l₁.length * val B l₂ := by
  induction l₁ with
  | nil => simp only [List.nil_append, List.length_nil, Int.pow_zero, val_nil, Int.zero_add, Int.one_mul]
  | cons x l₁ ih =>
    simp only [List.cons_append, List.length_cons, val_cons, ih]
    rw [Int.pow_succ, Int.mul_add, ← Int.mul_assoc,
      Int.mul_comm B (B ^ l₁.length)]
    omega

theorem val_snoc (B : Int) (l : List Int) (x : Int) :
    val B (l ++ [x]) = val B l + B ^ l.length * x := by
  rw [val_append, val_cons, val_nil, Int.mul_zero, Int.add_zero]

theorem digits_get {B : Int} {l : List Int} (h : Digits B l) {i : Nat}
    (hi : i < l.length) : 0 ≤ l[i] ∧ l[i] < B :=
  h _ (List.getElem_mem hi)

theorem digits_take {B : Int} {l : List Int} (h : Digits B l) (i : Nat) :
    Digits B (l.take i) :=
  fun x hx => h x (List.mem_of_mem_take hx)

theorem digits_snoc {B : Int} {l : List Int} (h : Digits B l) {x : Int}
    (hx : 0 ≤ x ∧ x < B) : Digits B (l ++ [x]) := by
  intro y hy
  rcases List.mem_append.1 hy with hy | hy
  · exact h y hy
  · simp only [List.mem_singleton] at hy
    subst hy
    exact hx

theorem val_nonneg {B : Int} (hB : 0 ≤ B) {l : List Int} (h : Digits B l) :
    0 ≤ val B l := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    rw [val_cons]
    have hx := (h x List.mem_cons_self).1
    have hih := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact Int.add_nonneg hx (Int.mul_nonneg hB hih)

theorem val_lt {B : Int} (hB : 2 ≤ B) {l : List Int} (h : Digits B l) :
    val B l < B ^ l.length := by
  induction l with
  | nil => rw [val_nil, List.length_nil, Int.pow_zero]; omega
  | cons x xs ih =>
    have hx := (h x List.mem_cons_self).2
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [val_cons, List.length_cons, Int.pow_succ]
    have h1 : B * val B xs ≤ B * (B ^ xs.length - 1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h2 : B * (B ^ xs.length - 1) = B ^ xs.length * B - B := by
      rw [Int.mul_sub, Int.mul_one, Int.mul_comm B (B ^ xs.length)]
    omega

theorem take_succ_set {l : List Int} {i : Nat} (hi : i < l.length) (v : Int) :
    (l.set i v).take (i + 1) = l.take i ++ [v] := by
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => simp at hi
    | cons x l => rfl
  | succ i ih =>
    cases l with
    | nil => simp at hi
    | cons x l =>
      have hi' : i < l.length := by
        simp only [List.length_cons] at hi
        omega
      exact congrArg (fun t => x :: t) (ih hi')

theorem drop_succ_set {l : List Int} {i : Nat} (v : Int) :
    (l.set i v).drop (i + 1) = l.drop (i + 1) := by
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => rfl
    | cons x l => rfl
  | succ i ih =>
    cases l with
    | nil => rfl
    | cons x l => exact ih

theorem take_succ {l : List Int} {i : Nat} (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  rfl

theorem val_take_succ {B : Int} {l : List Int} {i : Nat} (hi : i < l.length) :
    val B (l.take (i + 1)) = val B (l.take i) + B ^ i * l[i] := by
  rw [take_succ hi, val_snoc, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]

theorem take_set_self {l : List Int} {i : Nat} (v : Int) :
    (l.set i v).take i = l.take i := by
  induction i generalizing l with
  | zero => rfl
  | succ i ih =>
    cases l with
    | nil => rfl
    | cons x l =>
      show ((x :: l).set (i + 1) v).take (i + 1) = (x :: l).take (i + 1)
      rw [List.set_cons_succ, List.take_succ_cons, List.take_succ_cons, ih]

theorem getElem_of_drop_eq {a b : List Int} {i : Nat} (h : a.drop i = b.drop i)
    (ha : i < a.length) (hb : i < b.length) : a[i] = b[i] := by
  have h1 : (a.drop i)[0]? = a[i]? := by simp [List.getElem?_drop]
  have h2 : (b.drop i)[0]? = b[i]? := by simp [List.getElem?_drop]
  rw [h] at h1
  rw [List.getElem?_eq_getElem ha] at h1
  rw [List.getElem?_eq_getElem hb] at h2
  exact Option.some.inj (h1.symm.trans h2)

end CDKaraSubAux

namespace CDKara

open CompCert SafeCompCert.Testing.CDKaratsubaSrc
open WP
open CDKaraSubAux

theorem arrayRO_store_disjK {m m' : Mem} {rb : Block} {ro : Int} {nr : Nat}
    {sb : Block} {so : Int} {sl : List Int} (h : ArrayRO m sb so sl)
    (hd : DisjK rb ro nr sb so sl.length) {i : Nat} (hi : i < nr) (hpos : 1 ≤ rb)
    {v : Val} (hs : Mem.store .Mint32 m rb (ro + 4 * (i : Int)) v = some m') :
    ArrayRO m' sb so sl := by
  refine ⟨h.ints, fun j hj => Mem.load_store_other hpos hs (h.load j hj) ?_⟩
  simp only [MemoryChunk.size]
  unfold DisjK at hd
  rcases hd with hd | hd | hd
  · exact .inl (Ne.symm hd)
  · exact .inr (.inr (by omega))
  · exact .inr (.inl (by omega))

theorem arrayRO_store_other' {m m' : Mem} {chunk : MemoryChunk} {b' : Block}
    {o' : Int} {v : Val} {b : Block} {o : Int} {l : List Int}
    (h : ArrayRO m b o l) (hs : Mem.store chunk m b' o' v = some m')
    (hpos : 1 ≤ b') (hne : 0 < l.length → b ≠ b') : ArrayRO m' b o l :=
  ⟨h.ints, fun i hi => Mem.load_store_other hpos hs (h.load i hi) (.inl (hne (by omega)))⟩

def subTailStmt : Statement :=
  Statement.Sifthenelse
    (Expr.Ebinop BinaryOperation.Olt (Expr.Evalof (Expr.Evar 77 T7) T7)
      (Expr.Eval (Val.Vint (Wrd.repr 32 0)) T7) T7)
    (Statement.Ssequence
      (Statement.Sdo (Expr.Eassign
        (Expr.Ederef (Expr.Ebinop BinaryOperation.Oadd (Expr.Evalof (Expr.Evar 91 T14) T14)
          (Expr.Evalof (Expr.Evar 82 T7) T7) T14) T7)
        (Expr.Ebinop BinaryOperation.Oadd (Expr.Evalof (Expr.Evar 77 T7) T7)
          (Expr.Evalof (Expr.Evar 20562571 T7) T7) T7) T7))
      (Statement.Sdo (Expr.Eassign (Expr.Evar 6155 T7)
        (Expr.Eval (Val.Vint (Wrd.repr 32 1)) T7) T7)))
    (Statement.Ssequence
      (Statement.Sdo (Expr.Eassign
        (Expr.Ederef (Expr.Ebinop BinaryOperation.Oadd (Expr.Evalof (Expr.Evar 91 T14) T14)
          (Expr.Evalof (Expr.Evar 82 T7) T7) T14) T7)
        (Expr.Evalof (Expr.Evar 77 T7) T7) T7))
      (Statement.Sdo (Expr.Eassign (Expr.Evar 6155 T7)
        (Expr.Eval (Val.Vint (Wrd.repr 32 0)) T7) T7)))

theorem cell_ofs {ce : CompositeEnv} (ofs : Ptrofs) {i : Nat} {len : Nat}
    (hi : i < len) (hb : Ptrofs.unsigned ofs + 4 * len ≤ Ptrofs.maxUnsigned + 1)
    (h1 : i ≤ 2147483647) :
    Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr (sizeof ce T7))
      (ptrofsOfInt .Signed (Wrd.repr 32 (i : Int))))) =
      Ptrofs.unsigned ofs + 4 * (i : Int) := by
  have h := index_offset_sz (ce := ce) (ty := T7) (len := len) ofs rfl
    (Int.natCast_nonneg i) (by omega) (by rw [Int.toNat_natCast]; exact hi) hb
  rw [Int.toNat_natCast] at h
  exact h

theorem sub_tail {c : WP.Ctx} {Q : Trace → Val → Mem → Prop} {n : Nat} {t : Trace}
    {k : Cont} {e : CEnv} {m₀ mi : Mem} {rb : Block} {ro : Ptrofs} {nr : Nat}
    {sb : Block} {so : Ptrofs} {sl cur : List Int} {base bw d : Int} {i : Nat}
    (hL : Loc c.ge fn_sub_num e m₀
      (locRange rb (Ptrofs.unsigned ro) (Ptrofs.unsigned ro + 4 * nr)) mi
      [some (.Vptr rb ro), some (.Vint (Wrd.repr 32 nr)), some (.Vptr sb so),
        some (.Vint (Wrd.repr 32 sl.length)), some (.Vint (Wrd.repr 32 base)),
        some (.Vint (Wrd.repr 32 i)), some (.Vint (Wrd.repr 32 bw)),
        some (.Vint (Wrd.repr 32 d))])
    (hAr : ArrayAt mi rb (Ptrofs.unsigned ro) cur)
    (hAs : ArrayRO mi sb (Ptrofs.unsigned so) sl)
    (hpk : PermsGe (fun _ _ => True) m₀ mi)
    (hcurlen : cur.length = nr) (hi : i < nr)
    (hdisj : DisjK rb (Ptrofs.unsigned ro) nr sb (Ptrofs.unsigned so) sl.length)
    (hbr : Ptrofs.unsigned ro + 4 * nr ≤ Ptrofs.maxUnsigned + 1)
    (hnr : nr ≤ 2147483647) (hbase2 : 2 ≤ base) (hbaseMax : base ≤ 46340)
    (hd : -base ≤ d ∧ d < base) (hrbpos : 1 ≤ rb) (hrblt : rb < m₀.nextblock)
    (hsblt : 0 < sl.length → sb < m₀.nextblock)
    (hk : ∀ m' (bw' out : Int), (bw' = 0 ∨ bw' = 1) → out = d + base * bw' →
      (0 ≤ out ∧ out < base) →
      Loc c.ge fn_sub_num e m₀
        (locRange rb (Ptrofs.unsigned ro) (Ptrofs.unsigned ro + 4 * nr)) m'
        [some (.Vptr rb ro), some (.Vint (Wrd.repr 32 nr)), some (.Vptr sb so),
          some (.Vint (Wrd.repr 32 sl.length)), some (.Vint (Wrd.repr 32 base)),
          some (.Vint (Wrd.repr 32 i)), some (.Vint (Wrd.repr 32 bw')),
          some (.Vint (Wrd.repr 32 d))] →
      ArrayAt m' rb (Ptrofs.unsigned ro) (cur.set i out) →
      ArrayRO m' sb (Ptrofs.unsigned so) sl →
      PermsGe (fun _ _ => True) m₀ m' →
      Wp c Q n t (.State fn_sub_num .Sskip k e m')) :
    Wp c Q n t (.State fn_sub_num subTailStmt k e mi) := by
  have hi' : i < cur.length := by rw [hcurlen]; exact hi
  have hoff : Ptrofs.unsigned (Ptrofs.add ro (Ptrofs.mul
        (Ptrofs.repr (sizeof c.ge.genvCenv T7))
        (ptrofsOfInt .Signed (Wrd.repr 32 (i : Int))))) =
      Ptrofs.unsigned ro + 4 * (i : Int) :=
    cell_ofs ro hi hbr (by omega)
  have hcell : ∀ b' o', (b' = rb ∧ Ptrofs.unsigned ro + 4 * (i : Int) ≤ o' ∧
        o' < Ptrofs.unsigned ro + 4 * (i : Int) + MemoryChunk.size .Mint32) →
      locRange rb (Ptrofs.unsigned ro) (Ptrofs.unsigned ro + 4 * nr) b' o' := by
    intro b' o' ⟨rfl, h1, h2⟩
    exact ⟨rfl, by omega, by simp only [MemoryChunk.size] at h2; omega⟩
  unfold subTailStmt
  csp_steps
  csp_simple
  csp_int
  apply wp_val_if (boolVal_ofBool _ _ _ _)
  · intro hneg
    simp only [decide_eq_true_eq] at hneg
    csp_steps
    csp_store
    · rw [hoff]; exact hAr.writable i hi'
    · intro ms hs
      rw [hoff] at hs
      have hAr1 : ArrayAt ms rb (Ptrofs.unsigned ro) (cur.set i (d + base)) :=
        arrayAt_store hAr hi' ⟨by omega, by omega⟩ hrbpos hs
      have hAs1 : ArrayRO ms sb (Ptrofs.unsigned so) sl :=
        arrayRO_store_disjK hAs hdisj hi hrbpos hs
      have hL1 := (loc_store_caller hL hs hrbpos hrblt).mono (fun b' o' h => by
        rcases h with h | h
        · exact h
        · exact hcell b' o' h)
      have hpk1 := pk_store hpk hs
      csp_steps
      csp_set'
      intro m' hL2 hs2
      have hAr2 := arrayAt_store_other' hAr1 hs2 (hL1.local_pos _)
        (fun _ => by bomega)
      have hAs2 := arrayRO_store_other' hAs1 hs2 (hL1.local_pos _)
        (fun hl => by have := hsblt hl; bomega)
      have hpk2 := pk_store hpk1 hs2
      csp_steps
      exact hk m' 1 (d + base) (.inr rfl) (by rw [Int.mul_one]) ⟨by omega, by omega⟩ hL2 hAr2 hAs2 hpk2
  · intro hnn
    simp only [decide_eq_false_iff_not, Int.not_lt] at hnn
    csp_steps
    csp_store
    · rw [hoff]; exact hAr.writable i hi'
    · intro ms hs
      rw [hoff] at hs
      have hAr1 : ArrayAt ms rb (Ptrofs.unsigned ro) (cur.set i d) :=
        arrayAt_store hAr hi' ⟨by omega, by omega⟩ hrbpos hs
      have hAs1 : ArrayRO ms sb (Ptrofs.unsigned so) sl :=
        arrayRO_store_disjK hAs hdisj hi hrbpos hs
      have hL1 := (loc_store_caller hL hs hrbpos hrblt).mono (fun b' o' h => by
        rcases h with h | h
        · exact h
        · exact hcell b' o' h)
      have hpk1 := pk_store hpk hs
      csp_steps
      csp_set'
      intro m' hL2 hs2
      have hAr2 := arrayAt_store_other' hAr1 hs2 (hL1.local_pos _)
        (fun _ => by bomega)
      have hAs2 := arrayRO_store_other' hAs1 hs2 (hL1.local_pos _)
        (fun hl => by have := hsblt hl; bomega)
      have hpk2 := pk_store hpk1 hs2
      csp_steps
      exact hk m' 0 d (.inl rfl) (by rw [Int.mul_zero, Int.add_zero]) ⟨hnn, hd.2⟩ hL2 hAr2 hAs2 hpk2

theorem sub_num_body_lib (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true)
    (h_add_num : AnyClient.LibCallee p "add_num" fdC_add_num)
    (h_sub_num : AnyClient.LibCallee p "sub_num" fdC_sub_num)
    (h_add_shifted : AnyClient.LibCallee p "add_shifted" fdC_add_shifted)
    (h_schoolbook : AnyClient.LibCallee p "schoolbook" fdC_schoolbook)
    (h_kara : AnyClient.LibCallee p "kara" fdC_kara)
    (h_karatsuba : AnyClient.LibCallee p "karatsuba" fdC_karatsuba) :
    ∀ m args x, subNumSpecI.Pre m args x → WP.Flat (globalenvC p) fdC_sub_num m args →
      (∃ t' s', Cstrategy.Step S (globalenvC p) (.Callstate fdC_sub_num args .Kstop m) t' s') ∧
      ∀ t' s', Cstrategy.Step S (globalenvC p) (.Callstate fdC_sub_num args .Kstop m) t' s' →
        ∀ n, WP.Wp (kctx S p hS hp) (subNumSpecI.Post x args m) n t' s' := by
  rintro m args ⟨rb, ro, rl, sb, so, sl, base⟩
    ⟨rfl, hnsnr, hAr, hAs, hbr, hbs, hdisj, hnrlen, hbaseInt, hbase2, hbaseMax, hDigR, hDigS,
      hvalle⟩ hflat
  dsimp only at hnsnr hAr hAs hbr hbs hdisj hnrlen hbaseInt hbase2 hbaseMax hDigR hDigS hvalle
  have hrb_lt : 0 < rl.length → rb < m.nextblock := fun hl => ArrayAt.lt_next hflat.1 hAr hl
  have hsb_lt : 0 < sl.length → sb < m.nextblock := fun hl => ArrayRO.lt_next hflat.1 hAs hl
  unfold fdC_sub_num
  refine AnyClient.table_entry_loc_client (c := kctx S p hS hp) (f := fn_sub_num)
    (m₀ := m) (ce₀ := PTree.empty) entry0_sub_num frame0_sub_num (agree_sub_num _) rfl
    hflat.1 fun e m₂ hL n => ?_
  have hAr₂ : ArrayAt m₂ rb (Ptrofs.unsigned ro) rl :=
    arrayAt_loc hL hAr (fun _ _ _ h => h)
  have hAs₂ : ArrayRO m₂ sb (Ptrofs.unsigned so) sl :=
    arrayRO_loc hL hAs (fun _ _ _ h => h)
  have hpk₂ : PermsGe (fun _ _ => True) m m₂ := hL.pk_entry
  have hLW := hL.mono (W' := locRange rb (Ptrofs.unsigned ro)
    (Ptrofs.unsigned ro + 4 * rl.length)) (fun _ _ h => False.elim h)
  clear hL
  csp_steps
  csp_set'
  intro m₃ hL₃ hs₃
  have hAr₃ : ArrayAt m₃ rb (Ptrofs.unsigned ro) rl :=
    arrayAt_store_other' hAr₂ hs₃ (hLW.local_pos _)
      (fun hl => by have := hrb_lt hl; bomega)
  have hAs₃ : ArrayRO m₃ sb (Ptrofs.unsigned so) sl :=
    arrayRO_store_other' hAs₂ hs₃ (hLW.local_pos _)
      (fun hl => by have := hsb_lt hl; bomega)
  have hpk₃ : PermsGe (fun _ _ => True) m m₃ := pk_store hpk₂ hs₃
  clear hLW
  csp_steps
  csp_set'
  intro m₄ hL₄ hs₄
  have hAr₄ : ArrayAt m₄ rb (Ptrofs.unsigned ro) rl :=
    arrayAt_store_other' hAr₃ hs₄ (hL₃.local_pos _)
      (fun hl => by have := hrb_lt hl; bomega)
  have hAs₄ : ArrayRO m₄ sb (Ptrofs.unsigned so) sl :=
    arrayRO_store_other' hAs₃ hs₄ (hL₃.local_pos _)
      (fun hl => by have := hsb_lt hl; bomega)
  have hpk₄ : PermsGe (fun _ _ => True) m m₄ := pk_store hpk₃ hs₄
  clear hL₃
  csp_steps
  refine wp_loop (m₀ := m₄) (Inv := fun t mi => t = E0 ∧ ∃ i cur bw dv, i ≤ rl.length ∧
      (bw = 0 ∨ bw = 1) ∧
      Loc (kctx S p hS hp).ge fn_sub_num e m
        (locRange rb (Ptrofs.unsigned ro) (Ptrofs.unsigned ro + 4 * rl.length)) mi
        [some (.Vptr rb ro), some (.Vint (Wrd.repr 32 rl.length)), some (.Vptr sb so),
          some (.Vint (Wrd.repr 32 sl.length)), some (.Vint (Wrd.repr 32 base)),
          some (.Vint (Wrd.repr 32 i)), some (.Vint (Wrd.repr 32 bw)), dv] ∧
      ArrayAt mi rb (Ptrofs.unsigned ro) cur ∧ cur.length = rl.length ∧
      cur.drop i = rl.drop i ∧ Digits base (cur.take i) ∧
      val base (cur.take i) + val base (sl.take i) =
        val base (rl.take i) + base ^ i * bw ∧
      ArrayRO mi sb (Ptrofs.unsigned so) sl ∧ PermsGe (fun _ _ => True) m mi)
    ?_ ⟨rfl, 0, rl, 0, none, Nat.zero_le _, .inl rfl, hL₄, hAr₄, rfl, rfl,
      fun x hx => (by simp at hx), (by simp [val_nil]), hAs₄, hpk₄⟩
  rintro n ih t mi ⟨rfl, i, cur, bw, dv, hi_le, hbw, hLi, hAri, hcurlen, hdrop, hdig, hvaleq,
    hAsi, hpki⟩
  have hbwR : 0 ≤ bw ∧ bw ≤ 1 := by rcases hbw with h | h <;> omega
  apply wp_det_later det_for
  csp_simple
  csp_int
  apply wp_val_for (boolVal_ofBool _ _ _ _)
  · intro hlt
    simp only [decide_eq_true_eq, Int.ofNat_lt] at hlt
    have hrblt : rb < m.nextblock := hrb_lt (by omega)
    have hrbpos : 1 ≤ rb := ArrayAt.pos hflat.1 hAr (by omega)
    have hdigi : 0 ≤ rl[i] ∧ rl[i] < base := digits_get hDigR hlt
    have hcuri : cur[i] = rl[i] := by
      have d1 : (cur.drop i)[0]? = cur[i]? := by rw [List.getElem?_drop]; simp
      have d2 : (rl.drop i)[0]? = rl[i]? := by rw [List.getElem?_drop]; simp
      have h3 : cur[i]? = rl[i]? := by rw [← d1, ← d2, hdrop]
      rw [List.getElem?_eq_getElem (by rw [hcurlen]; exact hlt),
        List.getElem?_eq_getElem hlt] at h3
      exact Option.some.inj h3
    csp_steps
    have hai := arrayAt_loadv hAri (by rw [hcurlen]; exact hbr)
      (show (0 : Int) ≤ (i : Int) by omega) (by omega) (by simpa [hcurlen] using hlt)
    simp only [Int.toNat_natCast] at hai
    csp_set'
    intro md hLd hs_d
    have hArd : ArrayAt md rb (Ptrofs.unsigned ro) cur :=
      arrayAt_store_other' hAri hs_d (hLi.local_pos _) (fun _ => by bomega)
    have hAsd : ArrayRO md sb (Ptrofs.unsigned so) sl :=
      arrayRO_store_other' hAsi hs_d (hLi.local_pos _)
        (fun hl => by have := hsb_lt hl; bomega)
    have hpkd : PermsGe (fun _ _ => True) m md := pk_store hpki hs_d
    clear hLi
    csp_steps
    csp_simple
    csp_int
    apply wp_val_if (boolVal_ofBool _ _ _ _)
    · intro hins
      simp only [decide_eq_true_eq, Int.ofNat_lt] at hins
      have hdigs : 0 ≤ sl[i] ∧ sl[i] < base := digits_get hDigS hins
      csp_steps
      have hsi := arrayRO_loadv hAsd hbs (show (0 : Int) ≤ (i : Int) by omega) (by omega)
        (by simpa using hins)
      simp only [Int.toNat_natCast] at hsi
      csp_set'
      intro md₂ hLd₂ hs_d₂
      have hArd₂ : ArrayAt md₂ rb (Ptrofs.unsigned ro) cur :=
        arrayAt_store_other' hArd hs_d₂ (hLd.local_pos _) (fun _ => by bomega)
      have hAsd₂ : ArrayRO md₂ sb (Ptrofs.unsigned so) sl :=
        arrayRO_store_other' hAsd hs_d₂ (hLd.local_pos _)
          (fun hl => by have := hsb_lt hl; bomega)
      have hpkd₂ : PermsGe (fun _ _ => True) m md₂ := pk_store hpkd hs_d₂
      clear hLd
      csp_step
      csp_step
      refine sub_tail hLd₂ hArd₂ hAsd₂ hpkd₂ hcurlen hlt hdisj hbr hnrlen hbase2 hbaseMax
        ⟨by omega, by omega⟩ hrbpos hrblt hsb_lt ?_
      intro m' bw' out hbw' hout houtdig hLb hArb hAsb hpkb
      csp_steps
      csp_incr'
      intro m'' hLc hs_i
      have hArc : ArrayAt m'' rb (Ptrofs.unsigned ro) (cur.set i out) :=
        arrayAt_store_other' hArb hs_i (hLb.local_pos _) (fun _ => by bomega)
      have hAsc : ArrayRO m'' sb (Ptrofs.unsigned so) sl :=
        arrayRO_store_other' hAsb hs_i (hLb.local_pos _)
          (fun hl => by have := hsb_lt hl; bomega)
      have hpkc : PermsGe (fun _ _ => True) m m'' := pk_store hpkb hs_i
      clear hLb
      csp_steps
      refine ih E0 m'' ⟨rfl, i + 1, cur.set i out, bw',
        some (.Vint (Wrd.repr 32 ((cur[i] - bw) - sl[i]))), hlt, hbw', ?_, hArc,
        by rw [List.length_set]; exact hcurlen, ?_, ?_, ?_, hAsc, hpkc⟩
      · rw [Int.natCast_add, Int.cast_ofNat_Int]
        exact hLc
      · rw [drop_succ_set, ← List.drop_drop, hdrop, List.drop_drop]
      · rw [take_succ_set (by rw [hcurlen]; exact hlt)]
        exact digits_snoc hdig houtdig
      · have hlen_i : (cur.take i).length = i := by
          rw [List.length_take, Nat.min_eq_left (by omega)]
        have e1 : out + sl[i] + bw = rl[i] + base * bw' := by omega
        have key : base ^ i * out + base ^ i * sl[i] + base ^ i * bw =
            base ^ i * rl[i] + base ^ i * base * bw' := by
          have hr : base ^ i * out + base ^ i * sl[i] + base ^ i * bw =
              base ^ i * (out + sl[i] + bw) := by
            rw [Int.mul_add, Int.mul_add]
          rw [hr, e1, Int.mul_add, Int.mul_assoc]
        rw [take_succ_set (by rw [hcurlen]; exact hlt), val_snoc, hlen_i,
          val_take_succ hins, val_take_succ hlt, Int.pow_succ]
        omega
    · intro hins
      simp only [decide_eq_false_iff_not, Int.not_lt] at hins
      have hinsN : sl.length ≤ i := by omega
      csp_step
      refine sub_tail hLd hArd hAsd hpkd hcurlen hlt hdisj hbr hnrlen hbase2 hbaseMax
        ⟨by omega, by omega⟩ hrbpos hrblt hsb_lt ?_
      intro m' bw' out hbw' hout houtdig hLb hArb hAsb hpkb
      csp_steps
      csp_incr'
      intro m'' hLc hs_i
      have hArc : ArrayAt m'' rb (Ptrofs.unsigned ro) (cur.set i out) :=
        arrayAt_store_other' hArb hs_i (hLb.local_pos _) (fun _ => by bomega)
      have hAsc : ArrayRO m'' sb (Ptrofs.unsigned so) sl :=
        arrayRO_store_other' hAsb hs_i (hLb.local_pos _)
          (fun hl => by have := hsb_lt hl; bomega)
      have hpkc : PermsGe (fun _ _ => True) m m'' := pk_store hpkb hs_i
      clear hLb
      csp_steps
      refine ih E0 m'' ⟨rfl, i + 1, cur.set i out, bw',
        some (.Vint (Wrd.repr 32 (cur[i] - bw))), hlt, hbw', ?_, hArc,
        by rw [List.length_set]; exact hcurlen, ?_, ?_, ?_, hAsc, hpkc⟩
      · rw [Int.natCast_add, Int.cast_ofNat_Int]
        exact hLc
      · rw [drop_succ_set, ← List.drop_drop, hdrop, List.drop_drop]
      · rw [take_succ_set (by rw [hcurlen]; exact hlt)]
        exact digits_snoc hdig houtdig
      · have hlen_i : (cur.take i).length = i := by
          rw [List.length_take, Nat.min_eq_left (by omega)]
        have e1 : out + bw = rl[i] + base * bw' := by omega
        have key : base ^ i * out + base ^ i * bw =
            base ^ i * rl[i] + base ^ i * base * bw' := by
          have hr : base ^ i * out + base ^ i * bw = base ^ i * (out + bw) := by
            rw [Int.mul_add]
          rw [hr, e1, Int.mul_add, Int.mul_assoc]
        have htake : sl.take (i + 1) = sl.take i := by
          rw [List.take_of_length_le (show sl.length ≤ i + 1 by omega),
            List.take_of_length_le hinsN]
        rw [take_succ_set (by rw [hcurlen]; exact hlt), val_snoc, hlen_i,
          htake, val_take_succ hlt, Int.pow_succ]
        omega
  · intro hge
    simp only [decide_eq_false_iff_not, Int.not_lt] at hge
    have hil : i = rl.length := by omega
    subst hil
    csp_steps
    refine wp_skip_ret_loc hLi fun m' hu hu' => ?_
    have hdigCur : Digits base cur := by
      have h := hdig
      rwa [List.take_of_length_le (show cur.length ≤ rl.length by omega)] at h
    have hvaleq' : val base cur + val base sl =
        val base rl + base ^ rl.length * bw := by
      have h := hvaleq
      rw [List.take_of_length_le (show cur.length ≤ rl.length by omega),
        List.take_of_length_le hnsnr,
        List.take_of_length_le (Nat.le_refl _)] at h
      exact h
    have hbw0 : bw = 0 := by
      rcases hbw with h0 | h1
      · exact h0
      · exfalso
        have hlt : val base cur < base ^ rl.length := by
          have hv := val_lt hbase2 hdigCur
          rwa [hcurlen] at hv
        rw [h1, Int.mul_one] at hvaleq'
        omega
    rw [hbw0, Int.mul_zero, Int.add_zero] at hvaleq'
    have hAr' : ArrayAt m' rb (Ptrofs.unsigned ro) cur :=
      arrayAt_unchanged' hAri hu'
        (fun hl => by
          simp only [Mem.validBlock, decide_eq_true_eq]
          have h1 : rb < m.nextblock := hrb_lt (by omega)
          have h2 := hLi.next
          bomega)
        (fun x hx1 hx2 => hrb_lt (by omega))
    refine ⟨rfl, rfl, ⟨cur, hAr', hcurlen, by show val base cur = val base rl - val base sl; omega, hdigCur⟩, ⟨hu⟩,
      (Loc.pk_ret hLi hpki hu').mono (fun _ _ _ => trivial)⟩

end CDKara
end Pilot
end CsemDirect
end SafeCompCert
