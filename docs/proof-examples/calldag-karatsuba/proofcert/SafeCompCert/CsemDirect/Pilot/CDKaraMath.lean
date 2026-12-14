import SafeCompCert.CsemDirect.Pilot.CDKaraSpec

namespace SafeCompCert
namespace CsemDirect
namespace Pilot
namespace CDKaraMath

open SafeCompCert.Testing.CDBigNumSpec (val Digits)
open CDKara (needK)

@[simp] theorem val_nil (B : Int) : val B [] = 0 := rfl

@[simp] theorem val_cons (B x : Int) (xs : List Int) :
    val B (x :: xs) = x + B * val B xs := rfl

theorem val_singleton (B x : Int) : val B [x] = x := by simp

theorem digits_nil (B : Int) : Digits B [] := by
  intro x hx
  cases hx

theorem digits_cons {B x : Int} {xs : List Int} :
    Digits B (x :: xs) ↔ (0 ≤ x ∧ x < B) ∧ Digits B xs := by
  constructor
  · intro h
    refine ⟨h x (by simp), fun y hy => h y ?_⟩
    exact List.mem_cons_of_mem x hy
  · rintro ⟨hx, hxs⟩ y hy
    cases hy with
    | head => exact hx
    | tail _ hy => exact hxs y hy

theorem val_append (B : Int) (l₁ l₂ : List Int) :
    val B (l₁ ++ l₂) = val B l₁ + B ^ l₁.length * val B l₂ := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
    have hpow : B ^ (xs.length + 1) = B * B ^ xs.length := by
      rw [Int.pow_succ, Int.mul_comm]
    simp only [List.cons_append, val_cons, List.length_cons, ih]
    rw [hpow, Int.mul_add, Int.mul_assoc]
    omega

theorem val_replicate_zero (B : Int) (n : Nat) : val B (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, val_cons, ih]; simp

theorem val_nonneg {B : Int} (hB : 0 ≤ B) {l : List Int} (hl : Digits B l) :
    0 ≤ val B l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := digits_cons.mp hl
    rw [val_cons]
    exact Int.add_nonneg hx.1 (Int.mul_nonneg hB (ih hxs))

theorem val_lt {B : Int} (hB : 1 ≤ B) {l : List Int} (hl : Digits B l) :
    val B l < B ^ l.length := by
  induction l with
  | nil => show val B [] < B ^ (0 : Nat); rw [val_nil, Int.pow_zero]; omega
  | cons x xs ih =>
    obtain ⟨⟨hx0, hxB⟩, hxs⟩ := digits_cons.mp hl
    have ih' := ih hxs
    have hcoef : B * val B xs ≤ B * (B ^ xs.length - 1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [Int.mul_sub, Int.mul_one] at hcoef
    have hpow : B ^ (xs.length + 1) = B * B ^ xs.length := by
      rw [Int.pow_succ, Int.mul_comm]
    rw [val_cons, List.length_cons, hpow]
    omega

theorem digits_append {B : Int} {l₁ l₂ : List Int} :
    Digits B (l₁ ++ l₂) ↔ Digits B l₁ ∧ Digits B l₂ := by
  constructor
  · intro h
    exact ⟨fun x hx => h x (List.mem_append.mpr (Or.inl hx)),
      fun x hx => h x (List.mem_append.mpr (Or.inr hx))⟩
  · rintro ⟨h₁, h₂⟩ x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h₁ x hx
    · exact h₂ x hx

theorem digits_take {B : Int} {l : List Int} (hl : Digits B l) (i : Nat) :
    Digits B (l.take i) :=
  fun x hx => hl x (List.take_subset i l hx)

theorem digits_drop {B : Int} {l : List Int} (hl : Digits B l) (i : Nat) :
    Digits B (l.drop i) :=
  fun x hx => hl x (List.drop_subset i l hx)

theorem digits_get {B : Int} {l : List Int} (hl : Digits B l) {i : Nat}
    (hi : i < l.length) : 0 ≤ l[i] ∧ l[i] < B :=
  hl _ (List.getElem_mem hi)

theorem digits_replicate_zero {B : Int} (hB : 0 < B) (n : Nat) :
    Digits B (List.replicate n 0) := by
  intro x hx
  rw [List.mem_replicate] at hx
  omega

theorem val_eq_of_digits_len {B : Int} (hB : 2 ≤ B) {l l' : List Int}
    (hl : Digits B l) (hl' : Digits B l') (hlen : l.length = l'.length)
    (hval : val B l = val B l') : l = l' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons y ys => simp at hlen
  | cons x xs ih =>
    cases l' with
    | nil => simp at hlen
    | cons y ys =>
      obtain ⟨hx, hxs⟩ := digits_cons.mp hl
      obtain ⟨hy, hys⟩ := digits_cons.mp hl'
      rw [val_cons, val_cons] at hval
      simp only [List.length_cons] at hlen
      have hlen' : xs.length = ys.length := by omega
      have hxy : x = y := by
        have e := congrArg (fun z : Int => z % B) hval
        rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt hx.1 hx.2, Int.emod_eq_of_lt hy.1 hy.2] at e
        exact e
      have hvv : val B xs = val B ys := by
        have h2 : B * val B xs = B * val B ys := by omega
        have e := congrArg (fun z : Int => z / B) h2
        rwa [Int.mul_ediv_cancel_left _ (show B ≠ 0 by omega),
          Int.mul_ediv_cancel_left _ (show B ≠ 0 by omega)] at e
      subst hxy
      exact congrArg (x :: ·) (ih hxs hys hlen' hvv)

theorem val_set {B : Int} {l : List Int} {i : Nat} (hi : i < l.length) (z : Int) :
    val B (l.set i z) = val B l + (z - l[i]) * B ^ i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      rw [List.set_cons_zero]
      simp only [val_cons, Int.pow_zero, List.getElem_cons_zero]
      omega
    | succ i =>
      have hi' : i < xs.length := by
        simp only [List.length_cons] at hi
        omega
      rw [List.set_cons_succ, val_cons, val_cons, ih hi']
      have hpow : B ^ (i + 1) = B * B ^ i := by rw [Int.pow_succ, Int.mul_comm]
      rw [List.getElem_cons_succ, hpow, Int.mul_add, Int.mul_left_comm]
      omega

theorem length_take_of_le {l : List Int} {i : Nat} (hi : i ≤ l.length) :
    (l.take i).length = i := by
  rw [List.length_take]
  omega

theorem length_drop_eq (l : List Int) (i : Nat) : (l.drop i).length = l.length - i :=
  List.length_drop

theorem val_take_add {B : Int} {l : List Int} {i : Nat} (hi : i ≤ l.length) :
    val B l = val B (l.take i) + B ^ i * val B (l.drop i) := by
  have e : val B l = val B (l.take i ++ l.drop i) := by rw [List.take_append_drop]
  rw [e, val_append, length_take_of_le hi]

theorem take_succ_val {B : Int} {xl : List Int} {i : Nat} (hi : i < xl.length) :
    val B (xl.take (i + 1)) = val B (xl.take i) + B ^ i * xl[i] := by
  rw [← List.take_append_getElem hi, val_append, length_take_of_le (by omega),
    val_singleton]

theorem val_take_lt {B : Int} (hB : 1 ≤ B) {xl : List Int} (hl : Digits B xl)
    {h : Nat} (hh : h ≤ xl.length) : val B (xl.take h) < B ^ h := by
  have := val_lt hB (digits_take hl h)
  rwa [length_take_of_le hh] at this

theorem val_drop_lt {B : Int} (hB : 1 ≤ B) {xl : List Int} (hl : Digits B xl)
    (h : Nat) : val B (xl.drop h) < B ^ (xl.length - h) := by
  have := val_lt hB (digits_drop hl h)
  rwa [length_drop_eq] at this

theorem val_take_nonneg {B : Int} (hB : 0 ≤ B) {xl : List Int} (hl : Digits B xl)
    (h : Nat) : 0 ≤ val B (xl.take h) :=
  val_nonneg hB (digits_take hl h)

theorem val_drop_nonneg {B : Int} (hB : 0 ≤ B) {xl : List Int} (hl : Digits B xl)
    (h : Nat) : 0 ≤ val B (xl.drop h) :=
  val_nonneg hB (digits_drop hl h)

def addC0 (B c : Int) : List Int → List Int
  | [] => [c]
  | y :: ys => (y + c) % B :: addC0 B ((y + c) / B) ys

def addC (B c : Int) : List Int → List Int → List Int
  | [], yl => addC0 B c yl
  | x :: xs, [] => (x + c) % B :: addC B ((x + c) / B) xs []
  | x :: xs, y :: ys => (x + y + c) % B :: addC B ((x + y + c) / B) xs ys

@[simp] theorem addC0_nil (B c : Int) : addC0 B c [] = [c] := rfl

@[simp] theorem addC0_cons (B c y : Int) (ys : List Int) :
    addC0 B c (y :: ys) = (y + c) % B :: addC0 B ((y + c) / B) ys := rfl

@[simp] theorem addC_nil_left (B c : Int) (yl : List Int) :
    addC B c [] yl = addC0 B c yl := rfl

@[simp] theorem addC_cons_nil (B c x : Int) (xs : List Int) :
    addC B c (x :: xs) [] = (x + c) % B :: addC B ((x + c) / B) xs [] := rfl

@[simp] theorem addC_cons_cons (B c x y : Int) (xs ys : List Int) :
    addC B c (x :: xs) (y :: ys)
      = (x + y + c) % B :: addC B ((x + y + c) / B) xs ys := rfl

theorem addC0_val_gen (B c : Int) (yl : List Int) :
    val B (addC0 B c yl) = val B yl + c := by
  induction yl generalizing c with
  | nil => simp
  | cons y ys ih =>
    have hsplit := Int.mul_ediv_add_emod (y + c) B
    simp only [addC0_cons, val_cons, ih, Int.mul_add]
    omega

theorem addC_val_gen (B c : Int) (xl yl : List Int) :
    val B (addC B c xl yl) = val B xl + val B yl + c := by
  induction xl generalizing yl c with
  | nil =>
    rw [addC_nil_left, addC0_val_gen]
    simp
  | cons x xs ih =>
    cases yl with
    | nil =>
      have hsplit := Int.mul_ediv_add_emod (x + c) B
      simp only [addC_cons_nil, val_cons, val_nil, ih, Int.mul_add]
      omega
    | cons y ys =>
      have hsplit := Int.mul_ediv_add_emod (x + y + c) B
      simp only [addC_cons_cons, val_cons, ih, Int.mul_add]
      omega

theorem addC_val {B : Int} (hB : 2 ≤ B) {xl yl : List Int}
    (hxl : Digits B xl) (hyl : Digits B yl) {c : Int} (hc : c = 0 ∨ c = 1) :
    val B (addC B c xl yl) = val B xl + val B yl + c :=
  addC_val_gen B c xl yl

theorem addC_carry01 {B c x y : Int} (hB : 2 ≤ B)
    (hx : 0 ≤ x ∧ x < B) (hy : 0 ≤ y ∧ y < B) (hc : c = 0 ∨ c = 1) :
    (x + y + c) / B = 0 ∨ (x + y + c) / B = 1 := by
  have h0 : 0 ≤ (x + y + c) / B :=
    Int.ediv_nonneg (by omega) (by omega)
  have h2 : (x + y + c) / B < 2 :=
    Int.ediv_lt_of_lt_mul (by omega) (show x + y + c < 2 * B by omega)
  omega

theorem addC0_carry01 {B c y : Int} (hB : 2 ≤ B)
    (hy : 0 ≤ y ∧ y < B) (hc : c = 0 ∨ c = 1) :
    (y + c) / B = 0 ∨ (y + c) / B = 1 := by
  have h0 : 0 ≤ (y + c) / B := Int.ediv_nonneg (by omega) (by omega)
  have h2 : (y + c) / B < 2 :=
    Int.ediv_lt_of_lt_mul (by omega) (show y + c < 2 * B by omega)
  omega

theorem addC0_digits {B : Int} (hB : 2 ≤ B) {yl : List Int}
    (hyl : Digits B yl) {c : Int} (hc : c = 0 ∨ c = 1) :
    Digits B (addC0 B c yl) := by
  induction yl generalizing c with
  | nil =>
    rw [addC0_nil]
    intro z hz
    rw [List.mem_singleton] at hz
    subst hz
    omega
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := digits_cons.mp hyl
    rw [addC0_cons, digits_cons]
    exact ⟨⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩,
      ih hys (addC0_carry01 hB hy hc)⟩

theorem addC_digits {B : Int} (hB : 2 ≤ B) {xl yl : List Int}
    (hxl : Digits B xl) (hyl : Digits B yl) {c : Int} (hc : c = 0 ∨ c = 1) :
    Digits B (addC B c xl yl) := by
  induction xl generalizing yl c with
  | nil =>
    rw [addC_nil_left]
    exact addC0_digits hB hyl hc
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := digits_cons.mp hxl
    cases yl with
    | nil =>
      rw [addC_cons_nil, digits_cons]
      exact ⟨⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩,
        ih hxs (digits_nil B) (addC0_carry01 hB hx hc)⟩
    | cons y ys =>
      obtain ⟨hy, hys⟩ := digits_cons.mp hyl
      rw [addC_cons_cons, digits_cons]
      exact ⟨⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩,
        ih hxs hys (addC_carry01 hB hx hy hc)⟩

theorem addC0_length (B c : Int) (yl : List Int) :
    (addC0 B c yl).length = yl.length + 1 := by
  induction yl generalizing c with
  | nil => rfl
  | cons y ys ih => rw [addC0_cons, List.length_cons, ih, List.length_cons]

theorem addC_length (B c : Int) (xl yl : List Int) :
    (addC B c xl yl).length = max xl.length yl.length + 1 := by
  induction xl generalizing yl c with
  | nil => rw [addC_nil_left, addC0_length]; simp
  | cons x xs ih =>
    cases yl with
    | nil => rw [addC_cons_nil, List.length_cons, ih]; simp
    | cons y ys =>
      rw [addC_cons_cons, List.length_cons, ih, List.length_cons, List.length_cons]
      omega

def subDig (B s : Int) : Int := if s < 0 then s + B else s

def subBor (s : Int) : Int := if s < 0 then 1 else 0

def subC (B b : Int) : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, [] => subDig B (x - b) :: subC B (subBor (x - b)) xs []
  | x :: xs, y :: ys => subDig B (x - y - b) :: subC B (subBor (x - y - b)) xs ys

@[simp] theorem subC_nil (B b : Int) (yl : List Int) : subC B b [] yl = [] := rfl

@[simp] theorem subC_cons_nil (B b x : Int) (xs : List Int) :
    subC B b (x :: xs) [] = subDig B (x - b) :: subC B (subBor (x - b)) xs [] := rfl

@[simp] theorem subC_cons_cons (B b x y : Int) (xs ys : List Int) :
    subC B b (x :: xs) (y :: ys)
      = subDig B (x - y - b) :: subC B (subBor (x - y - b)) xs ys := rfl

theorem subBor_mem (s : Int) : subBor s = 0 ∨ subBor s = 1 := by
  unfold subBor
  split <;> omega

theorem subDig_eq (B s : Int) : subDig B s = s + subBor s * B := by
  unfold subDig subBor
  split <;> omega

theorem subDig_digit {B s : Int} (hlo : -B ≤ s) (hhi : s < B) :
    0 ≤ subDig B s ∧ subDig B s < B := by
  unfold subDig
  split <;> omega

theorem subC_length (B b : Int) (xl yl : List Int) :
    (subC B b xl yl).length = xl.length := by
  induction xl generalizing yl b with
  | nil => rfl
  | cons x xs ih =>
    cases yl with
    | nil => rw [subC_cons_nil, List.length_cons, List.length_cons, ih]
    | cons y ys => rw [subC_cons_cons, List.length_cons, List.length_cons, ih]

theorem subC_digits {B : Int} (hB : 2 ≤ B) {xl yl : List Int}
    (hxl : Digits B xl) (hyl : Digits B yl) {b : Int} (hb : b = 0 ∨ b = 1) :
    Digits B (subC B b xl yl) := by
  induction xl generalizing yl b with
  | nil => rw [subC_nil]; exact digits_nil B
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := digits_cons.mp hxl
    cases yl with
    | nil =>
      rw [subC_cons_nil, digits_cons]
      exact ⟨subDig_digit (by omega) (by omega),
        ih hxs (digits_nil B) (subBor_mem _)⟩
    | cons y ys =>
      obtain ⟨hy, hys⟩ := digits_cons.mp hyl
      rw [subC_cons_cons, digits_cons]
      exact ⟨subDig_digit (by omega) (by omega),
        ih hxs hys (subBor_mem _)⟩

theorem subC_tail_le {B x y b vx vy : Int} (hB : 1 ≤ B)
    (hx0 : 0 ≤ x) (hxB : x < B) (hy0 : 0 ≤ y) (hyB : y < B)
    (hb : b = 0 ∨ b = 1) (h : y + B * vy + b ≤ x + B * vx) :
    vy + subBor (x - y - b) ≤ vx := by
  unfold subBor
  by_cases hs : x - y - b < 0
  · rw [if_pos hs]
    by_cases hvx : vx ≤ vy
    · have hmul : B * vx ≤ B * vy := Int.mul_le_mul_of_nonneg_left hvx (by omega)
      omega
    · omega
  · rw [if_neg hs]
    by_cases hvx : vx ≤ vy - 1
    · have hmul : B * vx ≤ B * (vy - 1) := Int.mul_le_mul_of_nonneg_left hvx (by omega)
      rw [Int.mul_sub, Int.mul_one] at hmul
      omega
    · omega

theorem subC_val_gen {B : Int} (hB : 2 ≤ B) {xl yl : List Int}
    (hxl : Digits B xl) (hyl : Digits B yl) {b : Int} (hb : b = 0 ∨ b = 1)
    (hlen : yl.length ≤ xl.length) (hle : val B yl + b ≤ val B xl) :
    val B (subC B b xl yl) = val B xl - val B yl - b := by
  induction xl generalizing yl b with
  | nil =>
    cases yl with
    | nil =>
      rw [subC_nil, val_nil]
      omega
    | cons y ys => simp at hlen
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := digits_cons.mp hxl
    cases yl with
    | nil =>
      have htail : (0 : Int) + subBor (x - 0 - b) ≤ val B xs :=
        subC_tail_le (by omega) hx.1 hx.2 (by omega) (by omega) hb (by
          rw [val_cons, val_nil] at hle
          omega)
      have hle' : val B [] + subBor (x - b) ≤ val B xs := by
        have e : x - 0 - b = x - b := by omega
        rw [val_nil]
        rwa [e] at htail
      have ihv := ih hxs (digits_nil B) (subBor_mem _) (by simp) hle'
      rw [subC_cons_nil, val_cons, val_cons, ihv, val_nil, subDig_eq,
        Int.mul_comm (subBor (x - b)) B]
      simp only [Int.mul_sub]
      omega
    | cons y ys =>
      obtain ⟨hy, hys⟩ := digits_cons.mp hyl
      have htail : val B ys + subBor (x - y - b) ≤ val B xs :=
        subC_tail_le (by omega) hx.1 hx.2 hy.1 hy.2 hb (by
          rw [val_cons, val_cons] at hle
          omega)
      have hlen' : ys.length ≤ xs.length := by
        rw [List.length_cons, List.length_cons] at hlen
        omega
      have ihv := ih hxs hys (subBor_mem _) hlen' htail
      rw [subC_cons_cons, val_cons, val_cons, val_cons, ihv, subDig_eq,
        Int.mul_comm (subBor (x - y - b)) B]
      simp only [Int.mul_sub]
      omega

theorem subC_val {B : Int} (hB : 2 ≤ B) {xl yl : List Int}
    (hxl : Digits B xl) (hyl : Digits B yl)
    (hlen : yl.length ≤ xl.length) (hle : val B yl ≤ val B xl) :
    val B (subC B 0 xl yl) = val B xl - val B yl := by
  have h := subC_val_gen hB hxl hyl (Or.inl rfl) hlen (by omega)
  omega

theorem needK_eq_of_lt {m : Nat} (h : m < 4) : needK m = 0 := by
  match m with
  | 0 => rw [needK]
  | 1 => rw [needK]; simp
  | 2 => rw [needK]; simp
  | 3 => rw [needK]; simp
  | n + 4 => omega

theorem needK_eq {m : Nat} (h : 4 ≤ m) :
    needK m = max (max (needK (m / 2)) (needK (m - m / 2)))
      (4 * (m - m / 2) + 4 + needK (m - m / 2 + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [needK]
  simp only [show ¬ (k + 1 < 4) by omega, ↓reduceDIte]
  rfl

theorem needK_div2_le {m : Nat} (h : 4 ≤ m) : needK (m / 2) ≤ needK m := by
  rw [needK_eq h]
  exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)

theorem needK_hi_le {m : Nat} (h : 4 ≤ m) : needK (m - m / 2) ≤ needK m := by
  rw [needK_eq h]
  exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)

theorem needK_hi1_le {m : Nat} (h : 4 ≤ m) :
    4 * (m - m / 2) + 4 + needK (m - m / 2 + 1) ≤ needK m := by
  rw [needK_eq h]
  exact Nat.le_max_right _ _

theorem needK_four : needK 4 = 12 := by
  have e : needK 4 = max (max (needK 2) (needK 2)) (4 * 2 + 4 + needK 3) :=
    needK_eq (m := 4) (by omega)
  rw [needK_eq_of_lt (m := 2) (by omega), needK_eq_of_lt (m := 3) (by omega)] at e
  omega

theorem needK_five : needK 5 = 28 := by
  have e : needK 5 = max (max (needK 2) (needK 3)) (4 * 3 + 4 + needK 4) :=
    needK_eq (m := 5) (by omega)
  rw [needK_eq_of_lt (m := 2) (by omega), needK_eq_of_lt (m := 3) (by omega),
    needK_four] at e
  omega

theorem needK_six : needK 6 = 28 := by
  have e : needK 6 = max (max (needK 3) (needK 3)) (4 * 3 + 4 + needK 4) :=
    needK_eq (m := 6) (by omega)
  rw [needK_eq_of_lt (m := 3) (by omega), needK_four] at e
  omega

theorem needK_seven : needK 7 = 48 := by
  have e : needK 7 = max (max (needK 3) (needK 4)) (4 * 4 + 4 + needK 5) :=
    needK_eq (m := 7) (by omega)
  rw [needK_eq_of_lt (m := 3) (by omega), needK_four, needK_five] at e
  omega

theorem needK_eight : needK 8 = 48 := by
  have e : needK 8 = max (max (needK 4) (needK 4)) (4 * 4 + 4 + needK 5) :=
    needK_eq (m := 8) (by omega)
  rw [needK_four, needK_five] at e
  omega

private theorem needK_le_aux : ∀ k m, m < k → needK m ≤ 8 * m := by
  intro k
  induction k with
  | zero => intro m hm; omega
  | succ k ih =>
    intro m hm
    by_cases hlt : m < 4
    · rw [needK_eq_of_lt hlt]; omega
    by_cases hsmall : m ≤ 8
    · have hcases : m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
        simp only [needK_four, needK_five, needK_six, needK_seven, needK_eight] <;> omega
    · have hge : 4 ≤ m := by omega
      have hh : m / 2 < k := by omega
      have hhi : m - m / 2 < k := by omega
      have hhi1 : m - m / 2 + 1 < k := by omega
      have e1 := ih (m / 2) hh
      have e2 := ih (m - m / 2) hhi
      have e3 := ih (m - m / 2 + 1) hhi1
      rw [needK_eq hge]
      have hdiv : m / 2 + m / 2 ≤ m ∧ m ≤ m / 2 + m / 2 + 1 := by omega
      omega

theorem needK_le (m : Nat) : needK m ≤ 8 * m :=
  needK_le_aux (m + 1) m (by omega)

end CDKaraMath
end Pilot
end CsemDirect
end SafeCompCert
