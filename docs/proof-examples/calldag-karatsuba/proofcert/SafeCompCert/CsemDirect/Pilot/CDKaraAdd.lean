import SafeCompCert.CsemDirect.Pilot.CDKaraSpec
import SafeCompCert.CsemDirect.WP.ArrayExtra
import SafeCompCert.CsemDirect.WP.LocalMem
import SafeCompCert.CsemDirect.Pilot.CDKaraMath
import SafeCompCert.CsemDirect.Pilot.CDKaraMem
import SafeCompCert.CsemDirect.WP.Div

namespace SafeCompCert
namespace CsemDirect
namespace Pilot
namespace CDKara

open CompCert SafeCompCert.Testing.CDKaratsubaSrc
open WP

open SafeCompCert.Testing.CDBigNumSpec (val Digits)

namespace CDKaraAddAux

def addC (B : Int) (c : Int) : List Int → List Int → List Int × Int
  | _, [] => ([], c)
  | [], y :: yt =>
      let d := y + c
      let (t, e) := addC B (d / B) [] yt
      (d % B :: t, e)
  | x :: xt, y :: yt =>
      let d := y + c + x
      let (t, e) := addC B (d / B) xt yt
      (d % B :: t, e)

theorem addC_length (xs : List Int) : ∀ (ys : List Int),
    ∀ {B c : Int}, (addC B c xs ys).1.length = ys.length := by
  intro ys
  induction ys generalizing xs with
  | nil => rintro B c; rfl
  | cons y yt ih =>
    rintro B c
    cases xs with
    | nil =>
      simp only [addC]
      cases h : addC B ((y + c) / B) [] yt with | mk t e =>
      have ht : t.length = yt.length := by
        have h2 := ih (xs := ([] : List Int)) (B := B) (c := (y + c) / B)
        rw [h] at h2; exact h2
      simp only [Prod.fst, List.length_cons, ht]
    | cons x xt =>
      simp only [addC]
      cases h : addC B ((y + c + x) / B) xt yt with | mk t e =>
      have ht : t.length = yt.length := by
        have h2 := ih (xs := xt) (B := B) (c := (y + c + x) / B)
        rw [h] at h2; exact h2
      simp only [Prod.fst, List.length_cons, ht]

theorem val_take_succ (B : Int) (l : List Int) {n : Nat} (hn : n < l.length) :
    val B (l.take n) + B ^ n * l[n] = val B (l.take (n + 1)) := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => simp at hn
    | cons y yt => simp [val]
  | succ n ih =>
    cases l with
    | nil => simp at hn
    | cons y yt =>
      have hn' : n < yt.length := by simpa using hn
      have hi := ih (l := yt) hn'
      simp only [List.take_succ_cons, val, List.getElem_cons_succ]
      have hpow : B ^ (n + 1) = B * B ^ n := Int.pow_succ' B n
      have h1 : B ^ (n + 1) * yt[n] = B * (B ^ n * yt[n]) := by
        rw [hpow, Int.mul_assoc]
      have hd : B * (val B (yt.take n) + B ^ n * yt[n])
          = B * val B (yt.take n) + B * (B ^ n * yt[n]) := Int.mul_add _ _ _
      rw [← hi, hd, h1]; omega

theorem val_addC (B c : Int) (xs : List Int) : ∀ (ys : List Int),
    val B (addC B c xs ys).1 + B ^ ys.length * (addC B c xs ys).2
    = val B (xs.take ys.length) + (val B ys + c) := by
  intro ys
  induction ys generalizing B c xs with
  | nil =>
    simp only [addC, val, Prod.fst, Prod.snd, List.length_nil, List.take_zero, Int.one_mul, Int.zero_add, Int.add_zero]
    show B ^ (0 : Nat) * c = c
    simp
  | cons y yt ih =>
    cases xs with
    | nil =>
      simp only [addC, val, List.length_cons, List.take_cons]
      cases h : addC B ((y + c) / B) [] yt with | mk t e =>
      have hi := ih (B := B) (xs := ([] : List Int)) (c := (y + c) / B)
      rw [h] at hi
      have htlen : t.length = yt.length := by
        have := addC_length ([] : List Int) yt (B := B) (c := (y + c) / B)
        rw [h] at this; exact this
      simp only [Prod.fst, Prod.snd, List.take_nil] at hi
      simp only [Prod.fst, Prod.snd, val]
      have hpow : B ^ (yt.length + 1) = B * B ^ yt.length := Int.pow_succ' B _
      have hdiv : (y + c) % B + B * ((y + c) / B) = y + c := Int.emod_add_mul_ediv _ _
      have h1 : B ^ (yt.length + 1) * e = B * (B ^ yt.length * e) := by
        rw [hpow, Int.mul_assoc]
      have hd : B * (val B t + B ^ yt.length * e)
          = B * val B t + B * (B ^ yt.length * e) := Int.mul_add _ _ _
      have hgoal : (y + c) % B + B * val B t + B ^ (yt.length + 1) * e
          = (y + c) % B + B * (val B t + B ^ yt.length * e) := by
        rw [h1, hd]; omega
      have hd2 : B * (val B ([] : List Int) + (val B yt + (y + c) / B))
          = B * val B ([] : List Int) + B * (val B yt + (y + c) / B) := Int.mul_add _ _ _
      have hd3 : B * (val B yt + (y + c) / B)
          = B * val B yt + B * ((y + c) / B) := Int.mul_add _ _ _
      have hvn : val B ([] : List Int) = 0 := rfl
      rw [hgoal, hi]
      simp only [hvn, List.take_nil] at hd2 ⊢
      omega
    | cons x xt =>
      simp only [addC, val, List.length_cons, List.take_succ_cons]
      cases h : addC B ((y + c + x) / B) xt yt with | mk t e =>
      have hi := ih (B := B) (xs := xt) (c := (y + c + x) / B)
      rw [h] at hi
      have htlen : t.length = yt.length := by
        have := addC_length xt yt (B := B) (c := (y + c + x) / B)
        rw [h] at this; exact this
      simp only [Prod.fst, Prod.snd] at hi
      simp only [Prod.fst, Prod.snd, val]
      have hpow : B ^ (yt.length + 1) = B * B ^ yt.length := Int.pow_succ' B _
      have hdiv : (y + c + x) % B + B * ((y + c + x) / B) = y + c + x := Int.emod_add_mul_ediv _ _
      have h1 : B ^ (yt.length + 1) * e = B * (B ^ yt.length * e) := by
        rw [hpow, Int.mul_assoc]
      have hd : B * (val B t + B ^ yt.length * e)
          = B * val B t + B * (B ^ yt.length * e) := Int.mul_add _ _ _
      have hgoal : (y + c + x) % B + B * val B t + B ^ (yt.length + 1) * e
          = (y + c + x) % B + B * (val B t + B ^ yt.length * e) := by
        rw [h1, hd]; omega
      have hd2 : B * (val B (xt.take yt.length) + (val B yt + (y + c + x) / B))
          = B * val B (xt.take yt.length) + B * (val B yt + (y + c + x) / B) := Int.mul_add _ _ _
      have hd3 : B * (val B yt + (y + c + x) / B)
          = B * val B yt + B * ((y + c + x) / B) := Int.mul_add _ _ _
      rw [hgoal, hi]
      omega

theorem ediv_le_one {B d : Int} (hB : 2 ≤ B) (h0 : 0 ≤ d) (h1 : d ≤ 2 * B - 1) :
    d / B = 0 ∨ d / B = 1 := by
  have hq := Int.mul_ediv_add_emod d B
  have hm0 := Int.emod_nonneg d (by omega : B ≠ 0)
  have hm1 := Int.emod_lt_of_pos d (by omega : 0 < B)
  by_cases h2 : 2 ≤ d / B
  · have hle := Int.mul_le_mul_of_nonneg_left h2 (by omega : (0 : Int) ≤ B)
    rw [show B * (2 : Int) = 2 * B from Int.mul_comm B 2] at hle
    omega
  · by_cases h3 : d / B ≤ -1
    · have hle := Int.mul_le_mul_of_nonneg_left h3 (by omega : (0 : Int) ≤ B)
      omega
    · omega

theorem addC_spec {B : Int} (hB : 2 ≤ B) (c : Int) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (xs : List Int) :
    ∀ (ys : List Int), Digits B xs → Digits B ys →
    0 ≤ (addC B c xs ys).2 ∧ (addC B c xs ys).2 ≤ 1 ∧ Digits B (addC B c xs ys).1 ∧
    (∀ j (hj : j < ys.length) (hxj : j < xs.length),
      0 ≤ ys[j] + xs[j]'hxj ∧ ys[j] + xs[j]'hxj ≤ 2 * B - 2) := by
  intro ys
  induction ys generalizing c xs with
  | nil =>
    intro _ _
    exact ⟨hc0, hc1, by simp [addC, Digits], fun j hj _ => by simp at hj⟩
  | cons y yt ih =>
    intro hDx hDy
    have hy : 0 ≤ y ∧ y < B := hDy y (by simp)
    have hdyt : Digits B yt := fun z hz => hDy z (List.mem_cons_of_mem _ hz)
    cases xs with
    | nil =>
      simp only [addC]
      cases h : addC B ((y + c) / B) [] yt with | mk t e =>
      obtain ⟨hdv0, hdv1⟩ : 0 ≤ (y + c) / B ∧ (y + c) / B ≤ 1 := by
        rcases ediv_le_one (d := y + c) hB (by omega) (by omega) with h' | h' <;> simp [h']
      obtain ⟨h1, h2, h3, h4⟩ := ih ((y + c) / B) hdv0 hdv1 ([] : List Int) (fun z hz => nomatch hz) hdyt
      rw [h] at h1 h2 h3
      simp only [Prod.fst, Prod.snd] at h1 h2 h3 ⊢
      refine ⟨h1, h2, fun z hz => ?_, fun j hj hxj => by simp at hxj⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
      · exact h3 z hz
    | cons x xt =>
      have hx : 0 ≤ x ∧ x < B := hDx x (by simp)
      have hdxt : Digits B xt := fun z hz => hDx z (List.mem_cons_of_mem _ hz)
      simp only [addC]
      cases h : addC B ((y + c + x) / B) xt yt with | mk t e =>
      obtain ⟨hdv0, hdv1⟩ : 0 ≤ (y + c + x) / B ∧ (y + c + x) / B ≤ 1 := by
        rcases ediv_le_one (d := y + c + x) hB (by omega) (by omega) with h' | h' <;> simp [h']
      obtain ⟨h1, h2, h3, h4⟩ := ih ((y + c + x) / B) hdv0 hdv1 _ hdxt hdyt
      rw [h] at h1 h2 h3
      simp only [Prod.fst, Prod.snd] at h1 h2 h3 ⊢
      refine ⟨h1, h2, fun z hz => ?_, fun j hj hxj => ?_⟩
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
        · exact h3 z hz
      · cases j with
        | zero => simp only [List.getElem_cons_zero]; omega
        | succ j =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj hxj
          simp only [List.getElem_cons_succ]
          exact h4 j hj hxj

theorem addC_append {B c : Int} (xs₁ xs₂ : List Int) : ∀ (ys₁ ys₂ : List Int),
    (ys₁.length ≤ xs₁.length ∨ xs₂ = []) →
    addC B c (xs₁ ++ xs₂) (ys₁ ++ ys₂)
      = ((addC B c xs₁ ys₁).1 ++ (addC B (addC B c xs₁ ys₁).2 (xs₁.drop ys₁.length ++ xs₂) ys₂).1,
         (addC B (addC B c xs₁ ys₁).2 (xs₁.drop ys₁.length ++ xs₂) ys₂).2) := by
  intro ys₁
  induction ys₁ generalizing c xs₁ xs₂ with
  | nil => intro ys₂ _; simp [addC, List.drop_zero]
  | cons y yt ih =>
    intro ys₂ hlen
    cases xs₁ with
    | nil =>
      rcases hlen with h | rfl
      · simp at h
      · simp only [List.nil_append, addC, List.length_nil, List.drop_nil]
        cases h₁ : addC B ((y + c) / B) [] yt with | mk t₁ e₁ =>
        cases h₂ : addC B ((y + c) / B) [] (yt ++ ys₂) with | mk t₂ e₂ =>
        cases h₃ : addC B e₁ ([] : List Int) ys₂ with | mk t₃ e₃ =>
        have hi := @ih ((y + c) / B) [] [] ys₂ (.inr rfl)
        simp only [List.nil_append, List.drop_nil] at hi
        rw [h₁, h₂, h₃] at hi
        obtain ⟨e1, e2⟩ := Prod.mk.inj hi
        simp only [addC, h₂, h₃, Prod.fst, Prod.snd, List.cons_append, e1, e2]
    | cons x xt =>
      simp only [List.cons_append, addC]
      cases h₁ : addC B ((y + c + x) / B) xt yt with | mk t₁ e₁ =>
      cases h₂ : addC B ((y + c + x) / B) (xt ++ xs₂) (yt ++ ys₂) with | mk t₂ e₂ =>
      have hdrop : (x :: xt).drop (yt.length + 1) = xt.drop yt.length := rfl
      cases h₃ : addC B e₁ (xt.drop yt.length ++ xs₂) ys₂ with | mk t₃ e₃ =>
      have hi := @ih ((y + c + x) / B) xt xs₂ ys₂
        (by rcases hlen with h | h
            · simp only [List.length_cons] at h; exact .inl (by omega)
            · exact .inr h)
      rw [h₁, h₂, h₃] at hi
      obtain ⟨e1, e2⟩ := Prod.mk.inj hi
      simp only [h₃, Prod.fst, Prod.snd, List.length_cons, hdrop, List.cons_append, e1, e2]

theorem addC_take_step {B c : Int} (xl yl : List Int) {i : Nat} (hi : i < yl.length)
    (u : List Int × Int) (hu : u = addC B c (xl.take i) (yl.take i)) :
    addC B c (xl.take (i + 1)) (yl.take (i + 1))
      = (u.1 ++ [(yl[i]'hi + u.2 + (xl.getD i 0)) % B],
         (yl[i]'hi + u.2 + (xl.getD i 0)) / B) := by
  subst hu
  rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [Option.toList]
  have hdrop : (xl.take i).drop (yl.take i).length = [] :=
    List.drop_eq_nil_of_le (by simp only [List.length_take]; omega)
  by_cases hx : i < xl.length
  · rw [List.getElem?_eq_getElem hx]
    simp only [Option.toList]
    rw [addC_append (xl.take i) [xl[i]] (yl.take i) [yl[i]]
      (.inl (by rw [List.length_take, List.length_take]; omega)), hdrop]
    simp only [List.nil_append, addC, Prod.fst, Prod.snd,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some]
  · rw [List.getElem?_eq_none (by omega : xl.length ≤ i)]
    simp only [Option.toList_none, List.append_nil]
    rw [← List.append_nil (xl.take i)]
    rw [addC_append (xl.take i) [] (yl.take i) [yl[i]] (.inr rfl), hdrop]
    simp only [List.append_nil]
    simp only [List.nil_append, List.append_nil, addC, Prod.fst, Prod.snd,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : xl.length ≤ i),
      Option.getD_none, Int.add_zero]

end CDKaraAddAux

namespace CDKaraAddAux

open SafeCompCert.Testing.CDBigNumSpec (val Digits)

theorem arrayRO_store_disj {m m' : Mem} {b b' : Block} {o o' : Int} {l : List Int} {v : Val}
    (h : ArrayRO m b o l) (hs : Mem.store .Mint32 m b' o' v = some m') (hpos : 1 ≤ b')
    (hdisj : b ≠ b' ∨ o + 4 * l.length ≤ o' ∨ o' + 4 ≤ o) : ArrayRO m' b o l := by
  refine ⟨h.ints, fun i hi => ?_⟩
  rcases hdisj with hne | hle | hle
  · exact Mem.load_store_other hpos hs (h.load i hi) (.inl hne)
  · exact Mem.load_store_other hpos hs (h.load i hi)
      (.inr (by simp only [MemoryChunk.size]; omega))
  · exact Mem.load_store_other hpos hs (h.load i hi)
      (.inr (by simp only [MemoryChunk.size]; omega))

theorem disj_cell {rb xb : Block} {ro xo : Int} {n nx i : Nat}
    (hD : DisjK rb ro n xb xo nx) (hi : i < n) :
    xb ≠ rb ∨ xo + 4 * nx ≤ ro + 4 * i ∨ ro + 4 * i + 4 ≤ xo := by
  rcases hD with hne | hle | hle
  · exact .inl (Ne.symm hne)
  · right; right; omega
  · right; left; omega

theorem disj_range {rb xb : Block} {ro xo : Int} {n nx : Nat} (hD : DisjK rb ro n xb xo nx) :
    ∀ z, xo ≤ z → z < xo + 4 * nx → ¬ locRange rb ro (ro + 4 * n) xb z := by
  intro z hz1 hz2 hr
  rcases hD with hne | hle | hle
  · exact hne hr.1.symm
  · have := hr.2.2; omega
  · have := hr.2.1; omega

theorem block_pos_of_writable {m : Mem} (hwf : Mem.Wf m) {b : Block} {o : Int} {n : Nat}
    (h : WritableAt m b o n) (hn : 0 < n) : 1 ≤ b := by
  have hw := h 0 hn
  have hw' : Mem.validAccess m .Mint32 b o .Writable = true := by
    simpa using hw
  simp only [Mem.validAccess, Bool.and_eq_true] at hw'
  exact hwf.block_pos_of_perm ((rangePerm_iff m b .Cur _ _ _).1 hw'.1 o (Int.le_refl _)
    (by simp only [MemoryChunk.size]; omega))

theorem permsGe_store {m₁ m m' : Mem} (h : PermsGe (fun _ _ => True) m₁ m)
    {b : Block} {o : Int} {v : Val} (hs : Mem.store .Mint32 m b o v = some m') :
    PermsGe (fun _ _ => True) m₁ m' :=
  pk_store h hs

end CDKaraAddAux

namespace CDKaraAddAux

theorem digits_take {B : Int} {l : List Int} (h : Digits B l) (n : Nat) :
    Digits B (l.take n) :=
  fun z hz => h z (List.mem_of_mem_take hz)

theorem val_append (B : Int) (l₁ : List Int) : ∀ (l₂ : List Int),
    val B (l₁ ++ l₂) = val B l₁ + B ^ l₁.length * val B l₂ := by
  intro l₂
  induction l₁ with
  | nil => simp [val]
  | cons z zt ih =>
    simp only [List.cons_append, val, List.length_cons]
    rw [ih]
    have hpow : B ^ (zt.length + 1) = B * B ^ zt.length := Int.pow_succ' B _
    have hd : B * (val B zt + B ^ zt.length * val B l₂)
        = B * val B zt + B * (B ^ zt.length * val B l₂) := Int.mul_add _ _ _
    have ha : B * (B ^ zt.length * val B l₂) = (B * B ^ zt.length) * val B l₂ :=
      (Int.mul_assoc _ _ _).symm
    rw [hd, ha, ← hpow]; omega

theorem addC_final {B : Int} (hB : 2 ≤ B) {xl yl : List Int}
    (hle : xl.length ≤ yl.length) (hDx : Digits B xl) (hDy : Digits B yl) :
    ((addC B 0 xl yl).1 ++ [(addC B 0 xl yl).2]).length = yl.length + 1 ∧
    val B ((addC B 0 xl yl).1 ++ [(addC B 0 xl yl).2]) = val B xl + val B yl ∧
    Digits B ((addC B 0 xl yl).1 ++ [(addC B 0 xl yl).2]) := by
  have hlen := addC_length xl yl (B := B) (c := 0)
  have hval := val_addC B 0 xl yl
  rw [List.take_of_length_le hle] at hval
  obtain ⟨hc0, hc1, hDig, -⟩ := addC_spec hB 0 (Int.le_refl 0) (by omega) xl yl hDx hDy
  refine ⟨by simp [hlen], ?_, fun z hz => ?_⟩
  · rw [val_append, hlen]
    simp only [val, Int.mul_zero, Int.add_zero]
    omega
  · rcases List.mem_append.1 hz with hz | hz
    · exact hDig z hz
    · simp only [List.mem_singleton] at hz; subst hz; exact ⟨hc0, by omega⟩

theorem addC_take_carry {B : Int} (hB : 2 ≤ B) {xl yl : List Int}
    (hDx : Digits B xl) (hDy : Digits B yl) (i : Nat) :
    0 ≤ (addC B 0 (xl.take i) (yl.take i)).2 ∧
      (addC B 0 (xl.take i) (yl.take i)).2 ≤ 1 := by
  have h := addC_spec hB 0 (Int.le_refl 0) (by omega) (xl.take i) (yl.take i)
    (digits_take hDx i) (digits_take hDy i)
  exact ⟨h.1, h.2.1⟩

theorem addC_take_length {B : Int} {xl yl : List Int} {i : Nat} (hi : i ≤ yl.length) :
    (addC B 0 (xl.take i) (yl.take i)).1.length = i := by
  rw [addC_length]; exact List.length_take_of_le hi

end CDKaraAddAux

open CDKaraAddAux (addC)

theorem semMod_int_pos {ce : CompositeEnv} {m : Mem} {a1 a2 : Attr} (n1 : Wrd 32) {y : Int}
    (h0 : 0 < y) (h1 : y < 2147483648) :
    semBinaryOperation ce .Omod (.Vint n1) (.Tint .I32 .Signed a1) (.Vint (Wrd.repr 32 y))
      (.Tint .I32 .Signed a2) m = some (.Vint (Wrd.mods n1 (Wrd.repr 32 y))) := by
  have hz : ¬ Wrd.repr 32 y = 0 := by simpa using repr_ne_zero32 h0 h1
  simp [semBinaryOperation, semMod, semBinarith, classifyBinarith, binarithType, semCast,
    classifyCast, Archi.ptr64, castIntInt, repr_ne_mone32 h0 h1]
  exact hz

theorem tdiv_eq_ediv_of_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) : a.tdiv b = a / b :=
  Int.tdiv_eq_ediv_of_nonneg ha

theorem tmod_eq_emod_of_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) : a.tmod b = a % b :=
  Int.tmod_eq_emod_of_nonneg ha

theorem arrayRO_store_frame {m m' : Mem} {b bf : Block} {o o' : Int} {l : List Int}
    {chunk : MemoryChunk} {v : Val} (h : ArrayRO m b o l)
    (hs : Mem.store chunk m bf o' v = some m') (hpos : 1 ≤ bf)
    (hne : 0 < l.length → b ≠ bf) : ArrayRO m' b o l :=
  ⟨h.ints, fun i hi => Mem.load_store_other hpos hs (h.load i hi) (.inl (hne (by omega)))⟩

def SnocSt (ge : CGenv) (e : CEnv) (m₀ : Mem) (x : AddNumVars) (i : Nat) (cy : Int)
    (dv : Option Val) (m : Mem) : Prop :=
  Loc ge fn_add_num e m₀
      (locRange x.rb (Ptrofs.unsigned x.ro) (Ptrofs.unsigned x.ro + 4 * i)) m
      [some (.Vptr x.xb x.xo), some (.Vint (Wrd.repr 32 x.xl.length)),
        some (.Vptr x.yb x.yo), some (.Vint (Wrd.repr 32 x.yl.length)),
        some (.Vptr x.rb x.ro), some (.Vint (Wrd.repr 32 x.base)),
        some (.Vint (Wrd.repr 32 i)), some (.Vint (Wrd.repr 32 cy)), dv] ∧
    ArrayAt m x.rb (Ptrofs.unsigned x.ro) (addC x.base 0 (x.xl.take i) (x.yl.take i)).1 ∧
    cy = (addC x.base 0 (x.xl.take i) (x.yl.take i)).2 ∧
    WritableAt m x.rb (Ptrofs.unsigned x.ro + 4 * i) (x.yl.length + 1 - i) ∧
    ArrayRO m x.xb (Ptrofs.unsigned x.xo) x.xl ∧
    ArrayRO m x.yb (Ptrofs.unsigned x.yo) x.yl ∧
    PermsGe (fun _ _ => True) m₀ m ∧ i ≤ x.yl.length

def addTailStmt : Statement :=
  match fn_add_num.fnBody with
  | .Ssequence _ (.Ssequence (.Sfor _ _ _ (.Ssequence _ (.Ssequence _ s))) _) => s
  | _ => .Sskip

theorem add_tail {c : WP.Ctx} {Q : Trace → Val → Mem → Prop} {n : Nat} {t : Trace}
    {k : Cont} {e : CEnv} {m₀ : Mem} {x : AddNumVars} {i : Nat} {cy D : Int} {mi : Mem}
    (hDrx : DisjK x.rb (Ptrofs.unsigned x.ro) (x.yl.length + 1) x.xb
      (Ptrofs.unsigned x.xo) x.xl.length)
    (hDry : DisjK x.rb (Ptrofs.unsigned x.ro) (x.yl.length + 1) x.yb
      (Ptrofs.unsigned x.yo) x.yl.length)
    (hbr : Ptrofs.unsigned x.ro + 4 * (x.yl.length + 1) ≤ Ptrofs.maxUnsigned + 1)
    (hbase2 : 2 ≤ x.base) (hbaseHi : x.base ≤ 46340)
    (hrbpos : 1 ≤ x.rb) (hrblt : x.rb < m₀.nextblock)
    (hxb : 0 < x.xl.length → x.xb < m₀.nextblock)
    (hyb : 0 < x.yl.length → x.yb < m₀.nextblock)
    (hylen : x.yl.length ≤ 2147483647)
    (hi : i < x.yl.length) (hD0 : 0 ≤ D) (hD1 : D ≤ 2 * x.base - 1)
    (heq1 : (addC x.base 0 (x.xl.take (i + 1)) (x.yl.take (i + 1))).1
      = (addC x.base 0 (x.xl.take i) (x.yl.take i)).1 ++ [D % x.base])
    (hSt : SnocSt c.ge e m₀ x i cy (some (.Vint (Wrd.repr 32 D))) mi)
    (hk : ∀ m', Loc c.ge fn_add_num e m₀
        (locRange x.rb (Ptrofs.unsigned x.ro) (Ptrofs.unsigned x.ro + 4 * (i + 1))) m'
        [some (.Vptr x.xb x.xo), some (.Vint (Wrd.repr 32 x.xl.length)),
          some (.Vptr x.yb x.yo), some (.Vint (Wrd.repr 32 x.yl.length)),
          some (.Vptr x.rb x.ro), some (.Vint (Wrd.repr 32 x.base)),
          some (.Vint (Wrd.repr 32 i)), some (.Vint (Wrd.repr 32 (D / x.base))),
          some (.Vint (Wrd.repr 32 D))] →
      ArrayAt m' x.rb (Ptrofs.unsigned x.ro)
        (addC x.base 0 (x.xl.take (i + 1)) (x.yl.take (i + 1))).1 →
      WritableAt m' x.rb (Ptrofs.unsigned x.ro + 4 * (i + 1))
        (x.yl.length + 1 - (i + 1)) →
      ArrayRO m' x.xb (Ptrofs.unsigned x.xo) x.xl →
      ArrayRO m' x.yb (Ptrofs.unsigned x.yo) x.yl →
      PermsGe (fun _ _ => True) m₀ m' →
      Wp c Q n t (.State fn_add_num .Sskip k e m')) :
    Wp c Q n t (.State fn_add_num addTailStmt k e mi) := by
  obtain ⟨hL, hA, hcyEq, hW, hAx, hAy, hpk, hile⟩ := hSt
  have hnb : 1 ≤ m₀.nextblock := by have := hL.wf₀.nextblockPos; omega
  have hulen : (addC x.base 0 (x.xl.take i) (x.yl.take i)).1.length = i :=
    CDKaraAddAux.addC_take_length hile
  have hW' : WritableAt mi x.rb
      (Ptrofs.unsigned x.ro + 4 * ↑(addC x.base 0 (x.xl.take i) (x.yl.take i)).1.length)
      (x.yl.length + 1 - i) := by rw [hulen]; exact hW
  have hoffs : Ptrofs.unsigned (Ptrofs.add x.ro (Ptrofs.mul (Ptrofs.repr 4)
        (Ptrofs.ofInts (Wrd.repr 32 i))))
      = Ptrofs.unsigned x.ro + 4 * i :=
    index_offset x.ro (by omega) (by omega) (by omega) hbr
  have hmod0 : 0 ≤ D % x.base := Int.emod_nonneg _ (by omega)
  have hmod1 : D % x.base < x.base := Int.emod_lt_of_pos _ (by omega)
  simp only [addTailStmt, fn_add_num]
  csp_steps
  have hsemMod : semBinaryOperation c.ge.genvCenv .Omod (.Vint (Wrd.repr 32 D)) T7
      (.Vint (Wrd.repr 32 x.base)) T7 mi
      = some (.Vint (Wrd.mods (Wrd.repr 32 D) (Wrd.repr 32 x.base))) :=
    semMod_int_pos _ (by omega) (by omega)
  have hoffs2 : Ptrofs.unsigned (Ptrofs.add x.ro (Ptrofs.mul
        (Ptrofs.repr (sizeof c.ge.genvCenv T7))
        (ptrofsOfInt .Signed (Wrd.repr 32 i))))
      = Ptrofs.unsigned x.ro + 4 * i :=
    index_offset_sz x.ro rfl (by omega) (by omega) (by omega) hbr
  csp_store
  case hva => rw [hoffs2]; exact writableAt_head hW (by omega)
  intro m₃ hs₃
  csp_int at hs₃
  rw [tmod_eq_emod_of_nonneg hD0 (by omega),
    show sizeof c.ge.genvCenv T7 = 4 from rfl,
    unsigned_add_small x.ro (by omega) (by
      have hmax : Ptrofs.maxUnsigned = 18446744073709551615 := by decide
      omega),
    ← hulen] at hs₃
  obtain ⟨hA₃, hW₃⟩ := buf_snoc hA hW' (by omega) ⟨by omega, by omega⟩ hrbpos hs₃
  rw [← heq1] at hA₃
  have hW₃ : WritableAt m₃ x.rb (Ptrofs.unsigned x.ro + 4 * (i + 1))
      (x.yl.length + 1 - (i + 1)) := by
    have hlen2 : ((addC x.base 0 (x.xl.take i) (x.yl.take i)).1
        ++ [D % x.base]).length = i + 1 := by simp [hulen]
    rw [hlen2, show x.yl.length + 1 - i - 1 = x.yl.length + 1 - (i + 1) by omega] at hW₃
    exact hW₃
  have hdisjx : x.xb ≠ x.rb ∨ Ptrofs.unsigned x.xo + 4 * x.xl.length
        ≤ Ptrofs.unsigned x.ro
          + 4 * ↑(addC x.base 0 (x.xl.take i) (x.yl.take i)).1.length ∨
      Ptrofs.unsigned x.ro
          + 4 * ↑(addC x.base 0 (x.xl.take i) (x.yl.take i)).1.length + 4
        ≤ Ptrofs.unsigned x.xo :=
    CDKaraAddAux.disj_cell hDrx (by rw [hulen]; omega)
  have hdisjy : x.yb ≠ x.rb ∨ Ptrofs.unsigned x.yo + 4 * x.yl.length
        ≤ Ptrofs.unsigned x.ro
          + 4 * ↑(addC x.base 0 (x.xl.take i) (x.yl.take i)).1.length ∨
      Ptrofs.unsigned x.ro
          + 4 * ↑(addC x.base 0 (x.xl.take i) (x.yl.take i)).1.length + 4
        ≤ Ptrofs.unsigned x.yo :=
    CDKaraAddAux.disj_cell hDry (by rw [hulen]; omega)
  have hAx₃ := CDKaraAddAux.arrayRO_store_disj hAx hs₃ hrbpos hdisjx
  have hAy₃ := CDKaraAddAux.arrayRO_store_disj hAy hs₃ hrbpos hdisjy
  have hpk₃ := pk_store hpk hs₃
  have hL₃ := (loc_store_caller hL hs₃ hrbpos hrblt).mono (W' :=
    locRange x.rb (Ptrofs.unsigned x.ro) (Ptrofs.unsigned x.ro + 4 * (i + 1))) (by
    intro b' o' h
    rcases h with h | ⟨rfl, h1, h2⟩
    · exact ⟨h.1, h.2.1, by have := h.2.2; omega⟩
    · simp only [MemoryChunk.size] at h2
      exact ⟨rfl, by omega, by omega⟩)
  csp_steps
  have hsemDiv : semBinaryOperation c.ge.genvCenv .Odiv (.Vint (Wrd.repr 32 D)) T7
      (.Vint (Wrd.repr 32 x.base)) T7 m₃
      = some (.Vint (Wrd.divs (Wrd.repr 32 D) (Wrd.repr 32 x.base))) :=
    semDiv_int_pos _ (by omega) (by omega)
  csp_set'
  intro m₄ hL₄ hs₄
  csp_int at hL₄
  rw [tdiv_eq_ediv_of_nonneg hD0 (by omega)] at hL₄
  have hA₄ := arrayAt_store_other hA₃ hs₄ (by bomega) (by bomega)
  have hW₄ := writableAt_store hW₃ hs₄
  have hAx₄ := arrayRO_store_frame hAx₃ hs₄ (by have := hnb; bomega) (fun h => by have := hxb h; bomega)
  have hAy₄ := arrayRO_store_frame hAy₃ hs₄ (by have := hnb; bomega) (fun h => by have := hyb h; bomega)
  have hpk₄ := pk_store hpk₃ hs₄
  csp_steps
  exact hk m₄ hL₄ hA₄ hW₄ hAx₄ hAy₄ hpk₄

theorem add_num_body_lib (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true) :
    ∀ m args x, addNumSpecI.Pre m args x → WP.Flat (globalenvC p) fdC_add_num m args →
      (∃ t' s', Cstrategy.Step S (globalenvC p) (.Callstate fdC_add_num args .Kstop m) t' s') ∧
      ∀ t' s', Cstrategy.Step S (globalenvC p) (.Callstate fdC_add_num args .Kstop m) t' s' →
        ∀ n, Wp (kctx S p hS hp) (addNumSpecI.Post x args m) n t' s' := by
  rintro m args x hpre hflat
  obtain ⟨hargs, hlenle, hAx, hAy, hWr, hbx, hby, hbr, hDrx, hDry, hylen, -, hbase2,
    hbaseHi, hDx, hDy⟩ := hpre
  subst hargs
  have hrbpos : 1 ≤ x.rb := CDKaraAddAux.block_pos_of_writable hflat.1 hWr (by omega)
  have hrblt : x.rb < m.nextblock := WritableAt.lt_next hflat.1 hWr (by omega)
  have hxb : 0 < x.xl.length → x.xb < m.nextblock := ArrayRO.lt_next hflat.1 hAx
  have hyb : 0 < x.yl.length → x.yb < m.nextblock := ArrayRO.lt_next hflat.1 hAy
  have hnb : 1 ≤ m.nextblock := by have := hflat.1.nextblockPos; omega
  unfold fdC_add_num
  refine AnyClient.table_entry_loc_client (c := kctx S p hS hp)
    (Q := addNumSpecI.Post x
      [.Vptr x.xb x.xo, .Vint (Wrd.repr 32 x.xl.length), .Vptr x.yb x.yo,
        .Vint (Wrd.repr 32 x.yl.length), .Vptr x.rb x.ro, .Vint (Wrd.repr 32 x.base)] m)
    (f := fn_add_num) (m₀ := m)
    entry0_add_num frame0_add_num (agree_add_num _) ?_ hflat.1 fun e m₂ hL n => ?_
  · rfl
  have hAx₂ := arrayRO_loc hL hAx (fun _ _ _ h => h)
  have hAy₂ := arrayRO_loc hL hAy (fun _ _ _ h => h)
  have hWr₂ := writableAt_loc hL hWr (fun _ _ _ h => h)
  have hpk₂ := hL.pk_entry
  csp_steps
  csp_set'
  intro m₃ hL₃ hs₃
  have hAx₃ := arrayRO_store_frame hAx₂ hs₃ (by have := hnb; bomega) (fun h => by have := hxb h; bomega)
  have hAy₃ := arrayRO_store_frame hAy₂ hs₃ (by have := hnb; bomega) (fun h => by have := hyb h; bomega)
  have hWr₃ := writableAt_store hWr₂ hs₃
  have hpk₃ := pk_store hpk₂ hs₃
  csp_steps
  csp_set'
  intro m₄ hL₄ hs₄
  have hAx₄ := arrayRO_store_frame hAx₃ hs₄ (by have := hnb; bomega) (fun h => by have := hxb h; bomega)
  have hAy₄ := arrayRO_store_frame hAy₃ hs₄ (by have := hnb; bomega) (fun h => by have := hyb h; bomega)
  have hWr₄ := writableAt_store hWr₃ hs₄
  have hpk₄ := pk_store hpk₃ hs₄
  csp_steps
  have hSnoc0 : SnocSt (kctx S p hS hp).ge e m x 0 0 none m₄ :=
    ⟨hL₄.mono (fun _ _ h => h.elim), ArrayAt.nil, rfl, by simpa using hWr₄, hAx₄, hAy₄,
      hpk₄, Nat.zero_le _⟩
  refine wp_loop (m₀ := m₄) (Inv := fun t mi => t = E0 ∧ ∃ i cyv dv,
    SnocSt (kctx S p hS hp).ge e m x i cyv dv mi) ?_ ⟨rfl, 0, 0, none, hSnoc0⟩
  rintro n ih t mi ⟨rfl, i, cyv, dv, hSt⟩
  obtain ⟨hL, hA, hcyEq, hW, hAxm, hAym, hpk, hile⟩ := hSt
  apply wp_det_later det_for
  csp_simple
  csp_int
  apply wp_val_for (boolVal_ofBool _ _ _ _)
  · intro hlt
    simp only [decide_eq_true_eq, Int.ofNat_lt] at hlt
    have hyi := hDy _ (List.getElem_mem hlt)
    have hyi0 : 0 ≤ x.yl[i]'hlt := hyi.1
    have hyi1 : x.yl[i]'hlt < x.base := hyi.2
    have hcy := CDKaraAddAux.addC_take_carry hbase2 hDx hDy i
    rw [← hcyEq] at hcy
    have hcy0 : 0 ≤ cyv := hcy.1
    have hcy1 : cyv ≤ 1 := hcy.2
    have hldy : Mem.loadv .Mint32 mi (.Vptr x.yb (Ptrofs.add x.yo
          (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.ofInts (Wrd.repr 32 i)))))
        = some (.Vint (Wrd.repr 32 (x.yl[i]'hlt))) :=
      arrayRO_loadv hAym hby (by omega) (by omega) (by omega)
    csp_steps
    csp_set'
    intro m₁ hL₁ hs₁
    have hA₁ := arrayAt_store_other' hA hs₁ (by have := hnb; bomega) (fun _ => by bomega)
    have hW₁ := writableAt_store hW hs₁
    have hAx₁ := arrayRO_store_frame hAxm hs₁ (by have := hnb; bomega) (fun h => by have := hxb h; bomega)
    have hAy₁ := arrayRO_store_frame hAym hs₁ (by have := hnb; bomega) (fun h => by have := hyb h; bomega)
    have hpk₁ := pk_store hpk hs₁
    csp_steps
    csp_simple
    csp_int
    apply wp_val_if (boolVal_ofBool _ _ _ _)
    · intro hcond
      simp only [decide_eq_true_eq, Int.ofNat_lt] at hcond
      have hxi := hDx _ (List.getElem_mem hcond)
      have hxi0 : 0 ≤ x.xl[i]'hcond := hxi.1
      have hxi1 : x.xl[i]'hcond < x.base := hxi.2
      have hldx : Mem.loadv .Mint32 m₁ (.Vptr x.xb (Ptrofs.add x.xo
            (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.ofInts (Wrd.repr 32 i)))))
          = some (.Vint (Wrd.repr 32 (x.xl[i]'hcond))) :=
        arrayRO_loadv hAx₁ hbx (by omega) (by omega) (by omega)
      csp_steps
      csp_set'
      intro m₂ hL₂ hs₂
      have hA₂ := arrayAt_store_other' hA₁ hs₂ (by have := hnb; bomega) (fun _ => by bomega)
      have hW₂ := writableAt_store hW₁ hs₂
      have hAx₂ := arrayRO_store_frame hAx₁ hs₂ (by have := hnb; bomega) (fun h => by have := hxb h; bomega)
      have hAy₂ := arrayRO_store_frame hAy₁ hs₂ (by have := hnb; bomega) (fun h => by have := hyb h; bomega)
      have hpk₂ := pk_store hpk₁ hs₂
      have hgetD : x.xl.getD i 0 = x.xl[i]'hcond := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcond]
      have hstep := CDKaraAddAux.addC_take_step x.xl x.yl hlt
        (addC x.base 0 (x.xl.take i) (x.yl.take i)) rfl
      have heq1 : (addC x.base 0 (x.xl.take (i + 1)) (x.yl.take (i + 1))).1
          = (addC x.base 0 (x.xl.take i) (x.yl.take i)).1
            ++ [(x.yl[i]'hlt + cyv + x.xl[i]'hcond) % x.base] := by
        have h1 := congrArg Prod.fst hstep
        rw [← hcyEq, hgetD] at h1
        exact h1
      have heq2 : (addC x.base 0 (x.xl.take (i + 1)) (x.yl.take (i + 1))).2
          = (x.yl[i]'hlt + cyv + x.xl[i]'hcond) / x.base := by
        have h2 := congrArg Prod.snd hstep
        rw [← hcyEq, hgetD] at h2
        exact h2
      csp_step
      csp_step
      refine add_tail hDrx hDry hbr hbase2 hbaseHi hrbpos hrblt hxb hyb hylen hlt
        (by omega) (by omega) heq1 ⟨hL₂, hA₂, hcyEq, hW₂, hAx₂, hAy₂, hpk₂, hile⟩ ?_
      intro m₅ hL₅ hA₅ hW₅ hAx₅ hAy₅ hpk₅
      csp_steps
      csp_incr'
      intro m₆ hL₆ hs₆
      have hA₆ := arrayAt_store_other' hA₅ hs₆ (by have := hnb; bomega) (fun _ => by bomega)
      have hW₆ := writableAt_store hW₅ hs₆
      have hAx₆ := arrayRO_store_frame hAx₅ hs₆ (by have := hnb; bomega) (fun h => by have := hxb h; bomega)
      have hAy₆ := arrayRO_store_frame hAy₅ hs₆ (by have := hnb; bomega) (fun h => by have := hyb h; bomega)
      have hpk₆ := pk_store hpk₅ hs₆
      csp_steps
      refine ih E0 m₆ ⟨rfl, i + 1, (x.yl[i]'hlt + cyv + x.xl[i]'hcond) / x.base,
        some (.Vint (Wrd.repr 32 (x.yl[i]'hlt + cyv + x.xl[i]'hcond))),
        ⟨?_, hA₆, heq2.symm, hW₆, hAx₆, hAy₆, hpk₆, hlt⟩⟩
      first | exact hL₆ | (rw [Int.natCast_add, Int.cast_ofNat_Int]; exact hL₆)
    · intro hcond
      simp only [decide_eq_false_iff_not, Int.ofNat_lt] at hcond
      have hgetD : x.xl.getD i 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hcond)]
      have hstep := CDKaraAddAux.addC_take_step x.xl x.yl hlt
        (addC x.base 0 (x.xl.take i) (x.yl.take i)) rfl
      have heq1 : (addC x.base 0 (x.xl.take (i + 1)) (x.yl.take (i + 1))).1
          = (addC x.base 0 (x.xl.take i) (x.yl.take i)).1
            ++ [(x.yl[i]'hlt + cyv) % x.base] := by
        have h1 := congrArg Prod.fst hstep
        rw [← hcyEq, hgetD, Int.add_zero] at h1
        exact h1
      have heq2 : (addC x.base 0 (x.xl.take (i + 1)) (x.yl.take (i + 1))).2
          = (x.yl[i]'hlt + cyv) / x.base := by
        have h2 := congrArg Prod.snd hstep
        rw [← hcyEq, hgetD, Int.add_zero] at h2
        exact h2
      csp_step
      refine add_tail hDrx hDry hbr hbase2 hbaseHi hrbpos hrblt hxb hyb hylen hlt
        (by omega) (by omega) heq1 ⟨hL₁, hA₁, hcyEq, hW₁, hAx₁, hAy₁, hpk₁, hile⟩ ?_
      intro m₅ hL₅ hA₅ hW₅ hAx₅ hAy₅ hpk₅
      csp_steps
      csp_incr'
      intro m₆ hL₆ hs₆
      have hA₆ := arrayAt_store_other' hA₅ hs₆ (by have := hnb; bomega) (fun _ => by bomega)
      have hW₆ := writableAt_store hW₅ hs₆
      have hAx₆ := arrayRO_store_frame hAx₅ hs₆ (by have := hnb; bomega) (fun h => by have := hxb h; bomega)
      have hAy₆ := arrayRO_store_frame hAy₅ hs₆ (by have := hnb; bomega) (fun h => by have := hyb h; bomega)
      have hpk₆ := pk_store hpk₅ hs₆
      csp_steps
      refine ih E0 m₆ ⟨rfl, i + 1, (x.yl[i]'hlt + cyv) / x.base,
        some (.Vint (Wrd.repr 32 (x.yl[i]'hlt + cyv))),
        ⟨?_, hA₆, heq2.symm, hW₆, hAx₆, hAy₆, hpk₆, hlt⟩⟩
      first | exact hL₆ | (rw [Int.natCast_add, Int.cast_ofNat_Int]; exact hL₆)
  · intro hge
    simp only [decide_eq_false_iff_not, Int.ofNat_lt] at hge
    have hiyl : i = x.yl.length := by omega
    subst hiyl
    have htxt : x.xl.take x.yl.length = x.xl := List.take_of_length_le hlenle
    have htyt : x.yl.take x.yl.length = x.yl := List.take_of_length_le (Nat.le_refl _)
    rw [htxt, htyt] at hA hcyEq
    have hcy := CDKaraAddAux.addC_take_carry hbase2 hDx hDy x.yl.length
    rw [htxt, htyt, ← hcyEq] at hcy
    have hcy0 : 0 ≤ cyv := hcy.1
    have hcy1 : cyv ≤ 1 := hcy.2
    have hulen : (addC x.base 0 x.xl x.yl).1.length = x.yl.length :=
      CDKaraAddAux.addC_length _ _
    have hW' : WritableAt mi x.rb
        (Ptrofs.unsigned x.ro + 4 * ↑(addC x.base 0 x.xl x.yl).1.length)
        (x.yl.length + 1 - x.yl.length) := by rw [hulen]; exact hW
    have hoffs : Ptrofs.unsigned (Ptrofs.add x.ro (Ptrofs.mul (Ptrofs.repr 4)
          (Ptrofs.ofInts (Wrd.repr 32 x.yl.length))))
        = Ptrofs.unsigned x.ro + 4 * x.yl.length :=
      index_offset (len := x.yl.length + 1) x.ro (by omega) (by omega)
        (by rw [Int.toNat_natCast]; omega) hbr
    have hoffs2 : Ptrofs.unsigned (Ptrofs.add x.ro (Ptrofs.mul
          (Ptrofs.repr (sizeof (kctx S p hS hp).ge.genvCenv T7))
          (ptrofsOfInt .Signed (Wrd.repr 32 x.yl.length))))
        = Ptrofs.unsigned x.ro + 4 * x.yl.length :=
      index_offset_sz (len := x.yl.length + 1) x.ro rfl (by omega) (by omega)
        (by rw [Int.toNat_natCast]; omega) hbr
    csp_steps
    csp_store
    case hva =>
      have h1 : Mem.validAccess mi .Mint32 x.rb
          (Ptrofs.unsigned x.ro + 4 * x.yl.length) .Writable = true :=
        writableAt_head hW (by omega)
      first | rwa [hoffs] | rwa [hoffs2]
    intro m₇ hs₇
    first | rw [hoffs] at hs₇ | rw [hoffs2] at hs₇
    rw [← hulen] at hs₇
    obtain ⟨hA₇, -⟩ := buf_snoc hA hW' (by omega) ⟨by omega, by omega⟩ hrbpos hs₇
    rw [hcyEq] at hA₇
    have hpk₇ := pk_store hpk hs₇
    have hL₇ := (loc_store_caller hL hs₇ hrbpos hrblt).mono (W' :=
      locRange x.rb (Ptrofs.unsigned x.ro)
        (Ptrofs.unsigned x.ro + 4 * (x.yl.length + 1))) (by
      intro b' o' h
      rcases h with h | ⟨rfl, h1, h2⟩
      · exact ⟨h.1, h.2.1, by have := h.2.2; omega⟩
      · simp only [MemoryChunk.size] at h2
        exact ⟨rfl, by omega, by omega⟩)
    csp_steps
    refine wp_skip_ret_loc hL₇ fun m' hu hu' => ?_
    have hfin := CDKaraAddAux.addC_final hbase2 hlenle hDx hDy
    refine ⟨rfl, rfl, ⟨_, ?_, hfin.1, hfin.2.1, hfin.2.2⟩, ⟨hu⟩,
      PermsGe.mono (Loc.pk_ret hL₇ hpk₇ hu') (fun _ _ _ => trivial)⟩
    exact arrayAt_unchanged' hA₇ hu'
      (fun _ => by simp only [Mem.validBlock, decide_eq_true_eq]; have := hL₇.next; bomega)
      (fun _ _ _ => hrblt)

end CDKara
end Pilot
end CsemDirect
end SafeCompCert
