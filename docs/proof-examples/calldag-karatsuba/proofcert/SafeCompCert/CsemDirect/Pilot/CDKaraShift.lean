import SafeCompCert.CsemDirect.Pilot.CDKaraSpec
import SafeCompCert.CsemDirect.WP.ArrayExtra
import SafeCompCert.CsemDirect.WP.Div

namespace SafeCompCert
namespace CsemDirect
namespace Pilot
namespace CDKara

open CompCert SafeCompCert.Testing.CDKaratsubaSrc
open WP
open SafeCompCert.Testing.CDBigNumSpec (val Digits)

namespace CDKaraShiftAux

theorem val_nil (B : Int) : val B [] = 0 := rfl
theorem val_cons (B : Int) (x : Int) (xs : List Int) : val B (x :: xs) = x + B * val B xs := rfl

theorem val_single (B v : Int) : val B [v] = v := by
  rw [val_cons, val_nil]
  omega

theorem val_append {B : Int} (la lb : List Int) :
    val B (la ++ lb) = val B la + B ^ la.length * val B lb := by
  induction la with
  | nil => rw [List.nil_append, val_nil, List.length_nil]; simp
  | cons x xs ih =>
    rw [List.cons_append, val_cons, ih, val_cons, List.length_cons, Int.pow_succ, Int.mul_add]
    have e : B * (B ^ xs.length * val B lb) = B ^ xs.length * B * val B lb := by
      rw [← Int.mul_assoc, Int.mul_comm B (B ^ xs.length)]
    rw [e]
    omega

theorem val_nonneg {B : Int} (hB : 0 ≤ B) {l : List Int} (hd : Digits B l) : 0 ≤ val B l := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    have hx := hd x List.mem_cons_self
    have hxs : Digits B xs := fun y hy => hd y (List.mem_cons_of_mem _ hy)
    have e := ih hxs
    rw [val_cons]
    have h2 : 0 ≤ B * val B xs := Int.mul_nonneg hB e
    omega

theorem val_take_drop {B : Int} (l : List Int) (i : Nat) :
    val B (l.take i) + B ^ i * val B (l.drop i) = val B l := by
  induction l generalizing i with
  | nil => simp [val_nil]
  | cons x xs ih =>
    cases i with
    | zero => simp [val_nil]
    | succ j =>
      rw [List.take_cons, List.drop_cons]
      simp only [Nat.add_sub_cancel]
      rw [val_cons, val_cons, Int.pow_succ, ← ih j, Int.mul_add]
      · have e : B * (B ^ j * val B (List.drop j xs)) = B ^ j * B * val B (List.drop j xs) := by
          rw [← Int.mul_assoc, Int.mul_comm B (B ^ j)]
        rw [e]
        omega
      · omega
      · omega

theorem digits_drop {B : Int} {l : List Int} (hd : Digits B l) (i : Nat) : Digits B (l.drop i) :=
  fun x hx => hd x (List.mem_of_mem_drop hx)

theorem digits_set {B : Int} {l : List Int} (hd : Digits B l) {j : Nat} {v : Int}
    (hv : 0 ≤ v ∧ v < B) : Digits B (l.set j v) := by
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with h | rfl
  · exact hd x h
  · exact hv

theorem getD_bound {B : Int} (hB : 0 < B) {l : List Int} (hd : Digits B l) (i : Nat) :
    0 ≤ l.getD i 0 ∧ l.getD i 0 < B := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => exact ⟨Int.le_refl 0, hB⟩
  | some x => exact hd x (List.mem_of_getElem? h)

theorem getD_length {l : List Int} {i : Nat} (hi : i < l.length) : l.getD i 0 = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem drop_cons' {l : List Int} {j : Nat} (hj : j < l.length) :
    l.drop j = l[j] :: l.drop (j + 1) := by
  induction l generalizing j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons x xs ih =>
    cases j with
    | zero => rfl
    | succ j' =>
      have hj' : j' < xs.length := by simpa using hj
      rw [List.drop_succ_cons, ih hj']
      simp

theorem drop_val_getD {B : Int} (l : List Int) (i : Nat) :
    val B (l.drop i) = l.getD i 0 + B * val B (l.drop (i + 1)) := by
  by_cases hi : i < l.length
  · rw [drop_cons' hi, val_cons]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  · have h1 : l.drop i = [] := by
      rw [List.drop_eq_nil_iff]; omega
    have h2 : l.drop (i + 1) = [] := by
      rw [List.drop_eq_nil_iff]; omega
    have h3 : l.getD i 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.2 (by omega)]
      rfl
    rw [h1, h2, h3, val_nil]
    simp

theorem take_set_succ {l : List Int} {j : Nat} (hj : j < l.length) (v : Int) :
    (l.set j v).take (j + 1) = l.take j ++ [v] := by
  induction l generalizing j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons x xs ih =>
    cases j with
    | zero => rfl
    | succ j' =>
      have hj' : j' < xs.length := by simpa using hj
      rw [List.set_cons_succ, List.take_succ_cons, List.take_succ_cons, ih hj', List.cons_append]

theorem pow_one_le {B : Int} (hB : 1 ≤ B) : ∀ n : Nat, 1 ≤ B ^ n
  | 0 => by rw [Int.pow_zero]; exact Int.le_refl 1
  | n + 1 => by
    have ih := pow_one_le hB n
    rw [Int.pow_succ]
    have h3 : B ^ n * 1 ≤ B ^ n * B :=
      Int.mul_le_mul_of_nonneg_left hB (by omega)
    rw [Int.mul_one] at h3
    omega

theorem pow_le_aux {B : Int} (hB : 1 ≤ B) {a b : Nat} (h : a ≤ b) : B ^ a ≤ B ^ b := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  rw [Int.pow_add]
  have h1 : 0 < B ^ a := Int.pow_pos (by omega)
  have h2 : 1 ≤ B ^ d := pow_one_le hB d
  have h3 : B ^ a * 1 ≤ B ^ a * B ^ d := Int.mul_le_mul_of_nonneg_left h2 (Int.le_of_lt h1)
  omega

theorem alg_step {P B vt cy vr vs vr1 vs1 d cd sd : Int}
    (hd : d = cd + cy + sd) (her : vr = cd + B * vr1) (hes : vs = sd + B * vs1) :
    vt + P * (d % B) + (P * B) * (d / B + vr1 + vs1) = vt + P * (cy + vr + vs) := by
  have e1 : B * (d / B) + d % B = d := Int.mul_ediv_add_emod d B
  have scal : d % B + B * (d / B + vr1 + vs1) = cy + vr + vs := by
    rw [Int.mul_add, Int.mul_add]
    omega
  rw [Int.mul_assoc P B (d / B + vr1 + vs1)]
  have ef : P * (d % B) + P * (B * (d / B + vr1 + vs1)) = P * (cy + vr + vs) := by
    rw [← Int.mul_add, scal]
  omega

theorem pure_step {B : Int} (hB : 2 ≤ B) {rl sl cur : List Int} {k i : Nat} {cy d : Int}
    (hcy : 0 ≤ cy ∧ cy ≤ 1)
    (hdsl : Digits B sl) (hdcur : Digits B cur)
    (hj : k + i < cur.length)
    (hcell : cur.getD (k + i) 0 = rl.getD (k + i) 0)
    (hd : d = cur.getD (k + i) 0 + cy + sl.getD i 0)
    (heq : val B (cur.take (k + i)) + B ^ (k + i) *
        (cy + val B (rl.drop (k + i)) + val B (sl.drop i))
      = val B rl + B ^ k * val B sl) :
    0 ≤ d / B ∧ d / B ≤ 1 ∧
    val B ((cur.set (k + i) (d % B)).take (k + (i + 1))) + B ^ (k + (i + 1)) *
        (d / B + val B (rl.drop (k + (i + 1))) + val B (sl.drop (i + 1)))
      = val B rl + B ^ k * val B sl ∧
    Digits B (cur.set (k + i) (d % B)) := by
  have hcB := getD_bound (show (0:Int) < B by omega) hdcur (k + i)
  have hsB := getD_bound (show (0:Int) < B by omega) hdsl i
  have hd0 : 0 ≤ d := by omega
  have hd2 : d < 2 * B := by omega
  have hdiv0 : 0 ≤ d / B := Int.ediv_nonneg hd0 (by omega)
  have hdiv1 : d / B ≤ 1 := by
    have := Int.ediv_lt_of_lt_mul (show (0:Int) < B by omega) (a := d) (b := 2) hd2
    omega
  have hmod : 0 ≤ d % B ∧ d % B < B :=
    ⟨Int.emod_nonneg d (by omega), Int.emod_lt_of_pos d (by omega)⟩
  refine ⟨hdiv0, hdiv1, ?_, digits_set hdcur hmod⟩
  have hki : k + (i + 1) = (k + i) + 1 := by omega
  rw [hki, take_set_succ hj, val_append, val_single, List.length_take,
    Nat.min_eq_left (by omega : k + i ≤ cur.length), Int.pow_succ]
  have her : val B (rl.drop (k + i)) = rl.getD (k + i) 0 + B * val B (rl.drop (k + i + 1)) :=
    drop_val_getD rl (k + i)
  have hes : val B (sl.drop i) = sl.getD i 0 + B * val B (sl.drop (i + 1)) :=
    drop_val_getD sl i
  have e := alg_step (P := B ^ (k + i)) (vt := val B (cur.take (k + i)))
    (cy := cy) (vr := val B (rl.drop (k + i))) (vs := val B (sl.drop i))
    (vr1 := val B (rl.drop (k + i + 1))) (vs1 := val B (sl.drop (i + 1)))
    (d := d) (cd := rl.getD (k + i) 0) (sd := sl.getD i 0)
    (by rw [hd, hcell]) her hes
  rw [e]
  exact heq

theorem pure_end {B : Int} (hB : 2 ≤ B) {rl sl cur : List Int} {k i : Nat} {cy : Int}
    (hdsl : Digits B sl) (hdcur : Digits B cur) (hcy : 0 ≤ cy)
    (hlen : cur.length = rl.length) (hge : rl.length ≤ k + i)
    (heq : val B (cur.take (k + i)) + B ^ (k + i) *
        (cy + val B (rl.drop (k + i)) + val B (sl.drop i))
      = val B rl + B ^ k * val B sl)
    (hfits : val B rl + B ^ k * val B sl < B ^ rl.length) :
    val B cur = val B rl + B ^ k * val B sl := by
  have htake : cur.take (k + i) = cur := List.take_of_length_le (by omega)
  have hdrop : rl.drop (k + i) = [] := by
    rw [List.drop_eq_nil_iff]; exact hge
  rw [htake, hdrop, val_nil] at heq
  have hv1 : 0 ≤ val B cur := val_nonneg (by omega) hdcur
  have hv2 : 0 ≤ val B (sl.drop i) := val_nonneg (by omega) (digits_drop hdsl i)
  have hp1 : 0 < B ^ (k + i) := Int.pow_pos (by omega)
  have hp2 : B ^ rl.length ≤ B ^ (k + i) := pow_le_aux (by omega) hge
  have hX : cy + val B (sl.drop i) = 0 := by
    have hs0 : 0 ≤ cy + val B (sl.drop i) := by omega
    have hnot : ¬ 1 ≤ cy + val B (sl.drop i) := by
      intro hge1
      have hle : B ^ (k + i) * 1 ≤ B ^ (k + i) * (cy + 0 + val B (sl.drop i)) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hp1)
      rw [Int.mul_one] at hle
      omega
    omega
  have hprod : B ^ (k + i) * (cy + 0 + val B (sl.drop i)) = 0 := by
    have hz : cy + 0 + val B (sl.drop i) = 0 := by omega
    rw [hz]
    exact Int.mul_zero _
  omega

theorem pure_init {B : Int} {rl sl : List Int} {k : Nat} :
    val B (rl.take (k + 0)) + B ^ (k + 0) *
        (0 + val B (rl.drop (k + 0)) + val B (sl.drop 0))
      = val B rl + B ^ k * val B sl := by
  simp only [Nat.add_zero, List.drop_zero, Int.zero_add]
  have e := val_take_drop (B := B) rl k
  rw [Int.mul_add]
  omega

theorem arrayAt_lt {m₀ : Mem} (hwf : Mem.Wf m₀) {b : Block} {o : Int} {l : List Int}
    (hA : ArrayAt m₀ b o l) (hne : l ≠ []) : b < m₀.nextblock ∧ 1 ≤ b := by
  rcases l with _ | ⟨x, xs⟩
  · exact absurd rfl hne
  · exact ⟨ArrayAt.lt_next hwf hA (by simp), ArrayAt.pos hwf hA (by simp)⟩

theorem loc_store_caller' {ge : CGenv} {f : Function} {e : CEnv} {m₀ : Mem}
    {W W' : Mem.LocPred} {m m' : Mem} {vs : List (Option Val)}
    (h : Loc ge f e m₀ W m vs) {b : Block} {o : Int} {v : Val}
    (hs : Mem.store .Mint32 m b o v = some m') (hpos : 1 ≤ b) (hb : b < m₀.nextblock)
    (hmono : ∀ b' o', W b' o' → W' b' o')
    (hcov : ∀ o', o ≤ o' → o' < o + 4 → W' b o') :
    Loc ge f e m₀ W' m' vs := by
  have h1 := loc_store_caller h hs hpos hb
  exact h1.mono (W' := W') (fun b' o' hw => by
    rcases hw with hw | ⟨rfl, h1, h2⟩
    · exact hmono b' o' hw
    · exact hcov o' h1 (by simp only [MemoryChunk.size] at h2; omega))

theorem getD_set_ne {l : List Int} {j t : Nat} (h : t ≠ j) (v : Int) :
    (l.set j v).getD t 0 = l.getD t 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem unsigned_add_W (ofs : Ptrofs) {ce : CompositeEnv} {k i : Nat}
    (hki : (k:Int) + i ≤ 2147483647) {len : Nat} (hil : k + i < len)
    (hb : Ptrofs.unsigned ofs + 4 * len ≤ Ptrofs.maxUnsigned + 1) :
    Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr (sizeof ce T7))
      (ptrofsOfInt .Signed (Wrd.add (Wrd.repr 32 k) (Wrd.repr 32 i)))))
      = Ptrofs.unsigned ofs + 4 * (k + i) := by
  rw [add_repr]
  have hto : (((k:Int) + i).toNat) = k + i := by
    rw [← Int.natCast_add, Int.toNat_natCast]
  have h := index_offset_sz ofs (ce := ce) (ty := T7) (by rfl) (i := ((k:Int) + i))
    (by omega) hki (by rwa [hto]) hb
  rwa [hto] at h

theorem unsigned_add_nat (ofs : Ptrofs) {ce : CompositeEnv} {i : Nat}
    (hi : i ≤ 2147483647) {len : Nat} (hil : i < len)
    (hb : Ptrofs.unsigned ofs + 4 * len ≤ Ptrofs.maxUnsigned + 1) :
    Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr (sizeof ce T7))
      (ptrofsOfInt .Signed (Wrd.repr 32 i)))) = Ptrofs.unsigned ofs + 4 * i := by
  have h := index_offset_sz ofs (ce := ce) (ty := T7) (by rfl : sizeof ce T7 = 4)
    (i := (i : Int)) (by omega) (by omega) (by rwa [Int.toNat_natCast]) hb
  simpa using h

end CDKaraShiftAux

open CDKaraShiftAux

theorem tdiv_ediv_of_nonneg_pos {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) : a.tdiv b = a / b := by
  obtain ⟨m, rfl⟩ : ∃ m : Nat, a = (m : Int) := ⟨a.toNat, (Int.toNat_of_nonneg ha).symm⟩
  obtain ⟨n, rfl⟩ : ∃ n : Nat, b = (n : Int) :=
    ⟨b.toNat, (Int.toNat_of_nonneg (Int.le_of_lt hb)).symm⟩
  rfl

theorem tmod_emod_of_nonneg_pos {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) : a.tmod b = a % b := by
  obtain ⟨m, rfl⟩ : ∃ m : Nat, a = (m : Int) := ⟨a.toNat, (Int.toNat_of_nonneg ha).symm⟩
  obtain ⟨n, rfl⟩ : ∃ n : Nat, b = (n : Int) :=
    ⟨b.toNat, (Int.toNat_of_nonneg (Int.le_of_lt hb)).symm⟩
  rfl

theorem idx_r : idx fn_add_shifted 91 = 0 := rfl
theorem idx_nr : idx fn_add_shifted 5847 = 1 := rfl
theorem idx_s : idx fn_add_shifted 92 = 2 := rfl
theorem idx_ns : idx fn_add_shifted 5911 = 3 := rfl
theorem idx_k : idx fn_add_shifted 84 = 4 := rfl
theorem idx_base : idx fn_add_shifted 20562571 = 5 := rfl
theorem idx_i : idx fn_add_shifted 82 = 6 := rfl
theorem idx_cy : idx fn_add_shifted 6284 = 7 := rfl
theorem idx_d : idx fn_add_shifted 77 = 8 := rfl

macro "vnorm" h:ident : tactic => `(tactic| (
  simp only [idx_r, idx_nr, idx_s, idx_ns, idx_k, idx_base, idx_i, idx_cy, idx_d,
    List.set_cons_zero, List.set_cons_succ, loadResult_int32] at $h:ident))

theorem entryVals_add_shifted (b : Block) (o : Ptrofs) (n : Wrd 32) (b2 : Block) (o2 : Ptrofs)
    (n2 n3 n4 : Wrd 32) :
    entryVals fn_add_shifted [.Vptr b o, .Vint n, .Vptr b2 o2, .Vint n2, .Vint n3, .Vint n4]
      = [some (.Vptr b o), some (.Vint n), some (.Vptr b2 o2), some (.Vint n2),
         some (.Vint n3), some (.Vint n4), none, none, none] := rfl

theorem add_shifted_body_lib (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true) :
    ∀ m args x, addShiftedSpecI.Pre m args x → WP.Flat (globalenvC p) fdC_add_shifted m args →
      (∃ t' s', Cstrategy.Step S (globalenvC p) (.Callstate fdC_add_shifted args .Kstop m) t' s') ∧
      ∀ t' s', Cstrategy.Step S (globalenvC p) (.Callstate fdC_add_shifted args .Kstop m) t' s' →
        ∀ n, WP.Wp (kctx S p hS hp) (addShiftedSpecI.Post x args m) n t' s' := by
  intro m args x hpre hflat
  obtain ⟨rb, ro, rl, sb, so, sl, k, B⟩ := x
  obtain ⟨hargs, hR, hSarr, hbR, hbS, hDisj, hnrB, hnsB, hkB, hbaseInt, hb2, hb46340, hdR, hdS, hfits⟩ :=
    hpre
  subst hargs
  dsimp only at hR hSarr hbR hbS hDisj hnrB hnsB hkB hbaseInt hb2 hb46340 hdR hdS hfits hflat ⊢
  have hBpos : (0:Int) < B := by omega
  have hSRbase : SR 32 B := by
    refine ⟨by simp only [Nat.reduceSub, Int.reducePow]; omega,
      by simp only [Nat.reduceSub, Int.reducePow]; omega⟩
  have hdisj : ∀ u : Int, Ptrofs.unsigned so ≤ u → u < Ptrofs.unsigned so + 4 * sl.length →
      ¬ locRange rb (Ptrofs.unsigned ro) (Ptrofs.unsigned ro + 4 * rl.length) sb u := by
    intro u h1 h2 hr
    obtain ⟨hrb, hrlo, hrhi⟩ := hr
    dsimp only [DisjK] at hDisj
    rcases hDisj with h | h | h
    · exact h hrb.symm
    · omega
    · omega
  refine AnyClient.table_entry_loc_client (c := kctx S p hS hp) (f := fn_add_shifted)
    entry0_add_shifted frame0_add_shifted (agree_add_shifted _) rfl hflat.1 ?_
  intro e m₂ hL n
  rw [entryVals_add_shifted] at hL
  have hpk2 : PermsGe (fun _ _ => True) m m₂ := Loc.pk_entry hL
  csp_steps
  csp_set'
  intro m₃ hL₃ hs₃
  vnorm hL₃
  have hpk3 : PermsGe (fun _ _ => True) m m₃ := pk_store hpk2 hs₃
  csp_steps
  csp_set'
  intro m₄ hL₄ hs₄
  vnorm hL₄
  have hpk4 : PermsGe (fun _ _ => True) m m₄ := pk_store hpk3 hs₄
  csp_steps
  have hA0 : ArrayAt m₄ rb (Ptrofs.unsigned ro) rl := arrayAt_loc hL₄ hR (fun _ _ _ h => h)
  have hLm : Loc (kctx S p hS hp).ge fn_add_shifted e m
      (locRange rb (Ptrofs.unsigned ro) (Ptrofs.unsigned ro + 4 * rl.length)) m₄
      [some (.Vptr rb ro), some (.Vint (Wrd.repr 32 rl.length)), some (.Vptr sb so),
        some (.Vint (Wrd.repr 32 sl.length)), some (.Vint (Wrd.repr 32 k)),
        some (.Vint (Wrd.repr 32 B)), some (.Vint (Wrd.repr 32 0)),
        some (.Vint (Wrd.repr 32 0)), none] :=
    hL₄.mono (fun _ _ h => False.elim h)

  have hInsl : InInt (sl.length:Int) := ⟨by omega, by omega⟩
  refine wp_loop (m₀ := m₄) (Inv := fun t mi => t = E0 ∧
      ∃ (i : Nat) (cy : Int) (cur : List Int) (dv : Option Val),
        i ≤ rl.length ∧ (k + i ≤ rl.length ∨ i = 0) ∧ (0 ≤ cy ∧ cy ≤ 1) ∧
        cur.length = rl.length ∧ Digits B cur ∧
        (val B (cur.take (k + i)) + B ^ (k + i) *
            (cy + val B (rl.drop (k + i)) + val B (sl.drop i))
          = val B rl + B ^ k * val B sl) ∧
        (∀ t, k + i ≤ t → cur.getD t 0 = rl.getD t 0) ∧
        ArrayAt mi rb (Ptrofs.unsigned ro) cur ∧
        PermsGe (fun _ _ => True) m mi ∧
        Loc (kctx S p hS hp).ge fn_add_shifted e m
          (locRange rb (Ptrofs.unsigned ro) (Ptrofs.unsigned ro + 4 * rl.length)) mi
          [some (.Vptr rb ro), some (.Vint (Wrd.repr 32 rl.length)), some (.Vptr sb so),
            some (.Vint (Wrd.repr 32 sl.length)), some (.Vint (Wrd.repr 32 k)),
            some (.Vint (Wrd.repr 32 B)), some (.Vint (Wrd.repr 32 i)),
            some (.Vint (Wrd.repr 32 cy)), dv])
    ?_ ⟨rfl, 0, 0, rl, none, Nat.zero_le _, .inr rfl, ⟨Int.le_refl 0, by omega⟩, rfl, hdR,
      pure_init, fun _ _ => rfl, hA0, hpk4, hLm⟩
  rintro n ih t mi ⟨rfl, i, cy, cur, dv, hiB, hki, hcy, hlen, hdig, heq, hget, hA, hpk, hLi⟩
  have hkiInt : (k:Int) + i ≤ 2147483647 := by
    rcases hki with h | h <;> omega
  apply wp_det_later det_for
  csp_simple
  csp_int
  apply wp_val_for (boolVal_ofBool _ _ _ _)
  · intro hlt
    have hltI : (k:Int) + (i:Int) < (rl.length:Int) := of_decide_eq_true hlt
    have hltN : k + i < rl.length := by omega
    have hjc : k + i < cur.length := by omega
    have hrlne : rl ≠ [] := by
      intro h; rw [h] at hltN; simp at hltN
    have hrb : rb < m.nextblock := (arrayAt_lt hLi.wf₀ hR hrlne).1
    have hrbpos : 1 ≤ rb := (arrayAt_lt hLi.wf₀ hR hrlne).2
    have hcellD : cur.getD (k + i) 0 = rl.getD (k + i) 0 := hget (k + i) (Nat.le_refl _)
    have hcB := getD_bound hBpos hdig (k + i)
    have hsB := getD_bound hBpos hdS i
    have hldv : Mem.loadv .Mint32 mi (.Vptr rb (Ptrofs.add ro
        (Ptrofs.mul (Ptrofs.repr (sizeof (kctx S p hS hp).ge.genvCenv T7))
          (ptrofsOfInt .Signed (Wrd.add (Wrd.repr 32 k) (Wrd.repr 32 i))))))
        = some (.Vint (Wrd.repr 32 cur[k + i])) := by
      simp only [Mem.loadv]
      rw [unsigned_add_W ro hkiInt hltN hbR]
      exact hA.load (k + i) hjc
    csp_steps
    csp_set'
    intro mA hLA hsA
    vnorm hLA
    have hAA : ArrayAt mA rb (Ptrofs.unsigned ro) cur :=
      arrayAt_store_other' hA hsA (hLi.local_pos _) (fun _ => by rw [idx_d]; have := hLi.next; bomega)
    have hpkA : PermsGe (fun _ _ => True) m mA := pk_store hpk hsA
    have hd1Int : InInt (cur[k + i] + cy) := by
      have e1 : cur[k + i] = cur.getD (k + i) 0 := (getD_length hjc).symm
      refine ⟨by omega, by omega⟩
    csp_steps
    csp_simple
    csp_int
    apply wp_val_if (boolVal_ofBool _ _ _ _)
    · intro hlt2
      have hlt2I : (i:Int) < (sl.length:Int) := of_decide_eq_true hlt2
      have hlt2N : i < sl.length := by omega
      have hSmi : ArrayRO mA sb (Ptrofs.unsigned so) sl := arrayRO_loc hLA hSarr hdisj
      have hsld : Mem.loadv .Mint32 mA (.Vptr sb (Ptrofs.add so
          (Ptrofs.mul (Ptrofs.repr (sizeof (kctx S p hS hp).ge.genvCenv T7))
            (ptrofsOfInt .Signed (Wrd.repr 32 i)))))
          = some (.Vint (Wrd.repr 32 sl[i])) := by
        simp only [Mem.loadv]
        rw [unsigned_add_nat so (by omega) hlt2N hbS]
        exact hSmi.load i hlt2N
      csp_steps
      csp_set'
      intro mB hLB hsB
      vnorm hLB
      have hAB : ArrayAt mB rb (Ptrofs.unsigned ro) cur :=
        arrayAt_store_other' hAA hsB (hLA.local_pos _) (fun _ => by rw [idx_d]; have := hLA.next; bomega)
      have hpkB : PermsGe (fun _ _ => True) m mB := pk_store hpkA hsB
      have hdval : (cur[k + i] + cy) + sl[i] = cur.getD (k + i) 0 + cy + sl.getD i 0 := by
        rw [getD_length hjc, getD_length hlt2N]
      have hdInt : InInt ((cur[k + i] + cy) + sl[i]) := by
        have e1 : cur[k + i] = cur.getD (k + i) 0 := (getD_length hjc).symm
        have e2 : sl[i] = sl.getD i 0 := (getD_length hlt2N).symm
        refine ⟨by omega, by omega⟩

      have hd0 : 0 ≤ (cur[k + i] + cy) + sl[i] := by
        have e1 : cur[k + i] = cur.getD (k + i) 0 := (getD_length hjc).symm
        have e2 : sl[i] = sl.getD i 0 := (getD_length hlt2N).symm
        omega
      have hSRd : SR 32 ((cur[k + i] + cy) + sl[i]) := by
        obtain ⟨h1, h2⟩ := hdInt
        refine ⟨by simp only [Nat.reduceSub, Int.reducePow]; omega,
          by simp only [Nat.reduceSub, Int.reducePow]; omega⟩
      have hmodv : Wrd.mods (Wrd.repr 32 ((cur[k + i] + cy) + sl[i])) (Wrd.repr 32 B)
          = Wrd.repr 32 (((cur[k + i] + cy) + sl[i]) % B) := by
        rw [mods_repr (by decide) hSRd hSRbase, tmod_emod_of_nonneg_pos hd0 hBpos]
      have hdivv : Wrd.divs (Wrd.repr 32 ((cur[k + i] + cy) + sl[i])) (Wrd.repr 32 B)
          = Wrd.repr 32 (((cur[k + i] + cy) + sl[i]) / B) := by
        rw [divs_repr (by decide) hSRd hSRbase, tdiv_ediv_of_nonneg_pos hd0 hBpos]
      have hmodInt : IsInt (((cur[k + i] + cy) + sl[i]) % B) := by
        have h0 : 0 ≤ ((cur[k + i] + cy) + sl[i]) % B := Int.emod_nonneg _ (show B ≠ 0 by omega)
        have h1m : ((cur[k + i] + cy) + sl[i]) % B < B := Int.emod_lt_of_pos _ hBpos
        exact ⟨by omega, by omega⟩
      csp_steps
      csp_store
      case hw.hw.hw.h1.hw.hw.h1.hw.hr.hop =>
        exact semMod_int32 _ _ hSRbase (by omega) (by omega)
      case hw.hw.hw.h1.hw.hw.h1.hw.hc => rfl
      case hw.hw.hw.h1.hw.hw.h1.hw.hva =>
        have hw2 := unsigned_add_W (ce := (kctx S p hS hp).ge.genvCenv) ro hkiInt hltN hbR
        rw [add_repr] at hw2
        rw [hw2]
        exact hAB.writable (k + i) hjc
      intro mS hsS
      have hw2 := unsigned_add_W (ce := (kctx S p hS hp).ge.genvCenv) ro hkiInt hltN hbR
      rw [add_repr] at hw2
      rw [hmodv, hw2] at hsS
      have hLS : Loc (kctx S p hS hp).ge fn_add_shifted e m
          (locRange rb (Ptrofs.unsigned ro) (Ptrofs.unsigned ro + 4 * rl.length)) mS
          [some (.Vptr rb ro), some (.Vint (Wrd.repr 32 rl.length)), some (.Vptr sb so),
            some (.Vint (Wrd.repr 32 sl.length)), some (.Vint (Wrd.repr 32 k)),
            some (.Vint (Wrd.repr 32 B)), some (.Vint (Wrd.repr 32 i)),
            some (.Vint (Wrd.repr 32 cy)), some (.Vint (Wrd.repr 32 ((cur[k + i] + cy) + sl[i])))] :=
        loc_store_caller' hLB hsS hrbpos hrb (fun _ _ h => h)
          (fun o' h1 h2 => ⟨rfl, by omega, by omega⟩)
      have hAS : ArrayAt mS rb (Ptrofs.unsigned ro)
          (cur.set (k + i) (((cur[k + i] + cy) + sl[i]) % B)) :=
        arrayAt_store hAB hjc hmodInt hrbpos hsS
      have hpkS : PermsGe (fun _ _ => True) m mS := pk_store hpkB hsS
      csp_steps
      have hsemDiv : semBinaryOperation (kctx S p hS hp).ge.genvCenv .Odiv
          (.Vint (Wrd.repr 32 ((cur[k + i] + cy) + sl[i]))) T7
          (.Vint (Wrd.repr 32 B)) T7 mS
          = some (.Vint (Wrd.divs (Wrd.repr 32 ((cur[k + i] + cy) + sl[i]))
              (Wrd.repr 32 B))) :=
        semDiv_int_pos _ (by omega) (by omega)
      csp_set'
      intro mC hLC hsC
      vnorm hLC
      rw [hdivv] at hLC
      have hAC2 : ArrayAt mC rb (Ptrofs.unsigned ro)
          (cur.set (k + i) (((cur[k + i] + cy) + sl[i]) % B)) :=
        arrayAt_store_other' hAS hsC (hLS.local_pos _) (fun _ => by rw [idx_cy]; have := hLS.next; bomega)
      have hpkC : PermsGe (fun _ _ => True) m mC := pk_store hpkS hsC
      csp_steps
      csp_incr'
      intro mI hLI hsI
      vnorm hLI
      rw [show (i:Int) + 1 = ((i + 1 : Nat):Int) by omega] at hLI
      have hAI : ArrayAt mI rb (Ptrofs.unsigned ro)
          (cur.set (k + i) (((cur[k + i] + cy) + sl[i]) % B)) :=
        arrayAt_store_other' hAC2 hsI (hLC.local_pos _) (fun _ => by rw [idx_i]; have := hLC.next; bomega)
      have hpkI : PermsGe (fun _ _ => True) m mI := pk_store hpkC hsI
      csp_steps
      obtain ⟨hdiv0, hdiv1, heq', hdig'⟩ := pure_step (B := B) (by omega) (cy := cy)
        (d := (cur[k + i] + cy) + sl[i]) hcy hdS hdig hjc hcellD hdval heq
      refine ih E0 mI ⟨rfl, i + 1, ((cur[k + i] + cy) + sl[i]) / B,
        cur.set (k + i) (((cur[k + i] + cy) + sl[i]) % B),
        some (.Vint (Wrd.repr 32 ((cur[k + i] + cy) + sl[i]))),
        by omega, .inl (by omega), ⟨hdiv0, hdiv1⟩, by rw [List.length_set]; exact hlen,
        hdig', heq', ?_, hAI, hpkI, hLI⟩
      intro t ht
      rw [getD_set_ne (by omega : t ≠ k + i)]
      exact hget t (by omega)
    · intro hge2
      have hge2I : ¬ ((i:Int) < (sl.length:Int)) := of_decide_eq_false hge2
      have hge2N : sl.length ≤ i := by omega
      have hgetD0 : sl.getD i 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.2 hge2N]
        rfl
      have hdval : cur[k + i] + cy = cur.getD (k + i) 0 + cy + sl.getD i 0 := by
        rw [getD_length hjc, hgetD0]
        omega
      have hd0 : 0 ≤ cur[k + i] + cy := by
        have e1 : cur[k + i] = cur.getD (k + i) 0 := (getD_length hjc).symm
        omega
      have hSRd : SR 32 (cur[k + i] + cy) := by
        obtain ⟨h1, h2⟩ := hd1Int
        refine ⟨by simp only [Nat.reduceSub, Int.reducePow]; omega,
          by simp only [Nat.reduceSub, Int.reducePow]; omega⟩
      have hmodv : Wrd.mods (Wrd.repr 32 (cur[k + i] + cy)) (Wrd.repr 32 B)
          = Wrd.repr 32 ((cur[k + i] + cy) % B) := by
        rw [mods_repr (by decide) hSRd hSRbase, tmod_emod_of_nonneg_pos hd0 hBpos]
      have hdivv : Wrd.divs (Wrd.repr 32 (cur[k + i] + cy)) (Wrd.repr 32 B)
          = Wrd.repr 32 ((cur[k + i] + cy) / B) := by
        rw [divs_repr (by decide) hSRd hSRbase, tdiv_ediv_of_nonneg_pos hd0 hBpos]
      have hmodInt : IsInt ((cur[k + i] + cy) % B) := by
        have h0 : 0 ≤ (cur[k + i] + cy) % B := Int.emod_nonneg _ (show B ≠ 0 by omega)
        have h1m : (cur[k + i] + cy) % B < B := Int.emod_lt_of_pos _ hBpos
        exact ⟨by omega, by omega⟩
      csp_steps
      csp_store
      case hw.hw.hw.h1.hw.hw.h2.hr.hop =>
        exact semMod_int32 _ _ hSRbase (by omega) (by omega)
      case hw.hw.hw.h1.hw.hw.h2.hc => rfl
      case hw.hw.hw.h1.hw.hw.h2.hva =>
        have hw2 := unsigned_add_W (ce := (kctx S p hS hp).ge.genvCenv) ro hkiInt hltN hbR
        rw [add_repr] at hw2
        rw [hw2]
        exact hAA.writable (k + i) hjc
      intro mS hsS
      have hw2 := unsigned_add_W (ce := (kctx S p hS hp).ge.genvCenv) ro hkiInt hltN hbR
      rw [add_repr] at hw2
      rw [hmodv, hw2] at hsS
      have hLS : Loc (kctx S p hS hp).ge fn_add_shifted e m
          (locRange rb (Ptrofs.unsigned ro) (Ptrofs.unsigned ro + 4 * rl.length)) mS
          [some (.Vptr rb ro), some (.Vint (Wrd.repr 32 rl.length)), some (.Vptr sb so),
            some (.Vint (Wrd.repr 32 sl.length)), some (.Vint (Wrd.repr 32 k)),
            some (.Vint (Wrd.repr 32 B)), some (.Vint (Wrd.repr 32 i)),
            some (.Vint (Wrd.repr 32 cy)), some (.Vint (Wrd.repr 32 (cur[k + i] + cy)))] :=
        loc_store_caller' hLA hsS hrbpos hrb (fun _ _ h => h)
          (fun o' h1 h2 => ⟨rfl, by omega, by omega⟩)
      have hAS : ArrayAt mS rb (Ptrofs.unsigned ro) (cur.set (k + i) ((cur[k + i] + cy) % B)) :=
        arrayAt_store hAA hjc hmodInt hrbpos hsS
      have hpkS : PermsGe (fun _ _ => True) m mS := pk_store hpkA hsS
      csp_steps
      have hsemDiv : semBinaryOperation (kctx S p hS hp).ge.genvCenv .Odiv
          (.Vint (Wrd.repr 32 (cur[k + i] + cy))) T7
          (.Vint (Wrd.repr 32 B)) T7 mS
          = some (.Vint (Wrd.divs (Wrd.repr 32 (cur[k + i] + cy)) (Wrd.repr 32 B))) :=
        semDiv_int_pos _ (by omega) (by omega)
      csp_set'
      intro mC hLC hsC
      vnorm hLC
      rw [hdivv] at hLC
      have hAC2 : ArrayAt mC rb (Ptrofs.unsigned ro) (cur.set (k + i) ((cur[k + i] + cy) % B)) :=
        arrayAt_store_other' hAS hsC (hLS.local_pos _) (fun _ => by rw [idx_cy]; have := hLS.next; bomega)
      have hpkC : PermsGe (fun _ _ => True) m mC := pk_store hpkS hsC
      csp_steps
      csp_incr'
      intro mI hLI hsI
      vnorm hLI
      rw [show (i:Int) + 1 = ((i + 1 : Nat):Int) by omega] at hLI
      have hAI : ArrayAt mI rb (Ptrofs.unsigned ro) (cur.set (k + i) ((cur[k + i] + cy) % B)) :=
        arrayAt_store_other' hAC2 hsI (hLC.local_pos _) (fun _ => by rw [idx_i]; have := hLC.next; bomega)
      have hpkI : PermsGe (fun _ _ => True) m mI := pk_store hpkC hsI
      csp_steps
      obtain ⟨hdiv0, hdiv1, heq', hdig'⟩ := pure_step (B := B) (by omega) (cy := cy)
        (d := cur[k + i] + cy) hcy hdS hdig hjc hcellD hdval heq
      refine ih E0 mI ⟨rfl, i + 1, (cur[k + i] + cy) / B,
        cur.set (k + i) ((cur[k + i] + cy) % B),
        some (.Vint (Wrd.repr 32 (cur[k + i] + cy))),
        by omega, .inl (by omega), ⟨hdiv0, hdiv1⟩, by rw [List.length_set]; exact hlen,
        hdig', heq', ?_, hAI, hpkI, hLI⟩
      intro t ht
      rw [getD_set_ne (by omega : t ≠ k + i)]
      exact hget t (by omega)
  · intro hge
    have hgeI : ¬ ((k:Int) + (i:Int) < (rl.length:Int)) := of_decide_eq_false hge
    have hgeN : rl.length ≤ k + i := by omega
    refine wp_skip_ret_loc hLi fun m' hu hu' => ?_
    have hval : val B cur = val B rl + B ^ k * val B sl :=
      pure_end (by omega) hdS hdig hcy.1 hlen hgeN heq hfits
    refine ⟨rfl, rfl, ⟨cur, ?_, hlen, hval, hdig⟩, ⟨hu⟩, ?_⟩
    · refine arrayAt_unchanged' hA hu' ?_ ?_
      · intro hl0
        have hrlne : rl ≠ [] := by
          intro h; rw [h] at hlen; simp only [List.length_nil] at hlen; omega
        have hlt : rb < m.nextblock := (arrayAt_lt hLi.wf₀ hR hrlne).1
        have hnext := hLi.next
        simp only [Mem.validBlock, decide_eq_true_eq]
        bomega
      · intro u hu1 hu2
        have hlt : rb < m.nextblock := (arrayAt_lt hLi.wf₀ hR (by
          intro h; rw [h] at hlen; simp only [List.length_nil] at hlen
          have h1' : Ptrofs.unsigned ro ≤ u := hu1
          have h2' : u < Ptrofs.unsigned ro + 4 * (cur.length:Int) := hu2
          rw [hlen] at h2'; simp at h2'; omega)).1
        exact hlt
    · exact (Loc.pk_ret hLi hpk hu').mono (fun _ _ _ => trivial)

end CDKara
end Pilot
end CsemDirect
end SafeCompCert
