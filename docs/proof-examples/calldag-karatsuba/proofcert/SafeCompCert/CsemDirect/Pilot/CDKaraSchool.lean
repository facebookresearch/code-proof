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

namespace CDKaraSchoolAux

open SafeCompCert.Testing.CDBigNumSpec

theorem val_append (B : Int) (u v : List Int) :
    val B (u ++ v) = val B u + B ^ u.length * val B v := by
  induction u with
  | nil => simp [val]
  | cons a u ih =>
      simp only [List.cons_append, val, ih, List.length_cons]
      rw [Int.pow_succ', Int.mul_add, ← Int.mul_assoc B (B ^ u.length) (val B v),
        Int.add_assoc]

theorem val_replicate_zero (B : Int) (n : Nat) : val B (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, val, ih]

theorem val_cons (B a : Int) (l : List Int) : val B (a :: l) = a + B * val B l := rfl

theorem val_set (B : Int) (st : List Int) (k : Nat) (v : Int) (hk : k < st.length) :
    val B (st.set k v) = val B st + (v - st[k]) * B ^ k := by
  induction st generalizing k with
  | nil => simp at hk
  | cons a st ih =>
      cases k with
      | zero =>
          simp only [List.set_cons_zero, val, List.getElem_cons_zero, Int.pow_zero,
            Int.mul_one]
          omega
      | succ k =>
          have hk' : k < st.length := by simpa using hk
          rw [List.set_cons_succ, val_cons, val_cons, ih k hk']
          simp only [List.getElem_cons_succ, Int.pow_succ]
          rw [Int.mul_add, Int.mul_left_comm B (v - st[k]'hk') (B ^ k),
            Int.mul_comm B (B ^ k), Int.add_assoc]

theorem digits_replicate_zero {B : Int} (hB : 0 < B) (n : Nat) :
    Digits B (List.replicate n 0) := by
  intro x hx
  rw [List.mem_replicate] at hx
  obtain ⟨-, rfl⟩ := hx
  exact ⟨Int.le_refl 0, hB⟩

theorem digits_set {B : Int} {st : List Int} {k : Nat} {v : Int}
    (hd : Digits B st) (hv : 0 ≤ v ∧ v < B) : Digits B (st.set k v) := by
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with h | rfl
  · exact hd x h
  · exact hv

theorem digits_get {B : Int} {l : List Int} (hd : Digits B l) {i : Nat} (hi : i < l.length) :
    0 ≤ l[i] ∧ l[i] < B :=
  hd _ (List.getElem_mem hi)

theorem digits_getD {B : Int} {l : List Int} (hd : Digits B l) {i : Nat} (hi : i < l.length) :
    0 ≤ l.getD i 0 ∧ l.getD i 0 < B := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact hd _ (List.getElem_mem hi)

theorem val_take_succ (B : Int) (x : List Int) (i : Nat) (hi : i < x.length) :
    val B (x.take (i + 1)) = val B (x.take i) + x[i] * B ^ i := by
  have h1 : x.take (i + 1) = x.take i ++ [x[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi]
    rfl
  rw [h1, val_append]
  have hlen : (x.take i).length = i := by
    rw [List.length_take]; exact Nat.min_eq_left (Nat.le_of_lt hi)
  rw [hlen]
  simp only [val, Int.mul_zero, Int.add_zero]
  rw [Int.mul_comm (B ^ i) x[i]]

theorem tmod_tdiv_eq {d B : Int} (hd : 0 ≤ d) (hB : 0 < B) :
    d.tmod B + B * d.tdiv B = d ∧ 0 ≤ d.tmod B ∧ d.tmod B < B ∧ 0 ≤ d.tdiv B := by
  have hm : d.tmod B = d % B := Int.tmod_eq_emod_of_nonneg hd
  have hq : d.tdiv B = d / B := Int.tdiv_eq_ediv_of_nonneg hd
  rw [hm, hq]
  exact ⟨by have h := Int.mul_ediv_add_emod d B; omega,
    Int.emod_nonneg _ (by omega : B ≠ 0),
    Int.emod_lt_of_pos _ hB, Int.ediv_nonneg hd (Int.le_of_lt hB)⟩

theorem tdiv_le_of_le {d B : Int} (hd : 0 ≤ d) (hB : 0 < B) (hdB : d ≤ B * B - 1) :
    d.tdiv B ≤ B - 1 := by
  have hq : d.tdiv B = d / B := Int.tdiv_eq_ediv_of_nonneg hd
  rw [hq]
  have h1 : d / B * B ≤ d := Int.ediv_mul_le d (show B ≠ 0 by omega)
  have hq0 : 0 ≤ d / B := Int.ediv_nonneg hd (Int.le_of_lt hB)
  by_cases h : d / B ≤ B - 1
  · exact h
  · have h2 : B * B ≤ d / B * B :=
      Int.mul_le_mul_of_nonneg_right (by omega : B ≤ d / B) (Int.le_of_lt hB)
    omega

theorem inner_step_val {B : Int} (hB : 0 < B) (xl yl st : List Int) (i j : Nat)
    {cy : Int} (hij : i + j < st.length) (hyj : j < yl.length)
    (hd0 : 0 ≤ st.getD (i + j) 0 + xl.getD i 0 * yl.getD j 0 + cy)
    (h : val B st + B ^ (i + j) * cy = val B (xl.take i) * val B yl +
      B ^ i * xl.getD i 0 * val B (yl.take j)) :
    let d := st.getD (i + j) 0 + xl.getD i 0 * yl.getD j 0 + cy
    val B (st.set (i + j) (d.tmod B)) + B ^ (i + (j + 1)) * d.tdiv B =
      val B (xl.take i) * val B yl + B ^ i * xl.getD i 0 * val B (yl.take (j + 1)) := by
  intro d
  have hcel : st.getD (i + j) 0 = st[i + j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hij, Option.getD_some]
  have hyv : yl.getD j 0 = yl[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hyj, Option.getD_some]
  obtain ⟨hde, -, -, -⟩ := tmod_tdiv_eq hd0 hB
  have hvs := val_set B st (i + j) (d.tmod B) hij
  have hvt := val_take_succ B yl j hyj
  have hd_def : d = st.getD (i + j) 0 + xl.getD i 0 * yl.getD j 0 + cy := rfl
  have hpa : ∀ a b : Nat, B ^ (a + b) = B ^ a * B ^ b := by
    intro a b
    induction b with
    | zero => simp
    | succ b ih =>
      show B ^ ((a + b) + 1) = B ^ a * B ^ (b + 1)
      rw [Int.pow_succ, ih, Int.pow_succ, Int.mul_assoc]
  have hpowA : B ^ (i + (j + 1)) * d.tdiv B = (B * d.tdiv B) * B ^ (i + j) := by
    calc B ^ (i + (j + 1)) * d.tdiv B
        = (B ^ (i + j) * B) * d.tdiv B := by
          rw [show i + (j + 1) = (i + j) + 1 from by omega, Int.pow_succ]
      _ = B ^ (i + j) * (B * d.tdiv B) := Int.mul_assoc _ _ _
      _ = (B * d.tdiv B) * B ^ (i + j) := Int.mul_comm _ _
  have hsplit : (d.tmod B) * B ^ (i + j) + (B * d.tdiv B) * B ^ (i + j) =
      st.getD (i + j) 0 * B ^ (i + j) + (xl.getD i 0 * yl.getD j 0) * B ^ (i + j) +
        cy * B ^ (i + j) := by
    have hdsplit : d.tmod B + B * d.tdiv B =
        st.getD (i + j) 0 + xl.getD i 0 * yl.getD j 0 + cy := by omega
    calc (d.tmod B) * B ^ (i + j) + (B * d.tdiv B) * B ^ (i + j)
        = (d.tmod B + B * d.tdiv B) * B ^ (i + j) := (Int.add_mul _ _ _).symm
      _ = (st.getD (i + j) 0 + xl.getD i 0 * yl.getD j 0 + cy) * B ^ (i + j) := by
          rw [hdsplit]
      _ = st.getD (i + j) 0 * B ^ (i + j) + (xl.getD i 0 * yl.getD j 0) * B ^ (i + j) +
            cy * B ^ (i + j) := by rw [Int.add_mul, Int.add_mul]
  have hpowB : B ^ i * xl.getD i 0 * (yl[j] * B ^ j) =
      (xl.getD i 0 * yl.getD j 0) * B ^ (i + j) := by
    rw [← hyv, hpa i j]
    calc (B ^ i * xl.getD i 0) * (yl.getD j 0 * B ^ j)
        = B ^ i * (xl.getD i 0 * (yl.getD j 0 * B ^ j)) := Int.mul_assoc _ _ _
      _ = B ^ i * ((xl.getD i 0 * yl.getD j 0) * B ^ j) := by
          rw [← Int.mul_assoc (xl.getD i 0) (yl.getD j 0) (B ^ j)]
      _ = ((xl.getD i 0 * yl.getD j 0) * B ^ j) * B ^ i := Int.mul_comm _ _
      _ = (xl.getD i 0 * yl.getD j 0) * (B ^ j * B ^ i) := Int.mul_assoc _ _ _
      _ = (xl.getD i 0 * yl.getD j 0) * (B ^ i * B ^ j) := by
          rw [Int.mul_comm (B ^ j) (B ^ i)]
  rw [Int.mul_comm (B ^ (i + j)) cy] at h
  rw [hvs, ← hcel, hpowA, hvt,
    Int.mul_add (B ^ i * xl.getD i 0) (val B (yl.take j)) (yl[j] * B ^ j), hpowB,
    Int.sub_mul]
  omega

def ZeroFrom (rl : List Int) (s : Nat) : Prop :=
  ∀ t (ht : t < rl.length), s ≤ t → rl[t] = 0

theorem zeroFrom_set {rl : List Int} {s k : Nat} (hk : k < rl.length) {v : Int}
    (hs : k < s) (hz : ZeroFrom rl s) : ZeroFrom (rl.set k v) s := by
  intro t ht hst
  rw [List.length_set] at ht
  rw [List.getElem_set_ne (by omega : k ≠ t)]
  exact hz t ht hst

theorem zeroFrom_set_below {rl : List Int} {s k : Nat} (hk : k < rl.length) {v : Int}
    (hs : s ≤ k) (hz : ZeroFrom rl s) : ZeroFrom (rl.set k v) (k + 1) := by
  intro t ht hst
  rw [List.length_set] at ht
  rw [List.getElem_set_ne (by omega : k ≠ t)]
  exact hz t ht (by omega)

theorem zeroFrom_mono {rl : List Int} {s s' : Nat} (h : s ≤ s') (hz : ZeroFrom rl s) :
    ZeroFrom rl s' :=
  fun t ht hst => hz t ht (Nat.le_trans h hst)

theorem zeroFrom_replicate (n s : Nat) : ZeroFrom (List.replicate n 0) s := by
  intro t ht _
  simp [List.getElem_replicate]

theorem replicate_snoc : ∀ (n : Nat) (a : Int),
    List.replicate n a ++ [a] = List.replicate (n + 1) a
  | 0, _ => rfl
  | n + 1, a => by simp [List.replicate_succ, replicate_snoc n a]

end CDKaraSchoolAux

theorem semMod_int_pos {ce : CompositeEnv} {m : Mem} {a1 a2 : Attr} (n1 : Wrd 32) {y : Int}
    (h0 : 0 < y) (h1 : y < 2147483648) :
    semBinaryOperation ce .Omod (.Vint n1) (.Tint .I32 .Signed a1) (.Vint (Wrd.repr 32 y))
      (.Tint .I32 .Signed a2) m = some (.Vint (Wrd.mods n1 (Wrd.repr 32 y))) := by
  have hz : ¬ Wrd.repr 32 y = 0 := by simpa using repr_ne_zero32 h0 h1
  simp [semBinaryOperation, semMod, semBinarith, classifyBinarith, binarithType, semCast,
    classifyCast, Archi.ptr64, castIntInt, repr_ne_mone32 h0 h1]
  exact hz

theorem load_store_disj {m m' : Mem} {b : Block} {o : Int} {sb : Block} {so : Int} {v : Val}
    {z : Int}
    (hpos : 1 ≤ sb) (hs : Mem.store .Mint32 m sb so v = some m')
    (hdisj : sb ≠ b ∨ so + 4 ≤ o ∨ o + 4 ≤ so)
    (hl : Mem.load .Mint32 m b o = some (.Vint (Wrd.repr 32 z))) :
    Mem.load .Mint32 m' b o = some (.Vint (Wrd.repr 32 z)) := by
  refine Mem.load_store_other hpos hs hl ?_
  rcases hdisj with hne | h1 | h1
  · exact .inl fun hbe => hne hbe.symm
  · exact .inr (by simp only [MemoryChunk.size] at *; omega)
  · exact .inr (by simp only [MemoryChunk.size] at *; omega)

theorem loc_rng {ge : CGenv} {f : Function} {e : CEnv} {m₀ m m' : Mem}
    {W FP : Mem.LocPred} {vs : List (Option Val)} {rb : Block} {oro : Int} {t : Nat}
    {v : Val}
    (hL : Loc ge f e m₀ W m vs) (hWle : ∀ b o, W b o → FP b o)
    (hs : Mem.store .Mint32 m rb (oro + 4 * (t : Int)) v = some m')
    (hpos : 1 ≤ rb) (hb : rb < m₀.nextblock)
    (hcell : ∀ o', oro + 4 * (t : Int) ≤ o' → o' < oro + 4 * (t : Int) + 4 → FP rb o') :
    ∃ W', Loc ge f e m₀ W' m' vs ∧ ∀ b o, W' b o → FP b o :=
  ⟨_, loc_store_caller hL hs hpos hb, fun b' o' h' => by
    rcases h' with h' | ⟨rfl, h1, h2⟩
    · exact hWle b' o' h'
    · exact hcell o' h1 (by simp only [MemoryChunk.size] at h2; omega)⟩

def sbZero : Statement :=
  match fn_schoolbook.fnBody with
  | .Ssequence z _ => z
  | _ => .Sskip

def sbOuter : Statement :=
  match fn_schoolbook.fnBody with
  | .Ssequence _ o => o
  | _ => .Sskip

def sbOuterBody : Statement :=
  match sbOuter with
  | .Sfor _ _ _ b => b
  | _ => .Sskip

def sbInner : Statement :=
  match sbOuterBody with
  | .Ssequence _ (.Ssequence i _) => i
  | _ => .Sskip

theorem sbBody : fn_schoolbook.fnBody = .Ssequence sbZero sbOuter := rfl

theorem sbZero_shape : ∃ (a1 : Statement) (c : Expr) (a3 b : Statement),
    sbZero = .Sfor a1 c a3 b := ⟨_, _, _, _, rfl⟩

theorem sbOuter_shape : ∃ (a1 : Statement) (c : Expr) (a3 : Statement),
    sbOuter = .Sfor a1 c a3 sbOuterBody := ⟨_, _, _, rfl⟩

theorem sbOuterBody_shape : ∃ (s1 carry : Statement),
    sbOuterBody = .Ssequence s1 (.Ssequence sbInner carry) := ⟨_, _, rfl⟩

theorem sbInnerBody_shape : ∃ (a1 : Statement) (c : Expr) (a3 : Statement)
    (sd sst scy : Statement),
    sbInner = .Sfor a1 c a3 (.Ssequence sd (.Ssequence sst scy)) :=
  ⟨_, _, _, _, _, _, rfl⟩

theorem sbZero_shape2 : ∃ (a : Expr) (c : Expr) (a3 : Statement) (b : Expr),
    sbZero = .Sfor (.Sdo a) c a3 (.Sdo b) := ⟨_, _, _, _, rfl⟩

theorem sbOuter_shape2 : ∃ (a : Expr) (c : Expr) (a3 : Statement),
    sbOuter = .Sfor (.Sdo a) c a3 sbOuterBody := ⟨_, _, _, rfl⟩

theorem sbOuterBody_shape2 :
    sbOuterBody = .Ssequence (.Sdo (.Eassign (.Evar 6284 T7) (.Eval (.Vint (Wrd.repr 32 0)) T7) T7)) (.Ssequence sbInner (.Sdo (.Eassign (.Ederef (.Ebinop .Oadd (.Evalof (.Evar 91 T14) T14) (.Ebinop .Oadd (.Evalof (.Evar 82 T7) T7) (.Evalof (.Evar 86 T7) T7) T7) T14) T7) (.Evalof (.Evar 6284 T7) T7) T7))) := rfl

theorem sbInner_shape2 : ∃ (a : Expr) (c : Expr) (a3 : Statement) (sd sst scy : Expr),
    sbInner = .Sfor (.Sdo a) c a3 (.Ssequence (.Sdo sd) (.Ssequence (.Sdo sst) (.Sdo scy))) :=
  ⟨_, _, _, _, _, _, rfl⟩

theorem sbZero_shape3 :
    sbZero = .Sfor (.Sdo (.Eassign (.Evar 82 T7) (.Eval (.Vint (Wrd.repr 32 0)) T7) T7)) (.Ebinop .Olt (.Evalof (.Evar 82 T7) T7) (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 2)) T7) (.Evalof (.Evar 86 T7) T7) T7) T7) (.Sdo (.Epostincr .Incr (.Evar 82 T7) T7)) (.Sdo (.Eassign (.Ederef (.Ebinop .Oadd (.Evalof (.Evar 91 T14) T14) (.Evalof (.Evar 82 T7) T7) T14) T7) (.Eval (.Vint (Wrd.repr 32 0)) T7) T7)) := rfl

theorem sbOuter_shape3 :
    sbOuter = .Sfor (.Sdo (.Eassign (.Evar 82 T7) (.Eval (.Vint (Wrd.repr 32 0)) T7) T7)) (.Ebinop .Olt (.Evalof (.Evar 82 T7) T7) (.Evalof (.Evar 86 T7) T7) T7) (.Sdo (.Epostincr .Incr (.Evar 82 T7) T7)) sbOuterBody := rfl

theorem sbInner_shape3 :
    sbInner = .Sfor (.Sdo (.Eassign (.Evar 83 T7) (.Eval (.Vint (Wrd.repr 32 0)) T7) T7)) (.Ebinop .Olt (.Evalof (.Evar 83 T7) T7) (.Evalof (.Evar 86 T7) T7) T7) (.Sdo (.Epostincr .Incr (.Evar 83 T7) T7))
      (.Ssequence (.Sdo (.Eassign (.Evar 77 T7) (.Ebinop .Oadd (.Ebinop .Oadd (.Evalof (.Ederef (.Ebinop .Oadd (.Evalof (.Evar 91 T14) T14) (.Ebinop .Oadd (.Evalof (.Evar 82 T7) T7) (.Evalof (.Evar 83 T7) T7) T7) T14) T7) T7) (.Ebinop .Omul (.Evalof (.Ederef (.Ebinop .Oadd (.Evalof (.Evar 97 T14) T14) (.Evalof (.Evar 82 T7) T7) T14) T7) T7) (.Evalof (.Ederef (.Ebinop .Oadd (.Evalof (.Evar 98 T14) T14) (.Evalof (.Evar 83 T7) T7) T14) T7) T7) T7) T7) (.Evalof (.Evar 6284 T7) T7) T7) T7)) (.Ssequence (.Sdo (.Eassign (.Ederef (.Ebinop .Oadd (.Evalof (.Evar 91 T14) T14) (.Ebinop .Oadd (.Evalof (.Evar 82 T7) T7) (.Evalof (.Evar 83 T7) T7) T7) T14) T7) (.Ebinop .Omod (.Evalof (.Evar 77 T7) T7) (.Evalof (.Evar 20562571 T7) T7) T7) T7)) (.Sdo (.Eassign (.Evar 6284 T7) (.Ebinop .Odiv (.Evalof (.Evar 77 T7) T7) (.Evalof (.Evar 20562571 T7) T7) T7) T7)))) := rfl

theorem sbIdxI : WP.idx fn_schoolbook 82 = 5 := rfl
theorem sbIdxJ : WP.idx fn_schoolbook 83 = 6 := rfl
theorem sbIdxCy : WP.idx fn_schoolbook 6284 = 7 := rfl
theorem sbIdxD : WP.idx fn_schoolbook 77 = 8 := rfl

macro "sbnorm" h:ident : tactic => `(tactic| (
  try simp only [sbIdxI, sbIdxJ, sbIdxCy, sbIdxD, List.set_cons_zero, List.set_cons_succ,
    loadResult_int32, loadResult_ptr] at $h:ident
  try csp_int at $h:ident))

macro "sbincr'" h:term : tactic => `(tactic| focus (
  apply wp_incr_loc_at' $h
  csp_side
  csp_norm))

macro "sbsimple'" h:term : tactic => `(tactic| focus (
  apply wp_simple $h (by intro _ _ hh; cases hh)
  csp_side
  csp_norm))

variable {c : WP.Ctx} {Q : Trace → Val → Mem → Prop} {e : CEnv} {m₀ : Mem}
  {xb yb rb : Block} {xo yo ro : Ptrofs} {xl yl : List Int} {B : Int}

structure SbFacts : Prop where
  hX : ArrayRO m₀ xb (Ptrofs.unsigned xo) xl
  hY : ArrayRO m₀ yb (Ptrofs.unsigned yo) yl
  hylen : yl.length = xl.length
  hbx : Ptrofs.unsigned xo + 4 * xl.length ≤ Ptrofs.maxUnsigned + 1
  hby : Ptrofs.unsigned yo + 4 * yl.length ≤ Ptrofs.maxUnsigned + 1
  hbr : Ptrofs.unsigned ro + 4 * (2 * xl.length) ≤ Ptrofs.maxUnsigned + 1
  hdisjx : DisjK rb (Ptrofs.unsigned ro) (2 * xl.length) xb (Ptrofs.unsigned xo) xl.length
  hdisjy : DisjK rb (Ptrofs.unsigned ro) (2 * xl.length) yb (Ptrofs.unsigned yo) yl.length
  hmlen : 2 * xl.length ≤ 2147483647
  hB2 : 2 ≤ B
  hBhi : B ≤ 46340
  hdx : Digits B xl
  hdy : Digits B yl

def SbWb (W : Mem.LocPred) : Prop :=
  ∀ b o, W b o → locRange rb (Ptrofs.unsigned ro)
    (Ptrofs.unsigned ro + 4 * (2 * xl.length)) b o

def SbBlk : Prop := 0 < 2 * xl.length → rb < m₀.nextblock ∧ 1 ≤ rb

def SbP0 (t : Trace) (m : Mem) : Prop := t = E0 ∧ ∃ W,
  Loc c.ge fn_schoolbook e m₀ W m [some (.Vptr xb xo), some (.Vptr yb yo),
    some (.Vptr rb ro), some (.Vint (Wrd.repr 32 (xl.length : Int))),
    some (.Vint (Wrd.repr 32 B)), none, none, none, none] ∧
  (SbWb (rb := rb) (ro := ro) (xl := xl) W) ∧ WritableAt m rb (Ptrofs.unsigned ro) (2 * xl.length) ∧
  PermsGe (fun _ _ => True) m₀ m ∧ (SbBlk (xl := xl) (rb := rb) (m₀ := m₀))

def SbZSt (iloc nl : Nat) (W : Mem.LocPred) (m : Mem) : Prop :=
  Loc c.ge fn_schoolbook e m₀ W m [some (.Vptr xb xo), some (.Vptr yb yo),
    some (.Vptr rb ro), some (.Vint (Wrd.repr 32 (xl.length : Int))),
    some (.Vint (Wrd.repr 32 B)), some (.Vint (Wrd.repr 32 (iloc : Int))), none, none, none] ∧
  (SbWb (rb := rb) (ro := ro) (xl := xl) W) ∧ WritableAt m rb (Ptrofs.unsigned ro) (2 * xl.length) ∧
  (∀ k, k < nl → Mem.load .Mint32 m rb (Ptrofs.unsigned ro + 4 * (k : Int)) =
    some (.Vint (Wrd.repr 32 0))) ∧
  PermsGe (fun _ _ => True) m₀ m ∧ (SbBlk (xl := xl) (rb := rb) (m₀ := m₀))

def SbZI (t : Trace) (m : Mem) : Prop := t = E0 ∧ ∃ (i : Nat) (W : Mem.LocPred),
  i ≤ 2 * xl.length ∧ SbZSt (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (B := B) i i W m

def SbZPb (t : Trace) (m : Mem) : Prop := t = E0 ∧ ∃ (i : Nat) (W : Mem.LocPred),
  i < 2 * xl.length ∧ SbZSt (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (B := B) i i W m

def SbZJ (t : Trace) (m : Mem) : Prop := t = E0 ∧ ∃ (i : Nat) (W : Mem.LocPred),
  i < 2 * xl.length ∧ SbZSt (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (B := B) i (i + 1) W m

def SbZQv (v : Val) (t : Trace) (m : Mem) : Prop := t = E0 ∧
  ∃ (i : Nat) (W : Mem.LocPred), i ≤ 2 * xl.length ∧ SbZSt (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (B := B) i i W m ∧
  v = Val.ofBool (decide ((i : Int) < 2 * (xl.length : Int)))

def SbMid (t : Trace) (m : Mem) : Prop := t = E0 ∧ ∃ W,
  Loc c.ge fn_schoolbook e m₀ W m [some (.Vptr xb xo), some (.Vptr yb yo),
    some (.Vptr rb ro), some (.Vint (Wrd.repr 32 (xl.length : Int))),
    some (.Vint (Wrd.repr 32 B)),
    some (.Vint (Wrd.repr 32 ((2 * xl.length : Nat) : Int))), none, none, none] ∧
  (SbWb (rb := rb) (ro := ro) (xl := xl) W) ∧ ArrayAt m rb (Ptrofs.unsigned ro) (List.replicate (2 * xl.length) 0) ∧
  PermsGe (fun _ _ => True) m₀ m ∧ (SbBlk (xl := xl) (rb := rb) (m₀ := m₀))

def SbOSt (iloc im : Nat) (st : List Int) (W : Mem.LocPred)
    (oj ocy od : Option Val) (m : Mem) : Prop :=
  Loc c.ge fn_schoolbook e m₀ W m [some (.Vptr xb xo), some (.Vptr yb yo),
    some (.Vptr rb ro), some (.Vint (Wrd.repr 32 (xl.length : Int))),
    some (.Vint (Wrd.repr 32 B)), some (.Vint (Wrd.repr 32 (iloc : Int))), oj, ocy, od] ∧
  ArrayAt m rb (Ptrofs.unsigned ro) st ∧ st.length = 2 * xl.length ∧ Digits B st ∧
  val B st = val B (xl.take im) * val B yl ∧
  (∀ k (hk : k < st.length), im + xl.length ≤ k → st[k] = 0) ∧
  (SbWb (rb := rb) (ro := ro) (xl := xl) W) ∧ PermsGe (fun _ _ => True) m₀ m ∧ (SbBlk (xl := xl) (rb := rb) (m₀ := m₀))

def SbOI (t : Trace) (m : Mem) : Prop := t = E0 ∧
  ∃ (i : Nat) (st : List Int) (W : Mem.LocPred) (oj ocy od : Option Val),
  i ≤ xl.length ∧ SbOSt (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B) i i st W oj ocy od m

def SbOPb (t : Trace) (m : Mem) : Prop := t = E0 ∧
  ∃ (i : Nat) (st : List Int) (W : Mem.LocPred) (oj ocy od : Option Val),
  i < xl.length ∧ SbOSt (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B) i i st W oj ocy od m

def SbOJ (t : Trace) (m : Mem) : Prop := t = E0 ∧
  ∃ (i : Nat) (st : List Int) (W : Mem.LocPred) (oj ocy od : Option Val),
  i < xl.length ∧ SbOSt (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B) i (i + 1) st W oj ocy od m

def SbOQv (v : Val) (t : Trace) (m : Mem) : Prop := t = E0 ∧
  ∃ (i : Nat) (st : List Int) (W : Mem.LocPred) (oj ocy od : Option Val),
  i ≤ xl.length ∧ SbOSt (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B) i i st W oj ocy od m ∧
  v = Val.ofBool (decide ((i : Int) < (xl.length : Int)))

def SbISt (i jloc jm : Nat) (st : List Int) (cy : Int) (W : Mem.LocPred)
    (od : Option Val) (m : Mem) : Prop :=
  Loc c.ge fn_schoolbook e m₀ W m [some (.Vptr xb xo), some (.Vptr yb yo),
    some (.Vptr rb ro), some (.Vint (Wrd.repr 32 (xl.length : Int))),
    some (.Vint (Wrd.repr 32 B)), some (.Vint (Wrd.repr 32 (i : Int))),
    some (.Vint (Wrd.repr 32 (jloc : Int))), some (.Vint (Wrd.repr 32 cy)), od] ∧
  ArrayAt m rb (Ptrofs.unsigned ro) st ∧ st.length = 2 * xl.length ∧ Digits B st ∧
  0 ≤ cy ∧ cy ≤ B - 1 ∧
  val B st + B ^ (i + jm) * cy = val B (xl.take i) * val B yl +
    B ^ i * xl.getD i 0 * val B (yl.take jm) ∧
  (∀ k (hk : k < st.length), i + xl.length ≤ k → st[k] = 0) ∧
  (SbWb (rb := rb) (ro := ro) (xl := xl) W) ∧ PermsGe (fun _ _ => True) m₀ m ∧ (SbBlk (xl := xl) (rb := rb) (m₀ := m₀))

def SbII (i : Nat) (t : Trace) (m : Mem) : Prop := t = E0 ∧ i < xl.length ∧
  ∃ (j : Nat) (st : List Int) (cy : Int) (W : Mem.LocPred) (od : Option Val),
  j ≤ xl.length ∧ SbISt (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B) i j j st cy W od m

def SbIPb (i : Nat) (t : Trace) (m : Mem) : Prop := t = E0 ∧ i < xl.length ∧
  ∃ (j : Nat) (st : List Int) (cy : Int) (W : Mem.LocPred) (od : Option Val),
  j < xl.length ∧ SbISt (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B) i j j st cy W od m

def SbIJ (i : Nat) (t : Trace) (m : Mem) : Prop := t = E0 ∧ i < xl.length ∧
  ∃ (j : Nat) (st : List Int) (cy : Int) (W : Mem.LocPred) (od : Option Val),
  j < xl.length ∧ SbISt (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B) i j (j + 1) st cy W od m

def SbIQ (i : Nat) (t : Trace) (m : Mem) : Prop := t = E0 ∧
  ∃ (st : List Int) (cy : Int) (W : Mem.LocPred) (od : Option Val),
  i < xl.length ∧ SbISt (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B) i xl.length xl.length st cy W od m

def SbIPre (i : Nat) (t : Trace) (m : Mem) : Prop := t = E0 ∧ i < xl.length ∧
  ∃ (st : List Int) (W : Mem.LocPred) (oj od : Option Val),
  SbOSt (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B) i i st W oj (some (.Vint (Wrd.repr 32 0))) od m

def SbIQv (i : Nat) (v : Val) (t : Trace) (m : Mem) : Prop := t = E0 ∧ i < xl.length ∧
  ∃ (j : Nat) (st : List Int) (cy : Int) (W : Mem.LocPred) (od : Option Val),
  j ≤ xl.length ∧ SbISt (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B) i j j st cy W od m ∧
  v = Val.ofBool (decide ((j : Int) < (xl.length : Int)))

def SbID (i : Nat) (t : Trace) (m : Mem) : Prop := t = E0 ∧ i < xl.length ∧
  ∃ (j : Nat) (st : List Int) (cy : Int) (W : Mem.LocPred),
  j < xl.length ∧ SbISt (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B) i j j st cy W
    (some (.Vint (Wrd.repr 32 (st.getD (i + j) 0 + xl.getD i 0 * yl.getD j 0 + cy)))) m

def SbIS (i : Nat) (t : Trace) (m : Mem) : Prop := t = E0 ∧ i < xl.length ∧
  ∃ (j : Nat) (st : List Int) (cy d : Int) (W : Mem.LocPred),
  j < xl.length ∧
  Loc c.ge fn_schoolbook e m₀ W m [some (.Vptr xb xo), some (.Vptr yb yo),
    some (.Vptr rb ro), some (.Vint (Wrd.repr 32 (xl.length : Int))),
    some (.Vint (Wrd.repr 32 B)), some (.Vint (Wrd.repr 32 (i : Int))),
    some (.Vint (Wrd.repr 32 (j : Int))), some (.Vint (Wrd.repr 32 cy)),
    some (.Vint (Wrd.repr 32 d))] ∧
  ArrayAt m rb (Ptrofs.unsigned ro) (st.set (i + j) (d.tmod B)) ∧
  st.length = 2 * xl.length ∧ Digits B st ∧
  0 ≤ cy ∧ cy ≤ B - 1 ∧
  d = st.getD (i + j) 0 + xl.getD i 0 * yl.getD j 0 + cy ∧ 0 ≤ d ∧ d ≤ B * B - 1 ∧
  val B st + B ^ (i + j) * cy = val B (xl.take i) * val B yl +
    B ^ i * xl.getD i 0 * val B (yl.take j) ∧
  (∀ k (hk : k < st.length), i + xl.length ≤ k → st[k] = 0) ∧
  (SbWb (rb := rb) (ro := ro) (xl := xl) W) ∧ PermsGe (fun _ _ => True) m₀ m ∧ (SbBlk (xl := xl) (rb := rb) (m₀ := m₀))

theorem sb_ptr_eq_of_unsigned {a b : Ptrofs}
    (h : Ptrofs.unsigned a = Ptrofs.unsigned b) : a = b := by
  obtain ⟨f1⟩ := a; obtain ⟨f2⟩ := b
  have h3 : (f1.val : Int) = (f2.val : Int) := h
  congr 1
  exact Fin.eq_of_val_eq (by omega)

theorem sb_load_x (hF : SbFacts (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B)) {W : Mem.LocPred} {m : Mem} {vs : List (Option Val)}
    (hL : Loc c.ge fn_schoolbook e m₀ W m vs) (hW : SbWb (rb := rb) (ro := ro) (xl := xl) W)
    {i : Nat} (hi : i < xl.length) :
    Mem.loadv .Mint32 m (.Vptr xb (Ptrofs.add xo (Ptrofs.mul (Ptrofs.repr 4)
      (Ptrofs.ofInts (Wrd.repr 32 (i : Int)))))) = some (.Vint (Wrd.repr 32 xl[i])) := by
  have htn : ((i : Int)).toNat = i := by omega
  have h0 := arrayRO_loadv hF.hX hF.hbx (show (0 : Int) ≤ (i : Int) by omega)
    (show (i : Int) ≤ 2147483647 by have := hF.hmlen; omega)
    (show ((i : Int)).toNat < xl.length by rw [htn]; exact hi)
  simp only [htn] at h0
  refine loc_loadv hL h0 ?_
  intro o' h1 h2 hWo
  have heq : Ptrofs.unsigned (Ptrofs.add xo (Ptrofs.mul (Ptrofs.repr 4)
      (Ptrofs.ofInts (Wrd.repr 32 (i : Int))))) = Ptrofs.unsigned xo + 4 * (i : Int) := by
    have := index_offset xo (show (0 : Int) ≤ (i : Int) by omega)
      (show (i : Int) ≤ 2147483647 by have := hF.hmlen; omega)
      (show ((i : Int)).toNat < xl.length by rw [htn]; exact hi) hF.hbx
    rwa [htn] at this
  rw [heq] at h1 h2
  have hloc := hW xb o' hWo
  simp only [locRange] at hloc
  have hd := hF.hdisjx
  simp only [DisjK] at hd
  simp only [MemoryChunk.size] at h2
  rcases hd with h | h | h
  · exact h hloc.1.symm
  · omega
  · omega

theorem sb_load_y (hF : SbFacts (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B)) {W : Mem.LocPred} {m : Mem} {vs : List (Option Val)}
    (hL : Loc c.ge fn_schoolbook e m₀ W m vs) (hW : SbWb (rb := rb) (ro := ro) (xl := xl) W)
    {j : Nat} (hj : j < yl.length) :
    Mem.loadv .Mint32 m (.Vptr yb (Ptrofs.add yo (Ptrofs.mul (Ptrofs.repr 4)
      (Ptrofs.ofInts (Wrd.repr 32 (j : Int)))))) = some (.Vint (Wrd.repr 32 yl[j])) := by
  have htn : ((j : Int)).toNat = j := by omega
  have h0 := arrayRO_loadv hF.hY hF.hby (show (0 : Int) ≤ (j : Int) by omega)
    (show (j : Int) ≤ 2147483647 by have := hF.hmlen; have := hF.hylen; omega)
    (show ((j : Int)).toNat < yl.length by rw [htn]; exact hj)
  simp only [htn] at h0
  refine loc_loadv hL h0 ?_
  intro o' h1 h2 hWo
  have heq : Ptrofs.unsigned (Ptrofs.add yo (Ptrofs.mul (Ptrofs.repr 4)
      (Ptrofs.ofInts (Wrd.repr 32 (j : Int))))) = Ptrofs.unsigned yo + 4 * (j : Int) := by
    have := index_offset yo (show (0 : Int) ≤ (j : Int) by omega)
      (show (j : Int) ≤ 2147483647 by have := hF.hmlen; have := hF.hylen; omega)
      (show ((j : Int)).toNat < yl.length by rw [htn]; exact hj) hF.hby
    rwa [htn] at this
  rw [heq] at h1 h2
  have hloc := hW yb o' hWo
  simp only [locRange] at hloc
  have hd := hF.hdisjy
  simp only [DisjK] at hd
  simp only [MemoryChunk.size] at h2
  have := hF.hylen
  rcases hd with h | h | h
  · exact h hloc.1.symm
  · omega
  · omega

theorem sb_load_r (hF : SbFacts (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B)) {m : Mem} {st : List Int}
    (hA : ArrayAt m rb (Ptrofs.unsigned ro) st) (hst : st.length = 2 * xl.length)
    {k : Nat} (hk : k < st.length) :
    Mem.loadv .Mint32 m (.Vptr rb (Ptrofs.add ro (Ptrofs.mul (Ptrofs.repr 4)
      (Ptrofs.ofInts (Wrd.repr 32 (k : Int)))))) = some (.Vint (Wrd.repr 32 st[k])) := by
  have htn : ((k : Int)).toNat = k := by omega
  have h0 := arrayAt_loadv hA (show Ptrofs.unsigned ro + 4 * st.length ≤
      Ptrofs.maxUnsigned + 1 by rw [hst]; exact hF.hbr)
    (show (0 : Int) ≤ (k : Int) by omega)
    (show (k : Int) ≤ 2147483647 by have := hF.hmlen; omega)
    (show ((k : Int)).toNat < st.length by rw [htn]; exact hk)
  simp only [htn] at h0
  exact h0

theorem sbWb_store {W : Mem.LocPred} (hW : SbWb (rb := rb) (ro := ro) (xl := xl) W) {k : Nat}
    (hk : k < 2 * xl.length) :
    SbWb (rb := rb) (ro := ro) (xl := xl) (fun b' o' => W b' o' ∨ (b' = rb ∧ Ptrofs.unsigned ro + 4 * (k : Int) ≤ o' ∧
      o' < Ptrofs.unsigned ro + 4 * (k : Int) + MemoryChunk.size .Mint32)) := by
  intro b o' h
  rcases h with h | ⟨rfl, h1, h2⟩
  · exact hW b o' h
  · simp only [locRange, MemoryChunk.size] at *
    exact ⟨trivial, by omega, by omega⟩

theorem sb_offset_r (hF : SbFacts (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B)) {k : Nat} (hk : k < 2 * xl.length) :
    Ptrofs.unsigned (Ptrofs.add ro (Ptrofs.mul (Ptrofs.repr (sizeof c.ge.genvCenv T7))
      (ptrofsOfInt .Signed (Wrd.repr 32 (k : Int))))) =
      Ptrofs.unsigned ro + 4 * (k : Int) := by
  have htn : ((k : Int)).toNat = k := by omega
  have := index_offset_sz ro (ce := c.ge.genvCenv) (ty := T7) rfl
    (show (0 : Int) ≤ (k : Int) by omega)
    (show (k : Int) ≤ 2147483647 by have := hF.hmlen; omega)
    (len := 2 * xl.length) (show ((k : Int)).toNat < 2 * xl.length by rw [htn]; exact hk)
    hF.hbr
  rwa [htn] at this

theorem sb_offset_r_add (hF : SbFacts (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B)) {a b : Nat}
    (hk : a + b < 2 * xl.length) :
    Ptrofs.unsigned (Ptrofs.add ro (Ptrofs.mul (Ptrofs.repr (sizeof c.ge.genvCenv T7))
      (ptrofsOfInt .Signed (Wrd.repr 32 ((a : Int) + (b : Int)))))) =
      Ptrofs.unsigned ro + 4 * ((a : Int) + (b : Int)) := by
  have h := index_offset_sz ro (ce := c.ge.genvCenv) (ty := T7) rfl
    (show (0 : Int) ≤ (a : Int) + (b : Int) by omega)
    (show (a : Int) + (b : Int) ≤ 2147483647 by have := hF.hmlen; omega)
    (len := 2 * xl.length) (by omega) hF.hbr
  rwa [show ((a : Int) + (b : Int)).toNat = a + b from by omega,
    show ((a + b : Nat) : Int) = (a : Int) + (b : Int) from by simp] at h

theorem sb_zero (hF : SbFacts (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B)) :
    Triple c Q fn_schoolbook e (SbP0 (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (B := B)) sbZero (SbMid (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (B := B)) (fun _ _ => False)
      (fun _ _ => False) := by
  rw [sbZero_shape3]
  refine triple_for (I := SbZI (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (B := B)) (by intro h; cases h) ?_ ?_
  ·
    apply triple_do
    intro k N hk t m hp j hj
    obtain ⟨rfl, W, hL, hW, hWr, hpk, hblk⟩ := hp
    csp_set'
    intro m' hL' hs'
    sbnorm hL'
    refine hk _ _ _ ⟨rfl, 0, W, Nat.zero_le _, hL', hW, writableAt_store hWr hs',
      fun k hk => by omega, pk_store hpk hs', hblk⟩ j hj
  · refine triple_for_loop (I := SbZI (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (B := B)) (J := SbZJ (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (B := B)) (Qn := SbMid (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (B := B)) (Qv := SbZQv (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (B := B))
      (Pb := SbZPb (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (B := B)) ?_ ?_ ?_ ?_
    ·
      intro k N hk t m hp j hj
      obtain ⟨rfl, i, W, hi, hSt⟩ := hp
      have hL := hSt.1
      have hmlen := hF.hmlen
      have hylen := hF.hylen
      csp_simple
      csp_int
      exact hk _ _ _ ⟨rfl, i, W, hi, hSt, rfl⟩ j hj
    ·
      intro v t m hq
      obtain ⟨rfl, i, W, hi, hSt, rfl⟩ := hq
      refine ⟨decide ((i : Int) < 2 * (xl.length : Int)), boolVal_ofBool _ _ _ _, ?_, ?_⟩
      · intro hb
        simp only [decide_eq_true_eq] at hb
        exact ⟨rfl, i, W, by omega, hSt⟩
      · intro hb
        simp only [decide_eq_false_iff_not, Int.not_lt] at hb
        obtain ⟨hL, hW, hWr, hloads, hpk, hblk⟩ := hSt
        have hi2 : i = 2 * xl.length := by omega
        subst hi2
        refine ⟨rfl, W, hL, hW, ⟨fun x hx => ?_, fun k hk => ?_,
          fun k hk => hWr k (by simpa using hk)⟩, hpk, hblk⟩
        · rw [List.mem_replicate] at hx
          obtain ⟨-, rfl⟩ := hx
          exact ⟨by omega, by omega⟩
        · rw [List.getElem_replicate]
          exact hloads k (by simpa using hk)
    ·
      apply triple_do
      intro k N hk t m hp j hj
      obtain ⟨rfl, i, W, hi, hL, hW, hWr, hloads, hpk, hblk⟩ := hp
      have hblk' := hblk (by omega)
      have heq := sb_offset_r (c := c) hF hi
      csp_store
      · rw [heq]
        exact hWr i hi
      · intro m' hs
        rw [heq] at hs
        have hL' := loc_store_caller hL hs hblk'.2 hblk'.1
        refine hk _ _ _ ⟨rfl, i, _, hi, hL', sbWb_store hW hi,
          writableAt_store hWr hs, ?_, pk_store hpk hs, hblk⟩ j hj
        intro k hk
        by_cases hki : k = i
        · subst hki
          exact Mem.load_store_same hblk'.2 hs
        · exact load_store_disj hblk'.2 hs
            (.inr (.inr (by omega))) (hloads k (by omega))
    ·
      apply triple_do
      intro k N hk t m hp j hj
      obtain ⟨rfl, i, W, hi, hSt⟩ := hp
      have hL := hSt.1
      csp_incr'
      intro m' hL' hs'
      sbnorm hL'
      sbnorm hs'
      obtain ⟨-, hW, hWr, hloads, hpk, hblk⟩ := hSt
      refine hk _ _ _ ⟨rfl, i + 1, W, by omega, hL', hW, writableAt_store hWr hs',
        fun k hk => ?_, pk_store hpk hs', hblk⟩ j hj
      refine load_store_disj (hL.local_pos 5) hs'
        (.inl ?_) (hloads k hk)
      have hb2 := (hblk (by omega)).1
      bomega

theorem arrayAt_store_local {m m' : Mem} {st : List Int} {lb : Block} {v : Val}
    (hA : ArrayAt m rb (Ptrofs.unsigned ro) st)
    (hs : Mem.store .Mint32 m lb 0 v = some m')
    (hpos : 1 ≤ lb) (hne : lb ≠ rb) : ArrayAt m' rb (Ptrofs.unsigned ro) st :=
  ⟨hA.ints, fun i hi => Mem.load_store_other hpos hs (hA.load i hi)
      (.inl fun hbe => hne hbe.symm),
    fun i hi => validAccess_store hs (hA.writable i hi)⟩

theorem sbArrayAt_store_loc {ge : CGenv} {f : Function} {e : CEnv} {W : Mem.LocPred}
    {m m' : Mem} {vs : List (Option Val)} {st : List Int} {jj : Nat} {v : Val}
    (hL : Loc ge f e m₀ W m vs)
    (hA : ArrayAt m rb (Ptrofs.unsigned ro) st)
    (hs : Mem.store .Mint32 m (m₀.nextblock + jj) 0 v = some m')
    (hblk : SbBlk (m₀ := m₀) (rb := rb) (xl := xl)) (hst : st.length = 2 * xl.length) :
    ArrayAt m' rb (Ptrofs.unsigned ro) st := by
  refine arrayAt_store_other' hA hs (hL.local_pos jj) (fun hpos' => ?_)
  have hb2 := (hblk (by omega)).1
  bomega

theorem sb_inner (hF : SbFacts (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B)) {i : Nat} :
    Triple c Q fn_schoolbook e (SbIPre (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B) i) sbInner (SbIQ (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B) i) (fun _ _ => False)
      (fun _ _ => False) := by
  rw [sbInner_shape3]
  refine triple_for (I := SbII (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B) i) (by intro h; cases h) ?_ ?_
  ·
    apply triple_do
    intro k N hk t m hp j hj
    obtain ⟨rfl, hi, st, W, oj, od, hL, hA, hst, hdig, hval, hsuf, hW, hpk, hblk⟩ := hp
    csp_set'
    intro m' hL' hs'
    sbnorm hL'
    sbnorm hs'
    have hA' := sbArrayAt_store_loc hL hA hs' hblk hst
    refine hk _ _ _ ⟨rfl, hi, 0, st, 0, W, od, Nat.zero_le _, hL', hA', hst, hdig,
      Int.le_refl 0, (by have := hF.hB2; omega), ?_, hsuf, hW,
      pk_store hpk hs', hblk⟩ j hj
    simp only [Nat.add_zero, List.take_zero, CDKaraSchoolAux.val_cons]
    rw [show val B ([] : List Int) = 0 from rfl]
    omega
  · refine triple_for_loop (I := SbII (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B) i) (J := SbIJ (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B) i) (Qn := SbIQ (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B) i)
      (Qv := SbIQv (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B) i) (Pb := SbIPb (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B) i) ?_ ?_ ?_ ?_
    ·
      intro k N hk t m hp jx hjx
      obtain ⟨rfl, hi, jj, st, cy, W, od, hjj, hSt⟩ := hp
      have hL := hSt.1
      have hmlen := hF.hmlen
      have hylen := hF.hylen
      csp_simple
      csp_int
      exact hk _ _ _ ⟨rfl, hi, jj, st, cy, W, od, hjj, hSt, rfl⟩ jx hjx
    ·
      intro v t m hq
      obtain ⟨rfl, hi, jj, st, cy, W, od, hjj, hSt, rfl⟩ := hq
      refine ⟨decide ((jj : Int) < (xl.length : Int)), boolVal_ofBool _ _ _ _, ?_, ?_⟩
      · intro hb
        simp only [decide_eq_true_eq] at hb
        exact ⟨rfl, hi, jj, st, cy, W, od, by omega, hSt⟩
      · intro hb
        simp only [decide_eq_false_iff_not, Int.not_lt] at hb
        have hjj2 : jj = xl.length := by omega
        subst hjj2
        exact ⟨rfl, st, cy, W, od, hi, hSt⟩
    ·
      refine triple_seq (R := SbID (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B) i) ?_
        (triple_seq (R := SbIS (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B) i) ?_ ?_)
      ·
        apply triple_do
        intro k N hk t m hp jx hjx
        obtain ⟨rfl, hi, jj, st, cy, W, od, hjj, hL, hA, hst, hdig, hcy0, hcyB,
          hval, hsuf, hW, hpk, hblk⟩ := hp
        have hij : i + jj < st.length := by omega
        have hyj : jj < yl.length := by have := hF.hylen; omega
        have hlr := sb_load_r hF hA hst hij
        rw [show ((i + jj : Nat) : Int) = (i : Int) + (jj : Int) from by simp] at hlr
        have hlx := sb_load_x hF hL hW hi
        have hly := sb_load_y hF hL hW hyj
        have hlr2 : Mem.loadv .Mint32 m (.Vptr rb (Ptrofs.add ro
            (Ptrofs.mul (Ptrofs.repr (sizeof c.ge.genvCenv T7))
              (ptrofsOfInt .Signed (Wrd.repr 32 ((i : Int) + (jj : Int))))))) =
            some (.Vint (Wrd.repr 32 st[i + jj])) := by
          have hofs : Ptrofs.add ro (Ptrofs.mul (Ptrofs.repr (sizeof c.ge.genvCenv T7))
                (ptrofsOfInt .Signed (Wrd.repr 32 ((i : Int) + (jj : Int))))) =
              Ptrofs.add ro (Ptrofs.mul (Ptrofs.repr 4)
                (Ptrofs.ofInts (Wrd.repr 32 ((i : Int) + (jj : Int))))) := by
            apply sb_ptr_eq_of_unsigned
            rw [index_offset_sz ro (ce := c.ge.genvCenv) (ty := T7) rfl (by omega)
                (by have := hF.hmlen; omega) (len := st.length) (by omega)
                (by rw [hst]; exact hF.hbr),
              index_offset ro (by omega) (by have := hF.hmlen; omega)
                (len := st.length) (by omega) (by rw [hst]; exact hF.hbr)]
          rw [hofs]; exact hlr
        have hlx2 : Mem.loadv .Mint32 m (.Vptr xb (Ptrofs.add xo
            (Ptrofs.mul (Ptrofs.repr (sizeof c.ge.genvCenv T7))
              (ptrofsOfInt .Signed (Wrd.repr 32 (i : Int)))))) =
            some (.Vint (Wrd.repr 32 xl[i])) := by
          have hofs : Ptrofs.add xo (Ptrofs.mul (Ptrofs.repr (sizeof c.ge.genvCenv T7))
                (ptrofsOfInt .Signed (Wrd.repr 32 (i : Int)))) =
              Ptrofs.add xo (Ptrofs.mul (Ptrofs.repr 4)
                (Ptrofs.ofInts (Wrd.repr 32 (i : Int)))) := by
            apply sb_ptr_eq_of_unsigned
            rw [index_offset_sz xo (ce := c.ge.genvCenv) (ty := T7) rfl (by omega)
                (by have := hF.hmlen; omega) (len := xl.length) (by omega) hF.hbx,
              index_offset xo (by omega) (by have := hF.hmlen; omega)
                (len := xl.length) (by omega) hF.hbx]
          rw [hofs]; exact hlx
        have hly2 : Mem.loadv .Mint32 m (.Vptr yb (Ptrofs.add yo
            (Ptrofs.mul (Ptrofs.repr (sizeof c.ge.genvCenv T7))
              (ptrofsOfInt .Signed (Wrd.repr 32 (jj : Int)))))) =
            some (.Vint (Wrd.repr 32 yl[jj])) := by
          have hofs : Ptrofs.add yo (Ptrofs.mul (Ptrofs.repr (sizeof c.ge.genvCenv T7))
                (ptrofsOfInt .Signed (Wrd.repr 32 (jj : Int)))) =
              Ptrofs.add yo (Ptrofs.mul (Ptrofs.repr 4)
                (Ptrofs.ofInts (Wrd.repr 32 (jj : Int)))) := by
            apply sb_ptr_eq_of_unsigned
            rw [index_offset_sz yo (ce := c.ge.genvCenv) (ty := T7) rfl (by omega)
                (by have := hF.hmlen; have := hF.hylen; omega) (len := yl.length)
                (by omega) hF.hby,
              index_offset yo (by omega) (by have := hF.hmlen; have := hF.hylen; omega)
                (len := yl.length) (by omega) hF.hby]
          rw [hofs]; exact hly
        have hbcell := CDKaraSchoolAux.digits_getD hdig hij
        have hbxi := CDKaraSchoolAux.digits_getD hF.hdx hi
        have hbyj := CDKaraSchoolAux.digits_getD hF.hdy hyj
        have hbcell' := CDKaraSchoolAux.digits_get hdig hij
        have hbxi' := CDKaraSchoolAux.digits_get hF.hdx hi
        have hbyj' := CDKaraSchoolAux.digits_get hF.hdy hyj
        have hBB : B * B ≤ 2147483647 := by
          have h1 : B * B ≤ 46340 * 46340 :=
            Int.mul_le_mul hF.hBhi hF.hBhi (by have := hF.hB2; omega) (by omega)
          omega
        have hcel : st.getD (i + jj) 0 = st[i + jj] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hij, Option.getD_some]
        have hxil : xl.getD i 0 = xl[i] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        have hyjl : yl.getD jj 0 = yl[jj] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hyj, Option.getD_some]
        have hB2 := hF.hB2
        have hBhi := hF.hBhi
        set_option csp.assumption.maxHeartbeats 0 in
        csp_set'
        all_goals first | exact hlr2 | exact hlx2 | exact hly2 | skip
        csp_side
        all_goals csp_norm
        intro m' hL' hs'
        sbnorm hL'
        sbnorm hs'
        rw [← hcel, ← hxil, ← hyjl] at hL'
        have hA' := sbArrayAt_store_loc hL hA hs' hblk hst
        refine hk _ _ _ ⟨rfl, hi, jj, st, cy, W, hjj, hL', hA', hst, hdig, hcy0,
          hcyB, hval, hsuf, hW, pk_store hpk hs', hblk⟩ jx hjx
      ·
        apply triple_do
        intro k N hk t m hp jx hjx
        obtain ⟨rfl, hi, jj, st, cy, W, hjj, hL, hA, hst, hdig, hcy0, hcyB,
          hval, hsuf, hW, hpk, hblk⟩ := hp
        have hij : i + jj < st.length := by omega
        have hyj : jj < yl.length := by have := hF.hylen; omega
        have hbcell := CDKaraSchoolAux.digits_getD hdig hij
        have hbxi := CDKaraSchoolAux.digits_getD hF.hdx hi
        have hbyj := CDKaraSchoolAux.digits_getD hF.hdy hyj
        have hB2 := hF.hB2
        have hBhi := hF.hBhi
        have hd0 : 0 ≤ st.getD (i + jj) 0 + xl.getD i 0 * yl.getD jj 0 + cy := by
          have hmul : 0 ≤ xl.getD i 0 * yl.getD jj 0 :=
            Int.mul_nonneg hbxi.1 hbyj.1
          omega
        have hdB : st.getD (i + jj) 0 + xl.getD i 0 * yl.getD jj 0 + cy ≤ B * B - 1 := by
          have hmul : xl.getD i 0 * yl.getD jj 0 ≤ (B - 1) * (B - 1) :=
            Int.mul_le_mul (by omega) (by omega) hbyj.1 (by omega)
          have : (B - 1) * (B - 1) ≤ B * B - 2 * B + 1 := by
            have h1 : (B - 1) * (B - 1) = B * B - 2 * B + 1 := by
              rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one,
                Int.mul_one]
              omega
            omega
          omega
        have hblk' := hblk (by omega)
        have heq := sb_offset_r_add (c := c) (a := i) (b := jj) hF (by omega)
        have hmod : semBinaryOperation c.ge.genvCenv .Omod
            (.Vint (Wrd.repr 32 (st.getD (i + jj) 0 + xl.getD i 0 * yl.getD jj 0 + cy)))
            (.Tint .I32 .Signed noattr) (.Vint (Wrd.repr 32 B))
            (.Tint .I32 .Signed noattr) m =
            some (.Vint (Wrd.mods
              (Wrd.repr 32 (st.getD (i + jj) 0 + xl.getD i 0 * yl.getD jj 0 + cy))
              (Wrd.repr 32 B))) :=
          semMod_int_pos _ (by omega) (by omega)
        csp_store
        · rw [heq]
          exact hA.writable (i + jj) hij
        · intro m' hs
          rw [heq] at hs
          have hBB : B * B ≤ 2147483647 := by
            have h1 : B * B ≤ 46340 * 46340 :=
              Int.mul_le_mul hF.hBhi hF.hBhi (by have := hF.hB2; omega) (by omega)
            omega
          csp_int at hs
          have hL' := loc_store_caller hL hs hblk'.2 hblk'.1
          have htmb := CDKaraSchoolAux.tmod_tdiv_eq hd0 (by omega : 0 < B)
          have htmI : IsInt ((st.getD (i + jj) 0 + xl.getD i 0 * yl.getD jj 0 + cy).tmod B) :=
            ⟨by omega, by omega⟩
          have hA' := arrayAt_store hA hij htmI hblk'.2 hs
          refine hk _ _ _ ⟨rfl, hi, jj, st, cy, _, _, hjj, hL', hA', hst, hdig,
            hcy0, hcyB, rfl, hd0, hdB, hval, hsuf, sbWb_store hW (by omega),
            pk_store hpk hs, hblk⟩ jx hjx
      ·
        apply triple_do
        intro k N hk t m hp jx hjx
        obtain ⟨rfl, hi, jj, st, cy, d, W, hjj, hL, hA', hst, hdig, hcy0, hcyB,
          hd_def, hd0, hdB, hval, hsuf, hW, hpk, hblk⟩ := hp
        have hB2 := hF.hB2
        have hBhi := hF.hBhi
        have hBB : B * B ≤ 2147483647 := by
          have h1 : B * B ≤ 46340 * 46340 :=
            Int.mul_le_mul hF.hBhi hF.hBhi (by omega) (by omega)
          omega
        have hdiv : semBinaryOperation c.ge.genvCenv .Odiv
            (.Vint (Wrd.repr 32 d)) (.Tint .I32 .Signed noattr)
            (.Vint (Wrd.repr 32 B)) (.Tint .I32 .Signed noattr) m =
            some (.Vint (Wrd.divs (Wrd.repr 32 d) (Wrd.repr 32 B))) :=
          semDiv_int_pos _ (by omega) (by omega)
        csp_set'
        intro m' hL' hs'
        sbnorm hL'
        sbnorm hs'
        have hij : i + jj < st.length := by omega
        have hyj : jj < yl.length := by have := hF.hylen; omega
        have hA'' := sbArrayAt_store_loc (st := st.set (i + jj) (d.tmod B)) hL hA' hs'
          hblk (by rw [List.length_set]; exact hst)
        have htq := CDKaraSchoolAux.tmod_tdiv_eq hd0 (by omega : 0 < B)
        have hcy'1 : d.tdiv B ≤ B - 1 := CDKaraSchoolAux.tdiv_le_of_le hd0 (by omega) hdB
        have hdig' : Digits B (st.set (i + jj) (d.tmod B)) :=
          CDKaraSchoolAux.digits_set hdig ⟨htq.2.1, htq.2.2.1⟩
        have hval' : val B (st.set (i + jj) (d.tmod B)) + B ^ (i + (jj + 1)) * d.tdiv B =
            val B (xl.take i) * val B yl + B ^ i * xl.getD i 0 * val B (yl.take (jj + 1)) := by
          have h := CDKaraSchoolAux.inner_step_val (by omega : 0 < B) xl yl st i jj
            hij hyj (hd_def ▸ hd0) hval
          rw [hd_def]
          exact h
        have hsuf' : ∀ k (hk : k < (st.set (i + jj) (d.tmod B)).length),
            i + xl.length ≤ k → (st.set (i + jj) (d.tmod B))[k] = 0 := by
          intro k hk hk2
          rw [List.length_set] at hk
          rw [List.getElem_set_ne (by omega : i + jj ≠ k)]
          exact hsuf k hk hk2
        refine hk _ _ _ ⟨rfl, hi, jj, _, _, W, _, hjj, hL', hA'', by
          rw [List.length_set]; exact hst, hdig', htq.2.2.2, hcy'1, hval',
          hsuf', hW, pk_store hpk hs', hblk⟩ jx hjx
    ·
      apply triple_do
      intro k N hk t m hp jx hjx
      obtain ⟨rfl, hi, jj, st, cy, W, od, hjj, hSt⟩ := hp
      have hL := hSt.1
      csp_incr'
      intro m' hL' hs'
      sbnorm hL'
      sbnorm hs'
      obtain ⟨-, hA, hst, hdig, hcy0, hcyB, hval, hsuf, hW, hpk, hblk⟩ := hSt
      have hA' := sbArrayAt_store_loc hL hA hs' hblk hst
      refine hk _ _ _ ⟨rfl, hi, jj + 1, st, cy, W, od, by omega, hL', hA', hst,
        hdig, hcy0, hcyB, hval, hsuf, hW, pk_store hpk hs', hblk⟩ jx hjx

def SbQF (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B) (t : Trace) (m : Mem) : Prop := t = E0 ∧
  ∃ (st : List Int) (W : Mem.LocPred) (oj ocy od : Option Val),
  SbOSt (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B) xl.length xl.length st W oj ocy od m

theorem sb_outer (hF : SbFacts (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B)) :
    Triple c Q fn_schoolbook e (SbMid (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (B := B)) sbOuter (SbQF (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B)) (fun _ _ => False)
      (fun _ _ => False) := by
  rw [sbOuter_shape3]
  refine triple_for (I := SbOI (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B)) (by intro h; cases h) ?_ ?_
  ·
    apply triple_do
    intro k N hk t m hp j hj
    obtain ⟨rfl, W, hL, hW, hA, hpk, hblk⟩ := hp
    csp_set'
    intro m' hL' hs'
    sbnorm hL'
    sbnorm hs'
    have hA' : ArrayAt m' rb (Ptrofs.unsigned ro)
        (List.replicate (2 * xl.length) 0) :=
      sbArrayAt_store_loc hL hA hs' hblk List.length_replicate
    refine hk _ _ _ ⟨rfl, 0, _, W, none, none, none, Nat.zero_le _, hL', hA',
      List.length_replicate, CDKaraSchoolAux.digits_replicate_zero (by have := hF.hB2; omega) _,
      ?_, CDKaraSchoolAux.zeroFrom_replicate _ _, hW, pk_store hpk hs', hblk⟩ j hj
    have hv0 : val B (xl.take 0) = 0 := rfl
    rw [hv0, CDKaraSchoolAux.val_replicate_zero]
    simp
  · refine triple_for_loop (I := SbOI (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B)) (J := SbOJ (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B)) (Qn := SbQF (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B)) (Qv := SbOQv (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B))
      (Pb := SbOPb (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B)) ?_ ?_ ?_ ?_
    ·
      intro k N hk t m hp j hj
      obtain ⟨rfl, i, st, W, oj, ocy, od, hi, hSt⟩ := hp
      have hL := hSt.1
      have hmlen := hF.hmlen
      have hylen := hF.hylen
      csp_simple
      csp_int
      exact hk _ _ _ ⟨rfl, i, st, W, oj, ocy, od, hi, hSt, rfl⟩ j hj
    ·
      intro v t m hq
      obtain ⟨rfl, i, st, W, oj, ocy, od, hi, hSt, rfl⟩ := hq
      refine ⟨decide ((i : Int) < (xl.length : Int)), boolVal_ofBool _ _ _ _, ?_, ?_⟩
      · intro hb
        simp only [decide_eq_true_eq] at hb
        exact ⟨rfl, i, st, W, oj, ocy, od, by omega, hSt⟩
      · intro hb
        simp only [decide_eq_false_iff_not, Int.not_lt] at hb
        have hi2 : i = xl.length := by omega
        subst hi2
        exact ⟨rfl, st, W, oj, ocy, od, hSt⟩
    ·
      rw [sbOuterBody_shape2]
      refine triple_seq (R := fun t m => t = E0 ∧
        ∃ (i : Nat) (st : List Int) (W : Mem.LocPred) (oj od : Option Val),
        SbIPre (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B) i t m ∧ st.length = 2 * xl.length) ?_
        (triple_seq (R := fun t m => t = E0 ∧
          ∃ (i : Nat), SbIQ (c := c) (e := e) (m₀ := m₀) (xb := xb) (yb := yb) (rb := rb) (xo := xo) (yo := yo) (ro := ro) (xl := xl) (yl := yl) (B := B) i t m ∧ i < xl.length) ?_ ?_)
      ·
        apply triple_do
        intro k N hk t m hp j hj
        obtain ⟨rfl, i, st, W, oj, ocy, od, hi, hL, hA, hst, hdig, hval, hsuf,
          hW, hpk, hblk⟩ := hp
        csp_set'
        intro m' hL' hs'
        sbnorm hL'
        sbnorm hs'
        have hA' := sbArrayAt_store_loc hL hA hs' hblk hst
        refine hk _ _ _ ⟨rfl, i, st, W, oj, od,
          ⟨rfl, hi, st, W, oj, od, hL', hA', hst, hdig, hval, hsuf, hW,
            pk_store hpk hs', hblk⟩, hst⟩ j hj
      ·
        intro k N hk hkC tt mm hp
        obtain ⟨rfl, i, st, W, oj, od, hpre, hst⟩ := hp
        refine (sb_inner hF (i := i)) k N hk ⟨?_, fun _ _ h => h.elim,
          fun _ _ h => h.elim⟩ E0 mm hpre
        intro t2 m2 hq
        refine hkC.normal t2 m2 ⟨hq.1, i, hq, ?_⟩
        obtain ⟨-, st₂, cy₂, W₂, od₂, hi₂, -⟩ := hq
        exact hi₂
      ·
        apply triple_do
        intro k N hk t m hp j hj
        obtain ⟨rfl, i, ⟨-, st, cy, W, od, hi, hL, hA, hst, hdig, hcy0, hcyB,
          hval, hsuf, hW, hpk, hblk⟩, -⟩ := hp
        have hBhi := hF.hBhi
        have hblk' := hblk (by omega)
        have heq := sb_offset_r_add (c := c) (a := i) (b := xl.length) hF (by omega)
        csp_store
        · rw [heq]
          exact hA.writable (i + xl.length) (by omega)
        · intro m' hs
          rw [heq] at hs
          have hL' := loc_store_caller hL hs hblk'.2 hblk'.1
          have hA' := arrayAt_store hA (by omega) (⟨by omega, by omega⟩ : IsInt cy)
            hblk'.2 hs
          have htake : yl.take xl.length = yl := by
            rw [← hF.hylen]; exact List.take_length
          rw [htake] at hval
          have h0cell : st[i + xl.length] = 0 := hsuf (i + xl.length) (by omega)
            (Nat.le_refl _)
          have hxiD : xl.getD i 0 = xl[i] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
              Option.getD_some]
          have hval' : val B (st.set (i + xl.length) cy) =
              val B (xl.take (i + 1)) * val B yl := by
            have hvs := CDKaraSchoolAux.val_set B st (i + xl.length) cy (by omega)
            have hts := CDKaraSchoolAux.val_take_succ B xl i hi
            have hswap : (xl.getD i 0 * B ^ i) * val B yl =
                B ^ i * xl.getD i 0 * val B yl := by
              rw [Int.mul_comm (xl.getD i 0) (B ^ i), Int.mul_assoc]
            rw [hvs, h0cell, hts, ← hxiD, Int.add_mul, hswap]
            simp only [Int.sub_zero]
            rw [Int.mul_comm (B ^ (i + xl.length)) cy] at hval
            omega
          have hsuf' : ∀ k (hk : k < (st.set (i + xl.length) cy).length),
              i + 1 + xl.length ≤ k → (st.set (i + xl.length) cy)[k] = 0 := by
            intro kk hk hk2
            rw [List.length_set] at hk
            rw [List.getElem_set_ne (by omega : i + xl.length ≠ kk)]
            exact hsuf kk hk (by omega)
          refine hk _ _ _ ⟨rfl, i, _, _, _, _, _, hi, hL', hA', by
            rw [List.length_set]; exact hst,
            CDKaraSchoolAux.digits_set hdig ⟨hcy0, by omega⟩, hval', hsuf',
            sbWb_store hW (by omega), pk_store hpk hs, hblk⟩ j hj
    ·
      apply triple_do
      intro k N hk t m hp j hj
      obtain ⟨rfl, i, st, W, oj, ocy, od, hi, hSt⟩ := hp
      have hL := hSt.1
      csp_incr'
      intro m' hL' hs'
      sbnorm hL'
      sbnorm hs'
      obtain ⟨-, hA, hst, hdig, hval, hsuf, hW, hpk, hblk⟩ := hSt
      have hA' := sbArrayAt_store_loc hL hA hs' hblk hst
      refine hk _ _ _ ⟨rfl, i + 1, st, W, oj, ocy, od, by omega, hL', hA', hst,
        hdig, hval, hsuf, hW, pk_store hpk hs', hblk⟩ j hj

theorem schoolbook_body_lib (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true) :
    ∀ m args x, schoolbookSpecI.Pre m args x → Flat (globalenvC p) fdC_schoolbook m args →
      (∃ t' s', Cstrategy.Step S (globalenvC p)
        (.Callstate fdC_schoolbook args .Kstop m) t' s') ∧
      ∀ t' s', Cstrategy.Step S (globalenvC p)
        (.Callstate fdC_schoolbook args .Kstop m) t' s' →
        ∀ n, Wp (kctx S p hS hp) (schoolbookSpecI.Post x args m) n t' s' := by
  rintro m args ⟨xb, xo, xl, yb, yo, yl, rb, ro, B⟩ hpre hflat
  obtain ⟨rfl, hylen, hX0, hY0, hW0, hbx, hby, hbr, hDX, hDY, h2M, hB2, hBhi,
    hDx, hDy⟩ := hpre
  have hwf : Mem.Wf m := hflat.1
  have hperm0 : 0 < 2 * xl.length →
      Mem.perm m rb (Ptrofs.unsigned ro) .Cur .Writable = true := by
    intro hpos
    have hva := hW0 0 hpos
    simp only [Int.natCast_zero, Int.mul_zero, Int.add_zero] at hva
    exact (rangePerm_iff m rb .Cur .Writable _ _).1
      (by simp only [Mem.validAccess, Bool.and_eq_true] at hva; exact hva.1)
      _ (Int.le_refl _) (by simp only [MemoryChunk.size]; omega)
  have hF : SbFacts (m₀ := m) (xb := xb) (xo := xo) (xl := xl) (yb := yb)
      (yo := yo) (yl := yl) (rb := rb) (ro := ro) (B := B) :=
    ⟨hX0, hY0, hylen, hbx, hby, hbr, hDX, hDY, h2M, hB2, hBhi, hDx, hDy⟩
  unfold fdC_schoolbook
  refine AnyClient.table_entry_loc_client (c := kctx S p hS hp) (f := fn_schoolbook)
    (m₀ := m) (args := [.Vptr xb xo, .Vptr yb yo, .Vptr rb ro,
      .Vint (Wrd.repr 32 xl.length), .Vint (Wrd.repr 32 B)])
    entry0_schoolbook frame0_schoolbook (agree_schoolbook _) rfl hflat.1 ?_
  intro e m₂ hL n
  have hblk : SbBlk (m₀ := m) (rb := rb) (xl := xl) := fun hpos =>
    ⟨lt_of_perm hwf (hperm0 hpos), hwf.block_pos_of_perm (hperm0 hpos)⟩
  have hT : Triple (kctx S p hS hp)
      (schoolbookSpecI.Post ⟨xb, xo, xl, yb, yo, yl, rb, ro, B⟩
        [.Vptr xb xo, .Vptr yb yo, .Vptr rb ro, .Vint (Wrd.repr 32 xl.length),
          .Vint (Wrd.repr 32 B)] m)
      fn_schoolbook e
      (SbP0 (c := kctx S p hS hp) (e := e) (m₀ := m) (xb := xb) (xo := xo) (xl := xl)
        (yb := yb) (yo := yo) (rb := rb) (ro := ro) (B := B))
      fn_schoolbook.fnBody
      (SbQF (c := kctx S p hS hp) (e := e) (m₀ := m) (xb := xb) (xo := xo) (xl := xl)
        (yb := yb) (yo := yo) (yl := yl) (rb := rb) (ro := ro) (B := B))
      (fun _ _ => False) (fun _ _ => False) := by
    rw [sbBody]
    exact triple_seq (sb_zero hF) (sb_outer hF)
  refine triple_run hT rfl ?_ ?_
  · refine conts_body (fun t mm hq => ?_)
    obtain ⟨rfl, st, W, oj, ocy, od, hL₁, hA₁, hst₁, hdig₁, hval₁, -, hWle,
      hpk₁, -⟩ := hq
    rw [List.take_length] at hval₁
    refine ⟨m, W, _, hL₁, fun m' hu hu' => ?_⟩
    have hpk' := hL₁.pk_ret hpk₁ hu'
    have hrblt : 0 < 2 * xl.length → rb < m.nextblock :=
      fun hpos => lt_of_perm hwf (hperm0 hpos)
    have hA' : ArrayAt m' rb (Ptrofs.unsigned ro) st :=
      arrayAt_unchanged' hA₁ hu'
        (fun hl => by
          simp only [Mem.validBlock, decide_eq_true_eq]
          have hpos : 0 < 2 * xl.length := by omega
          have h1 := hrblt hpos
          have h2 := hL₁.next
          bomega)
        (fun x h1 h2 => hrblt (by omega))
    refine ⟨rfl, rfl, ⟨st, hA', hst₁, hval₁, hdig₁⟩,
      ⟨Mem.unchangedOn_mono hu (fun b o hnot _ hfp => hnot (hWle b o hfp))⟩,
      fun b o k pp _ hpp => hpk' b o k pp trivial hpp⟩
  · exact ⟨rfl, (fun _ _ => False), hL, (fun _ _ h => h.elim),
      writableAt_loc hL hW0 (fun x _ _ h => h), hL.pk_entry, hblk⟩

end CDKara
end Pilot
end CsemDirect
end SafeCompCert
