import SafeCompCert.CsemDirect.Pilot.CDKaraSpec
import SafeCompCert.CsemDirect.Pilot.CDKaraMath
import SafeCompCert.CsemDirect.Pilot.CDKaraAdd
import SafeCompCert.CsemDirect.Pilot.CDKaraSub
import SafeCompCert.CsemDirect.Pilot.CDKaraShift
import SafeCompCert.CsemDirect.Pilot.CDKaraSchool
import SafeCompCert.CsemDirect.WP.ArrayExtra
import SafeCompCert.CsemDirect.WP.Tactics
import SafeCompCert.CsemDirect.WP.LocalMem

namespace SafeCompCert
namespace CsemDirect
namespace Pilot
namespace CDKara

open CompCert SafeCompCert.Testing.CDKaratsubaSrc
open WP

open SafeCompCert.Testing.CDBigNumSpec (val Digits)

namespace CDKaraKaraAux

@[simp] theorem val_nil (B : Int) : val B [] = 0 := rfl

@[simp] theorem val_cons (B x : Int) (xs : List Int) :
    val B (x :: xs) = x + B * val B xs := rfl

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
  | nil => simp [val]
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

theorem digits_take {B : Int} {l : List Int} (hl : Digits B l) (i : Nat) :
    Digits B (l.take i) :=
  fun x hx => hl x (List.take_subset i l hx)

theorem digits_drop {B : Int} {l : List Int} (hl : Digits B l) (i : Nat) :
    Digits B (l.drop i) :=
  fun x hx => hl x (List.drop_subset i l hx)

theorem length_take_of_le {l : List Int} {i : Nat} (hi : i ≤ l.length) :
    (l.take i).length = i := by
  rw [List.length_take]; omega

theorem val_take_add {B : Int} {l : List Int} {i : Nat} (hi : i ≤ l.length) :
    val B l = val B (l.take i) + B ^ i * val B (l.drop i) := by
  have h := val_append B (l.take i) (l.drop i)
  rwa [List.take_append_drop, length_take_of_le hi] at h

theorem val_take_lt {B : Int} (hB : 1 ≤ B) {xl : List Int} (hl : Digits B xl)
    {h : Nat} (hh : h ≤ xl.length) : val B (xl.take h) < B ^ h := by
  have := val_lt hB (digits_take hl h)
  rwa [length_take_of_le hh] at this

theorem val_drop_lt {B : Int} (hB : 1 ≤ B) {xl : List Int} (hl : Digits B xl)
    (h : Nat) : val B (xl.drop h) < B ^ (xl.length - h) := by
  have := val_lt hB (digits_drop hl h)
  rwa [List.length_drop] at this

theorem needK_eq {m : Nat} (hm : 4 ≤ m) :
    needK m = max (max (needK (m / 2)) (needK (m - m / 2)))
      (4 * (m - m / 2) + 4 + needK (m - m / 2 + 1)) :=
  CDKaraMath.needK_eq hm

theorem needK_le_h {m : Nat} (hm : 4 ≤ m) : needK (m / 2) ≤ needK m :=
  CDKaraMath.needK_div2_le hm

theorem needK_le_hi {m : Nat} (hm : 4 ≤ m) : needK (m - m / 2) ≤ needK m :=
  CDKaraMath.needK_hi_le hm

theorem needK_hi1_le {m : Nat} (hm : 4 ≤ m) :
    4 * (m - m / 2) + 4 + needK (m - m / 2 + 1) ≤ needK m :=
  CDKaraMath.needK_hi1_le hm

theorem needK_le_small : ∀ m : Nat, m < 4 → needK m = 0 :=
  fun _ h => CDKaraMath.needK_eq_of_lt h

theorem needK_le : ∀ m : Nat, needK m ≤ 8 * m :=
  CDKaraMath.needK_le

theorem unsigned_add (o : Ptrofs) {k : Int} (h0 : 0 ≤ k)
    (hb : Ptrofs.unsigned o + 4 * k < Ptrofs.maxUnsigned + 1) :
    Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr (4 * k))) =
      Ptrofs.unsigned o + 4 * k := by
  have hmax : Ptrofs.maxUnsigned + 1 = 18446744073709551616 := by decide
  exact unsigned_add_small o (by omega) (by rw [hmax] at hb; exact hb)

theorem unsigned_add_end (o : Ptrofs) {d : Int} (h0 : 0 ≤ d)
    (hb : Ptrofs.unsigned o + d ≤ Ptrofs.maxUnsigned + 1) :
    Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr d)) = Ptrofs.unsigned o + d ∨
    (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr d)) = 0 ∧
      Ptrofs.unsigned o + d = Ptrofs.maxUnsigned + 1) := by
  have hmax : Ptrofs.maxUnsigned + 1 = 18446744073709551616 := by decide
  rcases (by omega : Ptrofs.unsigned o + d < 18446744073709551616 ∨
      Ptrofs.unsigned o + d ≥ 18446744073709551616) with hlt | hge
  · exact .inl (unsigned_add_small o h0 hlt)
  · right
    have hsum : Ptrofs.unsigned o + d = Ptrofs.maxUnsigned + 1 := by
      rw [hmax] at hb ⊢; omega
    refine ⟨?_, hsum⟩
    simp only [Ptrofs.unsigned, Wrd.unsigned, Ptrofs.add, Wrd.add, Ptrofs.repr,
      Wrd.repr] at hsum ⊢
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofInt]
    have hd : (d % ↑(2 ^ 64 : Nat)).toNat = d.toNat % 2 ^ 64 := by
      rw [Int.toNat_emod h0 (Int.natCast_nonneg _)]
      simp
    rw [hd, Nat.add_mod_mod]
    have h3 : BitVec.toNat o + d.toNat = 18446744073709551616 := by omega
    rw [h3]
    decide

theorem unsigned_nonneg (o : Ptrofs) : 0 ≤ Ptrofs.unsigned o :=
  Int.ofNat_nonneg _

theorem unsigned_le (o : Ptrofs) : Ptrofs.unsigned o ≤ Ptrofs.maxUnsigned := by
  have h := o.isLt
  have hmax : Ptrofs.maxUnsigned + 1 = 18446744073709551616 := by decide
  have e : Ptrofs.unsigned o = (o.toNat : Int) := rfl
  omega

theorem shift_eq_repr (o : Ptrofs) {k : Int} (h0 : 0 ≤ k) (h1 : k ≤ 2147483647) :
    Ptrofs.add o (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.ofInts (Wrd.repr 32 k))) =
      Ptrofs.add o (Ptrofs.repr (4 * k)) := by
  congr 1
  rw [ofInts_repr ⟨by omega, by omega⟩]
  exact mul_repr 4 k

theorem ptr_shift {ce : CompositeEnv} {ty : CType} (hsz : sizeof ce ty = 4)
    (o : Ptrofs) {k : Int} (h0 : 0 ≤ k) (h1 : k ≤ 2147483647) :
    Ptrofs.add o (Ptrofs.mul (Ptrofs.repr (sizeof ce ty))
      (ptrofsOfInt .Signed (Wrd.repr 32 k))) =
      Ptrofs.add o (Ptrofs.repr (4 * k)) := by
  rw [hsz]
  exact shift_eq_repr o h0 h1

theorem arrayRO_split {m : Mem} {b : Block} {o : Int} {l : List Int}
    (h : ArrayRO m b o l) {k : Nat} (hk : k ≤ l.length) :
    ArrayRO m b o (l.take k) ∧ ArrayRO m b (o + 4 * (k : Int)) (l.drop k) := by
  refine ⟨?_, ?_⟩
  · refine ⟨fun x hx => h.ints x (List.mem_of_mem_take hx), fun i hi => ?_⟩
    have hi' : i < l.length := by
      rw [List.length_take] at hi; omega
    rw [List.getElem_take]
    exact h.load i hi'
  · refine ⟨fun x hx => h.ints x (List.mem_of_mem_drop hx), fun i hi => ?_⟩
    have hlen : (l.drop k).length = l.length - k := List.length_drop
    have hi' : k + i < l.length := by omega
    rw [List.getElem_drop]
    have e := h.load (k + i) hi'
    rwa [show o + 4 * ((k + i : Nat) : Int) =
      o + 4 * (k : Int) + 4 * (i : Int) by omega] at e

theorem writableAt_sub {m : Mem} {b : Block} {o : Int} {N : Nat}
    (h : WritableAt m b o N) {k n : Nat} (hk : k + n ≤ N) :
    WritableAt m b (o + 4 * (k : Int)) n := by
  intro i hi
  have e := h (k + i) (by omega)
  rwa [show o + 4 * ((k + i : Nat) : Int) =
    o + 4 * (k : Int) + 4 * (i : Int) by omega] at e

theorem arrayAt_join {m : Mem} {b : Block} {o : Int}
    {l₁ l₂ : List Int} (h₁ : ArrayAt m b o l₁)
    (h₂ : ArrayAt m b (o + 4 * (l₁.length : Int)) l₂) :
    ArrayAt m b o (l₁ ++ l₂) := by
  have hRO : ArrayRO m b o (l₁ ++ l₂) := by
    refine ⟨fun x hx => ?_, fun i hi => ?_⟩
    · rcases List.mem_append.1 hx with hx | hx
      · exact h₁.ints x hx
      · exact h₂.ints x hx
    · rw [List.length_append] at hi
      by_cases hil : i < l₁.length
      · rw [List.getElem_append_left hil]; exact h₁.load i hil
      · rw [List.getElem_append_right (by omega : l₁.length ≤ i)]
        have hi₂ : i - l₁.length < l₂.length := by omega
        have e := h₂.load (i - l₁.length) hi₂
        rwa [show o + 4 * (l₁.length : Int) + 4 * ((i - l₁.length : Nat) : Int) =
          o + 4 * (i : Int) by
            have hcast : ((i - l₁.length : Nat) : Int) =
                (i : Int) - (l₁.length : Int) := Int.ofNat_sub (by omega)
            rw [hcast]; omega] at e
  refine ⟨hRO.ints, hRO.load, fun i hi => ?_⟩
  rw [List.length_append] at hi
  by_cases hil : i < l₁.length
  · exact h₁.writable i hil
  · have hi₂ : i - l₁.length < l₂.length := by omega
    have e := h₂.writable (i - l₁.length) hi₂
    rwa [show o + 4 * (l₁.length : Int) + 4 * ((i - l₁.length : Nat) : Int) =
      o + 4 * (i : Int) by
        have hcast : ((i - l₁.length : Nat) : Int) =
            (i : Int) - (l₁.length : Int) := Int.ofNat_sub (by omega)
        rw [hcast]; omega] at e

theorem arrayAt_split {m : Mem} {b : Block} {o : Int} {l : List Int}
    (h : ArrayAt m b o l) {k : Nat} (hk : k ≤ l.length) :
    ArrayAt m b o (l.take k) ∧ ArrayAt m b (o + 4 * (k : Int)) (l.drop k) := by
  obtain ⟨h₁, h₂⟩ := arrayRO_split h.toRO hk
  refine ⟨?_, ?_⟩
  · refine ⟨h₁.ints, h₁.load, fun i hi => ?_⟩
    have hi' : i < l.length := by
      rw [List.length_take] at hi; omega
    exact h.writable i hi'
  · refine ⟨h₂.ints, h₂.load, fun i hi => ?_⟩
    have hlen : (l.drop k).length = l.length - k := List.length_drop
    have hi' : k + i < l.length := by omega
    have e := h.writable (k + i) hi'
    rwa [show o + 4 * ((k + i : Nat) : Int) =
      o + 4 * (k : Int) + 4 * (i : Int) by omega] at e

theorem arrayRO_unchanged' {m m' : Mem} {b : Block} {o : Int} {l : List Int}
    {P : Mem.LocPred} (h : ArrayRO m b o l) (hu : Mem.UnchangedOn P m m')
    (hv : 0 < l.length → Mem.validBlock m b = true)
    (hP : ∀ x, o ≤ x → x < o + 4 * (l.length : Int) → P b x) :
    ArrayRO m' b o l := by
  cases l with
  | nil => exact ⟨fun _ hh => (nomatch hh), fun _ hh => (nomatch hh)⟩
  | cons x l => exact arrayRO_unchanged h hu (hv (by simp)) hP

theorem disjK_symm {b₁ : Block} {o₁ : Int} {n₁ : Nat}
    {b₂ : Block} {o₂ : Int} {n₂ : Nat}
    (hd : DisjK b₁ o₁ n₁ b₂ o₂ n₂) : DisjK b₂ o₂ n₂ b₁ o₁ n₁ := by
  rcases hd with h | h | h
  · exact Or.inl (Ne.symm h)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem disjK_notIn {b₁ : Block} {o₁ : Int} {n₁ : Nat}
    {b₂ : Block} {o₂ : Int} {n₂ : Nat} (hd : DisjK b₁ o₁ n₁ b₂ o₂ n₂)
    {x : Int} (hx1 : o₂ ≤ x) (hx2 : x < o₂ + 4 * (n₂ : Int)) :
    ¬ locRange b₁ o₁ (o₁ + 4 * (n₁ : Int)) b₂ x := by
  rintro ⟨hb, h1lo, h1hi⟩
  rcases hd with hne | hle | hle
  · exact hne hb.symm
  · omega
  · omega

end CDKaraKaraAux

open CDKaraKaraAux

theorem kara_entryVals (xb yb rb wb : Block) (xo yo ro wo : Ptrofs)
    (m : Nat) (base : Int) :
    entryVals fn_kara [.Vptr xb xo, .Vptr yb yo, .Vptr rb ro,
        .Vint (Wrd.repr 32 (m : Int)), .Vptr wb wo, .Vint (Wrd.repr 32 base)] =
      [some (.Vptr xb xo), some (.Vptr yb yo), some (.Vptr rb ro),
        some (.Vint (Wrd.repr 32 (m : Int))), some (.Vptr wb wo),
        some (.Vint (Wrd.repr 32 base)), none, none, none, none, none, none] := rfl

theorem karatsuba_entryVals (ab bb cb wb : Block) (ao bo co wo : Ptrofs)
    (n : Nat) (base : Int) :
    entryVals fn_karatsuba [.Vptr ab ao, .Vptr bb bo,
        .Vint (Wrd.repr 32 (n : Int)), .Vptr cb co, .Vptr wb wo,
        .Vint (Wrd.repr 32 base)] =
      [some (.Vptr ab ao), some (.Vptr bb bo), some (.Vint (Wrd.repr 32 (n : Int))),
        some (.Vptr cb co), some (.Vptr wb wo), some (.Vint (Wrd.repr 32 base))] := rfl

set_option maxHeartbeats 16000000 in

theorem kara_body_lib (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true)
    (h_add : AnyClient.LibCallee p "add_num" fdC_add_num)
    (h_sub : AnyClient.LibCallee p "sub_num" fdC_sub_num)
    (h_shift : AnyClient.LibCallee p "add_shifted" fdC_add_shifted)
    (h_school : AnyClient.LibCallee p "schoolbook" fdC_schoolbook)
    (h_kara : AnyClient.LibCallee p "kara" fdC_kara) :
    ∀ m args x, karaSpecI.Pre m args x → WP.Flat (globalenvC p) fdC_kara m args →
      (∃ t' s', Cstrategy.Step S (globalenvC p)
        (.Callstate fdC_kara args .Kstop m) t' s') ∧
      ∀ t' s', Cstrategy.Step S (globalenvC p)
        (.Callstate fdC_kara args .Kstop m) t' s' →
        ∀ n, WP.Wp (kctx S p hS hp) (karaSpecI.Post x args m) n t' s' := by
  obtain ⟨bad, had, hfunad⟩ := h_add
  obtain ⟨bsb, hsb, hfunsb⟩ := h_sub
  obtain ⟨bsh, hsh, hfunsh⟩ := h_shift
  obtain ⟨bsc, hsc, hfunsc⟩ := h_school
  obtain ⟨bka, hka, hfunka⟩ := h_kara
  have hfunAdd : Genv.findFunct (globalenvC p).genvGenv (.Vptr bad Ptrofs.zero) =
      some fdC_add_num := AnyClient.findFunct_of_ptr hfunad
  have hfunSub : Genv.findFunct (globalenvC p).genvGenv (.Vptr bsb Ptrofs.zero) =
      some fdC_sub_num := AnyClient.findFunct_of_ptr hfunsb
  have hfunShift : Genv.findFunct (globalenvC p).genvGenv (.Vptr bsh Ptrofs.zero) =
      some fdC_add_shifted := AnyClient.findFunct_of_ptr hfunsh
  have hfunSchool : Genv.findFunct (globalenvC p).genvGenv (.Vptr bsc Ptrofs.zero) =
      some fdC_schoolbook := AnyClient.findFunct_of_ptr hfunsc
  have hfunKara : Genv.findFunct (globalenvC p).genvGenv (.Vptr bka Ptrofs.zero) =
      some fdC_kara := AnyClient.findFunct_of_ptr hfunka
  have hsymAdd : Genv.findSymbol (globalenvC p).genvGenv 5942489437002 = some bad := by
    have e : NameIdent.ofString "add_num" = 5942489437002 := by decide
    rw [← e]; exact had
  have hsymSub : Genv.findSymbol (globalenvC p).genvGenv 5942489429916 = some bsb := by
    have e : NameIdent.ofString "sub_num" = 5942489429916 := by decide
    rw [← e]; exact hsb
  have hsymShift : Genv.findSymbol (globalenvC p).genvGenv 89035387434572501834 = some bsh := by
    have e : NameIdent.ofString "add_shifted" = 89035387434572501834 := by decide
    rw [← e]; exact hsh
  have hsymSchool : Genv.findSymbol (globalenvC p).genvGenv 1520071206225646364 = some bsc := by
    have e : NameIdent.ofString "schoolbook" = 1520071206225646364 := by decide
    rw [← e]; exact hsc
  have hsymKara : Genv.findSymbol (globalenvC p).genvGenv 19509908 = some bka := by
    have e : NameIdent.ofString "kara" = 19509908 := by decide
    rw [← e]; exact hka
  intro m args x hpre hflat
  obtain ⟨hargs, hxlen, hylen, hneed, hX, hY, hRw, hWw, hnx, hny, hnr, hnw,
    hdRX, hdRY, hdWX, hdWY, hdRW, hlint, hB2, hBtop, hDX, hDY⟩ := hpre
  subst hargs
  unfold fdC_kara
  refine AnyClient.table_entry_loc_client (c := kctx S p hS hp)
    (f := fn_kara) (ce₀ := PTree.empty) entry0_kara frame0_kara
    (agree_kara _) rfl hflat.1 ?_
  intro e m₂ hL₀ n
  rw [kara_entryVals] at hL₀
  have hwf0 : Mem.Wf m := hL₀.wf₀
  have hX2 : ArrayRO m₂ x.xb (Ptrofs.unsigned x.xo) x.xl :=
    arrayRO_loc hL₀ hX (fun _ _ _ h => h)
  have hY2 : ArrayRO m₂ x.yb (Ptrofs.unsigned x.yo) x.yl :=
    arrayRO_loc hL₀ hY (fun _ _ _ h => h)
  have hR2 : WritableAt m₂ x.rb (Ptrofs.unsigned x.ro) (2 * x.m) :=
    writableAt_loc hL₀ hRw (fun _ _ _ h => h)
  have hpk0 : PermsGe (fun _ _ => True) m m₂ := hL₀.pk_entry
  have hrltC : ∀ y : Int, Ptrofs.unsigned x.ro ≤ y →
      y < Ptrofs.unsigned x.ro + 4 * (2 * x.m : Nat) → x.rb < m.nextblock := by
    intro y h1 h2
    by_cases hm0 : 2 * x.m = 0
    · have e0 : ((2 * x.m : Nat) : Int) = 0 := by exact_mod_cast hm0
      omega
    · exact WritableAt.lt_next hwf0 hRw (by omega)
  csp_steps
  csp_simple
  csp_int
  csp_steps
  case h1 =>
    intro hb
    have hm4 : x.m < 4 := by
      simp only [decide_eq_true_eq] at hb
      omega
    csp_steps
    csp_call_N (fun n hE => hE KIx.schoolbook)
    refine ⟨⟨x.xb, x.xo, x.xl, x.yb, x.yo, x.yl, x.rb, x.ro, x.base⟩, ?_, ?_⟩
    · refine ⟨by rw [hxlen], by rw [hxlen, hylen], hX2, hY2, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        hB2, hBtop, hDX, hDY⟩
      · rw [hxlen]; exact hR2
      · rw [hxlen]; exact hnx
      · rw [hylen]; exact hny
      · rw [hxlen]; exact hnr
      · rw [hxlen]; exact hdRX
      · rw [hxlen, hylen]; exact hdRY
      · rw [hxlen]; omega
    · rintro t₁ v m₃ ⟨rfl, rfl, ⟨rl, hrA, hrlen, hrval, hrDig⟩, ⟨hmod⟩, hpk⟩ _
      dsimp only at *
      have hframe : ∀ i, i < (decls fn_kara).length → ∀ o',
          ¬ locRange x.rb (Ptrofs.unsigned x.ro)
            (Ptrofs.unsigned x.ro + 4 * (2 * x.xl.length)) (m.nextblock + i) o' := by
        intro i _ o' hf
        rw [hxlen] at hf
        have hlt := hrltC o' hf.2.1 hf.2.2
        exact absurd hf.1 (by bomega)
      have hL3 := (loc_modifies hL₀ hmod hframe).mono
        (W' := fun b z =>
          locRange x.rb (Ptrofs.unsigned x.ro)
              (Ptrofs.unsigned x.ro + 4 * (2 * x.m)) b z ∨
            locRange x.wb (Ptrofs.unsigned x.wo)
              (Ptrofs.unsigned x.wo + 4 * x.wlen) b z)
        (fun b o hbo => by
          rcases hbo with h | h
          · cases h
          · rw [hxlen] at h; exact .inl h)
      have hpk3 : PermsGe (fun _ _ => True) m m₃ := hL₀.pk_call hpk0 hmod hpk
      clear hL₀
      csp_steps
      apply wp_skip_ret_loc hL3
      intro m' hu hu'
      have hpk' : PermsGe (fun _ _ => True) m m' := hL3.pk_ret hpk3 hu'
      have hrA' : ArrayAt m' x.rb (Ptrofs.unsigned x.ro) rl := by
        refine arrayAt_unchanged' hrA hu' ?_ (fun y h1 h2 => ?_)
        · intro h0
          have hlt : x.rb < m.nextblock := hrltC _ (Int.le_refl _) (by
            have e1 : ((2 * x.m : Nat) : Int) = (rl.length : Int) := by
              rw [hrlen, hxlen]
            omega)
          have hge := hL3.next
          simp only [Mem.validBlock, decide_eq_true_eq]
          bomega
        · have e1 : ((rl.length : Nat) : Int) = ((2 * x.m : Nat) : Int) := by
            rw [hrlen, hxlen]
          exact hrltC y h1 (by omega)
      refine ⟨rfl, rfl, ⟨rl, hrA', ?_, hrval, hrDig⟩, ⟨hu⟩, ?_⟩
      · rw [hrlen, hxlen]
      · intro b o k q _ hq; exact hpk' b o k q trivial hq
  case h2 =>
    intro hb
    have hm4 : 4 ≤ x.m := by
      simp only [decide_eq_false_iff_not] at hb
      omega
    have hInt : IsInt x.base := ⟨by omega, by omega⟩
    have hrlt : x.rb < m.nextblock := WritableAt.lt_next hwf0 hRw (by omega)
    have hvX : ∀ {mm : Mem}, m.nextblock ≤ mm.nextblock → Mem.validBlock mm x.xb = true := by
      intro mm hge
      have hlt := ArrayRO.lt_next hwf0 hX (by rw [hxlen]; omega)
      simp only [Mem.validBlock, decide_eq_true_eq]; bomega
    have hvY : ∀ {mm : Mem}, m.nextblock ≤ mm.nextblock → Mem.validBlock mm x.yb = true := by
      intro mm hge
      have hlt := ArrayRO.lt_next hwf0 hY (by rw [hylen]; omega)
      simp only [Mem.validBlock, decide_eq_true_eq]; bomega
    have hvR : ∀ {mm : Mem}, m.nextblock ≤ mm.nextblock → Mem.validBlock mm x.rb = true := by
      intro mm hge
      simp only [Mem.validBlock, decide_eq_true_eq]; bomega
    have hvW : ∀ {mm : Mem}, m.nextblock ≤ mm.nextblock → Mem.validBlock mm x.wb = true := by
      intro mm hge
      have hlt : x.wb < m.nextblock := by
        have e := needK_hi1_le hm4
        exact WritableAt.lt_next hwf0 hWw (by omega)
      simp only [Mem.validBlock, decide_eq_true_eq]; bomega
    have hdiv : ((x.m : Int) / 2) = ((x.m / 2 : Nat) : Int) := by omega
    have hdivsem : semBinaryOperation (kctx S p hS hp).ge.genvCenv .Odiv
        (.Vint (Wrd.repr 32 ((x.m : Int)))) (.Tint .I32 .Signed noattr)
        (.Vint (Wrd.repr 32 (2 : Int))) (.Tint .I32 .Signed noattr) m₂ =
        some (.Vint (Wrd.divs (Wrd.repr 32 ((x.m : Int))) (Wrd.repr 32 (2 : Int)))) :=
      semDiv_int_pos _ (by omega) (by omega)
    csp_steps
    csp_set
    csp_int
    intro m₃ hL₃
    clear hL₀
    rw [show ((x.m : Int)).tdiv 2 = (x.m : Int) / 2 from
      Int.tdiv_eq_ediv_of_nonneg (by omega), hdiv] at hL₃
    generalize hh : x.m / 2 = h
    have hsub : ((x.m : Int) - (h : Int)) = ((x.m - h : Nat) : Int) :=
      (Int.ofNat_sub (show h ≤ x.m by omega)).symm
    csp_steps
    csp_set
    csp_int
    intro m₄ hL₄
    clear hL₃
    rw [hh, hsub] at hL₄
    generalize hhi : x.m - h = hi
    have hsum : h + hi = x.m := by omega
    have hh2 : 2 ≤ h := by omega
    have hhi2 : 2 ≤ hi := by omega
    have hle : h ≤ hi := by omega
    have hhi1m : hi + 1 ≤ x.m := by omega
    have hneedH : needK h ≤ x.wlen := by
      have e := needK_le_h hm4; rw [hh] at e; omega
    have hneedHi : needK hi ≤ x.wlen := by
      have e := needK_le_hi hm4; rw [hh, hhi] at e; omega
    have hwlen4 : 4 * hi + 4 ≤ x.wlen := by
      have e := needK_hi1_le hm4; rw [hh, hhi] at e; omega
    have hneedHi1 : needK (hi + 1) ≤ x.wlen - (4 * hi + 4) := by
      have e := needK_hi1_le hm4; rw [hh, hhi] at e; omega
    have hx0len : (x.xl.take h).length = h := length_take_of_le (by rw [hxlen]; omega)
    have hx1len : (x.xl.drop h).length = hi := by rw [List.length_drop, hxlen]; omega
    have hy0len : (x.yl.take h).length = h := length_take_of_le (by rw [hylen]; omega)
    have hy1len : (x.yl.drop h).length = hi := by rw [List.length_drop, hylen]; omega
    have hDX0 : Digits x.base (x.xl.take h) := digits_take hDX h
    have hDX1 : Digits x.base (x.xl.drop h) := digits_drop hDX h
    have hDY0 : Digits x.base (x.yl.take h) := digits_take hDY h
    have hDY1 : Digits x.base (x.yl.drop h) := digits_drop hDY h
    have hsplitX : val x.base x.xl =
        val x.base (x.xl.take h) + x.base ^ h * val x.base (x.xl.drop h) :=
      val_take_add (by rw [hxlen]; omega)
    have hsplitY : val x.base x.yl =
        val x.base (x.yl.take h) + x.base ^ h * val x.base (x.yl.drop h) :=
      val_take_add (by rw [hylen]; omega)
    csp_steps
    csp_set
    intro m₅ hL₅
    clear hL₄
    have hptrSy : Ptrofs.add x.wo
        (Ptrofs.repr (sizeof (kctx S p hS hp).ge.genvCenv T7 * (↑(x.m - h) + 1))) =
        Ptrofs.add x.wo (Ptrofs.repr (4 * ((hi : Int) + 1))) := by
      rw [show sizeof (kctx S p hS hp).ge.genvCenv T7 = 4 from rfl, hhi]
    csp_steps
    csp_set
    csp_int
    intro m₆ hL₆
    clear hL₅
    rw [hptrSy] at hL₆
    generalize hoSy : Ptrofs.add x.wo (Ptrofs.repr (4 * ((hi : Int) + 1))) = oSy
    have hptrZ1 : Ptrofs.add x.wo
        (Ptrofs.repr (sizeof (kctx S p hS hp).ge.genvCenv T7 * (2 * ↑(x.m - h) + 2))) =
        Ptrofs.add x.wo (Ptrofs.repr (4 * (2 * (hi : Int) + 2))) := by
      rw [show sizeof (kctx S p hS hp).ge.genvCenv T7 = 4 from rfl, hhi]
    csp_steps
    csp_set
    csp_int
    intro m₇ hL₇
    clear hL₆
    rw [hptrZ1] at hL₇
    generalize hoZ1 : Ptrofs.add x.wo (Ptrofs.repr (4 * (2 * (hi : Int) + 2))) = oZ1
    have hptrW2 : Ptrofs.add x.wo
        (Ptrofs.repr (sizeof (kctx S p hS hp).ge.genvCenv T7 * (4 * ↑(x.m - h) + 4))) =
        Ptrofs.add x.wo (Ptrofs.repr (4 * (4 * (hi : Int) + 4))) := by
      rw [show sizeof (kctx S p hS hp).ge.genvCenv T7 = 4 from rfl, hhi]
    csp_steps
    csp_set
    csp_int
    intro m₈ hL₈
    clear hL₇
    rw [hptrW2] at hL₈
    generalize hoW2 : Ptrofs.add x.wo (Ptrofs.repr (4 * (4 * (hi : Int) + 4))) = oW2
    generalize hoXh : Ptrofs.add x.xo (Ptrofs.repr (4 * (h : Int))) = oXh
    generalize hoYh : Ptrofs.add x.yo (Ptrofs.repr (4 * (h : Int))) = oYh
    generalize hoR2h : Ptrofs.add x.ro (Ptrofs.repr (4 * (2 * (h : Int)))) = oR2h
    have hptrXh : Ptrofs.add x.xo
        (Ptrofs.mul (Ptrofs.repr (sizeof (kctx S p hS hp).ge.genvCenv T7))
          (ptrofsOfInt .Signed (Wrd.repr 32 (h : Int)))) = oXh :=
      hoXh ▸ ptr_shift (by rfl) x.xo (by omega) (by omega)
    have hptrYh : Ptrofs.add x.yo
        (Ptrofs.mul (Ptrofs.repr (sizeof (kctx S p hS hp).ge.genvCenv T7))
          (ptrofsOfInt .Signed (Wrd.repr 32 (h : Int)))) = oYh :=
      hoYh ▸ ptr_shift (by rfl) x.yo (by omega) (by omega)
    have hptrR2h : Ptrofs.add x.ro
        (Ptrofs.mul (Ptrofs.repr (sizeof (kctx S p hS hp).ge.genvCenv T7))
          (ptrofsOfInt .Signed (Wrd.repr 32 (2 * (h : Int))))) = oR2h :=
      hoR2h ▸ ptr_shift (by rfl) x.ro (by omega) (by omega)
    have huXh : Ptrofs.unsigned oXh = Ptrofs.unsigned x.xo + 4 * (h : Int) :=
      hoXh ▸ unsigned_add x.xo (k := (h : Int)) (by omega) (by omega)
    have huYh : Ptrofs.unsigned oYh = Ptrofs.unsigned x.yo + 4 * (h : Int) :=
      hoYh ▸ unsigned_add x.yo (k := (h : Int)) (by omega) (by omega)
    have huR2h : Ptrofs.unsigned oR2h = Ptrofs.unsigned x.ro + 4 * (2 * (h : Int)) :=
      hoR2h ▸ unsigned_add x.ro (k := 2 * (h : Int)) (by omega) (by omega)
    have huSy : Ptrofs.unsigned oSy = Ptrofs.unsigned x.wo + 4 * ((hi : Int) + 1) :=
      hoSy ▸ unsigned_add x.wo (k := (hi : Int) + 1) (by omega) (by omega)
    have huZ1 : Ptrofs.unsigned oZ1 = Ptrofs.unsigned x.wo + 4 * (2 * (hi : Int) + 2) :=
      hoZ1 ▸ unsigned_add x.wo (k := 2 * (hi : Int) + 2) (by omega) (by omega)
    have hW2cases : Ptrofs.unsigned oW2 =
          Ptrofs.unsigned x.wo + 4 * (4 * (hi : Int) + 4) ∨
        (Ptrofs.unsigned oW2 = 0 ∧
          Ptrofs.unsigned x.wo + 4 * (4 * (hi : Int) + 4) = Ptrofs.maxUnsigned + 1) :=
      hoW2 ▸ unsigned_add_end x.wo (d := 4 * (4 * (hi : Int) + 4)) (by omega) (by omega)
    have hn0 : Ptrofs.unsigned oW2 = 0 → x.wlen - (4 * hi + 4) = 0 := by
      intro hz
      rcases hW2cases with h1 | ⟨h1, h2⟩
      · have hnn := unsigned_nonneg x.wo
        omega
      · omega
    have hX8 : ArrayRO m₈ x.xb (Ptrofs.unsigned x.xo) x.xl :=
      arrayRO_loc hL₈ hX (fun _ _ _ h => h)
    have hY8 : ArrayRO m₈ x.yb (Ptrofs.unsigned x.yo) x.yl :=
      arrayRO_loc hL₈ hY (fun _ _ _ h => h)
    have hR8 : WritableAt m₈ x.rb (Ptrofs.unsigned x.ro) (2 * x.m) :=
      writableAt_loc hL₈ hRw (fun _ _ _ h => h)
    have hW8 : WritableAt m₈ x.wb (Ptrofs.unsigned x.wo) x.wlen :=
      writableAt_loc hL₈ hWw (fun _ _ _ h => h)
    have hpk8 : PermsGe (fun _ _ => True) m m₈ := hL₈.pk_entry
    have hge8 : m.nextblock ≤ m₈.nextblock := by have := hL₈.next; bomega
    obtain ⟨hX8t, hX8d⟩ := arrayRO_split (k := h) hX8 (by rw [hxlen]; omega)
    obtain ⟨hY8t, hY8d⟩ := arrayRO_split (k := h) hY8 (by rw [hylen]; omega)
    have hX8d' : ArrayRO m₈ x.xb (Ptrofs.unsigned oXh) (x.xl.drop h) := by
      rw [huXh]; exact hX8d
    have hY8d' : ArrayRO m₈ x.yb (Ptrofs.unsigned oYh) (x.yl.drop h) := by
      rw [huYh]; exact hY8d
    have hR8lo : WritableAt m₈ x.rb (Ptrofs.unsigned x.ro) (2 * h) := by
      have e := writableAt_sub hR8 (k := 0) (n := 2 * h) (by omega)
      simpa using e
    have hR8hi : WritableAt m₈ x.rb (Ptrofs.unsigned oR2h) (2 * hi) := by
      rw [huR2h]
      have e := writableAt_sub hR8 (k := 2 * h) (n := 2 * hi) (by omega)
      push_cast at e
      exact e
    csp_steps
    csp_call_N (fun n hE => hE KIx.kara)
    refine ⟨⟨x.xb, x.xo, x.xl.take h, x.yb, x.yo, x.yl.take h, x.rb, x.ro, h,
        x.wb, x.wo, x.wlen, x.base⟩, ?_, ?_⟩
    · refine ⟨rfl, hx0len, hy0len, hneedH, hX8t, hY8t, hR8lo, hW8, by dsimp only; omega, by dsimp only; omega,
        by dsimp only; omega, hnw, ?_, ?_, ?_, ?_, ?_, by dsimp only; omega, hB2, hBtop, hDX0, hDY0⟩
      · dsimp only; rcases hdRX with hd | hd | hd
        · exact .inl hd
        · exact .inr (.inl (by omega))
        · exact .inr (.inr (by omega))
      · dsimp only; rcases hdRY with hd | hd | hd
        · exact .inl hd
        · exact .inr (.inl (by omega))
        · exact .inr (.inr (by omega))
      · dsimp only; rcases hdWX with hd | hd | hd
        · exact .inl hd
        · exact .inr (.inl (by omega))
        · exact .inr (.inr (by omega))
      · dsimp only; rcases hdWY with hd | hd | hd
        · exact .inl hd
        · exact .inr (.inl (by omega))
        · exact .inr (.inr (by omega))
      · dsimp only; rcases hdRW with hd | hd | hd
        · exact .inl hd
        · exact .inr (.inl (by omega))
        · exact .inr (.inr (by omega))
    · rintro t₁ v m₉ ⟨rfl, rfl, ⟨z0l, hz0A, hz0len, hz0val, hz0Dig⟩, ⟨hmoda⟩, hpka⟩ _
      dsimp only at *
      have hframea : ∀ i, i < (decls fn_kara).length → ∀ o',
          ¬ (locRange x.rb (Ptrofs.unsigned x.ro)
              (Ptrofs.unsigned x.ro + 4 * (2 * h)) (m.nextblock + i) o' ∨
            locRange x.wb (Ptrofs.unsigned x.wo)
              (Ptrofs.unsigned x.wo + 4 * x.wlen) (m.nextblock + i) o') := by
        intro i _ o' hf
        have hwlt : x.wb < m.nextblock :=
          WritableAt.lt_next hwf0 hWw (by omega)
        rcases hf with ⟨hf, -, -⟩ | ⟨hf, -, -⟩ <;> bomega
      have hL9 := (loc_modifies hL₈ hmoda hframea).mono
        (W' := fun b z =>
          locRange x.rb (Ptrofs.unsigned x.ro)
              (Ptrofs.unsigned x.ro + 4 * (2 * x.m)) b z ∨
            locRange x.wb (Ptrofs.unsigned x.wo)
              (Ptrofs.unsigned x.wo + 4 * x.wlen) b z)
        (fun b o hbo => by
          rcases hbo with hbo | hbo
          · cases hbo
          · rcases hbo with hbo | hbo
            · exact .inl ⟨hbo.1, hbo.2.1, by have hb3 := hbo.2.2; (try dsimp only at hb3); omega⟩
            · exact .inr hbo)
      have hpk9 : PermsGe (fun _ _ => True) m m₉ := hL₈.pk_call hpk8 hmoda hpka
      have hge9 : m.nextblock ≤ m₉.nextblock :=
        Nat.le_trans (by have := hL₈.next; omega) hmoda.nextblock
      clear hL₈
      have hX9 : ArrayRO m₉ x.xb (Ptrofs.unsigned x.xo) x.xl := by
        refine arrayRO_unchanged' hX8 hmoda (fun _ => hvX hge8)
          (fun y h1 h2 hf => ?_)
        rcases hf with hf | hf
        · have hd : DisjK x.rb (Ptrofs.unsigned x.ro) (2 * h)
              x.xb (Ptrofs.unsigned x.xo) x.m := by
            rcases hdRX with hd | hd | hd
            · exact .inl hd
            · exact .inr (.inl (by omega))
            · exact .inr (.inr hd)
          exact disjK_notIn hd h1 (by omega) hf
        · exact disjK_notIn hdWX h1 (by omega) hf
      have hY9 : ArrayRO m₉ x.yb (Ptrofs.unsigned x.yo) x.yl := by
        refine arrayRO_unchanged' hY8 hmoda (fun _ => hvY hge8)
          (fun y h1 h2 hf => ?_)
        rcases hf with hf | hf
        · have hd : DisjK x.rb (Ptrofs.unsigned x.ro) (2 * h)
              x.yb (Ptrofs.unsigned x.yo) x.m := by
            rcases hdRY with hd | hd | hd
            · exact .inl hd
            · exact .inr (.inl (by omega))
            · exact .inr (.inr hd)
          exact disjK_notIn hd h1 (by omega) hf
        · exact disjK_notIn hdWY h1 (by omega) hf
      have hR9hi : WritableAt m₉ x.rb (Ptrofs.unsigned oR2h) (2 * hi) := by
        refine writableAt_unchanged hR8hi hmoda (hvR hge8)
          (fun y h1 h2 hf => ?_)
        rcases hf with hf | hf
        · obtain ⟨-, hf1, hf2⟩ := hf; (try dsimp only at hf2); rw [huR2h] at h1; omega
        · have hd : DisjK x.wb (Ptrofs.unsigned x.wo) x.wlen
              x.rb (Ptrofs.unsigned x.ro) (2 * x.m) := disjK_symm hdRW
          refine disjK_notIn hd ?_ ?_ hf
          · rw [huR2h] at h1; omega
          · rw [huR2h] at h1 h2; omega
      have hW9 : WritableAt m₉ x.wb (Ptrofs.unsigned x.wo) x.wlen :=
        writableAt_pk hpka (fun y h1 h2 => .inr ⟨rfl, h1, h2⟩) hW8
      obtain ⟨-, hX9d⟩ := arrayRO_split (k := h) hX9 (by rw [hxlen]; omega)
      obtain ⟨-, hY9d⟩ := arrayRO_split (k := h) hY9 (by rw [hylen]; omega)
      have hX9d' : ArrayRO m₉ x.xb (Ptrofs.unsigned oXh) (x.xl.drop h) := by
        rw [huXh]; exact hX9d
      have hY9d' : ArrayRO m₉ x.yb (Ptrofs.unsigned oYh) (x.yl.drop h) := by
        rw [huYh]; exact hY9d
      csp_steps
      csp_call_N (fun n hE => hE KIx.kara)
      refine ⟨⟨x.xb, oXh, x.xl.drop h, x.yb, oYh, x.yl.drop h, x.rb, oR2h, hi,
          x.wb, x.wo, x.wlen, x.base⟩, ?_, ?_⟩
      · refine ⟨?_, hx1len, hy1len, hneedHi, hX9d', hY9d', hR9hi, hW9,
          by show Ptrofs.unsigned oXh + 4 * (hi : Int) ≤ Ptrofs.maxUnsigned + 1; rw [huXh]; omega, by show Ptrofs.unsigned oYh + 4 * (hi : Int) ≤ Ptrofs.maxUnsigned + 1; rw [huYh]; omega, by show Ptrofs.unsigned oR2h + 4 * (2 * (hi : Int)) ≤ Ptrofs.maxUnsigned + 1; rw [huR2h]; omega, hnw,
          ?_, ?_, ?_, ?_, ?_, by show 2 * hi + 6 ≤ 2147483647; omega, hB2, hBtop, hDX1, hDY1⟩
        · rw [hptrXh, hptrYh, hptrR2h, hhi]
        · dsimp only; rcases hdRX with hd | hd | hd
          · exact .inl hd
          · exact .inr (.inl (by omega))
          · exact .inr (.inr (by omega))
        · dsimp only; rcases hdRY with hd | hd | hd
          · exact .inl hd
          · exact .inr (.inl (by omega))
          · exact .inr (.inr (by omega))
        · dsimp only; rcases hdWX with hd | hd | hd
          · exact .inl hd
          · exact .inr (.inl (by omega))
          · exact .inr (.inr (by omega))
        · dsimp only; rcases hdWY with hd | hd | hd
          · exact .inl hd
          · exact .inr (.inl (by omega))
          · exact .inr (.inr (by omega))
        · dsimp only; rcases hdRW with hd | hd | hd
          · exact .inl hd
          · exact .inr (.inl (by omega))
          · exact .inr (.inr (by omega))
      · rintro t₂ v m₁₀ ⟨rfl, rfl, ⟨z2l, hz2A, hz2len, hz2val, hz2Dig⟩, ⟨hmodb⟩, hpkb⟩ _
        dsimp only at *
        have hframeb : ∀ i, i < (decls fn_kara).length → ∀ o',
            ¬ (locRange x.rb (Ptrofs.unsigned oR2h)
                (Ptrofs.unsigned oR2h + 4 * (2 * hi)) (m.nextblock + i) o' ∨
              locRange x.wb (Ptrofs.unsigned x.wo)
                (Ptrofs.unsigned x.wo + 4 * x.wlen) (m.nextblock + i) o') := by
          intro i _ o' hf
          have hwlt : x.wb < m.nextblock := WritableAt.lt_next hwf0 hWw (by omega)
          rcases hf with ⟨hf, -, -⟩ | ⟨hf, -, -⟩ <;> bomega
        have hL10 := (loc_modifies hL9 hmodb hframeb).mono
          (W' := fun b z =>
            locRange x.rb (Ptrofs.unsigned x.ro)
                (Ptrofs.unsigned x.ro + 4 * (2 * x.m)) b z ∨
              locRange x.wb (Ptrofs.unsigned x.wo)
                (Ptrofs.unsigned x.wo + 4 * x.wlen) b z)
          (fun b o hbo => by
            rcases hbo with hbo | hbo
            · exact hbo
            · rcases hbo with hbo | hbo
              · refine .inl ⟨hbo.1, ?_, ?_⟩
                · have e := hbo.2.1; (try dsimp only at e); omega
                · have e := hbo.2.2; (try dsimp only at e); omega
              · exact .inr hbo)
        have hpk10 : PermsGe (fun _ _ => True) m m₁₀ := hL9.pk_call hpk9 hmodb hpkb
        have hge10 : m.nextblock ≤ m₁₀.nextblock := Nat.le_trans hge9 hmodb.nextblock
        clear hL9
        have hz0A10 : ArrayAt m₁₀ x.rb (Ptrofs.unsigned x.ro) z0l := by
          refine arrayAt_unchanged hz0A hmodb (hvR hge9) (fun y h1 h2 hf => ?_)
          rcases hf with hf | hf
          · obtain ⟨-, hf1, hf2⟩ := hf; (try dsimp only at hf2); rw [huR2h] at hf1; omega
          · have hd : DisjK x.wb (Ptrofs.unsigned x.wo) x.wlen
                x.rb (Ptrofs.unsigned x.ro) (2 * x.m) := disjK_symm hdRW
            refine disjK_notIn hd h1 ?_ hf
            rw [hz0len] at h2; omega
        have hz2A' : ArrayAt m₁₀ x.rb
            (Ptrofs.unsigned x.ro + 4 * (z0l.length : Int)) z2l := by
          have e : Ptrofs.unsigned x.ro + 4 * (z0l.length : Int) =
              Ptrofs.unsigned oR2h := by
            rw [huR2h, hz0len]; norm_cast
          rw [e]; exact hz2A
        have hR10 : ArrayAt m₁₀ x.rb (Ptrofs.unsigned x.ro) (z0l ++ z2l) :=
          arrayAt_join hz0A10 hz2A'
        have hlenApp : (z0l ++ z2l).length = 2 * x.m := by
          rw [List.length_append, hz0len, hz2len]; omega
        have hRval : val x.base (z0l ++ z2l) =
            val x.base (x.xl.take h) * val x.base (x.yl.take h) +
              x.base ^ (2 * h) *
                (val x.base (x.xl.drop h) * val x.base (x.yl.drop h)) := by
          rw [val_append, hz0len, hz0val, hz2val]
        have hX10 : ArrayRO m₁₀ x.xb (Ptrofs.unsigned x.xo) x.xl := by
          refine arrayRO_unchanged' hX9 hmodb (fun _ => hvX hge9) (fun y h1 h2 hf => ?_)
          rcases hf with hf | hf
          · have hd : DisjK x.rb (Ptrofs.unsigned oR2h) (2 * hi)
                x.xb (Ptrofs.unsigned x.xo) x.m := by
              rcases hdRX with hd | hd | hd
              · exact .inl hd
              · exact .inr (.inl (by omega))
              · exact .inr (.inr (by omega))
            exact disjK_notIn hd h1 (by omega) hf
          · exact disjK_notIn hdWX h1 (by omega) hf
        have hY10 : ArrayRO m₁₀ x.yb (Ptrofs.unsigned x.yo) x.yl := by
          refine arrayRO_unchanged' hY9 hmodb (fun _ => hvY hge9) (fun y h1 h2 hf => ?_)
          rcases hf with hf | hf
          · have hd : DisjK x.rb (Ptrofs.unsigned oR2h) (2 * hi)
                x.yb (Ptrofs.unsigned x.yo) x.m := by
              rcases hdRY with hd | hd | hd
              · exact .inl hd
              · exact .inr (.inl (by omega))
              · exact .inr (.inr (by omega))
            exact disjK_notIn hd h1 (by omega) hf
          · exact disjK_notIn hdWY h1 (by omega) hf
        have hW10 : WritableAt m₁₀ x.wb (Ptrofs.unsigned x.wo) x.wlen :=
          writableAt_pk hpk10 (fun _ _ _ => trivial) hWw
        have hW10sx : WritableAt m₁₀ x.wb (Ptrofs.unsigned x.wo) (hi + 1) := by
          have e := writableAt_sub hW10 (k := 0) (n := hi + 1) (by omega)
          simpa using e
        have hW10sy : WritableAt m₁₀ x.wb (Ptrofs.unsigned oSy) (hi + 1) := by
          rw [huSy]
          have e := writableAt_sub hW10 (k := hi + 1) (n := hi + 1) (by omega)
          push_cast at e
          exact e
        obtain ⟨hX10t, hX10d⟩ := arrayRO_split (k := h) hX10 (by rw [hxlen]; omega)
        obtain ⟨hY10t, hY10d⟩ := arrayRO_split (k := h) hY10 (by rw [hylen]; omega)
        have hX10d' : ArrayRO m₁₀ x.xb (Ptrofs.unsigned oXh) (x.xl.drop h) := by
          rw [huXh]; exact hX10d
        have hY10d' : ArrayRO m₁₀ x.yb (Ptrofs.unsigned oYh) (x.yl.drop h) := by
          rw [huYh]; exact hY10d
        csp_steps
        csp_call_N (fun n hE => hE KIx.addNum)
        refine ⟨⟨x.xb, x.xo, x.xl.take h, x.xb, oXh, x.xl.drop h, x.wb, x.wo,
            x.base⟩, ?_, ?_⟩
        · dsimp only [karaSps, addNumSpecI]; refine ⟨?_, by rw [hx0len, hx1len]; omega, hX10t, hX10d', ?_,
            by rw [hx0len]; omega, by rw [hx1len, huXh]; omega, by rw [hx1len]; omega,
            ?_, ?_, by rw [hx1len]; omega, hInt, hB2, hBtop, hDX0, hDX1⟩
          · rw [hx0len, hx1len, hptrXh, hhi]
          · rw [hx1len]; exact hW10sx
          · rw [hx0len, hx1len]
            rcases hdWX with hd | hd | hd
            · exact .inl hd
            · exact .inr (.inl (by omega))
            · exact .inr (.inr (by omega))
          · rw [hx1len]
            rcases hdWX with hd | hd | hd
            · exact .inl hd
            · exact .inr (.inl (by omega))
            · exact .inr (.inr (by omega))
        · rintro t₃ v m₁₁ ⟨rfl, rfl, ⟨sxl, hsxA, hsxlen, hsxval, hsxDig⟩, ⟨hmodc⟩, hpkc⟩ _
          dsimp only at *
          rw [hx1len] at hsxlen
          have hframec : ∀ i, i < (decls fn_kara).length → ∀ o',
              ¬ locRange x.wb (Ptrofs.unsigned x.wo)
                (Ptrofs.unsigned x.wo + 4 * ((x.xl.drop h).length + 1))
                (m.nextblock + i) o' := by
            intro i _ o' hf
            have hwlt : x.wb < m.nextblock := WritableAt.lt_next hwf0 hWw (by omega)
            have hf1 := hf.1
            bomega
          have hL11 := (loc_modifies hL10 hmodc hframec).mono
            (W' := fun b z =>
              locRange x.rb (Ptrofs.unsigned x.ro)
                  (Ptrofs.unsigned x.ro + 4 * (2 * x.m)) b z ∨
                locRange x.wb (Ptrofs.unsigned x.wo)
                  (Ptrofs.unsigned x.wo + 4 * x.wlen) b z)
            (fun b o hbo => by
              rcases hbo with hbo | hbo
              · exact hbo
              · exact .inr ⟨hbo.1, hbo.2.1, by have hb3 := hbo.2.2; (try dsimp only at hb3); omega⟩)
          have hpk11 : PermsGe (fun _ _ => True) m m₁₁ := hL10.pk_call hpk10 hmodc hpkc
          have hge11 : m.nextblock ≤ m₁₁.nextblock := Nat.le_trans hge10 hmodc.nextblock
          clear hL10
          have hR11 : ArrayAt m₁₁ x.rb (Ptrofs.unsigned x.ro) (z0l ++ z2l) := by
            refine arrayAt_unchanged hR10 hmodc (hvR hge10) (fun y h1 h2 hf => ?_)
            have hd : DisjK x.wb (Ptrofs.unsigned x.wo) ((x.xl.drop h).length + 1)
                x.rb (Ptrofs.unsigned x.ro) (2 * x.m) := by
              rw [hx1len]
              rcases disjK_symm hdRW with hd | hd | hd
              · exact .inl hd
              · exact .inr (.inl (by omega))
              · exact .inr (.inr hd)
            exact disjK_notIn hd h1 (by rw [hlenApp] at h2; exact h2) hf
          have hW11sy : WritableAt m₁₁ x.wb (Ptrofs.unsigned oSy) (hi + 1) := by
            refine writableAt_unchanged hW10sy hmodc (hvW hge10) (fun y h1 h2 hf => ?_)
            obtain ⟨-, hf1, hf2⟩ := hf
            omega
          have hY11 : ArrayRO m₁₁ x.yb (Ptrofs.unsigned x.yo) x.yl := by
            refine arrayRO_unchanged' hY10 hmodc (fun _ => hvY hge10)
              (fun y h1 h2 hf => ?_)
            have hd : DisjK x.wb (Ptrofs.unsigned x.wo) ((x.xl.drop h).length + 1)
                x.yb (Ptrofs.unsigned x.yo) x.m := by
              rw [hx1len]
              rcases hdWY with hd | hd | hd
              · exact .inl hd
              · exact .inr (.inl (by omega))
              · exact .inr (.inr hd)
            exact disjK_notIn hd h1 (by omega) hf
          obtain ⟨hY11t, hY11d⟩ := arrayRO_split (k := h) hY11 (by rw [hylen]; omega)
          have hY11d' : ArrayRO m₁₁ x.yb (Ptrofs.unsigned oYh) (x.yl.drop h) := by
            rw [huYh]; exact hY11d
          csp_steps
          csp_call_N (fun n hE => hE KIx.addNum)
          refine ⟨⟨x.yb, x.yo, x.yl.take h, x.yb, oYh, x.yl.drop h, x.wb, oSy,
              x.base⟩, ?_, ?_⟩
          · dsimp only [karaSps, addNumSpecI]; refine ⟨?_, by rw [hy0len, hy1len]; omega, hY11t, hY11d', ?_,
              by rw [hy0len]; omega, by rw [hy1len, huYh]; omega,
              by rw [hy1len, huSy]; omega, ?_, ?_, by rw [hy1len]; omega, hInt, hB2,
              hBtop, hDY0, hDY1⟩
            · rw [hy0len, hy1len, hptrYh, hhi, hoSy]
            · rw [hy1len]; exact hW11sy
            · rw [hy0len, hy1len]
              rcases hdWY with hd | hd | hd
              · exact .inl hd
              · exact .inr (.inl (by omega))
              · exact .inr (.inr (by omega))
            · rw [hy1len]
              rcases hdWY with hd | hd | hd
              · exact .inl hd
              · exact .inr (.inl (by omega))
              · exact .inr (.inr (by omega))
          · rintro t₄ v m₁₂ ⟨rfl, rfl, ⟨syl, hsyA, hsylen, hsyval, hsyDig⟩, ⟨hmodd⟩, hpkd⟩ _
            dsimp only at *
            rw [hy1len] at hsylen
            have hframed : ∀ i, i < (decls fn_kara).length → ∀ o',
                ¬ locRange x.wb (Ptrofs.unsigned oSy)
                  (Ptrofs.unsigned oSy + 4 * ((x.yl.drop h).length + 1))
                  (m.nextblock + i) o' := by
              intro i _ o' hf
              have hwlt : x.wb < m.nextblock := WritableAt.lt_next hwf0 hWw (by omega)
              have hf1 := hf.1
              bomega
            have hL12 := (loc_modifies hL11 hmodd hframed).mono
              (W' := fun b z =>
                locRange x.rb (Ptrofs.unsigned x.ro)
                    (Ptrofs.unsigned x.ro + 4 * (2 * x.m)) b z ∨
                  locRange x.wb (Ptrofs.unsigned x.wo)
                    (Ptrofs.unsigned x.wo + 4 * x.wlen) b z)
              (fun b o hbo => by
                rcases hbo with hbo | hbo
                · exact hbo
                · exact .inr ⟨hbo.1, by have e := hbo.2.1; (try dsimp only at e); omega,
                    by have e := hbo.2.2; (try dsimp only at e); omega⟩)
            have hpk12 : PermsGe (fun _ _ => True) m m₁₂ := hL11.pk_call hpk11 hmodd hpkd
            have hge12 : m.nextblock ≤ m₁₂.nextblock := Nat.le_trans hge11 hmodd.nextblock
            clear hL11
            have hsxA12 : ArrayAt m₁₂ x.wb (Ptrofs.unsigned x.wo) sxl := by
              refine arrayAt_unchanged hsxA hmodd (hvW hge11) (fun y h1 h2 hf => ?_)
              obtain ⟨-, hf1, hf2⟩ := hf
              omega
            have hR12 : ArrayAt m₁₂ x.rb (Ptrofs.unsigned x.ro) (z0l ++ z2l) := by
              refine arrayAt_unchanged hR11 hmodd (hvR hge11) (fun y h1 h2 hf => ?_)
              have hd : DisjK x.wb (Ptrofs.unsigned oSy) ((x.yl.drop h).length + 1)
                  x.rb (Ptrofs.unsigned x.ro) (2 * x.m) := by
                rw [hy1len]
                rcases disjK_symm hdRW with hd | hd | hd
                · exact .inl hd
                · exact .inr (.inl (by omega))
                · exact .inr (.inr (by omega))
              exact disjK_notIn hd h1 (by rw [hlenApp] at h2; exact h2) hf
            have hW12 : WritableAt m₁₂ x.wb (Ptrofs.unsigned x.wo) x.wlen :=
              writableAt_pk hpk12 (fun _ _ _ => trivial) hWw
            have hW12z1 : WritableAt m₁₂ x.wb (Ptrofs.unsigned oZ1) (2 * (hi + 1)) := by
              rw [huZ1]
              have e := writableAt_sub hW12 (k := 2 * hi + 2) (n := 2 * (hi + 1)) (by omega)
              push_cast at e
              exact e
            have hW12w2 : WritableAt m₁₂ x.wb (Ptrofs.unsigned oW2)
                (x.wlen - (4 * hi + 4)) := by
              rcases hW2cases with h1 | ⟨h1, h2⟩
              · rw [h1]
                have e := writableAt_sub hW12 (k := 4 * hi + 4)
                  (n := x.wlen - (4 * hi + 4)) (by omega)
                push_cast at e
                exact e
              · have hn0' : x.wlen - (4 * hi + 4) = 0 := hn0 h1
                rw [hn0']
                intro i hi0
                omega
            csp_steps
            csp_call_N (fun n hE => hE KIx.kara)
            refine ⟨⟨x.wb, x.wo, sxl, x.wb, oSy, syl, x.wb, oZ1, hi + 1, x.wb, oW2,
                x.wlen - (4 * hi + 4), x.base⟩, ?_, ?_⟩
            · dsimp only [karaSps, karaSpecI]; refine ⟨?_, hsxlen, hsylen, hneedHi1, hsxA12.toRO, hsyA.toRO, hW12z1,
                hW12w2, by omega, by rw [huSy]; omega, by rw [huZ1]; omega, ?_,
                ?_, ?_, ?_, ?_, ?_, by omega, hB2, hBtop, hsxDig, hsyDig⟩
              · rw [hoSy, hoZ1, hoW2, hhi, show ((hi : Int) + 1) = ((hi + 1 : Nat) : Int) by norm_cast]
              · rcases hW2cases with h1 | ⟨h1, h2⟩
                · rw [h1]
                  have e : ((x.wlen - (4 * hi + 4) : Nat) : Int) =
                      (x.wlen : Int) - (4 * (hi : Int) + 4) := by
                    exact_mod_cast (Int.ofNat_sub hwlen4)
                  omega
                · have hn0' : x.wlen - (4 * hi + 4) = 0 := hn0 h1
                  rw [hn0']
                  have hle := unsigned_le oW2
                  simp only [Int.natCast_zero, Int.mul_zero, Int.add_zero]
                  omega
              · exact .inr (.inr (by rw [huZ1]; omega))
              · exact .inr (.inr (by rw [huSy, huZ1]; omega))
              · rcases hW2cases with h1 | ⟨h1, h2⟩
                · exact .inr (.inr (by omega))
                · have hn0' : x.wlen - (4 * hi + 4) = 0 := hn0 h1
                  refine .inr (.inl ?_)
                  have e0 : ((x.wlen - (4 * hi + 4) : Nat) : Int) = 0 := by
                    rw [hn0']; rfl
                  have hnn := unsigned_nonneg x.wo
                  omega
              · rcases hW2cases with h1 | ⟨h1, h2⟩
                · exact .inr (.inr (by omega))
                · have hn0' : x.wlen - (4 * hi + 4) = 0 := hn0 h1
                  refine .inr (.inl ?_)
                  have e0 : ((x.wlen - (4 * hi + 4) : Nat) : Int) = 0 := by
                    rw [hn0']; rfl
                  have hnn := unsigned_nonneg oSy
                  omega
              · rcases hW2cases with h1 | ⟨h1, h2⟩
                · exact .inr (.inl (by omega))
                · have hn0' : x.wlen - (4 * hi + 4) = 0 := hn0 h1
                  refine .inr (.inr ?_)
                  have e0 : ((x.wlen - (4 * hi + 4) : Nat) : Int) = 0 := by
                    rw [hn0']; rfl
                  have hnn := unsigned_nonneg oZ1
                  omega
            · rintro t₅ v m₁₃ ⟨rfl, rfl, ⟨z1l, hz1A, hz1len, hz1val, hz1Dig⟩, ⟨hmode⟩, hpke⟩ _
              dsimp only at hz1len hz1val hz1A hmode
              have hframee : ∀ i, i < (decls fn_kara).length → ∀ o',
                  ¬ (locRange x.wb (Ptrofs.unsigned oZ1)
                      (Ptrofs.unsigned oZ1 + 4 * (2 * ((hi + 1 : Nat) : Int))) (m.nextblock + i) o' ∨
                    locRange x.wb (Ptrofs.unsigned oW2)
                      (Ptrofs.unsigned oW2 + 4 * ((x.wlen - (4 * hi + 4) : Nat) : Int))
                      (m.nextblock + i) o') := by
                intro i _ o' hf
                have hwlt : x.wb < m.nextblock := WritableAt.lt_next hwf0 hWw (by omega)
                rcases hf with ⟨hf, -, -⟩ | ⟨hf, -, -⟩ <;> bomega
              have hL13 := (loc_modifies hL12 hmode hframee).mono
                (W' := fun b z =>
                  locRange x.rb (Ptrofs.unsigned x.ro)
                      (Ptrofs.unsigned x.ro + 4 * (2 * x.m)) b z ∨
                    locRange x.wb (Ptrofs.unsigned x.wo)
                      (Ptrofs.unsigned x.wo + 4 * x.wlen) b z)
                (fun b o hbo => by
                  rcases hbo with hbo | hbo
                  · exact hbo
                  · rcases hbo with hbo | hbo
                    · exact .inr ⟨hbo.1, by have e := hbo.2.1; (try dsimp only at e); omega,
                        by have e := hbo.2.2; (try dsimp only at e); omega⟩
                    · rcases hW2cases with h1 | ⟨h1, h2⟩
                      · exact .inr ⟨hbo.1, by have e := hbo.2.1; (try dsimp only at e); omega,
                          by have e := hbo.2.2; (try dsimp only at e); omega⟩
                      · have hn0' : x.wlen - (4 * hi + 4) = 0 := hn0 h1
                        have e1 := hbo.2.1
                        have e2 := hbo.2.2
                        omega)
              have hpk13 : PermsGe (fun _ _ => True) m m₁₃ := hL12.pk_call hpk12 hmode hpke
              have hge13 : m.nextblock ≤ m₁₃.nextblock := Nat.le_trans hge12 hmode.nextblock
              clear hL12
              have hR13 : ArrayAt m₁₃ x.rb (Ptrofs.unsigned x.ro) (z0l ++ z2l) := by
                refine arrayAt_unchanged hR12 hmode (hvR hge12) (fun y h1 h2 hf => ?_)
                rcases hf with hf | hf
                · have hd : DisjK x.wb (Ptrofs.unsigned oZ1) (2 * (hi + 1))
                      x.rb (Ptrofs.unsigned x.ro) (2 * x.m) := by
                    rcases disjK_symm hdRW with hd | hd | hd
                    · exact .inl hd
                    · exact .inr (.inl (by push_cast; omega))
                    · exact .inr (.inr (by omega))
                  exact disjK_notIn hd h1 (by rw [hlenApp] at h2; exact h2) hf
                · rcases hW2cases with hw1 | ⟨hw1, hw2⟩
                  · have hd : DisjK x.wb (Ptrofs.unsigned oW2) (x.wlen - (4 * hi + 4))
                        x.rb (Ptrofs.unsigned x.ro) (2 * x.m) := by
                      rcases disjK_symm hdRW with hd | hd | hd
                      · exact .inl hd
                      · exact .inr (.inl (by omega))
                      · refine .inr (.inr ?_)
                        have e : ((x.wlen - (4 * hi + 4) : Nat) : Int) =
                            (x.wlen : Int) - (4 * (hi : Int) + 4) := by
                          exact_mod_cast (Int.ofNat_sub hwlen4)
                        omega
                    exact disjK_notIn hd h1 (by rw [hlenApp] at h2; exact h2) hf
                  · have hn0' : x.wlen - (4 * hi + 4) = 0 := hn0 hw1
                    obtain ⟨-, hf1, hf2⟩ := hf
                    omega
              obtain ⟨hz0A13t, hz2A13t⟩ := arrayAt_split hR13 (k := 2 * h) (by
                rw [List.length_append, hz0len, hz2len]; omega)
              have htake : (z0l ++ z2l).take (2 * h) = z0l := by
                rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
              have hdrop : (z0l ++ z2l).drop (2 * h) = z2l := by
                rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
                  List.nil_append]
              rw [htake] at hz0A13t
              rw [hdrop] at hz2A13t
              have hz2A13 : ArrayAt m₁₃ x.rb (Ptrofs.unsigned oR2h) z2l := by
                have e : Ptrofs.unsigned x.ro + 4 * ((2 * h : Nat) : Int) =
                    Ptrofs.unsigned oR2h := by
                  rw [huR2h]; norm_cast
                rw [e] at hz2A13t
                exact hz2A13t
              have hz1val13 : val x.base z1l =
                  (val x.base (x.xl.take h) + val x.base (x.xl.drop h)) *
                    (val x.base (x.yl.take h) + val x.base (x.yl.drop h)) := by
                rw [hz1val, hsxval, hsyval]
              have ha0 : 0 ≤ val x.base (x.xl.take h) := val_nonneg (by omega) hDX0
              have ha1 : 0 ≤ val x.base (x.xl.drop h) := val_nonneg (by omega) hDX1
              have hb0 : 0 ≤ val x.base (x.yl.take h) := val_nonneg (by omega) hDY0
              have hb1 : 0 ≤ val x.base (x.yl.drop h) := val_nonneg (by omega) hDY1
              have hz0le : val x.base z0l ≤ val x.base z1l := by
                have hexp : (val x.base (x.xl.take h) + val x.base (x.xl.drop h)) *
                      (val x.base (x.yl.take h) + val x.base (x.yl.drop h)) =
                    val x.base (x.xl.take h) * val x.base (x.yl.take h) +
                      (val x.base (x.xl.take h) * val x.base (x.yl.drop h) +
                        val x.base (x.xl.drop h) * val x.base (x.yl.take h) +
                        val x.base (x.xl.drop h) * val x.base (x.yl.drop h)) := by rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
                rw [hz0val, hz1val13, hexp]
                have p1 := Int.mul_nonneg ha0 hb1
                have p2 := Int.mul_nonneg ha1 hb0
                have p3 := Int.mul_nonneg ha1 hb1
                omega
              csp_steps
              csp_call_N (fun n hE => hE KIx.subNum)
              refine ⟨⟨x.wb, oZ1, z1l, x.rb, x.ro, z0l, x.base⟩, ?_, ?_⟩
              · dsimp only [karaSps, subNumSpecI]; refine ⟨?_, by rw [hz0len, hz1len]; omega, hz1A, hz0A13t.toRO,
                  by rw [hz1len, huZ1]; omega, by rw [hz0len]; omega, ?_,
                  by rw [hz1len]; omega, hInt, hB2, hBtop, hz1Dig, hz0Dig, hz0le⟩
                · rw [← hoZ1, hhi, hz1len, hz0len]
                  norm_cast
                · rw [hz0len, hz1len, huZ1]
                  rcases hdRW with hd | hd | hd
                  · exact .inl (Ne.symm hd)
                  · exact .inr (.inr (by omega))
                  · exact .inr (.inl (by omega))
              · rintro t₆ v m₁₄ ⟨rfl, rfl, ⟨z1l', hz1A', hz1len', hz1val', hz1Dig'⟩,
                    ⟨hmodf⟩, hpkf⟩ _
                dsimp only at *
                have hframef : ∀ i, i < (decls fn_kara).length → ∀ o',
                    ¬ locRange x.wb (Ptrofs.unsigned oZ1)
                      (Ptrofs.unsigned oZ1 + 4 * z1l.length) (m.nextblock + i) o' := by
                  intro i _ o' hf
                  have hwlt : x.wb < m.nextblock := WritableAt.lt_next hwf0 hWw (by omega)
                  have hf1 := hf.1
                  bomega
                have hL14 := (loc_modifies hL13 hmodf hframef).mono
                  (W' := fun b z =>
                    locRange x.rb (Ptrofs.unsigned x.ro)
                        (Ptrofs.unsigned x.ro + 4 * (2 * x.m)) b z ∨
                      locRange x.wb (Ptrofs.unsigned x.wo)
                        (Ptrofs.unsigned x.wo + 4 * x.wlen) b z)
                  (fun b o hbo => by
                    rcases hbo with hbo | hbo
                    · exact hbo
                    · exact .inr ⟨hbo.1, by have e := hbo.2.1; (try dsimp only at e); omega,
                        by have e := hbo.2.2; (try dsimp only at e); omega⟩)
                have hpk14 : PermsGe (fun _ _ => True) m m₁₄ := hL13.pk_call hpk13 hmodf hpkf
                have hge14 : m.nextblock ≤ m₁₄.nextblock := Nat.le_trans hge13 hmodf.nextblock
                clear hL13
                have hR14 : ArrayAt m₁₄ x.rb (Ptrofs.unsigned x.ro) (z0l ++ z2l) := by
                  refine arrayAt_unchanged hR13 hmodf (hvR hge13) (fun y h1 h2 hf => ?_)
                  have hd : DisjK x.wb (Ptrofs.unsigned oZ1) z1l.length
                      x.rb (Ptrofs.unsigned x.ro) (2 * x.m) := by
                    rw [hz1len, huZ1]
                    rcases disjK_symm hdRW with hd | hd | hd
                    · exact .inl hd
                    · exact .inr (.inl (by omega))
                    · exact .inr (.inr (by omega))
                  exact disjK_notIn hd h1 (by rw [hlenApp] at h2; exact h2) hf
                obtain ⟨-, hz2A14t⟩ := arrayAt_split hR14 (k := 2 * h) (by
                  rw [List.length_append, hz0len, hz2len]; omega)
                rw [hdrop] at hz2A14t
                have hz2A14 : ArrayAt m₁₄ x.rb (Ptrofs.unsigned oR2h) z2l := by
                  have e : Ptrofs.unsigned x.ro + 4 * ((2 * h : Nat) : Int) =
                      Ptrofs.unsigned oR2h := by
                    rw [huR2h]; norm_cast
                  rw [e] at hz2A14t
                  exact hz2A14t
                have hz1val14 : val x.base z1l' =
                    (val x.base (x.xl.take h) + val x.base (x.xl.drop h)) *
                        (val x.base (x.yl.take h) + val x.base (x.yl.drop h)) -
                      val x.base (x.xl.take h) * val x.base (x.yl.take h) := by
                  rw [hz1val', hz1val13, hz0val]
                have hz2le : val x.base z2l ≤ val x.base z1l' := by
                  have hexp : (val x.base (x.xl.take h) + val x.base (x.xl.drop h)) *
                        (val x.base (x.yl.take h) + val x.base (x.yl.drop h)) -
                        val x.base (x.xl.take h) * val x.base (x.yl.take h) =
                      val x.base (x.xl.drop h) * val x.base (x.yl.drop h) +
                        (val x.base (x.xl.take h) * val x.base (x.yl.drop h) +
                          val x.base (x.xl.drop h) * val x.base (x.yl.take h)) := by rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
                  rw [hz2val, hz1val14, hexp]
                  have p1 := Int.mul_nonneg ha0 hb1
                  have p2 := Int.mul_nonneg ha1 hb0
                  omega
                csp_steps
                csp_call_N (fun n hE => hE KIx.subNum)
                refine ⟨⟨x.wb, oZ1, z1l', x.rb, oR2h, z2l, x.base⟩, ?_, ?_⟩
                · dsimp only [karaSps, subNumSpecI]; refine ⟨?_, by rw [hz2len, hz1len', hz1len]; omega, hz1A', hz2A14.toRO,
                    by rw [hz1len', hz1len, huZ1]; omega, by rw [hz2len, huR2h]; omega, ?_,
                    by rw [hz1len', hz1len]; omega, hInt, hB2, hBtop, hz1Dig', hz2Dig, hz2le⟩
                  · rw [← hoZ1, hptrR2h, hhi, hz1len', hz1len, hz2len]
                    norm_cast
                  · rw [hz1len', hz1len, hz2len, huZ1, huR2h]
                    rcases hdRW with hd | hd | hd
                    · exact .inl (Ne.symm hd)
                    · exact .inr (.inr (by omega))
                    · exact .inr (.inl (by omega))
                · rintro t₇ v m₁₅ ⟨rfl, rfl, ⟨z1l'', hz1A'', hz1len'', hz1val'', hz1Dig''⟩,
                      ⟨hmodg⟩, hpkg⟩ _
                  dsimp only at *
                  have hframeg : ∀ i, i < (decls fn_kara).length → ∀ o',
                      ¬ locRange x.wb (Ptrofs.unsigned oZ1)
                        (Ptrofs.unsigned oZ1 + 4 * z1l'.length) (m.nextblock + i) o' := by
                    intro i _ o' hf
                    have hwlt : x.wb < m.nextblock := WritableAt.lt_next hwf0 hWw (by omega)
                    have hf1 := hf.1
                    bomega
                  have hL15 := (loc_modifies hL14 hmodg hframeg).mono
                    (W' := fun b z =>
                      locRange x.rb (Ptrofs.unsigned x.ro)
                          (Ptrofs.unsigned x.ro + 4 * (2 * x.m)) b z ∨
                        locRange x.wb (Ptrofs.unsigned x.wo)
                          (Ptrofs.unsigned x.wo + 4 * x.wlen) b z)
                    (fun b o hbo => by
                      rcases hbo with hbo | hbo
                      · exact hbo
                      · exact .inr ⟨hbo.1, by have e := hbo.2.1; (try dsimp only at e); omega,
                          by have e := hbo.2.2; (try dsimp only at e); omega⟩)
                  have hpk15 : PermsGe (fun _ _ => True) m m₁₅ := hL14.pk_call hpk14 hmodg hpkg
                  have hge15 : m.nextblock ≤ m₁₅.nextblock := Nat.le_trans hge14 hmodg.nextblock
                  clear hL14
                  have hR15 : ArrayAt m₁₅ x.rb (Ptrofs.unsigned x.ro) (z0l ++ z2l) := by
                    refine arrayAt_unchanged hR14 hmodg (hvR hge14) (fun y h1 h2 hf => ?_)
                    have hd : DisjK x.wb (Ptrofs.unsigned oZ1) z1l'.length
                        x.rb (Ptrofs.unsigned x.ro) (2 * x.m) := by
                      rw [hz1len', hz1len, huZ1]
                      rcases disjK_symm hdRW with hd | hd | hd
                      · exact .inl hd
                      · exact .inr (.inl (by omega))
                      · exact .inr (.inr (by omega))
                    exact disjK_notIn hd h1 (by rw [hlenApp] at h2; exact h2) hf
                  have hz1val15 : val x.base z1l'' =
                      val x.base (x.xl.take h) * val x.base (x.yl.drop h) +
                        val x.base (x.xl.drop h) * val x.base (x.yl.take h) := by
                    rw [hz1val'', hz1val14, hz2val, Int.add_mul, Int.mul_add, Int.mul_add]; omega
                  have htotal : val x.base (z0l ++ z2l) + x.base ^ h * val x.base z1l'' =
                      val x.base x.xl * val x.base x.yl := by
                    have hpow : x.base ^ (2 * h) = x.base ^ h * x.base ^ h := by
                      rw [← Int.pow_add]; congr 1; omega
                    have hm1 : x.base ^ h * x.base ^ h * (val x.base (x.xl.drop h) * val x.base (x.yl.drop h)) =
                        x.base ^ h * val x.base (x.xl.drop h) * (x.base ^ h * val x.base (x.yl.drop h)) := by
                      calc x.base ^ h * x.base ^ h * (val x.base (x.xl.drop h) * val x.base (x.yl.drop h))
                          = x.base ^ h * (x.base ^ h * (val x.base (x.xl.drop h) * val x.base (x.yl.drop h))) :=
                            Int.mul_assoc _ _ _
                        _ = x.base ^ h * ((x.base ^ h * val x.base (x.xl.drop h)) * val x.base (x.yl.drop h)) := by
                            rw [← Int.mul_assoc (x.base ^ h) (val x.base (x.xl.drop h)) (val x.base (x.yl.drop h))]
                        _ = x.base ^ h * ((val x.base (x.xl.drop h) * x.base ^ h) * val x.base (x.yl.drop h)) := by
                            rw [Int.mul_comm (x.base ^ h) (val x.base (x.xl.drop h))]
                        _ = x.base ^ h * (val x.base (x.xl.drop h) * (x.base ^ h * val x.base (x.yl.drop h))) := by
                            rw [Int.mul_assoc (val x.base (x.xl.drop h)) (x.base ^ h) (val x.base (x.yl.drop h))]
                        _ = x.base ^ h * val x.base (x.xl.drop h) * (x.base ^ h * val x.base (x.yl.drop h)) :=
                            (Int.mul_assoc _ _ _).symm
                    have hm3 : x.base ^ h * (val x.base (x.xl.take h) * val x.base (x.yl.drop h)) =
                        val x.base (x.xl.take h) * (x.base ^ h * val x.base (x.yl.drop h)) := by
                      rw [← Int.mul_assoc (x.base ^ h) (val x.base (x.xl.take h)) (val x.base (x.yl.drop h)),
                        Int.mul_comm (x.base ^ h) (val x.base (x.xl.take h)), Int.mul_assoc]
                    rw [hRval, hz1val15, hsplitX, hsplitY, hpow, Int.add_mul, Int.mul_add,
                      Int.mul_add, Int.mul_add, hm1, hm3,
                      ← Int.mul_assoc (x.base ^ h) (val x.base (x.xl.drop h)) (val x.base (x.yl.take h))]; omega
                  have hfits : val x.base (z0l ++ z2l) + x.base ^ h * val x.base z1l'' <
                      x.base ^ (2 * x.m) := by
                    rw [htotal]
                    have hxlt : val x.base x.xl < x.base ^ x.m := by
                      have e := val_lt (show 1 ≤ x.base by omega) hDX
                      rwa [hxlen] at e
                    have hylt : val x.base x.yl < x.base ^ x.m := by
                      have e := val_lt (show 1 ≤ x.base by omega) hDY
                      rwa [hylen] at e
                    have hxnn : 0 ≤ val x.base x.xl := val_nonneg (by omega) hDX
                    have hynn : 0 ≤ val x.base x.yl := val_nonneg (by omega) hDY
                    have hpow2 : x.base ^ (2 * x.m) = x.base ^ x.m * x.base ^ x.m := by
                      rw [← Int.pow_add]; congr 1; omega
                    rw [hpow2]
                    have hpos : 0 < x.base ^ x.m - val x.base x.xl := by omega
                    have hmul := Int.mul_nonneg hxnn (show 0 ≤ x.base ^ x.m - val x.base x.yl by omega)
                    have hmul2 := Int.mul_pos hpos (show 0 < x.base ^ x.m by
                      exact Int.pow_pos (by omega))
                    have hId : x.base ^ x.m * x.base ^ x.m -
                          val x.base x.xl * val x.base x.yl =
                        val x.base x.xl * (x.base ^ x.m - val x.base x.yl) +
                          (x.base ^ x.m - val x.base x.xl) * x.base ^ x.m := by
                      rw [Int.mul_sub, Int.sub_mul]; omega
                    omega
                  have hDigApp : Digits x.base (z0l ++ z2l) := by
                    intro z hz
                    rcases List.mem_append.1 hz with hz | hz
                    · exact hz0Dig z hz
                    · exact hz2Dig z hz
                  csp_steps
                  csp_call_N (fun n hE => hE KIx.addShifted)
                  refine ⟨⟨x.rb, x.ro, z0l ++ z2l, x.wb, oZ1, z1l'', h, x.base⟩, ?_, ?_⟩
                  · dsimp only [karaSps, addShiftedSpecI]; refine ⟨?_, hR15, hz1A''.toRO, by rw [hlenApp]; omega,
                      by rw [hz1len'', hz1len', hz1len, huZ1]; omega, ?_,
                      by rw [hlenApp]; omega, by rw [hz1len'', hz1len', hz1len]; omega,
                      by omega, hInt, hB2, hBtop, hDigApp,
                      hz1Dig'', by rw [hlenApp]; exact hfits⟩
                    · rw [← hoZ1, hhi, hlenApp, hz1len'', hz1len', hz1len]
                      norm_cast
                    · rw [hlenApp, hz1len'', hz1len', hz1len, huZ1]
                      rcases hdRW with hd | hd | hd
                      · exact .inl hd
                      · exact .inr (.inl (by omega))
                      · exact .inr (.inr (by omega))
                  · rintro t₈ v m₁₆ ⟨rfl, rfl, ⟨rl', hrl'A, hrl'len, hrl'val, hrl'Dig⟩,
                        ⟨hmodh⟩, hpkh⟩ _
                    dsimp only at *
                    have hframeh : ∀ i, i < (decls fn_kara).length → ∀ o',
                        ¬ locRange x.rb (Ptrofs.unsigned x.ro)
                          (Ptrofs.unsigned x.ro + 4 * (z0l ++ z2l).length)
                          (m.nextblock + i) o' := by
                      intro i _ o' hf
                      rw [hlenApp] at hf
                      have hf1 := hf.1
                      bomega
                    have hL16 := (loc_modifies hL15 hmodh hframeh).mono
                      (W' := fun b z =>
                        locRange x.rb (Ptrofs.unsigned x.ro)
                            (Ptrofs.unsigned x.ro + 4 * (2 * x.m)) b z ∨
                          locRange x.wb (Ptrofs.unsigned x.wo)
                            (Ptrofs.unsigned x.wo + 4 * x.wlen) b z)
                      (fun b o hbo => by
                        rcases hbo with hbo | hbo
                        · exact hbo
                        · exact .inl ⟨hbo.1, hbo.2.1, by have hb3 := hbo.2.2; (try dsimp only at hb3); omega⟩)
                    have hpk16 : PermsGe (fun _ _ => True) m m₁₆ :=
                      hL15.pk_call hpk15 hmodh hpkh
                    clear hL15
                    csp_steps
                    apply wp_skip_ret_loc hL16
                    intro m' hu hu'
                    have hpk' : PermsGe (fun _ _ => True) m m' := hL16.pk_ret hpk16 hu'
                    have hrl'A' : ArrayAt m' x.rb (Ptrofs.unsigned x.ro) rl' := by
                      refine arrayAt_unchanged' hrl'A hu' ?_ (fun y h1 h2 => hrlt)
                      intro _
                      have hge := hL16.next
                      simp only [Mem.validBlock, decide_eq_true_eq]
                      bomega
                    refine ⟨rfl, rfl, ⟨rl', hrl'A', ?_, ?_, hrl'Dig⟩, ⟨hu⟩, ?_⟩
                    · rw [hrl'len, hlenApp]
                    · rw [hrl'val]; exact htotal
                    · intro b o k q _ hq; exact hpk' b o k q trivial hq

set_option maxHeartbeats 16000000 in
theorem karatsuba_body_lib (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true)
    (h_kara : AnyClient.LibCallee p "kara" fdC_kara) :
    ∀ m args x, karatsubaSpecI.Pre m args x → WP.Flat (globalenvC p) fdC_karatsuba m args →
      (∃ t' s', Cstrategy.Step S (globalenvC p)
        (.Callstate fdC_karatsuba args .Kstop m) t' s') ∧
      ∀ t' s', Cstrategy.Step S (globalenvC p)
        (.Callstate fdC_karatsuba args .Kstop m) t' s' →
        ∀ n, WP.Wp (kctx S p hS hp) (karatsubaSpecI.Post x args m) n t' s' := by
  obtain ⟨bka, hka, hfunka⟩ := h_kara
  have hfunKara : Genv.findFunct (globalenvC p).genvGenv (.Vptr bka Ptrofs.zero) =
      some fdC_kara := AnyClient.findFunct_of_ptr hfunka
  have hsymKara : Genv.findSymbol (globalenvC p).genvGenv 19509908 = some bka := by
    have e : NameIdent.ofString "kara" = 19509908 := by decide
    rw [← e]; exact hka
  intro m args x hpre hflat
  obtain ⟨hargs, hlen, hA, hB, hC, hW, hnA, hnB, hnC, hnW, hdAC, hdBC, hdAW, hdBW, hdCW,
    hlenInt, hB2, hBtop, hDA, hDB⟩ := hpre
  subst hargs
  unfold fdC_karatsuba
  refine AnyClient.table_entry_loc_client (c := kctx S p hS hp)
    (f := fn_karatsuba) (ce₀ := PTree.empty) entry0_karatsuba frame0_karatsuba
    (agree_karatsuba _) rfl hflat.1 ?_
  intro e m₂ hL₀ n
  rw [karatsuba_entryVals] at hL₀

  have hA₂ : ArrayRO m₂ x.ab (Ptrofs.unsigned x.ao) x.al :=
    arrayRO_loc hL₀ hA (fun _ _ _ h => h)
  have hB₂ : ArrayRO m₂ x.bb (Ptrofs.unsigned x.bo) x.bl :=
    arrayRO_loc hL₀ hB (fun _ _ _ h => h)
  have hC₂ : WritableAt m₂ x.cb (Ptrofs.unsigned x.co) (2 * x.al.length) :=
    writableAt_loc hL₀ hC (fun _ _ _ h => h)
  have hW₂ : WritableAt m₂ x.wb (Ptrofs.unsigned x.wo) (8 * x.al.length) :=
    writableAt_loc hL₀ hW (fun _ _ _ h => h)
  have hpk₀ : PermsGe (fun _ _ => True) m m₂ := hL₀.pk_entry
  csp_steps
  csp_call_N (fun n hE => hE KIx.kara)
  refine ⟨⟨x.ab, x.ao, x.al, x.bb, x.bo, x.bl, x.cb, x.co, x.al.length, x.wb, x.wo,
      8 * x.al.length, x.base⟩, ?_, ?_⟩
  ·
    refine ⟨rfl, rfl, hlen, ?_, hA₂, hB₂, hC₂, hW₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hlenInt, hB2, hBtop, hDA, hDB⟩
    · have e := needK_le x.al.length
      exact e
    · exact hnA
    · rw [← hlen]; exact hnB
    · exact hnC
    · exact hnW
    · dsimp only; rcases hdAC with hd | hd | hd
      · exact .inl (Ne.symm hd)
      · exact .inr (.inr hd)
      · exact .inr (.inl hd)
    · dsimp only; rcases hdBC with hd | hd | hd
      · exact .inl (Ne.symm hd)
      · exact .inr (.inr (by omega))
      · exact .inr (.inl hd)
    · dsimp only; rcases hdAW with hd | hd | hd
      · exact .inl (Ne.symm hd)
      · exact .inr (.inr hd)
      · exact .inr (.inl hd)
    · dsimp only; rcases hdBW with hd | hd | hd
      · exact .inl (Ne.symm hd)
      · exact .inr (.inr (by omega))
      · exact .inr (.inl hd)
    · dsimp only; exact hdCW
  · rintro t₁ v m' ⟨rfl, rfl, ⟨rl, hrA, hrlen, hrval, hrDig⟩, ⟨hmod⟩, hpk⟩ _
    have hrlen2 : rl.length = 2 * x.al.length := hrlen
    have hframe : ∀ i, i < (decls fn_karatsuba).length → ∀ o',
        ¬ (fun b z =>
          locRange x.cb (Ptrofs.unsigned x.co)
              (Ptrofs.unsigned x.co + 4 * (2 * x.al.length)) b z ∨
            locRange x.wb (Ptrofs.unsigned x.wo)
              (Ptrofs.unsigned x.wo + 4 * (8 * x.al.length)) b z) (m.nextblock + i) o' := by
      intro i _ o' hf
      have hclt : x.cb < m.nextblock ∨ 2 * x.al.length = 0 := by
        by_cases hz : 2 * x.al.length = 0
        · exact .inr hz
        · exact .inl (WritableAt.lt_next hL₀.wf₀ hC (by omega))
      have hwlt : x.wb < m.nextblock ∨ 8 * x.al.length = 0 := by
        by_cases hz : 8 * x.al.length = 0
        · exact .inr hz
        · exact .inl (WritableAt.lt_next hL₀.wf₀ hW (by omega))
      rcases hf with ⟨hf, hf1, hf2⟩ | ⟨hf, hf1, hf2⟩ <;>
        rcases hclt with hlt | hz <;> rcases hwlt with hlt' | hz' <;> bomega
    have hL' : Loc (kctx S p hS hp).ge fn_karatsuba e m (fun b z =>
          locRange x.cb (Ptrofs.unsigned x.co)
              (Ptrofs.unsigned x.co + 4 * (2 * x.al.length)) b z ∨
            locRange x.wb (Ptrofs.unsigned x.wo)
              (Ptrofs.unsigned x.wo + 4 * (8 * x.al.length)) b z) m'
        [some (.Vptr x.ab x.ao), some (.Vptr x.bb x.bo),
          some (.Vint (Wrd.repr 32 (x.al.length : Int))), some (.Vptr x.cb x.co),
          some (.Vptr x.wb x.wo), some (.Vint (Wrd.repr 32 x.base))] := by
      have h := loc_modifies hL₀ hmod hframe
      exact h.mono (fun b o' hbo => by
        rcases hbo with hbo | hbo
        · cases hbo
        · exact hbo)
    have hpk' : PermsGe (fun _ _ => True) m m' := hL₀.pk_call hpk₀ hmod hpk
    csp_steps
    apply wp_skip_ret_loc hL'
    intro m'' hu hu'
    have hpk'' : PermsGe (fun _ _ => True) m m'' := hL'.pk_ret hpk' hu'
    have hrA'' : ArrayAt m'' x.cb (Ptrofs.unsigned x.co) rl := by
      refine arrayAt_unchanged' hrA hu' ?_ (fun y h1 h2 => ?_)
      · intro h0
        have hlt : x.cb < m.nextblock := WritableAt.lt_next hL₀.wf₀ hC (by omega)
        have hge : m.nextblock ≤ m'.nextblock := by
          have e1 := hL₀.next; have e2 := hmod.nextblock; bomega
        simp only [Mem.validBlock, decide_eq_true_eq]
        bomega
      · by_cases hz : 2 * x.al.length = 0
        · rw [hrlen2] at h2
          omega
        · exact WritableAt.lt_next hL₀.wf₀ hC (by omega)
    refine ⟨⟨rfl, rfl, ⟨rl, hrA''.toRO, hrlen, hrval, hrDig⟩, ⟨hu⟩⟩, ?_⟩
    intro b o' k q hr hq
    exact hpk'' b o' k q trivial hq

theorem kara_table_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true)
    (h_add_num : AnyClient.LibCallee p "add_num" fdC_add_num)
    (h_sub_num : AnyClient.LibCallee p "sub_num" fdC_sub_num)
    (h_add_shifted : AnyClient.LibCallee p "add_shifted" fdC_add_shifted)
    (h_schoolbook : AnyClient.LibCallee p "schoolbook" fdC_schoolbook)
    (h_kara : AnyClient.LibCallee p "kara" fdC_kara)
    (h_karatsuba : AnyClient.LibCallee p "karatsuba" fdC_karatsuba) :
    ∀ i, Transport.SpecOK S p (karaFds i)
      ((karaSps i).full (globalenvC p) (karaFds i)) := by
  apply AnyClient.table_ok_client
  intro i
  cases i with
  | addNum => exact add_num_body_lib S hS hp
  | subNum =>
    exact sub_num_body_lib S hS hp h_add_num h_sub_num h_add_shifted h_schoolbook
      h_kara h_karatsuba
  | addShifted => exact add_shifted_body_lib S hS hp
  | schoolbook => exact schoolbook_body_lib S hS hp
  | kara =>
    exact kara_body_lib S hS hp h_add_num h_sub_num h_add_shifted h_schoolbook h_kara
  | karatsuba => exact karatsuba_body_lib S hS hp h_kara

theorem karatsuba_ok_lib (S : ExtSpec) (hS : LocalStore.ExtHides S) {p : CsyntaxProgram}
    (hp : LocalStore.checkProgram p = true)
    (h_add_num : AnyClient.LibCallee p "add_num" fdC_add_num)
    (h_sub_num : AnyClient.LibCallee p "sub_num" fdC_sub_num)
    (h_add_shifted : AnyClient.LibCallee p "add_shifted" fdC_add_shifted)
    (h_schoolbook : AnyClient.LibCallee p "schoolbook" fdC_schoolbook)
    (h_kara : AnyClient.LibCallee p "kara" fdC_kara)
    (h_karatsuba : AnyClient.LibCallee p "karatsuba" fdC_karatsuba) :
    Transport.SpecOK S p fdC_karatsuba
      (karatsubaSpec.full (globalenvC p) fdC_karatsuba) := by
  have hI := kara_table_ok S hS hp h_add_num h_sub_num h_add_shifted h_schoolbook
    h_kara h_karatsuba KIx.karatsuba
  exact WP.specOK_imp hI (fun _ _ _ h => h)
    (fun _ _ _ _ _ _ _ hpost => hpost.1)

theorem karatsuba_okI_fixed (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_karatsuba (karatsubaSpecI.full ge fdC_karatsuba) := by
  have htab := kara_table_ok S hS (p := p) check_p
    ⟨add_num_blk, by
      rw [show NameIdent.ofString "add_num" = 5942489437002 by decide];
      exact symb_add_num, fptr_add_num⟩
    ⟨sub_num_blk, by
      rw [show NameIdent.ofString "sub_num" = 5942489429916 by decide];
      exact symb_sub_num, fptr_sub_num⟩
    ⟨add_shifted_blk, by
      rw [show NameIdent.ofString "add_shifted" = 89035387434572501834 by decide];
      exact symb_add_shifted, fptr_add_shifted⟩
    ⟨schoolbook_blk, by
      rw [show NameIdent.ofString "schoolbook" = 1520071206225646364 by decide];
      exact symb_schoolbook, fptr_schoolbook⟩
    ⟨kara_blk, by
      rw [show NameIdent.ofString "kara" = 19509908 by decide];
      exact symb_kara, fptr_kara⟩
    ⟨karatsuba_blk, by
      rw [show NameIdent.ofString "karatsuba" = 20879618926555796 by decide];
      exact symb_karatsuba, fptr_karatsuba⟩
  exact htab KIx.karatsuba

end CDKara
end Pilot
end CsemDirect
end SafeCompCert
