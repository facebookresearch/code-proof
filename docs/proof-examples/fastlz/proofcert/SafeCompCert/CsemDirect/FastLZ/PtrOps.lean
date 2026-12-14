import SafeCompCert.CsemDirect.WP.Ints

namespace SafeCompCert
namespace CsemDirect
namespace FastLZ

open CompCert WP

abbrev ptrAt (b : Block) (o : Ptrofs) (i : Nat) : Val :=
  .Vptr b (Ptrofs.add o (Ptrofs.repr i))

variable {ce : CompositeEnv} {m : Mem} {b : Block} {o : Ptrofs}
  {i j k n : Nat} {z : Int} {a a' a2 ai : Attr} {t t' : CType} {sg : Signedness}

theorem ptrofs_maxUnsigned_eq : Ptrofs.maxUnsigned = 18446744073709551615 := rfl

theorem ptrAt_zero (b : Block) (o : Ptrofs) : ptrAt b o 0 = .Vptr b o := by
  simp [ptrAt, Ptrofs.add, Ptrofs.repr, Wrd.add, Wrd.repr]

theorem unsigned_ptrAt (h : Ptrofs.unsigned o + i ≤ Ptrofs.maxUnsigned) :
    Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr i)) = Ptrofs.unsigned o + i :=
  unsigned_add_small o (by omega) (by rw [ptrofs_maxUnsigned_eq] at h; omega)

theorem ptrAt_inj (hi : Ptrofs.unsigned o + i ≤ Ptrofs.maxUnsigned)
    (hj : Ptrofs.unsigned o + j ≤ Ptrofs.maxUnsigned) (h : ptrAt b o i = ptrAt b o j) :
    i = j := by
  have h' := congrArg (fun v => match v with | .Vptr _ p => Ptrofs.unsigned p | _ => 0) h
  simp only [unsigned_ptrAt hi, unsigned_ptrAt hj] at h'
  omega

private theorem perm_nonempty {x : Int} {k : PermKind} {p : Permission}
    (h : Mem.perm m b x k p = true) : Mem.perm m b x k .Nonempty = true := by
  unfold Mem.perm permOrder' Permission.order at h ⊢
  cases hv : PMap.get b m.memAccess x k <;> simp [hv] at h ⊢
  cases p <;> cases ‹Permission› <;> simp_all [Permission.rank]

theorem weakValid_of_perm_range {p : Permission}
    (hp : ∀ x : Nat, x < n → Mem.perm m b (Ptrofs.unsigned o + x) .Cur p = true)
    (hn : 0 < n) (hi : i ≤ n) :
    Mem.weakValidPointer m b (Ptrofs.unsigned o + i) = true := by
  unfold Mem.weakValidPointer Mem.validPointer
  by_cases h : i < n
  · simp [perm_nonempty (hp i h)]
  · have h2 : i = n := by omega
    subst h2
    have hv := perm_nonempty (hp (i - 1) (by omega))
    have e : Ptrofs.unsigned o + ((i - 1 : Nat) : Int) = Ptrofs.unsigned o + i - 1 := by omega
    rw [e] at hv
    simp [hv]

theorem semCmp_vptr_same {p q : Ptrofs} (c : Comparison) :
    semCmp c (.Vptr b p) (.Tpointer t a) (.Vptr b q) (.Tpointer t' a') m =
      if Mem.weakValidPointer m b (Ptrofs.unsigned p) &&
         Mem.weakValidPointer m b (Ptrofs.unsigned q)
      then some (Val.ofBool (Ptrofs.cmpu c p q)) else none := by
  show cmpPtr m c (.Vptr b p) (.Vptr b q) = _
  unfold cmpPtr Val.cmpluBool
  simp [Archi.ptr64, Mem.weakValidPointer]

private theorem offset_beq (hi : Ptrofs.unsigned o + i ≤ Ptrofs.maxUnsigned)
    (hj : Ptrofs.unsigned o + j ≤ Ptrofs.maxUnsigned) :
    (Ptrofs.add o (Ptrofs.repr i) == Ptrofs.add o (Ptrofs.repr j)) = decide (i = j) := by
  by_cases h : i = j
  · subst h; simp
  · have ne : Ptrofs.add o (Ptrofs.repr i) ≠ Ptrofs.add o (Ptrofs.repr j) := fun e => h (by
      have := congrArg Ptrofs.unsigned e
      rw [unsigned_ptrAt hi, unsigned_ptrAt hj] at this; omega)
    simp [ne, h]

private theorem offset_ltu (hi : Ptrofs.unsigned o + i ≤ Ptrofs.maxUnsigned)
    (hj : Ptrofs.unsigned o + j ≤ Ptrofs.maxUnsigned) :
    Wrd.ltu (Ptrofs.add o (Ptrofs.repr i)) (Ptrofs.add o (Ptrofs.repr j)) = decide (i < j) := by
  unfold Wrd.ltu
  rw [show Wrd.unsigned (Ptrofs.add o (Ptrofs.repr i)) = Ptrofs.unsigned o + i from
        unsigned_ptrAt hi,
      show Wrd.unsigned (Ptrofs.add o (Ptrofs.repr j)) = Ptrofs.unsigned o + j from
        unsigned_ptrAt hj]
  by_cases h : i < j <;> simp [h] <;> omega

theorem semCmp_ptrAt (c : Comparison)
    (hwi : Mem.weakValidPointer m b (Ptrofs.unsigned o + i) = true)
    (hwj : Mem.weakValidPointer m b (Ptrofs.unsigned o + j) = true)
    (hi : Ptrofs.unsigned o + i ≤ Ptrofs.maxUnsigned)
    (hj : Ptrofs.unsigned o + j ≤ Ptrofs.maxUnsigned) :
    semCmp c (ptrAt b o i) (.Tpointer t a) (ptrAt b o j) (.Tpointer t' a') m =
      some (Val.ofBool (match c with
        | .Ceq => decide (i = j) | .Cne => decide (i ≠ j) | .Clt => decide (i < j)
        | .Cle => decide (i ≤ j) | .Cgt => decide (j < i) | .Cge => decide (j ≤ i))) := by
  rw [semCmp_vptr_same]
  simp only [unsigned_ptrAt hi, unsigned_ptrAt hj, hwi, hwj, Bool.and_true, ite_true]
  congr 2
  have hle : ∀ x y : Nat, decide (y < x) = !decide (x ≤ y) := fun x y => by
    by_cases h : x ≤ y <;> simp [h, Nat.not_lt] <;> omega
  cases c <;>
    simp [Ptrofs.cmpu, Wrd.cmpu, Wrd.eq, offset_beq hi hj, offset_ltu hi hj, offset_ltu hj hi,
      hle i j, hle j i]

theorem semLt_ptrAt (hwi : Mem.weakValidPointer m b (Ptrofs.unsigned o + i) = true)
    (hwj : Mem.weakValidPointer m b (Ptrofs.unsigned o + j) = true)
    (hi : Ptrofs.unsigned o + i ≤ Ptrofs.maxUnsigned)
    (hj : Ptrofs.unsigned o + j ≤ Ptrofs.maxUnsigned) :
    semBinaryOperation ce .Olt (ptrAt b o i) (.Tpointer t a) (ptrAt b o j)
      (.Tpointer t' a') m = some (Val.ofBool (decide (i < j))) :=
  by unfold semBinaryOperation; exact semCmp_ptrAt .Clt hwi hwj hi hj

theorem semLe_ptrAt (hwi : Mem.weakValidPointer m b (Ptrofs.unsigned o + i) = true)
    (hwj : Mem.weakValidPointer m b (Ptrofs.unsigned o + j) = true)
    (hi : Ptrofs.unsigned o + i ≤ Ptrofs.maxUnsigned)
    (hj : Ptrofs.unsigned o + j ≤ Ptrofs.maxUnsigned) :
    semBinaryOperation ce .Ole (ptrAt b o i) (.Tpointer t a) (ptrAt b o j)
      (.Tpointer t' a') m = some (Val.ofBool (decide (i ≤ j))) :=
  by unfold semBinaryOperation; exact semCmp_ptrAt .Cle hwi hwj hi hj

theorem semGt_ptrAt (hwi : Mem.weakValidPointer m b (Ptrofs.unsigned o + i) = true)
    (hwj : Mem.weakValidPointer m b (Ptrofs.unsigned o + j) = true)
    (hi : Ptrofs.unsigned o + i ≤ Ptrofs.maxUnsigned)
    (hj : Ptrofs.unsigned o + j ≤ Ptrofs.maxUnsigned) :
    semBinaryOperation ce .Ogt (ptrAt b o i) (.Tpointer t a) (ptrAt b o j)
      (.Tpointer t' a') m = some (Val.ofBool (decide (j < i))) :=
  by unfold semBinaryOperation; exact semCmp_ptrAt .Cgt hwi hwj hi hj

theorem semGe_ptrAt (hwi : Mem.weakValidPointer m b (Ptrofs.unsigned o + i) = true)
    (hwj : Mem.weakValidPointer m b (Ptrofs.unsigned o + j) = true)
    (hi : Ptrofs.unsigned o + i ≤ Ptrofs.maxUnsigned)
    (hj : Ptrofs.unsigned o + j ≤ Ptrofs.maxUnsigned) :
    semBinaryOperation ce .Oge (ptrAt b o i) (.Tpointer t a) (ptrAt b o j)
      (.Tpointer t' a') m = some (Val.ofBool (decide (j ≤ i))) :=
  by unfold semBinaryOperation; exact semCmp_ptrAt .Cge hwi hwj hi hj

theorem semEq_ptrAt (hwi : Mem.weakValidPointer m b (Ptrofs.unsigned o + i) = true)
    (hwj : Mem.weakValidPointer m b (Ptrofs.unsigned o + j) = true)
    (hi : Ptrofs.unsigned o + i ≤ Ptrofs.maxUnsigned)
    (hj : Ptrofs.unsigned o + j ≤ Ptrofs.maxUnsigned) :
    semBinaryOperation ce .Oeq (ptrAt b o i) (.Tpointer t a) (ptrAt b o j)
      (.Tpointer t' a') m = some (Val.ofBool (decide (i = j))) :=
  by unfold semBinaryOperation; exact semCmp_ptrAt .Ceq hwi hwj hi hj

theorem semNe_ptrAt (hwi : Mem.weakValidPointer m b (Ptrofs.unsigned o + i) = true)
    (hwj : Mem.weakValidPointer m b (Ptrofs.unsigned o + j) = true)
    (hi : Ptrofs.unsigned o + i ≤ Ptrofs.maxUnsigned)
    (hj : Ptrofs.unsigned o + j ≤ Ptrofs.maxUnsigned) :
    semBinaryOperation ce .One (ptrAt b o i) (.Tpointer t a) (ptrAt b o j)
      (.Tpointer t' a') m = some (Val.ofBool (decide (i ≠ j))) :=
  by unfold semBinaryOperation; exact semCmp_ptrAt .Cne hwi hwj hi hj

theorem ptrOffset_add (hk : (i : Int) + z = k) :
    Ptrofs.add (Ptrofs.add o (Ptrofs.repr i)) (Ptrofs.repr z) = Ptrofs.add o (Ptrofs.repr k) := by
  rw [ptrofs_add_add_repr, hk]

theorem ptrOffset_sub (hk : (i : Int) - z = k) :
    Ptrofs.sub (Ptrofs.add o (Ptrofs.repr i)) (Ptrofs.repr z) = Ptrofs.add o (Ptrofs.repr k) := by
  have e : Ptrofs.sub (Ptrofs.add o (Ptrofs.repr i)) (Ptrofs.repr z) =
      Ptrofs.add (Ptrofs.add o (Ptrofs.repr i)) (Ptrofs.repr (-z)) := by
    simp only [Ptrofs.sub, Ptrofs.add, Wrd.sub, Wrd.add, Ptrofs.repr, Wrd.repr,
      BitVec.sub_eq_add_neg, BitVec.ofInt_neg]
  rw [e, ptrofs_add_add_repr, show (i : Int) + -z = k by omega]

private theorem semAdd_ptrAt_ofInt (h : ptrofsOfInt sg (Wrd.repr 32 z) = Ptrofs.repr z)
    (hk : (i : Int) + z = k) :
    semBinaryOperation ce .Oadd (ptrAt b o i) (.Tpointer (.Tint .I8 .Unsigned a) a')
      (.Vint (Wrd.repr 32 z)) (.Tint .I32 sg ai) m = some (ptrAt b o k) := by
  show some (Val.Vptr b (Ptrofs.add (Ptrofs.add o (Ptrofs.repr i))
    (Ptrofs.mul (Ptrofs.repr 1) (ptrofsOfInt sg (Wrd.repr 32 z))))) = _
  rw [h, ptrofs_mul_repr, Int.one_mul, ptrOffset_add hk]

private theorem semSub_ptrAt_ofInt (h : ptrofsOfInt sg (Wrd.repr 32 z) = Ptrofs.repr z)
    (hk : (i : Int) - z = k) :
    semBinaryOperation ce .Osub (ptrAt b o i) (.Tpointer (.Tint .I8 .Unsigned a) a')
      (.Vint (Wrd.repr 32 z)) (.Tint .I32 sg ai) m = some (ptrAt b o k) := by
  show some (Val.Vptr b (Ptrofs.sub (Ptrofs.add o (Ptrofs.repr i))
    (Ptrofs.mul (Ptrofs.repr 1) (ptrofsOfInt sg (Wrd.repr 32 z))))) = _
  rw [h, ptrofs_mul_repr, Int.one_mul, ptrOffset_sub hk]

theorem semAdd_ptrAt_s32 (hz : SR 32 z) (hk : (i : Int) + z = k) :
    semBinaryOperation ce .Oadd (ptrAt b o i) (.Tpointer (.Tint .I8 .Unsigned a) a')
      (.Vint (Wrd.repr 32 z)) (.Tint .I32 .Signed ai) m = some (ptrAt b o k) :=
  semAdd_ptrAt_ofInt (by rw [ptrofsOfInt_signed]; exact ofInts_repr hz) hk

theorem semAdd_ptrAt_u32 (hz : UR 32 z) (hk : (i : Int) + z = k) :
    semBinaryOperation ce .Oadd (ptrAt b o i) (.Tpointer (.Tint .I8 .Unsigned a) a')
      (.Vint (Wrd.repr 32 z)) (.Tint .I32 .Unsigned ai) m = some (ptrAt b o k) :=
  semAdd_ptrAt_ofInt (by rw [ptrofsOfInt_unsigned]; exact ofIntu_repr hz) hk

theorem semSub_ptrAt_s32 (hz : SR 32 z) (hk : (i : Int) - z = k) :
    semBinaryOperation ce .Osub (ptrAt b o i) (.Tpointer (.Tint .I8 .Unsigned a) a')
      (.Vint (Wrd.repr 32 z)) (.Tint .I32 .Signed ai) m = some (ptrAt b o k) :=
  semSub_ptrAt_ofInt (by rw [ptrofsOfInt_signed]; exact ofInts_repr hz) hk

theorem semSub_ptrAt_u32 (hz : UR 32 z) (hk : (i : Int) - z = k) :
    semBinaryOperation ce .Osub (ptrAt b o i) (.Tpointer (.Tint .I8 .Unsigned a) a')
      (.Vint (Wrd.repr 32 z)) (.Tint .I32 .Unsigned ai) m = some (ptrAt b o k) :=
  semSub_ptrAt_ofInt (by rw [ptrofsOfInt_unsigned]; exact ofIntu_repr hz) hk

theorem semAdd_ptrAt_u32_nat (hn : n < 4294967296) :
    semBinaryOperation ce .Oadd (ptrAt b o i) (.Tpointer (.Tint .I8 .Unsigned a) a')
      (.Vint (Wrd.repr 32 n)) (.Tint .I32 .Unsigned ai) m = some (ptrAt b o (i + n)) :=
  semAdd_ptrAt_u32 (by constructor <;> omega) (by omega)

theorem semAdd_ptrAt_s32_nat (hn : n ≤ 2147483647) :
    semBinaryOperation ce .Oadd (ptrAt b o i) (.Tpointer (.Tint .I8 .Unsigned a) a')
      (.Vint (Wrd.repr 32 n)) (.Tint .I32 .Signed ai) m = some (ptrAt b o (i + n)) :=
  semAdd_ptrAt_s32 (by constructor <;> omega) (by omega)

theorem semSub_ptrAt_u32_nat (hn : n < 4294967296) (h : n ≤ i) :
    semBinaryOperation ce .Osub (ptrAt b o i) (.Tpointer (.Tint .I8 .Unsigned a) a')
      (.Vint (Wrd.repr 32 n)) (.Tint .I32 .Unsigned ai) m = some (ptrAt b o (i - n)) :=
  semSub_ptrAt_u32 (by constructor <;> omega) (by omega)

theorem semSub_ptrAt_s32_nat (hn : n ≤ 2147483647) (h : n ≤ i) :
    semBinaryOperation ce .Osub (ptrAt b o i) (.Tpointer (.Tint .I8 .Unsigned a) a')
      (.Vint (Wrd.repr 32 n)) (.Tint .I32 .Signed ai) m = some (ptrAt b o (i - n)) :=
  semSub_ptrAt_s32 (by constructor <;> omega) (by omega)

theorem semIncr_ptrAt :
    semIncrdecr ce .Incr (ptrAt b o i) (.Tpointer (.Tint .I8 .Unsigned a) a') m =
      some (ptrAt b o (i + 1)) :=
  semAdd_ptrAt_s32 (z := 1) (by decide) (by omega)

theorem semDecr_ptrAt (h : 1 ≤ i) :
    semIncrdecr ce .Decr (ptrAt b o i) (.Tpointer (.Tint .I8 .Unsigned a) a') m =
      some (ptrAt b o (i - 1)) :=
  semSub_ptrAt_s32 (z := 1) (by decide) (by omega)

theorem semAdd_base_s32 (hz : SR 32 z) (hk : z = k) :
    semBinaryOperation ce .Oadd (.Vptr b o) (.Tpointer (.Tint .I8 .Unsigned a) a')
      (.Vint (Wrd.repr 32 z)) (.Tint .I32 .Signed ai) m = some (ptrAt b o k) := by
  have h := semAdd_ptrAt_s32 (ce := ce) (m := m) (b := b) (o := o) (i := 0) (k := k) (a := a) (a' := a') (ai := ai) hz (by omega)
  rwa [ptrAt_zero] at h

theorem semAdd_base_u32 (hz : UR 32 z) (hk : z = k) :
    semBinaryOperation ce .Oadd (.Vptr b o) (.Tpointer (.Tint .I8 .Unsigned a) a')
      (.Vint (Wrd.repr 32 z)) (.Tint .I32 .Unsigned ai) m = some (ptrAt b o k) := by
  have h := semAdd_ptrAt_u32 (ce := ce) (m := m) (b := b) (o := o) (i := 0) (k := k) (a := a) (a' := a') (ai := ai) hz (by omega)
  rwa [ptrAt_zero] at h

theorem semIncr_base :
    semIncrdecr ce .Incr (.Vptr b o) (.Tpointer (.Tint .I8 .Unsigned a) a') m =
      some (ptrAt b o 1) := by
  have h := semIncr_ptrAt (ce := ce) (m := m) (b := b) (o := o) (i := 0) (a := a) (a' := a')
  rwa [ptrAt_zero] at h

private theorem offset_eq_repr (i : Nat) :
    Ptrofs.add o (Ptrofs.repr i) = Ptrofs.repr (Ptrofs.unsigned o + i) := by
  have h := ptrofs_add_repr (Ptrofs.unsigned o) (i : Int)
  rwa [ptrofs_repr_unsigned] at h

private theorem offset_sub_offset :
    Ptrofs.sub (Ptrofs.add o (Ptrofs.repr j)) (Ptrofs.add o (Ptrofs.repr i)) =
      Ptrofs.repr ((j : Int) - i) := by
  rw [offset_eq_repr, offset_eq_repr]
  show Wrd.sub (Wrd.repr 64 (Ptrofs.unsigned o + j)) (Wrd.repr 64 (Ptrofs.unsigned o + i)) = _
  rw [sub_repr]
  rw [show Ptrofs.unsigned o + (j : Int) - (Ptrofs.unsigned o + i) = (j : Int) - i by omega]
  rfl

private theorem divs_one (x : Ptrofs) : Wrd.divs x (Ptrofs.repr 1) = x := by
  unfold Wrd.divs zquot
  simp [Ptrofs.repr, Wrd.signed, Wrd.repr]

theorem semSub_ptrAt :
    semBinaryOperation ce .Osub (ptrAt b o j) (.Tpointer (.Tint .I8 .Unsigned a) a')
      (ptrAt b o i) (.Tpointer t a2) m = some (.Vlong (Wrd.repr 64 ((j : Int) - i))) := by
  show (if b == b then
      if 0 < (1 : Int) && (1 : Int) ≤ Ptrofs.maxSigned then
        some (Val.Vptrofs (Wrd.divs
          (Ptrofs.sub (Ptrofs.add o (Ptrofs.repr j)) (Ptrofs.add o (Ptrofs.repr i)))
          (Ptrofs.repr 1)))
      else none else none) = _
  rw [show (0 < (1 : Int) && (1 : Int) ≤ Ptrofs.maxSigned) = true from rfl]
  simp only [beq_self_eq_true, ite_true, divs_one, offset_sub_offset, Val.Vptrofs,
    Archi.ptr64, Ptrofs.toInt64]
  exact congrArg (fun x => some (Val.Vlong x)) (repr_unsigned_repr (by decide : 64 ≤ 64) _)

theorem semSub_ptrAt_of_le (h : i ≤ j) :
    semBinaryOperation ce .Osub (ptrAt b o j) (.Tpointer (.Tint .I8 .Unsigned a) a')
      (ptrAt b o i) (.Tpointer t a2) m = some (.Vlong (Wrd.repr 64 (j - i))) := by
  rw [semSub_ptrAt, show (j : Int) - i = ((j - i : Nat) : Int) by omega]

theorem semSub_ptrAt_base :
    semBinaryOperation ce .Osub (ptrAt b o i) (.Tpointer (.Tint .I8 .Unsigned a) a')
      (.Vptr b o) (.Tpointer t a2) m = some (.Vlong (Wrd.repr 64 i)) := by
  have h := semSub_ptrAt_of_le (ce := ce) (m := m) (b := b) (o := o) (j := i) (i := 0) (a := a) (a' := a') (a2 := a2) (t := t) (by omega)
  simpa [ptrAt_zero] using h

theorem semSub_ptrAt_ne {b' : Block} (h : b ≠ b') :
    semBinaryOperation ce .Osub (ptrAt b o j) (.Tpointer (.Tint .I8 .Unsigned a) a')
      (ptrAt b' o i) (.Tpointer t a2) m = none := by
  show (if b == b' then
      if 0 < (1 : Int) && (1 : Int) ≤ Ptrofs.maxSigned then
        some (Val.Vptrofs (Wrd.divs
          (Ptrofs.sub (Ptrofs.add o (Ptrofs.repr j)) (Ptrofs.add o (Ptrofs.repr i)))
          (Ptrofs.repr 1)))
      else none else none) = none
  simp [h]

theorem semCast_vptr {p : Ptrofs} :
    semCast (.Vptr b p) (.Tpointer t a) (.Tpointer t' a') m = some (.Vptr b p) := rfl

theorem semCast_long_i32 :
    semCast (.Vlong (Wrd.repr 64 z)) (.Tlong .Signed a) (.Tint .I32 sg a') m =
      some (.Vint (Wrd.repr 32 z)) := by
  show some (Val.Vint (castIntInt .I32 sg (Wrd.repr 32 (Wrd.unsigned (Wrd.repr 64 z))))) = _
  simp [castIntInt, repr_unsigned_repr (by decide : 32 ≤ 64)]

theorem semLe_u32_long {d : Int} (hz : UR 32 z) (hd : SR 64 d) :
    semBinaryOperation ce .Ole (.Vint (Wrd.repr 32 z)) (.Tint .I32 .Unsigned a)
      (.Vlong (Wrd.repr 64 d)) (.Tlong .Signed a') m =
      some (Val.ofBool (decide (z ≤ d))) := by
  show some (Val.ofBool (Wrd.cmp .Cle (castIntLong .Unsigned (Wrd.repr 32 z))
    (Wrd.repr 64 d))) = _
  have hz64 : SR 64 z := by obtain ⟨h1, h2⟩ := hz; constructor <;> omega
  rw [castIntLong_u hz]
  simp [Wrd.cmp, lt_repr (by decide : 0 < 64) hd hz64, not_decide_lt]

end FastLZ
end CsemDirect
end SafeCompCert
