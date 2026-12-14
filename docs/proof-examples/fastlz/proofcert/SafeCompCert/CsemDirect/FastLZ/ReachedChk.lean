import SafeCompCert.CsemDirect.Exec.CkEq
import SafeCompCert.Testing.FastLZSpec

namespace SafeCompCert.CsemDirect.FastLZ.Reached

open CompCert SafeCompCert SafeCompCert.CsemTCB
open SafeCompCert.Testing.FastLZSpec

def argVal (args : List Val) (i : Nat) : Val := (args[i]?).getD .Vundef

def argBlk (args : List Val) (i : Nat) : Block :=
  match argVal args i with
  | .Vptr b _ => b
  | _ => 0

def argOfs (args : List Val) (i : Nat) : Ptrofs :=
  match argVal args i with
  | .Vptr _ o => o
  | _ => Ptrofs.zero

def pointerB : Val → Bool
  | .Vptr _ _ => true
  | .Vlong n => decide (n = 0)
  | _ => false

theorem pointerArg_of_B {v : Val} (h : pointerB v = true) : PointerArg v := by
  cases v <;> simp only [pointerB, Bool.false_eq_true] at h
  · exact .inr (by rw [of_decide_eq_true h])
  · exact .inl ⟨_, _, rfl⟩

def readBytes (m : Mem) (b : Block) (o : Int) : Nat → List Nat
  | 0 => []
  | n + 1 =>
      (match Mem.load .Mint8unsigned m b o with
       | some (.Vint v) => (Wrd.unsigned v).toNat
       | _ => 0) :: readBytes m b (o + 1) n

theorem readBytes_length (m : Mem) (b : Block) (o : Int) (n : Nat) :
    (readBytes m b o n).length = n := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih => simp [readBytes, ih]

def bytesB (m : Mem) (b : Block) (o : Int) : List Nat → Bool
  | [] => true
  | x :: xs => decide (x < 256) &&
      decide (Mem.load .Mint8unsigned m b o = some (.Vint (Wrd.repr 32 x))) &&
      bytesB m b (o + 1) xs

theorem bytesAt_of_B {m : Mem} {b : Block} {o : Int} {bs : List Nat}
    (h : bytesB m b o bs = true) : BytesAt m b o bs := by
  induction bs generalizing o with
  | nil => exact ⟨fun x hx => absurd hx List.not_mem_nil,
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | cons x xs ih =>
      simp only [bytesB, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hx, hload⟩, hrest⟩ := h
      have hxs := ih hrest
      refine ⟨fun y hy => ?_, fun i hi => ?_⟩
      · cases List.mem_cons.mp hy with
        | inl hy => rw [hy]; exact hx
        | inr hy => exact hxs.bytes y hy
      · cases i with
        | zero => simpa using hload
        | succ i =>
            have := hxs.load i (by simpa using hi)
            have e : o + ((i + 1 : Nat) : Int) = (o + 1) + (i : Int) := by
              push_cast; omega
            rw [e]
            exact this

def writableB (m : Mem) (b : Block) (o : Int) : Nat → Bool
  | 0 => true
  | n + 1 => Mem.validAccess m .Mint8unsigned b o .Writable &&
      writableB m b (o + 1) n

theorem writable_of_B {m : Mem} {b : Block} {o : Int} {n : Nat}
    (h : writableB m b o n = true) : WritableBytes m b o n := by
  induction n generalizing o with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
      simp only [writableB, Bool.and_eq_true] at h
      intro i hi
      cases i with
      | zero => simpa using h.1
      | succ i =>
          have e : o + ((i + 1 : Nat) : Int) = (o + 1) + (i : Int) := by
            push_cast; omega
          rw [e]
          exact ih h.2 i (by omega)

def compressVars (m : Mem) (args : List Val) (i j n cap : Nat) : CompressVarsC where
  bi := argBlk args i
  oi := argOfs args i
  bo := argBlk args j
  oo := argOfs args j
  input := readBytes m (argBlk args i) (Ptrofs.unsigned (argOfs args i)) n
  cap := cap

def compressBuffersB (m : Mem) (args : List Val) (i j n cap : Nat) : Bool :=
  decide (1 ≤ n) && decide (n + n / 32 + 2 ≤ cap) &&
  decide (n + n / 32 + 2 ≤ 2147483647) &&
  decide (argBlk args i ≠ argBlk args j) &&
  decide (Ptrofs.unsigned (argOfs args i) + n ≤ Ptrofs.maxUnsigned) &&
  decide (Ptrofs.unsigned (argOfs args j) + cap ≤ Ptrofs.maxUnsigned) &&
  bytesB m (argBlk args i) (Ptrofs.unsigned (argOfs args i))
    (readBytes m (argBlk args i) (Ptrofs.unsigned (argOfs args i)) n) &&
  writableB m (argBlk args j) (Ptrofs.unsigned (argOfs args j)) cap

theorem compressBuffers_of_B {m : Mem} {args : List Val} {i j n cap : Nat}
    (h : compressBuffersB m args i j n cap = true) :
    CompressBuffersC m (compressVars m args i j n cap) := by
  simp only [compressBuffersB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  have hlen : (compressVars m args i j n cap).input.length = n :=
    readBytes_length _ _ _ _
  exact ⟨bytesAt_of_B h7, writable_of_B h8, .inl h4, by rw [hlen]; exact h2,
    by rw [hlen]; exact h5, h6, by rw [hlen]; exact h1, by rw [hlen]; exact h3⟩

def compressLevelB (lvl n cap : Nat) (m : Mem) (args : List Val) : Bool :=
  decide (args = [.Vint (Wrd.repr 32 lvl), .Vptr (argBlk args 1) (argOfs args 1),
      .Vint (Wrd.repr 32 n), .Vptr (argBlk args 3) (argOfs args 3)]) &&
    compressBuffersB m args 1 3 n cap

theorem compressLevelB_sound {lvl n cap : Nat} {m : Mem} {args : List Val}
    (h : compressLevelB lvl n cap m args = true) :
    ∃ x, CompressLevelPreC lvl m args x := by
  simp only [compressLevelB, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨compressVars m args 1 3 n cap, ?_, compressBuffers_of_B h.2⟩
  have hlen : (compressVars m args 1 3 n cap).input.length = n :=
    readBytes_length _ _ _ _
  rw [hlen]; exact h.1

def compressB (n cap : Nat) (m : Mem) (args : List Val) : Bool :=
  decide (args = [.Vptr (argBlk args 0) (argOfs args 0), .Vint (Wrd.repr 32 n),
      .Vptr (argBlk args 2) (argOfs args 2)]) &&
    compressBuffersB m args 0 2 n cap

theorem compressB_sound {n cap : Nat} {m : Mem} {args : List Val}
    (h : compressB n cap m args = true) : ∃ x, CompressPreC m args x := by
  simp only [compressB, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨compressVars m args 0 2 n cap, ?_, compressBuffers_of_B h.2⟩
  have hlen : (compressVars m args 0 2 n cap).input.length = n :=
    readBytes_length _ _ _ _
  rw [hlen]; exact h.1

def decompressB (n maxout : Nat) (m : Mem) (args : List Val) : Bool :=
  decide (args = [.Vptr (argBlk args 0) (argOfs args 0), .Vint (Wrd.repr 32 n),
      .Vptr (argBlk args 2) (argOfs args 2), .Vint (Wrd.repr 32 maxout)]) &&
  decide (2 ≤ n) && decide (n ≤ 2147483647) && decide (maxout ≤ 2147483647) &&
  decide (argBlk args 0 ≠ argBlk args 2) &&
  decide (Ptrofs.unsigned (argOfs args 0) + n ≤ Ptrofs.maxUnsigned) &&
  decide (Ptrofs.unsigned (argOfs args 2) + maxout ≤ Ptrofs.maxUnsigned) &&
  bytesB m (argBlk args 0) (Ptrofs.unsigned (argOfs args 0))
    (readBytes m (argBlk args 0) (Ptrofs.unsigned (argOfs args 0)) n) &&
  writableB m (argBlk args 2) (Ptrofs.unsigned (argOfs args 2)) maxout

theorem decompressB_sound {n maxout : Nat} {m : Mem} {args : List Val}
    (h : decompressB n maxout m args = true) : ∃ x, DecompressPreC m args x := by
  simp only [decompressB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨⟨argBlk args 0, argOfs args 0, argBlk args 2, argOfs args 2,
    readBytes m (argBlk args 0) (Ptrofs.unsigned (argOfs args 0)) n, maxout⟩,
    ?_, bytesAt_of_B h7, writable_of_B h8, .inl h4, ?_, h6, ?_, ?_, h3⟩ <;>
    simp only [readBytes_length]
  · exact h0
  · exact h5
  · exact h1
  · exact h2

def invalidLevelB (_m : Mem) (args : List Val) : Bool :=
  decide (args = [.Vint (Wrd.repr 32 (3 : Int)), argVal args 1,
      .Vint (Wrd.repr 32 (64 : Int)), argVal args 3]) &&
    pointerB (argVal args 1) && pointerB (argVal args 3)

theorem invalidLevelB_sound {m : Mem} {args : List Val}
    (h : invalidLevelB m args = true) : ∃ x, InvalidLevelPreC m args x := by
  simp only [invalidLevelB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨⟨3, argVal args 1, 64, argVal args 3⟩, h.1.1, by dsimp only []; simp [IsIntC], by dsimp only []; simp [IsIntC],
    by dsimp only []; simp [IsIntC], pointerArg_of_B h.1.2, pointerArg_of_B h.2⟩

def compressLevelZeroB (lvl : Nat) (_m : Mem) (args : List Val) : Bool :=
  decide (args = [.Vint (Wrd.repr 32 lvl), argVal args 1,
      .Vint (Wrd.repr 32 (0 : Int)), argVal args 3]) &&
    pointerB (argVal args 1) && pointerB (argVal args 3)

theorem compressLevelZeroB_sound {lvl : Nat} {m : Mem} {args : List Val}
    (h : compressLevelZeroB lvl m args = true) :
    ∃ x, CompressLevelZeroPreC lvl m args x := by
  simp only [compressLevelZeroB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨⟨argVal args 1, 0, argVal args 3⟩, h.1.1, by dsimp only []; simp [IsIntC], rfl,
    pointerArg_of_B h.1.2, pointerArg_of_B h.2⟩

def compressZeroB (_m : Mem) (args : List Val) : Bool :=
  decide (args = [argVal args 0, .Vint (Wrd.repr 32 (0 : Int)), argVal args 2]) &&
    pointerB (argVal args 0) && pointerB (argVal args 2)

theorem compressZeroB_sound {m : Mem} {args : List Val}
    (h : compressZeroB m args = true) : ∃ x, CompressZeroPreC m args x := by
  simp only [compressZeroB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨⟨argVal args 0, 0, argVal args 2⟩, h.1.1, by dsimp only []; simp [IsIntC], rfl,
    pointerArg_of_B h.1.2, pointerArg_of_B h.2⟩

def compressLevelNegativeB (lvl : Nat) (m : Mem) (args : List Val) : Bool :=
  decide (args = [.Vint (Wrd.repr 32 lvl), argVal args 1,
      .Vint (Wrd.repr 32 (-1 : Int)), .Vptr (argBlk args 3) (argOfs args 3)]) &&
    pointerB (argVal args 1) &&
    writableB m (argBlk args 3) (Ptrofs.unsigned (argOfs args 3)) 1

theorem compressLevelNegativeB_sound {lvl : Nat} {m : Mem} {args : List Val}
    (h : compressLevelNegativeB lvl m args = true) :
    ∃ x, CompressLevelNegativePreC lvl m args x := by
  simp only [compressLevelNegativeB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨⟨argVal args 1, -1, argBlk args 3, argOfs args 3⟩, h.1.1,
    by dsimp only []; simp [IsIntC], by dsimp only []; simp [IsIntC],
    pointerArg_of_B h.1.2, writable_of_B h.2⟩

def compressNegativeB (m : Mem) (args : List Val) : Bool :=
  decide (args = [argVal args 0, .Vint (Wrd.repr 32 (-1 : Int)),
      .Vptr (argBlk args 2) (argOfs args 2)]) &&
    pointerB (argVal args 0) &&
    writableB m (argBlk args 2) (Ptrofs.unsigned (argOfs args 2)) 1

theorem compressNegativeB_sound {m : Mem} {args : List Val}
    (h : compressNegativeB m args = true) :
    ∃ x, CompressNegativePreC m args x := by
  simp only [compressNegativeB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨⟨argVal args 0, -1, argBlk args 2, argOfs args 2⟩, h.1.1,
    by dsimp only []; simp [IsIntC], by dsimp only []; simp [IsIntC],
    pointerArg_of_B h.1.2, writable_of_B h.2⟩

def decompressRejectedB (_m : Mem) (args : List Val) : Bool :=
  decide (args = [argVal args 0, .Vint (Wrd.repr 32 (1 : Int)), argVal args 2,
      .Vint (Wrd.repr 32 (64 : Int))]) &&
    pointerB (argVal args 0) && pointerB (argVal args 2)

theorem decompressRejectedB_sound {m : Mem} {args : List Val}
    (h : decompressRejectedB m args = true) :
    ∃ x, DecompressRejectedPreC m args x := by
  simp only [decompressRejectedB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨⟨argVal args 0, 1, argVal args 2, 64⟩, h.1.1, by dsimp only []; simp [IsIntC], by dsimp only []; simp [IsIntC],
    .inl (by dsimp only []; simp [IsIntC]), pointerArg_of_B h.1.2, pointerArg_of_B h.2⟩

end SafeCompCert.CsemDirect.FastLZ.Reached
