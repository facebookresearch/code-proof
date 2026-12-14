import SafeCompCert.CsemDirect.Pilot.CDKaraProg
import SafeCompCert.CsemDirect.WP.Tactics
import SafeCompCert.CsemDirect.WP.LocalMem
import SafeCompCert.CsemDirect.WP.SpecImp
import SafeCompCert.CsemDirect.AnyClient.Ctx
import SafeCompCert.Testing.CDKaratsubaCsemSpec

namespace SafeCompCert
namespace CsemDirect
namespace Pilot
namespace CDKara

open CompCert SafeCompCert.Testing.CDKaratsubaSrc
open WP

open SafeCompCert.Testing.CDBigNumSpec (val Digits)

def needK : Nat → Nat
  | 0 => 0
  | m + 1 =>
    if m + 1 < 4 then 0
    else
      let h := (m + 1) / 2
      let hi := (m + 1) - h
      max (max (needK h) (needK hi)) (4 * hi + 4 + needK (hi + 1))

def DisjK (b₁ : Block) (o₁ : Int) (n₁ : Nat) (b₂ : Block) (o₂ : Int) (n₂ : Nat) : Prop :=
  b₁ ≠ b₂ ∨ o₁ + 4 * n₁ ≤ o₂ ∨ o₂ + 4 * n₂ ≤ o₁

structure AddNumVars where
  xb : Block
  xo : Ptrofs
  xl : List Int
  yb : Block
  yo : Ptrofs
  yl : List Int
  rb : Block
  ro : Ptrofs
  base : Int

def addNumSpecI : WP.Spec where
  X := AddNumVars
  Pre := fun m args x =>
    args = [.Vptr x.xb x.xo, .Vint (Wrd.repr 32 x.xl.length), .Vptr x.yb x.yo,
      .Vint (Wrd.repr 32 x.yl.length), .Vptr x.rb x.ro, .Vint (Wrd.repr 32 x.base)] ∧
    x.xl.length ≤ x.yl.length ∧
    ArrayRO m x.xb (Ptrofs.unsigned x.xo) x.xl ∧
    ArrayRO m x.yb (Ptrofs.unsigned x.yo) x.yl ∧
    WritableAt m x.rb (Ptrofs.unsigned x.ro) (x.yl.length + 1) ∧
    Ptrofs.unsigned x.xo + 4 * x.xl.length ≤ Ptrofs.maxUnsigned + 1 ∧
    Ptrofs.unsigned x.yo + 4 * x.yl.length ≤ Ptrofs.maxUnsigned + 1 ∧
    Ptrofs.unsigned x.ro + 4 * (x.yl.length + 1) ≤ Ptrofs.maxUnsigned + 1 ∧
    DisjK x.rb (Ptrofs.unsigned x.ro) (x.yl.length + 1) x.xb (Ptrofs.unsigned x.xo) x.xl.length ∧
    DisjK x.rb (Ptrofs.unsigned x.ro) (x.yl.length + 1) x.yb (Ptrofs.unsigned x.yo) x.yl.length ∧
    x.yl.length ≤ 2147483647 ∧ IsInt x.base ∧ 2 ≤ x.base ∧ x.base ≤ 46340 ∧
    Digits x.base x.xl ∧ Digits x.base x.yl
  Post := fun x _ m t v m' =>
    t = E0 ∧ v = .Vundef ∧
      (∃ rl, ArrayAt m' x.rb (Ptrofs.unsigned x.ro) rl ∧ rl.length = x.yl.length + 1 ∧
        val x.base rl = val x.base x.xl + val x.base x.yl ∧ Digits x.base rl) ∧
      Modifies (locRange x.rb (Ptrofs.unsigned x.ro)
        (Ptrofs.unsigned x.ro + 4 * (x.yl.length + 1))) m m' ∧
      PermsGe (locRange x.rb (Ptrofs.unsigned x.ro)
        (Ptrofs.unsigned x.ro + 4 * (x.yl.length + 1))) m m'

structure SubNumVars where
  rb : Block
  ro : Ptrofs
  rl : List Int
  sb : Block
  so : Ptrofs
  sl : List Int
  base : Int

def subNumSpecI : WP.Spec where
  X := SubNumVars
  Pre := fun m args x =>
    args = [.Vptr x.rb x.ro, .Vint (Wrd.repr 32 x.rl.length), .Vptr x.sb x.so,
      .Vint (Wrd.repr 32 x.sl.length), .Vint (Wrd.repr 32 x.base)] ∧
    x.sl.length ≤ x.rl.length ∧
    ArrayAt m x.rb (Ptrofs.unsigned x.ro) x.rl ∧
    ArrayRO m x.sb (Ptrofs.unsigned x.so) x.sl ∧
    Ptrofs.unsigned x.ro + 4 * x.rl.length ≤ Ptrofs.maxUnsigned + 1 ∧
    Ptrofs.unsigned x.so + 4 * x.sl.length ≤ Ptrofs.maxUnsigned + 1 ∧
    DisjK x.rb (Ptrofs.unsigned x.ro) x.rl.length x.sb (Ptrofs.unsigned x.so) x.sl.length ∧
    x.rl.length ≤ 2147483647 ∧ IsInt x.base ∧ 2 ≤ x.base ∧ x.base ≤ 46340 ∧
    Digits x.base x.rl ∧ Digits x.base x.sl ∧
    val x.base x.sl ≤ val x.base x.rl
  Post := fun x _ m t v m' =>
    t = E0 ∧ v = .Vundef ∧
      (∃ rl', ArrayAt m' x.rb (Ptrofs.unsigned x.ro) rl' ∧ rl'.length = x.rl.length ∧
        val x.base rl' = val x.base x.rl - val x.base x.sl ∧ Digits x.base rl') ∧
      Modifies (locRange x.rb (Ptrofs.unsigned x.ro)
        (Ptrofs.unsigned x.ro + 4 * x.rl.length)) m m' ∧
      PermsGe (locRange x.rb (Ptrofs.unsigned x.ro)
        (Ptrofs.unsigned x.ro + 4 * x.rl.length)) m m'

structure AddShiftedVars where
  rb : Block
  ro : Ptrofs
  rl : List Int
  sb : Block
  so : Ptrofs
  sl : List Int
  k : Nat
  base : Int

def addShiftedSpecI : WP.Spec where
  X := AddShiftedVars
  Pre := fun m args x =>
    args = [.Vptr x.rb x.ro, .Vint (Wrd.repr 32 x.rl.length), .Vptr x.sb x.so,
      .Vint (Wrd.repr 32 x.sl.length), .Vint (Wrd.repr 32 x.k), .Vint (Wrd.repr 32 x.base)] ∧
    ArrayAt m x.rb (Ptrofs.unsigned x.ro) x.rl ∧
    ArrayRO m x.sb (Ptrofs.unsigned x.so) x.sl ∧
    Ptrofs.unsigned x.ro + 4 * x.rl.length ≤ Ptrofs.maxUnsigned + 1 ∧
    Ptrofs.unsigned x.so + 4 * x.sl.length ≤ Ptrofs.maxUnsigned + 1 ∧
    DisjK x.rb (Ptrofs.unsigned x.ro) x.rl.length x.sb (Ptrofs.unsigned x.so) x.sl.length ∧
    x.rl.length ≤ 2147483647 ∧ x.sl.length ≤ 2147483647 ∧ x.k ≤ 2147483647 ∧ IsInt x.base ∧ 2 ≤ x.base ∧ x.base ≤ 46340 ∧
    Digits x.base x.rl ∧ Digits x.base x.sl ∧
    val x.base x.rl + x.base ^ x.k * val x.base x.sl < x.base ^ x.rl.length
  Post := fun x _ m t v m' =>
    t = E0 ∧ v = .Vundef ∧
      (∃ rl', ArrayAt m' x.rb (Ptrofs.unsigned x.ro) rl' ∧ rl'.length = x.rl.length ∧
        val x.base rl' = val x.base x.rl + x.base ^ x.k * val x.base x.sl ∧
        Digits x.base rl') ∧
      Modifies (locRange x.rb (Ptrofs.unsigned x.ro)
        (Ptrofs.unsigned x.ro + 4 * x.rl.length)) m m' ∧
      PermsGe (locRange x.rb (Ptrofs.unsigned x.ro)
        (Ptrofs.unsigned x.ro + 4 * x.rl.length)) m m'

structure SchoolVars where
  xb : Block
  xo : Ptrofs
  xl : List Int
  yb : Block
  yo : Ptrofs
  yl : List Int
  rb : Block
  ro : Ptrofs
  base : Int

def schoolbookSpecI : WP.Spec where
  X := SchoolVars
  Pre := fun m args x =>
    args = [.Vptr x.xb x.xo, .Vptr x.yb x.yo, .Vptr x.rb x.ro,
      .Vint (Wrd.repr 32 x.xl.length), .Vint (Wrd.repr 32 x.base)] ∧
    x.yl.length = x.xl.length ∧
    ArrayRO m x.xb (Ptrofs.unsigned x.xo) x.xl ∧
    ArrayRO m x.yb (Ptrofs.unsigned x.yo) x.yl ∧
    WritableAt m x.rb (Ptrofs.unsigned x.ro) (2 * x.xl.length) ∧
    Ptrofs.unsigned x.xo + 4 * x.xl.length ≤ Ptrofs.maxUnsigned + 1 ∧
    Ptrofs.unsigned x.yo + 4 * x.yl.length ≤ Ptrofs.maxUnsigned + 1 ∧
    Ptrofs.unsigned x.ro + 4 * (2 * x.xl.length) ≤ Ptrofs.maxUnsigned + 1 ∧
    DisjK x.rb (Ptrofs.unsigned x.ro) (2 * x.xl.length) x.xb (Ptrofs.unsigned x.xo) x.xl.length ∧
    DisjK x.rb (Ptrofs.unsigned x.ro) (2 * x.xl.length) x.yb (Ptrofs.unsigned x.yo) x.yl.length ∧
    2 * x.xl.length ≤ 2147483647 ∧ 2 ≤ x.base ∧ x.base ≤ 46340 ∧
    Digits x.base x.xl ∧ Digits x.base x.yl
  Post := fun x _ m t v m' =>
    t = E0 ∧ v = .Vundef ∧
      (∃ rl, ArrayAt m' x.rb (Ptrofs.unsigned x.ro) rl ∧ rl.length = 2 * x.xl.length ∧
        val x.base rl = val x.base x.xl * val x.base x.yl ∧ Digits x.base rl) ∧
      Modifies (locRange x.rb (Ptrofs.unsigned x.ro)
        (Ptrofs.unsigned x.ro + 4 * (2 * x.xl.length))) m m' ∧
      PermsGe (locRange x.rb (Ptrofs.unsigned x.ro)
        (Ptrofs.unsigned x.ro + 4 * (2 * x.xl.length))) m m'

structure KaraVars where
  xb : Block
  xo : Ptrofs
  xl : List Int
  yb : Block
  yo : Ptrofs
  yl : List Int
  rb : Block
  ro : Ptrofs
  m : Nat
  wb : Block
  wo : Ptrofs
  wlen : Nat
  base : Int

def karaSpecI : WP.Spec where
  X := KaraVars
  Pre := fun mm args x =>
    args = [.Vptr x.xb x.xo, .Vptr x.yb x.yo, .Vptr x.rb x.ro, .Vint (Wrd.repr 32 x.m),
      .Vptr x.wb x.wo, .Vint (Wrd.repr 32 x.base)] ∧
    x.xl.length = x.m ∧ x.yl.length = x.m ∧ needK x.m ≤ x.wlen ∧
    ArrayRO mm x.xb (Ptrofs.unsigned x.xo) x.xl ∧
    ArrayRO mm x.yb (Ptrofs.unsigned x.yo) x.yl ∧
    WritableAt mm x.rb (Ptrofs.unsigned x.ro) (2 * x.m) ∧
    WritableAt mm x.wb (Ptrofs.unsigned x.wo) x.wlen ∧
    Ptrofs.unsigned x.xo + 4 * x.m ≤ Ptrofs.maxUnsigned + 1 ∧
    Ptrofs.unsigned x.yo + 4 * x.m ≤ Ptrofs.maxUnsigned + 1 ∧
    Ptrofs.unsigned x.ro + 4 * (2 * x.m) ≤ Ptrofs.maxUnsigned + 1 ∧
    Ptrofs.unsigned x.wo + 4 * x.wlen ≤ Ptrofs.maxUnsigned + 1 ∧
    DisjK x.rb (Ptrofs.unsigned x.ro) (2 * x.m) x.xb (Ptrofs.unsigned x.xo) x.m ∧
    DisjK x.rb (Ptrofs.unsigned x.ro) (2 * x.m) x.yb (Ptrofs.unsigned x.yo) x.m ∧
    DisjK x.wb (Ptrofs.unsigned x.wo) x.wlen x.xb (Ptrofs.unsigned x.xo) x.m ∧
    DisjK x.wb (Ptrofs.unsigned x.wo) x.wlen x.yb (Ptrofs.unsigned x.yo) x.m ∧
    DisjK x.rb (Ptrofs.unsigned x.ro) (2 * x.m) x.wb (Ptrofs.unsigned x.wo) x.wlen ∧
    2 * x.m + 6 ≤ 2147483647 ∧ 2 ≤ x.base ∧ x.base ≤ 46340 ∧
    Digits x.base x.xl ∧ Digits x.base x.yl
  Post := fun x _ mm t v mm' =>
    t = E0 ∧ v = .Vundef ∧
      (∃ rl, ArrayAt mm' x.rb (Ptrofs.unsigned x.ro) rl ∧ rl.length = 2 * x.m ∧
        val x.base rl = val x.base x.xl * val x.base x.yl ∧ Digits x.base rl) ∧
      Modifies (fun b z =>
        locRange x.rb (Ptrofs.unsigned x.ro) (Ptrofs.unsigned x.ro + 4 * (2 * x.m)) b z ∨
        locRange x.wb (Ptrofs.unsigned x.wo) (Ptrofs.unsigned x.wo + 4 * x.wlen) b z) mm mm' ∧
      PermsGe (fun b z =>
        locRange x.rb (Ptrofs.unsigned x.ro) (Ptrofs.unsigned x.ro + 4 * (2 * x.m)) b z ∨
        locRange x.wb (Ptrofs.unsigned x.wo) (Ptrofs.unsigned x.wo + 4 * x.wlen) b z) mm mm'

def karatsubaSpecI : WP.Spec where
  X := Testing.CDKaratsubaCsem.KaratsubaVarsC
  Pre := Testing.CDKaratsubaCsem.KaratsubaPreC
  Post := fun x args m t v m' =>
    Testing.CDKaratsubaCsem.KaratsubaPostC x args m t v m' ∧
      PermsGe (fun b z =>
        locRange x.cb (Ptrofs.unsigned x.co)
            (Ptrofs.unsigned x.co + 4 * (2 * x.al.length)) b z ∨
          locRange x.wb (Ptrofs.unsigned x.wo)
            (Ptrofs.unsigned x.wo + 4 * (8 * x.al.length)) b z) m m'

def karatsubaSpec : WP.Spec where
  X := Testing.CDKaratsubaCsem.KaratsubaVarsC
  Pre := Testing.CDKaratsubaCsem.KaratsubaPreC
  Post := Testing.CDKaratsubaCsem.KaratsubaPostC

def mainSpec : WP.Spec where
  X := Unit
  Pre := fun _ args _ => args = []
  Post := fun _ _ _ t v _ => t = E0 ∧ ∃ r, v = .Vint r

inductive KIx where
  | addNum | subNum | addShifted | schoolbook | kara | karatsuba
deriving DecidableEq

def karaFds : KIx → CFundefC
  | .addNum => fdC_add_num
  | .subNum => fdC_sub_num
  | .addShifted => fdC_add_shifted
  | .schoolbook => fdC_schoolbook
  | .kara => fdC_kara
  | .karatsuba => fdC_karatsuba

def karaSps : KIx → WP.Spec
  | .addNum => addNumSpecI
  | .subNum => subNumSpecI
  | .addShifted => addShiftedSpecI
  | .schoolbook => schoolbookSpecI
  | .kara => karaSpecI
  | .karatsuba => karatsubaSpecI

def kctx (S : ExtSpec) (p : CsyntaxProgram) (hS : LocalStore.ExtHides S)
    (hp : LocalStore.checkProgram p = true) : WP.Ctx :=
  AnyClient.Ctx.ofClientTable S p hS hp karaFds karaSps

theorem entry0_add_num : WP.entryCheck PTree.empty fn_add_num = true := by decide
theorem frame0_add_num : WP.frameCheck PTree.empty fn_add_num = true := by decide
theorem entry0_sub_num : WP.entryCheck PTree.empty fn_sub_num = true := by decide
theorem frame0_sub_num : WP.frameCheck PTree.empty fn_sub_num = true := by decide
theorem entry0_add_shifted : WP.entryCheck PTree.empty fn_add_shifted = true := by decide
theorem frame0_add_shifted : WP.frameCheck PTree.empty fn_add_shifted = true := by decide
theorem entry0_schoolbook : WP.entryCheck PTree.empty fn_schoolbook = true := by decide
theorem frame0_schoolbook : WP.frameCheck PTree.empty fn_schoolbook = true := by decide
theorem entry0_kara : WP.entryCheck PTree.empty fn_kara = true := by decide
theorem frame0_kara : WP.frameCheck PTree.empty fn_kara = true := by decide
theorem entry0_karatsuba : WP.entryCheck PTree.empty fn_karatsuba = true := by decide
theorem frame0_karatsuba : WP.frameCheck PTree.empty fn_karatsuba = true := by decide

theorem agree_add_num (ce : CompositeEnv) : AnyClient.CeAgree ce PTree.empty (AnyClient.declTags fn_add_num) := by
  intro id hid
  simp only [AnyClient.declTags, fn_add_num, WP.decls] at hid
  cases hid
theorem agree_sub_num (ce : CompositeEnv) : AnyClient.CeAgree ce PTree.empty (AnyClient.declTags fn_sub_num) := by
  intro id hid
  simp only [AnyClient.declTags, fn_sub_num, WP.decls] at hid
  cases hid
theorem agree_add_shifted (ce : CompositeEnv) : AnyClient.CeAgree ce PTree.empty (AnyClient.declTags fn_add_shifted) := by
  intro id hid
  simp only [AnyClient.declTags, fn_add_shifted, WP.decls] at hid
  cases hid
theorem agree_schoolbook (ce : CompositeEnv) : AnyClient.CeAgree ce PTree.empty (AnyClient.declTags fn_schoolbook) := by
  intro id hid
  simp only [AnyClient.declTags, fn_schoolbook, WP.decls] at hid
  cases hid
theorem agree_kara (ce : CompositeEnv) : AnyClient.CeAgree ce PTree.empty (AnyClient.declTags fn_kara) := by
  intro id hid
  simp only [AnyClient.declTags, fn_kara, WP.decls] at hid
  cases hid
theorem agree_karatsuba (ce : CompositeEnv) : AnyClient.CeAgree ce PTree.empty (AnyClient.declTags fn_karatsuba) := by
  intro id hid
  simp only [AnyClient.declTags, fn_karatsuba, WP.decls] at hid
  cases hid

end CDKara
end Pilot
end CsemDirect
end SafeCompCert
