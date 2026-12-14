import SafeCompCert.CsemDirect.FastLZ.CompStmt
import SafeCompCert.CsemDirect.FastLZ.Table
import SafeCompCert.CsemDirect.FastLZ.RefComp

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP
open SafeCompCert.FastLZ.RefComp
open SafeCompCert.FastLZRef (byteAt htabUpdate Htab)
open SafeCompCert.Testing.FastLZSrc (fn_fastlz1_compress fn_fastlz2_compress)

set_option maxRecDepth 100000

abbrev CompS := SafeCompCert.FastLZRef.CState

abbrev CompX := Testing.FastLZSpec.CompressVarsC

abbrev CompFun (f : Function) : Prop :=
  f = fn_fastlz1_compress ∨ f = fn_fastlz2_compress

abbrev compU (n : Nat) : Option Val := some (.Vint (Wrd.repr 32 n))

structure CompFixed (m₀ : Mem) (args : List Val) (x : CompX) : Prop where
  hp : CompBufPre m₀ args x
  len13 : 13 ≤ x.input.length
  bi_lt : x.bi < m₀.nextblock
  bo_lt : x.bo < m₀.nextblock
  bo_pos : 1 ≤ x.bo

theorem CompFixed.ofPre {m₀ : Mem} {args : List Val} {x : CompX}
    (hp : CompBufPre m₀ args x) (hwf : Mem.Wf m₀)
    (h13 : 13 ≤ x.input.length) : CompFixed m₀ args x :=
  ⟨hp, h13, hp.input_in.lt_next hwf (by have := hp.len_pos; omega),
    writable_lt_next hp.output_wr hwf (by have := hp.cap_ge; omega),
    writable_pos hp.output_wr hwf (by have := hp.cap_ge; omega)⟩

abbrev compFp (x : CompX) (L : Nat) : Mem.LocPred :=
  locRange x.bo (Ptrofs.unsigned x.oo) (Ptrofs.unsigned x.oo + L)

abbrev compVsAt (x : CompX) (bound ip op copy : Nat)
    (hval ref dist steps refByte ipByte len anchor xv : Option Val) :
    List (Option Val) :=
  compVs (some (ptrAt x.bi x.oi 0)) (compU x.input.length)
    (some (ptrAt x.bo x.oo 0)) (some (ptrAt x.bi x.oi ip))
    (some (ptrAt x.bi x.oi bound)) (some (ptrAt x.bi x.oi (x.input.length - 13)))
    (some (ptrAt x.bo x.oo op)) hval (compU copy)
    ref dist steps refByte ipByte len anchor xv

structure CompMem (x : CompX) (m₀ : Mem) (bs : List Nat) (t : Htab)
    (m : Mem) : Prop where
  input_in : NBytesIn m x.bi (Ptrofs.unsigned x.oi) x.input
  out_in : NBytesIn m x.bo (Ptrofs.unsigned x.oo) bs
  wr : WP.WritableBytes m x.bo (Ptrofs.unsigned x.oo) x.cap
  tab : TabAt m (m₀.nextblock + 7) x.bi x.oi t
  pk : PermsKeptAll m₀ m

variable {m₀ m m' : Mem} {args : List Val} {x : CompX} {bs bs' : List Nat}
  {t t' : Htab}

theorem CompMem.store_local (P : CompFixed m₀ args x) (h : CompMem x m₀ bs t m)
    {chunk : MemoryChunk} {j : Nat} {o : Int} {v : Val} (hj : j ≠ 7)
    (hs : Mem.store chunk m (m₀.nextblock + j) o v = some m') :
    CompMem x m₀ bs t m' := by
  have h1 := P.bi_lt; have h2 := P.bo_lt; have h3 := P.bo_pos
  exact ⟨h.input_in.store_other hs (by bomega),
    h.out_in.store_other hs (by bomega), writableBytes_store h.wr hs,
    h.tab.store_other (by bomega) hs (by bomega), pk_store h.pk hs⟩

theorem CompMem.store_output (P : CompFixed m₀ args x) (h : CompMem x m₀ bs t m)
    {i : Nat} {v : Val} (hi : i < x.cap)
    (hs : Mem.store .Mint8unsigned m x.bo (Ptrofs.unsigned x.oo + i) v = some m')
    (hout : NBytesIn m' x.bo (Ptrofs.unsigned x.oo) bs') :
    CompMem x m₀ bs' t m' := by
  have h2 := P.bo_lt
  exact ⟨h.input_in.store_disjoint P.bo_pos hs
      (disjoint_sub_right P.hp.disjoint (i := i) (n := 1) (by omega)),
    hout, writableBytes_store h.wr hs,
    h.tab.store_other P.bo_pos hs (by bomega), pk_store h.pk hs⟩

theorem CompMem.store_byte (P : CompFixed m₀ args x) (h : CompMem x m₀ bs t m)
    {b : Nat} (hb : b < 256) (hlt : bs.length < x.cap)
    (hs : Mem.store .Mint8unsigned m x.bo
      (Ptrofs.unsigned x.oo + bs.length) (u8v b) = some m') :
    CompMem x m₀ (bs ++ [b]) t m' :=
  h.store_output P hlt hs (h.out_in.store_snoc hb P.bo_pos hs)

theorem CompMem.store_table (P : CompFixed m₀ args x) (h : CompMem x m₀ bs t m)
    {chunk : MemoryChunk} {o : Int} {v : Val}
    (hs : Mem.store chunk m (m₀.nextblock + 7) o v = some m')
    (htab : TabAt m' (m₀.nextblock + 7) x.bi x.oi t') :
    CompMem x m₀ bs t' m' := by
  have h1 := P.bi_lt; have h2 := P.bo_lt
  exact ⟨h.input_in.store_other hs (by bomega),
    h.out_in.store_other hs (by bomega), writableBytes_store h.wr hs, htab,
    pk_store h.pk hs⟩

theorem CompMem.store_tab (P : CompFixed m₀ args x) (h : CompMem x m₀ bs t m)
    {k p : Nat} (hk : k < 8192) (hpos : 1 ≤ m₀.nextblock + 7)
    (hs : Mem.store .Mptr m (m₀.nextblock + 7)
      (Ptrofs.unsigned (Ptrofs.repr (8 * k : Nat))) (ptrAt x.bi x.oi p) = some m') :
    CompMem x m₀ bs (htabUpdate t k p) m' :=
  h.store_table P hs (h.tab.store hk hpos hs)

theorem CompMem.load_input (P : CompFixed m₀ args x) (h : CompMem x m₀ bs t m)
    {i : Nat} (hi : i < x.input.length) :
    Mem.loadv .Mint8unsigned m (ptrAt x.bi x.oi i)
      = some (u8v (byteAt x.input i)) :=
  h.input_in.loadv_byteAt (by have := P.hp.nowrap_in; omega) hi

theorem CompMem.weak_input (P : CompFixed m₀ args x) (h : CompMem x m₀ bs t m)
    {i : Nat} (hi : i ≤ x.input.length) :
    Mem.weakValidPointer m x.bi (Ptrofs.unsigned x.oi + i) = true :=
  h.input_in.weakValid hi (by have := P.len13; omega)

variable {ge : CGenv} {f : Function} {e : CEnv} {vs : List (Option Val)} {L L' : Nat}

theorem comp_loc_enlarge
    (hL : Loc ge f e m₀ (compFp x L) m vs) (h : L ≤ L') :
    Loc ge f e m₀ (compFp x L') m vs :=
  hL.mono fun _ _ hh => ⟨hh.1, hh.2.1, by have := hh.2.2; omega⟩

theorem comp_loc_store_inside (P : CompFixed m₀ args x)
    (hL : Loc ge f e m₀ (compFp x L) m vs)
    {i : Nat} {v : Val} (hi : i < L)
    (hs : Mem.store .Mint8unsigned m x.bo (Ptrofs.unsigned x.oo + i) v = some m') :
    Loc ge f e m₀ (compFp x L) m' vs := by
  refine (loc_store_caller hL hs P.bo_pos P.bo_lt).mono fun b' o' hh => ?_
  rcases hh with hh | ⟨rfl, h1, h2⟩
  · exact hh
  · exact ⟨rfl, by omega, by simp only [MemoryChunk.size] at h2; omega⟩

theorem comp_loc_store_byte (P : CompFixed m₀ args x)
    (hL : Loc ge f e m₀ (compFp x L) m vs)
    {i : Nat} {v : Val} (hi : i ≤ L)
    (hs : Mem.store .Mint8unsigned m x.bo (Ptrofs.unsigned x.oo + i) v = some m') :
    Loc ge f e m₀ (compFp x (max L (i + 1))) m' vs := by
  refine (loc_store_caller hL hs P.bo_pos P.bo_lt).mono fun b' o' h => ?_
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · exact ⟨rfl, h1, by
      have h3 : (L : Int) ≤ ((max L (i + 1) : Nat) : Int) := by
        exact_mod_cast Nat.le_max_left L (i + 1)
      omega⟩
  · refine ⟨rfl, by omega, ?_⟩
    simp only [MemoryChunk.size] at h2
    have h3 : ((i + 1 : Nat) : Int) ≤ ((max L (i + 1) : Nat) : Int) := by
      exact_mod_cast Nat.le_max_right L (i + 1)
    omega

theorem comp_loc_forget {bound ip op copy : Nat}
    {hval ref dist steps refByte ipByte len anchor xv : Option Val}
    (hL : Loc ge f e m₀ (compFp x L) m
      (compVsAt x bound ip op copy hval ref dist steps refByte ipByte len anchor xv)) :
    Loc ge f e m₀ (compFp x L) m
      (compVsAt x bound ip op copy none none none none none none none none none) :=
  ((((((((hL.forget 8).forget 10).forget 11).forget 12).forget 13).forget 14).forget
    15).forget 16).forget 17

theorem comp_physLen_le_cap (P : CompFixed m₀ args x) {s : CompS}
    (h : CInv x.input.length s) : physLen s ≤ x.cap := by
  have h1 := physLen_le_of_cInv h
  have h2 := P.hp.cap_ge
  omega

theorem c1_idx_ip : idx fn_fastlz1_compress 5714 = 3 := by decide
theorem c1_idx_bound : idx fn_fastlz1_compress 340262747366994 = 4 := by decide
theorem c1_idx_limit : idx fn_fastlz1_compress 410279206184530 = 5 := by decide
theorem c1_idx_op : idx fn_fastlz1_compress 5720 = 6 := by decide
theorem c1_idx_hval : idx fn_fastlz1_compress 22325201 = 8 := by decide
theorem c1_idx_copy : idx fn_fastlz1_compress 25794060 = 9 := by decide
theorem c1_idx_ref : idx fn_fastlz1_compress 324507 = 10 := by decide
theorem c1_idx_distance : idx fn_fastlz1_compress 343897133139085 = 11 := by decide
theorem c1_idx_steps : idx fn_fastlz1_compress 1550116700 = 12 := by decide
theorem c1_idx_refByte : idx fn_fastlz1_compress 345077200778139 = 13 := by decide
theorem c1_idx_ipByte : idx fn_fastlz1_compress 5391831262802 = 14 := by decide
theorem c1_idx_len : idx fn_fastlz1_compress 357269 = 15 := by decide
theorem c1_idx_anchor : idx fn_fastlz1_compress 98117666250 = 16 := by decide
theorem c1_idx_x : idx fn_fastlz1_compress 97 = 17 := by decide
theorem comp2_idx_ip : idx fn_fastlz2_compress 5714 = 3 := by decide
theorem comp2_idx_bound : idx fn_fastlz2_compress 340262747366994 = 4 := by decide
theorem comp2_idx_limit : idx fn_fastlz2_compress 410279206184530 = 5 := by decide
theorem comp2_idx_op : idx fn_fastlz2_compress 5720 = 6 := by decide
theorem comp2_idx_hval : idx fn_fastlz2_compress 22325201 = 8 := by decide
theorem comp2_idx_copy : idx fn_fastlz2_compress 25794060 = 9 := by decide
theorem comp2_idx_ref : idx fn_fastlz2_compress 324507 = 10 := by decide
theorem comp2_idx_dist : idx fn_fastlz2_compress 343897133139085 = 11 := by decide
theorem comp2_idx_steps : idx fn_fastlz2_compress 1550116700 = 12 := by decide
theorem comp2_idx_refByte : idx fn_fastlz2_compress 345077200778139 = 13 := by decide
theorem comp2_idx_ipByte : idx fn_fastlz2_compress 5391831262802 = 14 := by decide
theorem comp2_idx_len : idx fn_fastlz2_compress 357269 = 15 := by decide
theorem comp2_idx_anchor : idx fn_fastlz2_compress 98117666250 = 16 := by decide
theorem comp2_idx_x : idx fn_fastlz2_compress 97 = 17 := by decide

macro "c1_vs" "at" h:ident : tactic => `(tactic|
  (try simp only [Nat.zero_add, ← Int.natCast_add, c1_idx_ip, c1_idx_bound,
      c1_idx_limit, c1_idx_op, c1_idx_hval, c1_idx_copy, c1_idx_ref,
      c1_idx_distance, c1_idx_steps, c1_idx_refByte, c1_idx_ipByte,
      c1_idx_len, c1_idx_anchor, c1_idx_x] at $h:ident
   try dsimp only [List.set] at $h:ident))

macro "comp2_vs" "at" h:ident : tactic => `(tactic|
  (try simp only [Nat.zero_add, ← Int.natCast_add, comp2_idx_ip, comp2_idx_bound,
      comp2_idx_limit, comp2_idx_op, comp2_idx_hval, comp2_idx_copy, comp2_idx_ref,
      comp2_idx_dist, comp2_idx_steps, comp2_idx_refByte, comp2_idx_ipByte,
      comp2_idx_len, comp2_idx_anchor, comp2_idx_x] at $h:ident
   try dsimp only [List.set] at $h:ident))

macro "comp_vs" "at" h:ident : tactic => `(tactic|
  (try simp only [Nat.zero_add, ← Int.natCast_add, c1_idx_ip, c1_idx_bound,
      c1_idx_limit, c1_idx_op, c1_idx_hval, c1_idx_copy, c1_idx_ref,
      c1_idx_distance, c1_idx_steps, c1_idx_refByte, c1_idx_ipByte,
      c1_idx_len, c1_idx_anchor, c1_idx_x, comp2_idx_ip, comp2_idx_bound,
      comp2_idx_limit, comp2_idx_op, comp2_idx_hval, comp2_idx_copy,
      comp2_idx_ref, comp2_idx_dist, comp2_idx_steps, comp2_idx_refByte,
      comp2_idx_ipByte, comp2_idx_len, comp2_idx_anchor, comp2_idx_x] at $h:ident
   try dsimp only [List.set] at $h:ident))

theorem comp_boolVal_nat {d : Nat} {sg : Signedness} {a : Attr} {m : Mem}
    (h : d < 4294967296) :
    boolVal (.Vint (Wrd.repr 32 d)) (.Tint .I32 sg a) m
      = some (decide (d ≠ 0)) := by
  rw [boolVal_int sg a m (by constructor <;> omega)]
  congr 1
  by_cases hd : d = 0 <;> simp [hd]

theorem comp_notbool_nat {d : Nat} {a : Attr} {m : Mem}
    (h : d < 4294967296) :
    semUnaryOperation .Onotbool (.Vint (Wrd.repr 32 d)) (.Tint .I32 .Unsigned a) m
      = some (Val.ofBool (decide (d = 0))) := by
  show semNotbool _ _ _ = _
  unfold semNotbool
  rw [comp_boolVal_nat h]
  by_cases hd : d = 0 <;> simp [hd]

end SafeCompCert.CsemDirect.FastLZ
