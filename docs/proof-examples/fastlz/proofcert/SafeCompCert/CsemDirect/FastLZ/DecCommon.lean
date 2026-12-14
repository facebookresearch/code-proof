import SafeCompCert.CsemDirect.FastLZ.FrameOps
import SafeCompCert.CsemDirect.FastLZ.PtrOps2
import SafeCompCert.CsemDirect.FastLZ.RefCopy
import SafeCompCert.CsemDirect.FastLZ.SpecDec

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP
open SafeCompCert.FastLZRef SafeCompCert.FastLZDec

set_option maxRecDepth 100000

abbrev DecX := Testing.FastLZSpec.DecompressVarsC

abbrev decFp (x : DecX) (L : Nat) : Mem.LocPred :=
  locRange x.bo (Ptrofs.unsigned x.oo) (Ptrofs.unsigned x.oo + L)

abbrev decVs (x : DecX) (ip outLen ctrl : Nat) : List (Option Val) :=
  [some (ptrAt x.bi x.oi 0), some (.Vint (Wrd.repr 32 x.input.length)),
   some (ptrAt x.bo x.oo 0), some (.Vint (Wrd.repr 32 x.maxout)),
   some (ptrAt x.bi x.oi ip), some (ptrAt x.bi x.oi x.input.length),
   some (ptrAt x.bi x.oi (x.input.length - 2)), some (ptrAt x.bo x.oo outLen),
   some (ptrAt x.bo x.oo x.maxout), some (.Vint (Wrd.repr 32 ctrl)),
   none, none, none, none, none]

abbrev decVsTail (x : DecX) (ip outLen : Nat) : List (Option Val) :=
  [some (ptrAt x.bi x.oi 0), some (.Vint (Wrd.repr 32 x.input.length)),
   some (ptrAt x.bo x.oo 0), some (.Vint (Wrd.repr 32 x.maxout)),
   some (ptrAt x.bi x.oi ip), some (ptrAt x.bi x.oi x.input.length),
   some (ptrAt x.bi x.oi (x.input.length - 2)), some (ptrAt x.bo x.oo outLen),
   some (ptrAt x.bo x.oo x.maxout), none, none, none, none, none, none]

abbrev decVsMatch (x : DecX) (s : DState) (ctrl ip1 L0 : Nat) :
    List (Option Val) :=
  [some (ptrAt x.bi x.oi 0), some (.Vint (Wrd.repr 32 x.input.length)),
   some (ptrAt x.bo x.oo 0), some (.Vint (Wrd.repr 32 x.maxout)),
   some (ptrAt x.bi x.oi ip1), some (ptrAt x.bi x.oi x.input.length),
   some (ptrAt x.bi x.oi (x.input.length - 2)),
   some (ptrAt x.bo x.oo s.out.length), some (ptrAt x.bo x.oo x.maxout),
   some (.Vint (Wrd.repr 32 ctrl)), some (.Vint (Wrd.repr 32 L0)),
   some (.Vint (Wrd.repr 32 ((ctrl % 32) * 256))), none, none, none]

structure DecBufs (x : DecX) (m₀ : Mem) (out : List Nat) (m : Mem) : Prop where
  input_in : NBytesIn m x.bi (Ptrofs.unsigned x.oi) x.input
  out_in : NBytesIn m x.bo (Ptrofs.unsigned x.oo) out
  wr : WP.WritableBytes m x.bo (Ptrofs.unsigned x.oo) x.maxout
  pk : PermsKeptAll m₀ m

structure DecState (fn : Function) (dec : List Nat → Nat → DecodeResult)
    (loop : List Nat → Nat → Nat → Nat → Nat → DState → DecodeResult)
    (ge : CGenv) (e : CEnv) (m₀ : Mem) (x : DecX) (f ctrl : Nat)
    (s : DState) (m : Mem) : Prop where
  res : dec x.input x.maxout = loop x.input x.input.length x.maxout (f + 1) ctrl s
  fuel : x.input.length - s.ip + 1 ≤ f + 1
  ctrl_lt : ctrl < 256
  ip_le : s.ip ≤ x.input.length
  out_le : s.out.length ≤ x.maxout
  bufs : DecBufs x m₀ s.out m
  loc : Loc ge fn e m₀ (decFp x s.out.length) m (decVs x s.ip s.out.length ctrl)

structure DecDone (fn : Function) (dec : List Nat → Nat → DecodeResult)
    (loop : List Nat → Nat → Nat → Nat → Nat → DState → DecodeResult)
    (token : List Nat → Nat → Nat → Nat → DState → Option DState)
    (ge : CGenv) (e : CEnv) (m₀ : Mem) (x : DecX) (f ctrl : Nat)
    (s s' : DState) (m : Mem) : Prop where
  res : dec x.input x.maxout = loop x.input x.input.length x.maxout (f + 1) ctrl s
  fuel : x.input.length - s.ip + 1 ≤ f + 1
  tok : token x.input x.input.length x.maxout ctrl s = some s'
  bufs : DecBufs x m₀ s'.out m
  loc : Loc ge fn e m₀ (decFp x s'.out.length) m (decVsTail x s'.ip s'.out.length)

structure DecBreak (fn : Function) (dec : List Nat → Nat → DecodeResult)
    (ge : CGenv) (e : CEnv) (m₀ : Mem) (x : DecX) (s' : DState) (m : Mem) : Prop where
  res : dec x.input x.maxout = ⟨s'.out.length, s'.out⟩
  bufs : DecBufs x m₀ s'.out m
  loc : Loc ge fn e m₀ (decFp x s'.out.length) m (decVsTail x s'.ip s'.out.length)

variable {ge : CGenv} {e : CEnv} {m₀ m m' : Mem} {x : DecX} {args : List Val}

theorem decPre_blocks_lt {fd : CFundefC} (hp : DecPre m₀ args x)
    (hf : Flat ge fd m₀ args) : x.bi < m₀.nextblock ∧ x.bo < m₀.nextblock := by
  have hv := hf.2.2.1
  rw [hp.args_eq] at hv
  exact ⟨(LocalStore.valOk_ptr.mp (hv (.Vptr x.bi x.oi) (by simp))).1,
    (LocalStore.valOk_ptr.mp (hv (.Vptr x.bo x.oo) (by simp))).1⟩

theorem DecBufs.store_local {out : List Nat} {chunk : MemoryChunk} {j : Nat}
    {o : Int} {v : Val} (hbi : x.bi < m₀.nextblock) (hbo : x.bo < m₀.nextblock)
    (h : DecBufs x m₀ out m)
    (hs : Mem.store chunk m (m₀.nextblock + j) o v = some m') :
    DecBufs x m₀ out m' :=
  ⟨h.input_in.store_other hs (by bomega), h.out_in.store_other hs (by bomega),
   writableBytes_store h.wr hs, pk_store h.pk hs⟩

theorem DecBufs.load_input {out : List Nat} {i : Nat} (h : DecBufs x m₀ out m)
    (hnw : Ptrofs.unsigned x.oi + x.input.length ≤ Ptrofs.maxUnsigned)
    (hi : i < x.input.length) :
    Mem.loadv .Mint8unsigned m (ptrAt x.bi x.oi i)
      = some (u8v (byteAt x.input i)) := by
  rw [byteAt_eq_getElem hi]
  exact h.input_in.loadv (unsigned_ptrAt (by omega)) hi

theorem DecBufs.after_copy {out out' : List Nat} {C : Nat} (h : DecBufs x m₀ out m)
    (hv : Mem.validBlock m x.bi = true)
    (hd : DisjointRanges x.bi (Ptrofs.unsigned x.oi) x.input.length
      x.bo (Ptrofs.unsigned x.oo + out.length) C)
    (hout : NBytesIn m' x.bo (Ptrofs.unsigned x.oo) out')
    (hwr : WP.WritableBytes m' x.bo (Ptrofs.unsigned x.oo) x.maxout)
    (hframe : Modifies (locRange x.bo (Ptrofs.unsigned x.oo + out.length)
      (Ptrofs.unsigned x.oo + out.length + C)) m m')
    (hpk : PermsKeptAll m m') :
    DecBufs x m₀ out' m' :=
  ⟨h.input_in.modifies_disjoint hframe hv hd, hout, hwr, h.pk.trans hpk⟩

theorem dec_loc_copy {f : Function} {vs : List (Option Val)} {L C : Nat}
    (hbo : x.bo < m₀.nextblock)
    (hL : Loc ge f e m₀ (decFp x L) m vs)
    (hm : Modifies (locRange x.bo (Ptrofs.unsigned x.oo + L)
      (Ptrofs.unsigned x.oo + L + C)) m m') :
    Loc ge f e m₀ (decFp x (L + C)) m' vs :=
  (loc_modifies_locRange hL hm hbo).mono fun _ _ h => by
    rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;> exact ⟨rfl, by omega, by omega⟩

theorem dec_post {fn : Function} {r : DecodeResult} {vs : List (Option Val)}
    {out : List Nat} {ret : Nat} {v : Val}
    (hbi : x.bi < m₀.nextblock) (hbo : x.bo < m₀.nextblock)
    (hB : DecBufs x m₀ out m) (hL : Loc ge fn e m₀ (decFp x out.length) m vs)
    (hres : r = ⟨ret, out⟩) (hv : v = .Vint (Wrd.repr 32 ret))
    (hu : Mem.UnchangedOn (fun b o => ¬ decFp x out.length b o) m₀ m')
    (hu' : Mem.UnchangedOn (fun b _ => b < m₀.nextblock) m m') :
    DecPost r x m₀ E0 v m' := by
  rw [hres]
  exact ⟨rfl, hv, hB.out_in.unchanged_entry hu' (validBlock_of_loc hL hbo) hbo,
    hB.input_in.unchanged_entry hu' (validBlock_of_loc hL hbi) hbi, ⟨hu⟩,
    pk_ret hB.pk hu',
    writable_unchanged_entry hB.wr hu' (validBlock_of_loc hL hbo) hbo⟩

theorem dec_cont_fuel {dec : List Nat → Nat → DecodeResult}
    {loop : List Nat → Nat → Nat → Nat → Nat → DState → DecodeResult}
    {f ctrl : Nat} {s s' : DState}
    (hres : dec x.input x.maxout
      = loop x.input x.input.length x.maxout (f + 1) ctrl s)
    (hfuel : x.input.length - s.ip + 1 ≤ f + 1) (hlt : s.ip < s'.ip)
    (hcont : ∀ g, loop x.input x.input.length x.maxout (g + 1) ctrl s
      = loop x.input x.input.length x.maxout g (byteAt x.input s'.ip)
          { s' with ip := s'.ip + 1 })
    (hc : s'.ip < x.input.length) :
    ∃ f', dec x.input x.maxout
        = loop x.input x.input.length x.maxout (f' + 1)
            (byteAt x.input s'.ip) { s' with ip := s'.ip + 1 }
      ∧ x.input.length - (s'.ip + 1) + 1 ≤ f' + 1 := by
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  exact ⟨f', by rw [hres]; exact hcont _, by omega⟩

theorem dec_repr32_mod (n : Nat) :
    Wrd.repr 32 (n : Int) = Wrd.repr 32 ((n % 4294967296 : Nat) : Int) := by
  apply BitVec.eq_of_toNat_eq
  simp [Wrd.repr]
  omega

theorem dec_notbool_ofBool {b : Bool} {a : Attr} {m : Mem} :
    semUnaryOperation .Onotbool (Val.ofBool b) (.Tint .I32 .Signed a) m
      = some (Val.ofBool (!b)) := by
  cases b <;> rfl

open WP in
macro_rules | `(tactic| csp_fact) => `(tactic| first
  | exact semAdd_ptrAt_s32_nat (by omega)
  | exact semAdd_ptrAt_u32_nat (by omega)
  | exact semSub_ptrAt_u32_nat (by omega) (by omega)
  | exact semSub_ptrAt_s32_nat (by omega) (by omega)
  | exact dec_notbool_ofBool)

macro "dec_store" m:ident hL:ident hB:ident hbi:ident hbo:ident : tactic =>
  `(tactic| (intro $m $hL hs; have $hB := ($hB).store_local $hbi $hbo hs))

macro "dec_bound_fail" p:term : tactic => `(tactic| (
  intro hfail
  simp at hfail
  csp_ret
  intro m' hu hu'
  exact $p hu hu'))

macro "dec_finish_tail" stmt:ident tail:ident S:ident hS:ident hq:ident
    hp:ident hbi:ident hbo:ident ih:ident : tactic => `(tactic| (
  intro m s' hD
  csp_step
  change Wp _ _ _ _ (CState.State _ $stmt _ _ _)
  refine $tail $S $hS $hq $hp $hbi $hbo hD ?_ ?_
  · intro m f' ctrl' s'' hI
    csp_steps
    exact $ih E0 m ⟨rfl, f', ctrl', s'', hI⟩
  intro m hBr
  obtain ⟨hres', hB, hL⟩ := hBr
  csp_steps
  csp_simple
  csp_int
  refine wp_ret_loc hL rfl semCast_long_i32 ?_
  intro m' hu hu'
  exact dec_post $hbi $hbo hB hL hres' (by simp) hu hu'))

end SafeCompCert.CsemDirect.FastLZ
