import SafeCompCert.CsemDirect.FastLZ.Bytes
import SafeCompCert.CsemDirect.Libc.Mem
import SafeCompCert.CsemDirect.LibMem.OldPerms

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP

export LibMem (PermsKeptAll)

variable {m₀ m m' m'' : Mem}

private theorem validBlock_of_lt_next {b : Block} (hb : b < m.nextblock) :
    Mem.validBlock m b = true := by
  simpa [Mem.validBlock] using hb

theorem pk_refl : PermsKeptAll m m := LibMem.PermsKept.refl _ _

theorem pk_trans (h : PermsKeptAll m₀ m) (h' : PermsKeptAll m m') :
    PermsKeptAll m₀ m' := h.trans h'

theorem old_of_pk (h : PermsKeptAll m m') :
    SafeCompCert.MemOldPerms.OldPermsKept m m' := LibMem.oldPermsKept_of h

theorem pk_of_old (h : SafeCompCert.MemOldPerms.OldPermsKept m m') :
    PermsKeptAll m m' := LibMem.permsKeptAll_of_old h

theorem old_refl : SafeCompCert.MemOldPerms.OldPermsKept m m := old_of_pk pk_refl

theorem old_trans (h : SafeCompCert.MemOldPerms.OldPermsKept m₀ m)
    (h' : SafeCompCert.MemOldPerms.OldPermsKept m m') :
    SafeCompCert.MemOldPerms.OldPermsKept m₀ m' :=
  old_of_pk ((pk_of_old h).trans (pk_of_old h'))

theorem old_perm (h : SafeCompCert.MemOldPerms.OldPermsKept m m') {b : Block}
    (hb : b < m.nextblock) (o : Int) (k : PermKind) (p : Permission) :
    Mem.perm m' b o k p = Mem.perm m b o k p :=
  h.2 b (validBlock_of_lt_next hb) o k p

theorem pk_lt_next (h : PermsKeptAll m m') {b : Block} (hb : b < m.nextblock) :
    b < m'.nextblock :=
  Nat.lt_of_lt_of_le hb h.nextblock

theorem pk_store (h : PermsKeptAll m₀ m) {ch : MemoryChunk} {b : Block}
    {o : Int} {v : Val} (hs : Mem.store ch m b o v = some m') :
    PermsKeptAll m₀ m' := h.trans (LibMem.permsKept_store hs)

theorem pk_of_storebytes {b : Block} {o : Int} {l : List Memval}
    (hs : Mem.storebytes m b o l = some m') : PermsKeptAll m m' :=
  LibMem.permsKept_storebytes hs

theorem pk_storebytes (h : PermsKeptAll m₀ m) {b : Block} {o : Int}
    {l : List Memval} (hs : Mem.storebytes m b o l = some m') :
    PermsKeptAll m₀ m' := h.trans (pk_of_storebytes hs)

theorem pk_memcpyPost {x : Libc.MemcpyArgs} {args : List Val} {t : Trace}
    {v : Val} (h : Libc.MemcpyPost x args m t v m') : PermsKeptAll m m' := by
  obtain ⟨-, -, _bytes, -, hs⟩ := h
  exact pk_of_storebytes hs

theorem pk_of_loc_empty {ge : CGenv} {f : Function} {e : CEnv}
    {W : Mem.LocPred} {vs : List (Option Val)} (hL : Loc ge f e m₀ W m vs)
    (hW : ∀ b o, ¬ W b o) : PermsKeptAll m₀ m := by
  refine ⟨hL.fr.nextblock, fun b o hv _ k p => ?_⟩
  have hb : b < m₀.nextblock := by simpa [Mem.validBlock] using hv
  exact (hL.perm hb (hW b o)).symm

theorem pk_of_loc_false {ge : CGenv} {f : Function} {e : CEnv}
    {vs : List (Option Val)} (hL : Loc ge f e m₀ (fun _ _ => False) m vs) :
    PermsKeptAll m₀ m :=
  pk_of_loc_empty hL fun _ _ h => h

theorem pk_of_loc_range_empty {ge : CGenv} {f : Function} {e : CEnv}
    {vs : List (Option Val)} {b : Block} {lo hi : Int}
    (hL : Loc ge f e m₀ (locRange b lo hi) m vs) (h : hi ≤ lo) :
    PermsKeptAll m₀ m :=
  pk_of_loc_empty hL fun _ _ hfp => by
    obtain ⟨-, h1, h2⟩ := hfp
    omega

theorem pk_of_modifies_empty {fp : Mem.LocPred} (h : Modifies fp m m')
    (hfp : ∀ b o, ¬ fp b o) : PermsKeptAll m m' :=
  (LibMem.PermsKept.of_unchangedOn h.unchanged).mono fun b o _ => hfp b o

theorem pk_of_modifies_false (h : Modifies (fun _ _ => False) m m') :
    PermsKeptAll m m' :=
  pk_of_modifies_empty h fun _ _ hF => hF

theorem pk_of_unchanged_empty {W : Mem.LocPred}
    (hu : Mem.UnchangedOn (fun b o => ¬ W b o) m m') (hW : ∀ b o, ¬ W b o) :
    PermsKeptAll m m' :=
  pk_of_modifies_empty ⟨hu⟩ hW

theorem old_of_modifies_false (h : Modifies (fun _ _ => False) m m') :
    SafeCompCert.MemOldPerms.OldPermsKept m m' :=
  old_of_pk (pk_of_modifies_false h)

theorem pk_ret (h : PermsKeptAll m₀ m)
    (hu' : Mem.UnchangedOn (fun b _ => b < m₀.nextblock) m m') :
    PermsKeptAll m₀ m' := by
  refine ⟨Nat.le_trans h.nextblock hu'.nextblock, fun b o hv _ k p => ?_⟩
  have hb : b < m₀.nextblock := by simpa [Mem.validBlock] using hv
  rw [← hu'.perm b o k p hb (validBlock_of_lt_next (pk_lt_next h hb))]
  exact h.perm b o hv trivial k p

theorem pk_trans_ret (h : PermsKeptAll m₀ m) (h' : PermsKeptAll m m')
    (hu' : Mem.UnchangedOn (fun b _ => b < m₀.nextblock) m' m'') :
    PermsKeptAll m₀ m'' :=
  pk_ret (h.trans h') hu'

theorem writable_of_pk (h : PermsKeptAll m m') {b : Block} {o : Int} {n : Nat}
    (hb : b < m.nextblock) (hw : WP.WritableBytes m b o n) :
    WP.WritableBytes m' b o n :=
  (rangePerm_iff m' b .Cur .Writable _ _).2 fun x h1 h2 => by
    rw [h.perm b x (validBlock_of_lt_next hb) trivial]
    exact (rangePerm_iff m b .Cur .Writable _ _).1 hw x h1 h2

theorem writable_of_pk_wf (hwf : Mem.Wf m) (h : PermsKeptAll m m') {b : Block}
    {o : Int} {n : Nat} (hw : WP.WritableBytes m b o n) :
    WP.WritableBytes m' b o n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (rangePerm_iff m' b .Cur .Writable _ _).2 fun x h1 h2 => by omega
  · exact writable_of_pk h (writable_lt_next hw hwf hn) hw

theorem writable_of_old (h : SafeCompCert.MemOldPerms.OldPermsKept m m')
    {b : Block} {o : Int} {n : Nat} (hb : b < m.nextblock)
    (hw : Testing.FastLZSpec.WritableBytes m b o n) :
    Testing.FastLZSpec.WritableBytes m' b o n :=
  writableBytes_iff_spec.1
    (writable_of_pk (pk_of_old h) hb (writableBytes_iff_spec.2 hw))

theorem writable_of_old_wf (hwf : Mem.Wf m)
    (h : SafeCompCert.MemOldPerms.OldPermsKept m m') {b : Block} {o : Int}
    {n : Nat} (hw : Testing.FastLZSpec.WritableBytes m b o n) :
    Testing.FastLZSpec.WritableBytes m' b o n :=
  writableBytes_iff_spec.1
    (writable_of_pk_wf hwf (pk_of_old h) (writableBytes_iff_spec.2 hw))

end SafeCompCert.CsemDirect.FastLZ
