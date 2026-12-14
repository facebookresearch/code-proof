import SafeCompCert.CsemDirect.FastLZ.Bytes

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP

theorem validBlock_of_loc {ge : CGenv} {f : Function} {e : CEnv} {m₀ m : Mem}
    {W : Mem.LocPred} {vs : List (Option Val)} {b : Block}
    (hL : Loc ge f e m₀ W m vs) (hb : b < m₀.nextblock) :
    Mem.validBlock m b = true := by
  have h := hL.next
  simp only [Mem.validBlock, decide_eq_true_eq]
  bomega

theorem NBytesIn.unchanged_entry {m₀ m m' : Mem} {b : Block} {o : Int} {bs : List Nat}
    (h : NBytesIn m b o bs)
    (hu : Mem.UnchangedOn (fun b _ => b < m₀.nextblock) m m')
    (hv : Mem.validBlock m b = true) (hb : b < m₀.nextblock) : NBytesIn m' b o bs :=
  ⟨h.bytes, bytesIn_unchanged h.wp hu hv (fun _ _ _ => hb)⟩

theorem writable_unchanged_entry {m₀ m m' : Mem} {b : Block} {o : Int} {n : Nat}
    (h : WP.WritableBytes m b o n)
    (hu : Mem.UnchangedOn (fun b _ => b < m₀.nextblock) m m')
    (hv : Mem.validBlock m b = true) (hb : b < m₀.nextblock) :
    WP.WritableBytes m' b o n :=
  (rangePerm_iff m' b .Cur .Writable _ _).2 fun x h1 h2 => by
    rw [← hu.perm b x .Cur .Writable hb hv]
    exact (rangePerm_iff m b .Cur .Writable _ _).1 h x h1 h2

theorem loc_modifies_locRange {ge : CGenv} {f : Function} {e : CEnv} {m₀ m m' : Mem}
    {W : Mem.LocPred} {vs : List (Option Val)} {b : Block} {lo hi : Int}
    (hL : Loc ge f e m₀ W m vs) (hm : Modifies (locRange b lo hi) m m')
    (hb : b < m₀.nextblock) :
    Loc ge f e m₀ (fun b' o => W b' o ∨ locRange b lo hi b' o) m' vs :=
  loc_modifies hL hm.unchanged (fun i _ o h => by
    obtain ⟨h1, -, -⟩ := h; bomega)

theorem loc_of_false_or {ge : CGenv} {f : Function} {e : CEnv} {m₀ m : Mem}
    {fp : Mem.LocPred} {vs : List (Option Val)}
    (h : Loc ge f e m₀ (fun b o => False ∨ fp b o) m vs) : Loc ge f e m₀ fp m vs :=
  h.mono fun _ _ h => h.elim False.elim id

end SafeCompCert.CsemDirect.FastLZ
