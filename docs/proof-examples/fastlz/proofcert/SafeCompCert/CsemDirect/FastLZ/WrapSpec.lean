import SafeCompCert.CsemDirect.FastLZ.Conv
import SafeCompCert.CsemDirect.FastLZ.FrameOps
import SafeCompCert.CsemDirect.FastLZ.Prog
import SafeCompCert.CsemDirect.FastLZ.RefApi

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP

def wrapCompressLevel1Spec : WP.Spec where
  X := Testing.FastLZSpec.CompressVarsC
  Pre := Testing.FastLZSpec.CompressLevelPreC 1
  Post := Testing.FastLZSpec.Compress1PostC

def wrapCompressLevel2Spec : WP.Spec where
  X := Testing.FastLZSpec.CompressVarsC
  Pre := Testing.FastLZSpec.CompressLevelPreC 2
  Post := Testing.FastLZSpec.Compress2PostC

def wrapCompressSpec : WP.Spec where
  X := Testing.FastLZSpec.CompressVarsC
  Pre := Testing.FastLZSpec.CompressPreC
  Post := Testing.FastLZSpec.CompressPostC

def wrapDecompressSpec : WP.Spec where
  X := Testing.FastLZSpec.DecompressVarsC
  Pre := Testing.FastLZSpec.DecompressPreC
  Post := Testing.FastLZSpec.DecompressPostC

def wrapInvalidLevelSpec : WP.Spec where
  X := Testing.FastLZSpec.InvalidLevelVarsC
  Pre := Testing.FastLZSpec.InvalidLevelPreC
  Post := Testing.FastLZSpec.ReturnZeroPostC

def wrapCompressLevel1ZeroSpec : WP.Spec where
  X := Testing.FastLZSpec.ZeroVarsC
  Pre := Testing.FastLZSpec.CompressLevelZeroPreC 1
  Post := Testing.FastLZSpec.ReturnZeroPostC

def wrapCompressLevel2ZeroSpec : WP.Spec where
  X := Testing.FastLZSpec.ZeroVarsC
  Pre := Testing.FastLZSpec.CompressLevelZeroPreC 2
  Post := Testing.FastLZSpec.ReturnZeroPostC

def wrapCompressZeroSpec : WP.Spec where
  X := Testing.FastLZSpec.ZeroVarsC
  Pre := Testing.FastLZSpec.CompressZeroPreC
  Post := Testing.FastLZSpec.ReturnZeroPostC

def wrapCompressLevel1NegativeSpec : WP.Spec where
  X := Testing.FastLZSpec.CompressNegativeVarsC
  Pre := Testing.FastLZSpec.CompressLevelNegativePreC 1
  Post := Testing.FastLZSpec.CompressNegativePostC

def wrapCompressLevel2NegativeSpec : WP.Spec where
  X := Testing.FastLZSpec.CompressNegativeVarsC
  Pre := Testing.FastLZSpec.CompressLevelNegativePreC 2
  Post := Testing.FastLZSpec.CompressNegativePostC

def wrapCompressNegativeSpec : WP.Spec where
  X := Testing.FastLZSpec.CompressNegativeVarsC
  Pre := Testing.FastLZSpec.CompressNegativePreC
  Post := Testing.FastLZSpec.CompressNegativePostC

def wrapDecompressRejectedSpec : WP.Spec where
  X := Testing.FastLZSpec.DecompressRejectedVarsC
  Pre := Testing.FastLZSpec.DecompressRejectedPreC
  Post := Testing.FastLZSpec.ReturnZeroPostC

variable {ge : CGenv} {f : Function} {e : CEnv} {m₀ m m' m'' : Mem}
  {vs : List (Option Val)} {args : List Val} {t : Trace} {v : Val}

theorem wrap_block_lt {fd : CFundefC} {b : Block} {o : Ptrofs}
    (hf : Flat ge fd m₀ args) (h : .Vptr b o ∈ args) : b < m₀.nextblock :=
  (LocalStore.valOk_ptr.mp (hf.2.2.1 _ h)).1

theorem wrap_validBlock {W : Mem.LocPred} {b : Block}
    (hL : Loc ge f e m₀ W m vs) (hb : b < m₀.nextblock) :
    Mem.validBlock m b = true := by
  have h := hL.next
  simp only [Mem.validBlock, decide_eq_true_eq]
  bomega

theorem wrap_nBytesIn_unchanged {b : Block} {o : Int} {bs : List Nat}
    (h : NBytesIn m b o bs) (hb : b < m₀.nextblock)
    (hv : Mem.validBlock m b = true)
    (hu : Mem.UnchangedOn (fun b _ => b < m₀.nextblock) m m') :
    NBytesIn m' b o bs :=
  ⟨h.bytes, bytesIn_unchanged h.wp hu hv fun _ _ _ => hb⟩

theorem wrap_loc_range {b : Block} {lo hi : Int}
    (hL : Loc ge f e m₀ (fun _ _ => False) m vs)
    (hm : Modifies (locRange b lo hi) m m') (hb : b < m₀.nextblock) :
    Loc ge f e m₀ (locRange b lo hi) m' vs :=
  (loc_modifies hL hm.unchanged (fun i _ o hfp => by
    obtain ⟨h1, -, -⟩ := hfp; bomega)).mono
    (fun _ _ h => h.elim False.elim id)

theorem wrap_loc_zero (hL : Loc ge f e m₀ (fun _ _ => False) m vs)
    (hm : Modifies (fun _ _ => False) m m') :
    Loc ge f e m₀ (fun _ _ => False) m' vs :=
  loc_unchanged hL hm.unchanged (fun _ _ h => h)

variable {x : Testing.FastLZSpec.CompressVarsC}
  {y : Testing.FastLZSpec.DecompressVarsC}

theorem wrap_compBufPre_entry (hp : CompBufPre m₀ args x)
    (hL : Loc ge f e m₀ (fun _ _ => False) m vs)
    (hbi : x.bi < m₀.nextblock) (hbo : x.bo < m₀.nextblock) :
    CompBufPre m args x :=
  ⟨hp.args_eq, hp.input_in.loc hL hbi (fun _ _ _ h => h),
    writable_loc hp.output_wr hL hbo (fun _ _ _ h => h), hp.disjoint,
    hp.cap_ge, hp.nowrap_in, hp.nowrap_out, hp.len_pos, hp.len_int⟩

theorem wrap_decPre_entry (hp : DecPre m₀ args y)
    (hL : Loc ge f e m₀ (fun _ _ => False) m vs)
    (hbi : y.bi < m₀.nextblock) (hbo : y.bo < m₀.nextblock) :
    DecPre m args y :=
  ⟨hp.args_eq, hp.input_in.loc hL hbi (fun _ _ _ h => h),
    writable_loc hp.output_wr hL hbo (fun _ _ _ h => h), hp.disjoint,
    hp.nowrap_in, hp.nowrap_out, hp.len_ge, hp.len_int, hp.maxout_int⟩

theorem wrap_compZeroPre_any {z : Testing.FastLZSpec.ZeroVarsC}
    (hp : CompZeroPre m₀ args z) : CompZeroPre m args z :=
  ⟨hp.args_eq, hp.length_int, hp.length_zero, hp.input_ptr, hp.output_ptr⟩

theorem wrap_compNegativePre_entry
    {z : Testing.FastLZSpec.CompressNegativeVarsC}
    (hp : CompNegativePre m₀ args z)
    (hL : Loc ge f e m₀ (fun _ _ => False) m vs) (hbo : z.bo < m₀.nextblock) :
    CompNegativePre m args z :=
  ⟨hp.args_eq, hp.length_int, hp.length_neg, hp.input_ptr,
    writable_loc hp.output_wr hL hbo (fun _ _ _ h => h)⟩

theorem wrap_compBufPost_return {out written : List Nat}
    (hbi : x.bi < m₀.nextblock) (hbo : x.bo < m₀.nextblock)
    (hL : Loc ge f e m₀ (locRange x.bo (Ptrofs.unsigned x.oo)
      (Ptrofs.unsigned x.oo + written.length)) m' vs)
    (hpk : PermsKeptAll m₀ m) (h : CompBufPost out written x m t v m')
    (hu : Mem.UnchangedOn (fun b o => ¬ locRange x.bo (Ptrofs.unsigned x.oo)
      (Ptrofs.unsigned x.oo + written.length) b o) m₀ m'')
    (hu' : Mem.UnchangedOn (fun b _ => b < m₀.nextblock) m' m'') :
    CompBufPost out written x m₀ t v m'' :=
  ⟨h.trace, h.ret,
    wrap_nBytesIn_unchanged h.written_in hbo (wrap_validBlock hL hbo) hu',
    wrap_nBytesIn_unchanged h.input_in hbi (wrap_validBlock hL hbi) hu', ⟨hu⟩,
    pk_trans_ret hpk h.perms hu',
    writable_unchanged_entry h.output_wr hu' (wrap_validBlock hL hbo) hbo⟩

theorem wrap_decPost_return {r : SafeCompCert.FastLZRef.DecodeResult}
    (hbi : y.bi < m₀.nextblock) (hbo : y.bo < m₀.nextblock)
    (hL : Loc ge f e m₀ (locRange y.bo (Ptrofs.unsigned y.oo)
      (Ptrofs.unsigned y.oo + r.written.length)) m' vs)
    (hpk : PermsKeptAll m₀ m) (h : DecPost r y m t v m')
    (hu : Mem.UnchangedOn (fun b o => ¬ locRange y.bo (Ptrofs.unsigned y.oo)
      (Ptrofs.unsigned y.oo + r.written.length) b o) m₀ m'')
    (hu' : Mem.UnchangedOn (fun b _ => b < m₀.nextblock) m' m'') :
    DecPost r y m₀ t v m'' :=
  ⟨h.trace, h.ret,
    wrap_nBytesIn_unchanged h.written_in hbo (wrap_validBlock hL hbo) hu',
    wrap_nBytesIn_unchanged h.input_in hbi (wrap_validBlock hL hbi) hu', ⟨hu⟩,
    pk_trans_ret hpk h.perms hu',
    writable_unchanged_entry h.output_wr hu' (wrap_validBlock hL hbo) hbo⟩

theorem wrap_compNegativePost_return
    {z : Testing.FastLZSpec.CompressNegativeVarsC}
    (hbo : z.bo < m₀.nextblock)
    (hL : Loc ge f e m₀ (locRange z.bo (Ptrofs.unsigned z.oo)
      (Ptrofs.unsigned z.oo + 1)) m' vs)
    (hpk : PermsKeptAll m₀ m) (h : CompNegativePost z m t v m')
    (hu : Mem.UnchangedOn (fun b o => ¬ locRange z.bo (Ptrofs.unsigned z.oo)
      (Ptrofs.unsigned z.oo + 1) b o) m₀ m'')
    (hu' : Mem.UnchangedOn (fun b _ => b < m₀.nextblock) m' m'') :
    CompNegativePost z m₀ t v m'' :=
  ⟨h.trace, h.ret,
    wrap_nBytesIn_unchanged h.written_in hbo (wrap_validBlock hL hbo) hu',
    ⟨hu⟩, pk_trans_ret hpk h.perms hu',
    writable_unchanged_entry h.output_wr hu' (wrap_validBlock hL hbo) hbo⟩

theorem wrap_zeroPost_return (h : ZeroPost m t v m')
    (hu : Mem.UnchangedOn (fun b o => ¬ (fun _ _ => False) b o) m₀ m'') :
    ZeroPost m₀ t v m'' :=
  ⟨h.trace, h.ret, ⟨hu⟩⟩

theorem wrap_pointerArg_loadResult {v : Val}
    (h : Testing.FastLZSpec.PointerArg v) :
    Val.loadResult .Mptr v = v :=
  by rcases h with ⟨b, o, rfl⟩ | rfl <;> rfl

theorem wrap_pointerArg_semCast {v : Val} {t1 t2 : CType} {a1 a2 : Attr}
    (h : Testing.FastLZSpec.PointerArg v) :
    semCast v (.Tpointer t1 a1) (.Tpointer t2 a2) m = some v :=
  by rcases h with ⟨b, o, rfl⟩ | rfl <;> rfl

end SafeCompCert.CsemDirect.FastLZ
