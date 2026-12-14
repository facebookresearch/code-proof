import SafeCompCert.CsemDirect.FastLZ.Comp2Tail
import SafeCompCert.CsemDirect.FastLZ.CompPatch
import SafeCompCert.CsemDirect.WP.MemCell

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP
open SafeCompCert.FastLZ.RefEncode SafeCompCert.FastLZ.RefComp
open SafeCompCert.FastLZ.RefStep2 SafeCompCert.FastLZ.RefLoop2
open SafeCompCert.FastLZRef (byteAt finalBytes finalWritten mark2
  compress2State compress2 compress2Written)
open SafeCompCert.Testing.FastLZSrc (fn_fastlz2_compress)

set_option maxRecDepth 100000

def comp2MarkerSeq : Statement := compDrop 1 comp2Final

theorem comp2_marker {c : WP.Ctx} {j : Nat} {e : CEnv} {m₀ m : Mem}
    {args : List Val} {x : CompX} (P : CompFixed m₀ args x) {s : CompS}
    (hs : s = compress2State x.input) (hinv : CInv x.input.length s)
    (hhead : HeadOk s) (hM : CompMem x m₀ (finalWritten s) s.htab m)
    (hL : Loc c.ge fn_fastlz2_compress e m₀ (compFp x (physLen s)) m
      (compVsAt x (x.input.length - 1) x.input.length (finalBytes s).length
        s.pending.length none none none none none none none none none)) :
    Wp c (comp2Post m₀ x) j E0
      (.State fn_fastlz2_compress comp2MarkerSeq .Kstop e m) := by
  obtain ⟨b, bs, hbuf, hb31⟩ := finalWritten_head hinv hhead
  have hnwo := P.hp.nowrap_out
  have h13 := P.len13
  have hcap : physLen s ≤ x.cap := comp_physLen_le_cap P hinv
  have hlen : (finalWritten s).length = physLen s := finalWritten_length s
  have hphys : 0 < physLen s := by rw [← hlen, hbuf]; simp
  comp_stmt
  csp_steps
  have hl : Mem.load .Mint8unsigned m x.bo (Ptrofs.unsigned x.oo + 0)
      = some (u8v b) := by
    have := hM.out_in.load (i := 0) (by rw [hbuf]; simp)
    simpa [hbuf] using this
  apply wp_assignop_mem_at rfl
  case hl => csp_eval
  case hty => rfl
  case hacc => rfl
  case hvol => rfl
  case hld =>
    rw [unsigned_ptrAt (by omega)]
    exact hl
  case hr => csp_eval
  case hop => rfl
  case hc => rfl
  case hva =>
    rw [unsigned_ptrAt (by omega)]
    exact writableBytes_access hM.wr (by omega)
  intro m' hsx
  dsimp only [castIntInt] at hsx
  csp_int at hsx
  rw [unsigned_ptrAt (by omega), byteVal_or32 (by omega)] at hsx
  have hout : NBytesIn m' x.bo (Ptrofs.unsigned x.oo) (mark2 (finalWritten s)) := by
    have := hM.out_in.store_set (i := 0) (by rw [hbuf]; simp) (by omega) P.bo_pos hsx
    rw [hbuf] at this ⊢
    exact this
  have hM := hM.store_output P (i := 0) (by omega) hsx hout
  have hL := comp_loc_store_inside P hL (by omega) hsx
  csp_steps
  csp_simple
  refine wp_ret_loc hL rfl semCast_long_i32 ?_
  intro m'' hu hu'
  show CompBufPost (compress2 x.input) (compress2Written x.input) x m₀ E0 _ m''
  rw [compress2_ge_four (by omega), compress2Written_ge_four (by omega), ← hs]
  refine ⟨rfl, by simp [mark2_length],
    nBytesIn_unchanged_lt hM.out_in hu' P.bo_lt (validBlock_of_loc hL P.bo_lt),
    nBytesIn_unchanged_lt hM.input_in hu' P.bi_lt (validBlock_of_loc hL P.bi_lt),
    ⟨by rw [mark2_length, hlen]; exact hu⟩, pk_ret hM.pk hu',
    writable_unchanged_entry hM.wr hu' (validBlock_of_loc hL P.bo_lt) P.bo_lt⟩

theorem comp2_final {c : WP.Ctx} {j : Nat} {e : CEnv} {m₀ m : Mem}
    {args : List Val} {x : CompX} (P : CompFixed m₀ args x)
    {s : CompS} (hs : s = compress2State x.input)
    (hS : Comp2TailState c.ge e m₀ x s m) (hip : s.ip = x.input.length) :
    Wp c (comp2Post m₀ x) j E0
      (.State fn_fastlz2_compress comp2Final .Kstop e m) := by
  obtain ⟨hinv, hhead, hM, hL⟩ := hS
  have hpend := hinv.pending_lt
  have hcap : physLen s ≤ x.cap := comp_physLen_le_cap P hinv
  rw [hip] at hL
  show Wp c (comp2Post m₀ x) j E0 (.State fn_fastlz2_compress
    (.Ssequence compPatchStmt comp2MarkerSeq) .Kstop e m)
  refine wp_det det_seq ?_
  refine comp_patch (Or.inr rfl) P hpend hcap (Nat.le_refl _) hM hL
    (fun m hM hout hL => ?_) j (Nat.le_refl j)
  intro i hi
  refine wp_det det_skip_seq ?_
  exact comp2_marker P hs hinv hhead ⟨hM.input_in, hout, hM.wr, hM.tab, hM.pk⟩ hL

theorem comp2_tail {c : WP.Ctx} {N : Nat} {e : CEnv} {m₀ m : Mem}
    {args : List Val} {x : CompX} (P : CompFixed m₀ args x) {s : CompS}
    (hS : Comp2Core c.ge e m₀ x s m)
    (hres : compress2State x.input
      = SafeCompCert.FastLZRef.leftoverAux x.input x.input.length
          (x.input.length + 1) s) :
    WpA c (comp2Post m₀ x) N E0
      (.State fn_fastlz2_compress comp2Tail .Kstop e m) := by
  intro j hj
  obtain ⟨hinv, hhead, hM, hL⟩ := hS
  have h13 := P.len13
  comp_stmt
  csp_steps
  csp_incr'
  intro m hL hsx
  have hM := hM.store_local P (by decide) hsx
  comp2_vs at hL
  rw [show x.input.length - 2 + 1 = x.input.length - 1 by omega] at hL
  refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_seq ?_))
  change Wp c (comp2Post m₀ x) j E0
    (.State fn_fastlz2_compress compLeftoverWhile (.Kseq comp2Final .Kstop) e m)
  refine comp2_leftover P ⟨hinv, hhead, hM, hL⟩ hres (by
    have := hinv.two_le_ip; omega) ?_ j (Nat.le_refl j)
  intro m hS hip i _
  exact wp_det det_skip_seq (comp2_final P rfl hS hip)

end SafeCompCert.CsemDirect.FastLZ
