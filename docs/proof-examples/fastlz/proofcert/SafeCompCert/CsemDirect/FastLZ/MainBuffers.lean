import SafeCompCert.CsemDirect.FastLZ.Prog
import SafeCompCert.CsemDirect.FastLZ.Bytes

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP

def mainFoot (bs : List Block) : Mem.LocPred :=
  fun b _ => b ∈ bs

structure MainVars where
  in1 : List Nat
  in2 : List Nat
  in3 : List Nat
  dec1 : List Nat
  dec2 : List Nat

structure MainInit (m : Mem) (x : MainVars) : Prop where
  in1_length : x.in1.length = 64
  in2_length : x.in2.length = 64
  in3_length : x.in3.length = 32
  dec1_length : x.dec1.length = 11
  dec2_length : x.dec2.length = 11
  in1_at : NBytesIn m fastlz_in1_blk 0 x.in1
  in2_at : NBytesIn m fastlz_in2_blk 0 x.in2
  in3_at : NBytesIn m fastlz_in3_blk 0 x.in3
  dec1_at : NBytesIn m fastlz_dec1_blk 0 x.dec1
  dec2_at : NBytesIn m fastlz_dec2_blk 0 x.dec2
  out1_wr : WP.WritableBytes m fastlz_out1_blk 0 68
  out2_wr : WP.WritableBytes m fastlz_out2_blk 0 68
  out3_wr : WP.WritableBytes m fastlz_out3_blk 0 35
  neg_out1_wr : WP.WritableBytes m fastlz_neg_out1_blk 0 1
  neg_out2_wr : WP.WritableBytes m fastlz_neg_out2_blk 0 1
  neg_out3_wr : WP.WritableBytes m fastlz_neg_out3_blk 0 1
  dec1_out_wr : WP.WritableBytes m fastlz_dec1_out_blk 0 64
  dec2_out_wr : WP.WritableBytes m fastlz_dec2_out_blk 0 64

variable {ge : CGenv} {f : Function} {e : CEnv} {m₀ m m' : Mem}
  {vs : List (Option Val)} {bs : List Block}

theorem main_lt (hlt : 81 < m₀.nextblock) {b : Block} (hb : b ≤ 81) :
    b < m₀.nextblock := by bomega

theorem main_input_loc {b : Block} {l : List Nat} (h : NBytesIn m₀ b 0 l)
    (hL : Loc ge f e m₀ (mainFoot bs) m vs) (hlt : 81 < m₀.nextblock)
    (hb : b ≤ 81) (hnot : b ∉ bs) : NBytesIn m b 0 l :=
  h.loc hL (main_lt hlt hb) (fun _ _ _ hf => hnot hf)

theorem main_writable_loc {b : Block} {n : Nat}
    (h : WP.WritableBytes m₀ b 0 n)
    (hL : Loc ge f e m₀ (mainFoot bs) m vs) (hlt : 81 < m₀.nextblock)
    (hb : b ≤ 81) (hnot : b ∉ bs) : WP.WritableBytes m b 0 n :=
  writable_loc h hL (main_lt hlt hb) (fun _ _ _ hf => hnot hf)

theorem main_loc_empty (hL : Loc ge f e m₀ (mainFoot bs) m vs)
    (hm : Modifies (fun _ _ => False) m m') :
    Loc ge f e m₀ (mainFoot bs) m' vs :=
  loc_unchanged hL hm.unchanged (fun _ _ h => h)

theorem main_loc_range {bo : Block} {lo hi : Int}
    (hL : Loc ge f e m₀ (mainFoot bs) m vs) (hlt : 81 < m₀.nextblock)
    (hb : bo ≤ 81)
    (hm : Modifies (locRange bo lo hi) m m') :
    Loc ge f e m₀ (mainFoot (bo :: bs)) m' vs :=
  (loc_modifies hL hm.unchanged (fun i _ o hfp => by
    obtain ⟨h1, -, -⟩ := hfp; bomega)).mono
    (fun b _ h => h.elim (List.mem_cons_of_mem bo)
      (fun hf => hf.1 ▸ List.mem_cons_self))

end SafeCompCert.CsemDirect.FastLZ
