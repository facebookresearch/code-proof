import SafeCompCert.CsemDirect.FastLZ.Dec2Pure
import SafeCompCert.CsemDirect.FastLZ.DecCommon
import SafeCompCert.CsemDirect.FastLZ.Prog
import SafeCompCert.CsemDirect.FastLZ.SpecHelp

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP
open SafeCompCert.FastLZRef SafeCompCert.FastLZDec
open SafeCompCert.Testing.FastLZSrc (fn_fastlz2_decompress)

set_option maxRecDepth 100000

abbrev Dec2State := DecState fn_fastlz2_decompress decompress2 decodeLoop2Aux
abbrev Dec2Done := DecDone fn_fastlz2_decompress decompress2 decodeLoop2Aux token2
abbrev Dec2Break := DecBreak fn_fastlz2_decompress decompress2

variable {ge : CGenv} {e : CEnv} {m₀ m m' : Mem} {x : DecX}

theorem dec2_post_none {f ctrl : Nat} {s : DState} {vs : List (Option Val)}
    (hbi : x.bi < m₀.nextblock) (hbo : x.bo < m₀.nextblock)
    (hB : DecBufs x m₀ s.out m)
    (hL : Loc ge fn_fastlz2_decompress e m₀ (decFp x s.out.length) m vs)
    (hres : decompress2 x.input x.maxout
      = decodeLoop2Aux x.input x.input.length x.maxout (f + 1) ctrl s)
    (htok : token2 x.input x.input.length x.maxout ctrl s = none)
    (hu : Mem.UnchangedOn (fun b o => ¬ decFp x s.out.length b o) m₀ m')
    (hu' : Mem.UnchangedOn (fun b _ => b < m₀.nextblock) m m') :
    DecPost (decompress2 x.input x.maxout) x m₀ E0 (.Vint (Wrd.repr 32 0)) m' :=
  dec_post hbi hbo hB hL (by rw [hres, decodeLoop2Aux_none htok]) rfl hu hu'

theorem dec2_entryVals (x : DecX) : entryVals fn_fastlz2_decompress
    [ptrAt x.bi x.oi 0, .Vint (Wrd.repr 32 x.input.length), ptrAt x.bo x.oo 0,
     .Vint (Wrd.repr 32 x.maxout)]
    = [some (ptrAt x.bi x.oi 0), some (.Vint (Wrd.repr 32 x.input.length)),
       some (ptrAt x.bo x.oo 0), some (.Vint (Wrd.repr 32 x.maxout)),
       none, none, none, none, none, none, none, none, none, none, none] := rfl

theorem dec2_idx_ip : idx fn_fastlz2_decompress 5714 = 4 := by decide
theorem dec2_idx_ip_limit : idx fn_fastlz2_decompress 410279206184530 = 5 := by decide
theorem dec2_idx_ip_bound : idx fn_fastlz2_decompress 340262747366994 = 6 := by decide
theorem dec2_idx_op : idx fn_fastlz2_decompress 5720 = 7 := by decide
theorem dec2_idx_op_limit : idx fn_fastlz2_decompress 410279206184536 = 8 := by decide
theorem dec2_idx_ctrl : idx fn_fastlz2_decompress 22394700 = 9 := by decide
theorem dec2_idx_len : idx fn_fastlz2_decompress 357269 = 10 := by decide
theorem dec2_idx_ofs : idx fn_fastlz2_decompress 377816 = 11 := by decide
theorem dec2_idx_distance : idx fn_fastlz2_decompress 343897133139085 = 12 := by decide
theorem dec2_idx_ref : idx fn_fastlz2_decompress 324507 = 13 := by decide
theorem dec2_idx_code : idx fn_fastlz2_decompress 20502028 = 14 := by decide

macro "dec2_vs" "at" h:ident : tactic => `(tactic|
  (try simp only [Nat.zero_add, ← Int.natCast_add, dec2_entryVals, dec2_idx_ip,
      dec2_idx_ip_limit, dec2_idx_ip_bound, dec2_idx_op, dec2_idx_op_limit,
      dec2_idx_ctrl, dec2_idx_len, dec2_idx_ofs, dec2_idx_distance,
      dec2_idx_ref, dec2_idx_code] at $h:ident
   try dsimp only [List.set] at $h:ident))

def dec2LoopBody : Statement :=
  match fn_fastlz2_decompress.fnBody with
  | .Ssequence _ (.Ssequence _ (.Ssequence _ (.Ssequence _ (.Ssequence _
      (.Ssequence _ (.Ssequence _ (.Ssequence _ (.Ssequence _
        (.Ssequence (.Swhile _ b) _))))))))) => b
  | _ => .Sskip

def dec2Tail : Statement :=
  match dec2LoopBody with
  | .Ssequence _ t => t
  | _ => .Sskip

def dec2Literal : Statement :=
  match dec2LoopBody with
  | .Ssequence (.Sifthenelse _ _ b) _ => b
  | _ => .Sskip

def dec2Chain : Statement :=
  match dec2LoopBody with
  | .Ssequence (.Sifthenelse _ (.Ssequence _ (.Ssequence _
      (.Ssequence (.Sifthenelse _ c _) _))) _) _ => c
  | _ => .Sskip

def dec2MatchCommon : Statement :=
  match dec2LoopBody with
  | .Ssequence (.Sifthenelse _ (.Ssequence _ (.Ssequence _
      (.Ssequence _ c))) _) _ => c
  | _ => .Sskip

def dec2Copy : Statement :=
  match dec2LoopBody with
  | .Ssequence (.Sifthenelse _ (.Ssequence _ (.Ssequence _
      (.Ssequence _ (.Ssequence _ (.Ssequence _ (.Ssequence _
        (.Ssequence _ (.Ssequence _ (.Ssequence _ c))))))))) _) _ => c
  | _ => .Sskip

abbrev dec2VsCopy (x : DecX) (s : DState) (ctrl ip2 W dist : Nat) :
    List (Option Val) :=
  [some (ptrAt x.bi x.oi 0), some (.Vint (Wrd.repr 32 x.input.length)),
   some (ptrAt x.bo x.oo 0), some (.Vint (Wrd.repr 32 x.maxout)),
   some (ptrAt x.bi x.oi ip2), some (ptrAt x.bi x.oi x.input.length),
   some (ptrAt x.bi x.oi (x.input.length - 2)),
   some (ptrAt x.bo x.oo s.out.length), some (ptrAt x.bo x.oo x.maxout),
   some (.Vint (Wrd.repr 32 ctrl)), some (.Vint (Wrd.repr 32 W)),
   none, some (.Vint (Wrd.repr 32 dist)), none, none]

structure Dec2MatchPre (ge : CGenv) (e : CEnv) (m₀ : Mem) (x : DecX)
    (f ctrl L0 ip1 : Nat) (s : DState) (m : Mem) : Prop where
  res : decompress2 x.input x.maxout
    = decodeLoop2Aux x.input x.input.length x.maxout (f + 1) ctrl s
  fuel : x.input.length - s.ip + 1 ≤ f + 1
  ctrl_lt : ctrl < 256
  ip_le : ip1 ≤ x.input.length
  out_le : s.out.length ≤ x.maxout
  tok : token2 x.input x.input.length x.maxout ctrl s
    = matchTail2 x.input x.input.length x.maxout ctrl s ip1 L0
  bufs : DecBufs x m₀ s.out m
  loc : Loc ge fn_fastlz2_decompress e m₀ (decFp x s.out.length) m
    (decVsMatch x s ctrl ip1 L0)

structure Dec2CopyPre (ge : CGenv) (e : CEnv) (m₀ : Mem) (x : DecX)
    (f ctrl W ip2 dist : Nat) (s : DState) (m : Mem) : Prop where
  res : decompress2 x.input x.maxout
    = decodeLoop2Aux x.input x.input.length x.maxout (f + 1) ctrl s
  fuel : x.input.length - s.ip + 1 ≤ f + 1
  len_lt : W < 4294967296
  out_le : s.out.length ≤ x.maxout
  dist_pos : 1 ≤ dist
  dist_le : dist ≤ 73727
  tok : token2 x.input x.input.length x.maxout ctrl s
    = decodedMatch x.maxout s ip2 W dist
  bufs : DecBufs x m₀ s.out m
  loc : Loc ge fn_fastlz2_decompress e m₀ (decFp x s.out.length) m
    (dec2VsCopy x s ctrl ip2 W dist)

structure Dec2ChainPre (ge : CGenv) (e : CEnv) (m₀ : Mem) (x : DecX)
    (f ctrl g len ipC : Nat) (s : DState) (m : Mem) : Prop where
  res : decompress2 x.input x.maxout
    = decodeLoop2Aux x.input x.input.length x.maxout (f + 1) ctrl s
  fuel : x.input.length - s.ip + 1 ≤ f + 1
  ctrl_lt : ctrl < 256
  h6 : ctrl / 32 - 1 = 6
  ip_le : ipC ≤ x.input.length
  out_le : s.out.length ≤ x.maxout
  ch : lengthChainAux x.input x.input.length (x.input.length + 1) 6 s.ip
    = lengthChainAux x.input x.input.length (g + 1) len ipC
  chfuel : x.input.length - ipC ≤ g + 1
  bufs : DecBufs x m₀ s.out m
  loc : Loc ge fn_fastlz2_decompress e m₀ (decFp x s.out.length) m
    (decVsMatch x s ctrl ipC len)

end SafeCompCert.CsemDirect.FastLZ
