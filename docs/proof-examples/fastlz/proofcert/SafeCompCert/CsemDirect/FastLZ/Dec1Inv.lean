import SafeCompCert.CsemDirect.FastLZ.DecCommon
import SafeCompCert.CsemDirect.FastLZ.Prog
import SafeCompCert.CsemDirect.FastLZ.RefDec1
import SafeCompCert.CsemDirect.FastLZ.SpecHelp

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP
open SafeCompCert.FastLZRef SafeCompCert.FastLZDec
open SafeCompCert.Testing.FastLZSrc (fn_fastlz1_decompress)

set_option maxRecDepth 100000

abbrev Dec1State := DecState fn_fastlz1_decompress decompress1 decodeLoop1Aux
abbrev Dec1Done := DecDone fn_fastlz1_decompress decompress1 decodeLoop1Aux token1
abbrev Dec1Break := DecBreak fn_fastlz1_decompress decompress1

variable {ge : CGenv} {e : CEnv} {m₀ m m' : Mem} {x : DecX}

theorem dec1_post_none {f ctrl : Nat} {s : DState} {vs : List (Option Val)}
    (hbi : x.bi < m₀.nextblock) (hbo : x.bo < m₀.nextblock)
    (hB : DecBufs x m₀ s.out m)
    (hL : Loc ge fn_fastlz1_decompress e m₀ (decFp x s.out.length) m vs)
    (hres : decompress1 x.input x.maxout
      = decodeLoop1Aux x.input x.input.length x.maxout (f + 1) ctrl s)
    (htok : token1 x.input x.input.length x.maxout ctrl s = none)
    (hu : Mem.UnchangedOn (fun b o => ¬ decFp x s.out.length b o) m₀ m')
    (hu' : Mem.UnchangedOn (fun b _ => b < m₀.nextblock) m m') :
    DecPost (decompress1 x.input x.maxout) x m₀ E0 (.Vint (Wrd.repr 32 0)) m' :=
  dec_post hbi hbo hB hL (by rw [hres, decodeLoop1Aux_none htok]) rfl hu hu'

theorem dec1_entryVals (x : DecX) : entryVals fn_fastlz1_decompress
    [ptrAt x.bi x.oi 0, .Vint (Wrd.repr 32 x.input.length), ptrAt x.bo x.oo 0,
     .Vint (Wrd.repr 32 x.maxout)]
    = [some (ptrAt x.bi x.oi 0), some (.Vint (Wrd.repr 32 x.input.length)),
       some (ptrAt x.bo x.oo 0), some (.Vint (Wrd.repr 32 x.maxout)),
       none, none, none, none, none, none, none, none, none, none, none] := rfl

theorem dec1_idx_ip : idx fn_fastlz1_decompress 5714 = 4 := by decide
theorem dec1_idx_ip_limit : idx fn_fastlz1_decompress 410279206184530 = 5 := by decide
theorem dec1_idx_ip_bound : idx fn_fastlz1_decompress 340262747366994 = 6 := by decide
theorem dec1_idx_op : idx fn_fastlz1_decompress 5720 = 7 := by decide
theorem dec1_idx_op_limit : idx fn_fastlz1_decompress 410279206184536 = 8 := by decide
theorem dec1_idx_ctrl : idx fn_fastlz1_decompress 22394700 = 9 := by decide
theorem dec1_idx_len : idx fn_fastlz1_decompress 357269 = 10 := by decide
theorem dec1_idx_ofs : idx fn_fastlz1_decompress 377816 = 11 := by decide
theorem dec1_idx_distance : idx fn_fastlz1_decompress 343897133139085 = 12 := by decide
theorem dec1_idx_code : idx fn_fastlz1_decompress 20502028 = 13 := by decide
theorem dec1_idx_ref : idx fn_fastlz1_decompress 324507 = 14 := by decide

macro "dec1_vs" "at" h:ident : tactic => `(tactic|
  (try simp only [Nat.zero_add, ← Int.natCast_add, dec1_entryVals, dec1_idx_ip,
      dec1_idx_ip_limit, dec1_idx_ip_bound, dec1_idx_op, dec1_idx_op_limit,
      dec1_idx_ctrl, dec1_idx_len, dec1_idx_ofs, dec1_idx_distance,
      dec1_idx_code, dec1_idx_ref] at $h:ident
   try dsimp only [List.set] at $h:ident))

def dec1LoopBody : Statement :=
  match fn_fastlz1_decompress.fnBody with
  | .Ssequence _ (.Ssequence _ (.Ssequence _ (.Ssequence _ (.Ssequence _
      (.Ssequence _ (.Ssequence _ (.Ssequence _ (.Ssequence _
        (.Ssequence (.Swhile _ b) _))))))))) => b
  | _ => .Sskip

def dec1Tail : Statement :=
  match dec1LoopBody with
  | .Ssequence _ t => t
  | _ => .Sskip

def dec1Literal : Statement :=
  match dec1LoopBody with
  | .Ssequence (.Sifthenelse _ _ b) _ => b
  | _ => .Sskip

def dec1MatchCommon : Statement :=
  match dec1LoopBody with
  | .Ssequence (.Sifthenelse _ (.Ssequence _ (.Ssequence _
      (.Ssequence _ c))) _) _ => c
  | _ => .Sskip

structure Dec1MatchPre (ge : CGenv) (e : CEnv) (m₀ : Mem) (x : DecX)
    (f ctrl L0 ip1 : Nat) (s : DState) (m : Mem) : Prop where
  res : decompress1 x.input x.maxout
    = decodeLoop1Aux x.input x.input.length x.maxout (f + 1) ctrl s
  fuel : x.input.length - s.ip + 1 ≤ f + 1
  ctrl_lt : ctrl < 256
  len_le : L0 ≤ 261
  ip_le : ip1 ≤ x.input.length
  out_le : s.out.length ≤ x.maxout
  tok : token1 x.input x.input.length x.maxout ctrl s
    = if ip1 < x.input.length then
        decodedMatch x.maxout s (ip1 + 1) (L0 + 3)
          ((ctrl % 32) * 256 + 1 + byteAt x.input ip1)
      else none
  bufs : DecBufs x m₀ s.out m
  loc : Loc ge fn_fastlz1_decompress e m₀ (decFp x s.out.length) m
    (decVsMatch x s ctrl ip1 L0)

end SafeCompCert.CsemDirect.FastLZ
