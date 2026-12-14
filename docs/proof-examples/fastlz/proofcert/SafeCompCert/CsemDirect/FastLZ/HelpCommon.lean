import SafeCompCert.CsemDirect.FastLZ.FrameOps
import SafeCompCert.CsemDirect.FastLZ.Prog
import SafeCompCert.CsemDirect.FastLZ.SpecHelp
import SafeCompCert.CsemDirect.FastLZ.LibcCopy
import SafeCompCert.CsemDirect.FastLZ.PtrOps2
import SafeCompCert.CsemDirect.WP.Heap
import SafeCompCert.CsemDirect.Libc.Has

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP

theorem loc_store_byte_range {ge : CGenv} {f : Function} {e : CEnv} {m₀ m m' : Mem}
    {vs : List (Option Val)} {b : Block} {lo hi : Int} {v : Val}
    (hL : Loc ge f e m₀ (locRange b lo hi) m vs) (hle : lo ≤ hi)
    (hs : Mem.store .Mint8unsigned m b hi v = some m') (hpos : 1 ≤ b)
    (hb : b < m₀.nextblock) : Loc ge f e m₀ (locRange b lo (hi + 1)) m' vs :=
  (loc_store_caller hL hs hpos hb).mono fun _ _ h => by
    rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
    · exact ⟨rfl, h1, by omega⟩
    · simp only [MemoryChunk.size] at h2
      exact ⟨rfl, by omega, by omega⟩

theorem NBytesIn.store_local {m₀ m m' : Mem} {b : Block} {o : Int} {bs : List Nat}
    {chunk : MemoryChunk} {i : Nat} {v : Val}
    (h : NBytesIn m b o bs)
    (hs : Mem.store chunk m (m₀.nextblock + i) 0 v = some m')
    (hb : b < m₀.nextblock) : NBytesIn m' b o bs :=
  h.store_other hs (fun h1 => by bomega)

theorem unsigned_repr64_of_lt {count : Nat} (h : count < 4294967296) :
    Wrd.unsigned (Wrd.repr 64 (count : Int)) = count :=
  unsigned_repr ⟨by omega, by omega⟩

end SafeCompCert.CsemDirect.FastLZ
