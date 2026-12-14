import SafeCompCert.CsemDirect.FastLZ.Dec2Inv

namespace SafeCompCert.CsemDirect.FastLZ
open CompCert WP
open SafeCompCert.FastLZRef SafeCompCert.FastLZDec
open SafeCompCert.Testing.FastLZSrc (fn_fastlz2_decompress)
set_option maxRecDepth 100000

theorem dec2_chain (S : ExtSpec) (hS : LocalStore.ExtHides S) {q : CsyntaxProgram}
    (hq : LocalStore.checkProgram q = true)
    {e : CEnv} {m₀ : Mem} {args : List Val} {x : DecX} (hp : DecPre m₀ args x)
    (hbi : x.bi < m₀.nextblock) (hbo : x.bo < m₀.nextblock)
    {f ctrl : Nat} {s : DState} {k : Cont} {n : Nat} (hk : callCont k = .Kstop)
    (hnormal : ∀ (m : Mem) (L0 ip1 : Nat),
      Dec2MatchPre (AnyClient.Ctx.ofClient S hS q hq).ge e m₀ x f ctrl L0 ip1 s m →
      Wp (AnyClient.Ctx.ofClient S hS q hq)
        (fun t v m' => DecPost (decompress2 x.input x.maxout) x m₀ t v m') n E0
        (.State fn_fastlz2_decompress .Sskip k e m)) :
    ∀ (g len ipC : Nat) (m : Mem),
      Dec2ChainPre (AnyClient.Ctx.ofClient S hS q hq).ge e m₀ x f ctrl g len ipC s m →
      Wp (AnyClient.Ctx.ofClient S hS q hq)
        (fun t v m' => DecPost (decompress2 x.input x.maxout) x m₀ t v m') n E0
        (.State fn_fastlz2_decompress dec2Chain k e m) := by

  have round : ∀ {g len ipC : Nat} {m : Mem},
      (∀ (g' : Nat) (m : Mem) (len' ip' : Nat), g = g' + 1 →
        Dec2ChainPre (AnyClient.Ctx.ofClient S hS q hq).ge e m₀ x f ctrl g' len' ip' s m →
        Wp (AnyClient.Ctx.ofClient S hS q hq)
          (fun t v m' => DecPost (decompress2 x.input x.maxout) x m₀ t v m') n E0
          (.State fn_fastlz2_decompress dec2Chain k e m)) →
      Dec2ChainPre (AnyClient.Ctx.ofClient S hS q hq).ge e m₀ x f ctrl g len ipC s m →
      Wp (AnyClient.Ctx.ofClient S hS q hq)
        (fun t v m' => DecPost (decompress2 x.input x.maxout) x m₀ t v m') n E0
        (.State fn_fastlz2_decompress dec2Chain k e m) := by
    intro g len ipC m hagain hP
    obtain ⟨hres, hfuel, hctrl, h6, hip, hout, hch, hchfuel, hB, hL⟩ := hP
    have hlen := hp.len_ge
    have hlenI := hp.len_int
    have hmaxI := hp.maxout_int
    have hnwI := hp.nowrap_in
    have hb : byteAt x.input ipC < 256 := byteAt_lt_256 hp.input_in.bytes _
    unfold dec2Chain dec2LoopBody
    conv => arg 5; arg 2; unfold fn_fastlz2_decompress; dsimp only

    refine wp_det det_dowhile ?_
    csp_steps
    have hw1 := hB.input_in.weakValid (i := ipC) (by omega) (by omega)
    have hw2 := hB.input_in.weakValid (i := x.input.length - 2) (by omega) (by omega)

    csp_simple
    csp_int
    csp_steps
    · dec_bound_fail dec2_post_none hbi hbo hB hL hres
        (token2_long_none h6 (by rw [hch]; exact lengthChainAux_succ_none (by omega)))
    intro h
    simp at h
    csp_steps
    have hl := hB.load_input hnwI (i := ipC) (by omega)
    csp_set'
    csp_int
    dec_store m hL hB hbi hbo
    csp_steps
    csp_incr'
    dec_store m hL hB hbi hbo
    dec2_vs at hL
    rw [show Val.loadResult MemoryChunk.Mint8unsigned
          (.Vint (Wrd.repr 32 (byteAt x.input ipC)))
        = .Vint (Wrd.repr 32 (byteAt x.input ipC)) from loadResult_u8 hb] at hL
    csp_steps
    csp_assignop'
    csp_int
    dec_store m hL hB hbi hbo
    dec2_vs at hL
    rw [show ((ctrl : Int) % 32 * 256) = (((ctrl % 32) * 256 : Nat) : Int) from by omega] at hL
    csp_steps
    csp_simple
    csp_int
    csp_steps
    · intro h255
      simp only [decide_eq_true_eq] at h255
      have h255n : byteAt x.input ipC = 255 := by omega
      obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      rw [h255n] at hL
      have hL := hL.forget 14
      dec2_vs at hL
      change Wp _ _ _ _ (CState.State _ dec2Chain _ _ _)
      refine hagain g' m (len + 255) (ipC + 1) rfl
        ⟨hres, hfuel, hctrl, h6, by omega, hout, ?_, by omega, hB, hL⟩
      rw [hch]
      exact lengthChainAux_succ_255 (by omega) h255n
    intro h255
    simp at h255
    have h255n : byteAt x.input ipC ≠ 255 := by omega
    have hL := hL.forget 14
    dec2_vs at hL
    refine hnormal m (len + byteAt x.input ipC) (ipC + 1)
      ⟨hres, hfuel, hctrl, by omega, hout, ?_, hB, hL⟩
    exact token2_long_tail h6 (by rw [hch]; exact lengthChainAux_succ_final (by omega) h255n)
  intro g
  induction g with
  | zero =>
    intro len ipC m hP
    exact round (fun g' _ _ _ h => absurd h (by omega)) hP
  | succ g ih =>
    intro len ipC m hP
    refine round ?_ hP
    intro g' m len' ip' h hP'
    obtain rfl : g' = g := by omega
    exact ih len' ip' m hP'

end SafeCompCert.CsemDirect.FastLZ
