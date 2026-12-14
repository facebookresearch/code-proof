import SafeCompCert.CsemDirect.FastLZ.Dec2Copy

namespace SafeCompCert.CsemDirect.FastLZ
open CompCert WP
open SafeCompCert.FastLZRef SafeCompCert.FastLZDec
open SafeCompCert.Testing.FastLZSrc (fn_fastlz2_decompress)
set_option maxRecDepth 100000

theorem dec2_match (S : ExtSpec) (hS : LocalStore.ExtHides S) {q : CsyntaxProgram}
    (hq : LocalStore.checkProgram q = true)
    (h_mv : AnyClient.LibCallee q "fastlz_memmove" fdC_fastlz_memmove)
    (hok_mv : Transport.SpecOK S q fdC_fastlz_memmove
      (memmoveSpec.full (globalenvC q) fdC_fastlz_memmove))
    {e : CEnv} {m₀ : Mem} {args : List Val} {x : DecX} (hp : DecPre m₀ args x)
    (hbi : x.bi < m₀.nextblock) (hbo : x.bo < m₀.nextblock)
    {f ctrl L0 ip1 : Nat} {s : DState} {m : Mem} {k : Cont} {n : Nat} (hk : callCont k = .Kstop)
    (hP : Dec2MatchPre (AnyClient.Ctx.ofClient S hS q hq).ge e m₀ x f ctrl L0 ip1 s m)
    (hnormal : ∀ (m : Mem) (s' : DState),
      Dec2Done (AnyClient.Ctx.ofClient S hS q hq).ge e m₀ x f ctrl s s' m →
      Wp (AnyClient.Ctx.ofClient S hS q hq)
        (fun t v m' => DecPost (decompress2 x.input x.maxout) x m₀ t v m') n E0
        (.State fn_fastlz2_decompress .Sskip k e m)) :
    Wp (AnyClient.Ctx.ofClient S hS q hq)
      (fun t v m' => DecPost (decompress2 x.input x.maxout) x m₀ t v m') n E0
      (.State fn_fastlz2_decompress dec2MatchCommon k e m) := by
  obtain ⟨hres, hfuel, hctrl, hip1, hout, htok, hB, hL⟩ := hP
  have hlen := hp.len_ge
  have hlenI := hp.len_int
  have hmaxI := hp.maxout_int
  have hnwI := hp.nowrap_in
  have hb : byteAt x.input ip1 < 256 := byteAt_lt_256 hp.input_in.bytes _
  unfold dec2MatchCommon dec2LoopBody
  conv => arg 5; arg 2; unfold fn_fastlz2_decompress; dsimp only

  csp_steps
  have hw1 := hB.input_in.weakValid (i := ip1) (by omega) (by omega)
  have hw2 := hB.input_in.weakValid (i := x.input.length) (by omega) (by omega)
  csp_simple
  csp_int
  csp_steps
  · dec_bound_fail dec2_post_none hbi hbo hB hL hres
      (by rw [htok]; exact matchTail2_none_of_not_lt (by omega))
  intro h
  simp at h
  csp_steps
  have hl := hB.load_input hnwI (i := ip1) h
  csp_set'
  csp_int
  dec_store m hL hB hbi hbo
  csp_steps
  csp_incr'
  dec_store m hL hB hbi hbo
  csp_steps
  csp_assignop'
  csp_int
  dec_store m hL hB hbi hbo
  dec2_vs at hL
  rw [show ((L0 : Int) + 3) = ((L0 + 3 : Nat) : Int) from by omega,
    show ((ctrl : Int) % 32 * 256) = (((ctrl % 32) * 256 : Nat) : Int) from by omega,
    show Val.loadResult MemoryChunk.Mint8unsigned
        (.Vint (Wrd.repr 32 (byteAt x.input ip1)))
      = .Vint (Wrd.repr 32 (byteAt x.input ip1)) from loadResult_u8 hb] at hL

  rw [dec_repr32_mod (L0 + 3)] at hL
  csp_steps
  csp_set'
  csp_int
  dec_store m hL hB hbi hbo
  dec2_vs at hL
  rw [show (((ctrl % 32) * 256 + byteAt x.input ip1 : Nat) : Int) + 1
      = (((ctrl % 32) * 256 + 1 + byteAt x.input ip1 : Nat) : Int) from by omega] at hL
  have hcopyNear (hnear : ¬ (byteAt x.input ip1 = 255 ∧ ctrl % 32 = 31)) :
      Wp (AnyClient.Ctx.ofClient S hS q hq)
        (fun t v m' => DecPost (decompress2 x.input x.maxout) x m₀ t v m') n E0
        (.State fn_fastlz2_decompress dec2Copy k e m) := by
    have hL := (hL.forget 11).forget 14
    dec2_vs at hL
    exact dec2_copy (W := (L0 + 3) % 4294967296) S hS hq h_mv hok_mv hp hbi hbo hk
      ⟨hres, hfuel, by omega, hout, by omega, by omega,
       by rw [htok]; exact matchTail2_near h hnear, hB, hL⟩ hnormal
  csp_steps
  csp_simple
  csp_int
  csp_steps
  · intro hc
    simp only [decide_eq_true_eq] at hc
    have hc255 : byteAt x.input ip1 = 255 := by omega
    csp_steps
    csp_simple
    csp_int
    csp_steps
    · intro ho
      simp only [decide_eq_true_eq] at ho
      have h31 : ctrl % 32 = 31 := by omega

      csp_steps
      have hw1 := hB.input_in.weakValid (i := ip1 + 1) (by omega) (by omega)
      have hw2 := hB.input_in.weakValid (i := x.input.length - 2) (by omega) (by omega)
      csp_simple
      csp_int
      csp_steps
      · dec_bound_fail dec2_post_none hbi hbo hB hL hres
          (by rw [htok]; exact matchTail2_far_none h ⟨hc255, h31⟩ (by omega))
      intro hlt
      simp at hlt
      have hb1 : byteAt x.input (ip1 + 1) < 256 := byteAt_lt_256 hp.input_in.bytes _
      have hb2 : byteAt x.input (ip1 + 2) < 256 := byteAt_lt_256 hp.input_in.bytes _
      csp_steps
      have hl := hB.load_input hnwI (i := ip1 + 1) (by omega)
      csp_set'
      csp_int
      dec_store m hL hB hbi hbo
      csp_steps
      csp_incr'
      dec_store m hL hB hbi hbo
      dec2_vs at hL
      rw [show ((byteAt x.input (ip1 + 1) : Int) * 256)
          = ((byteAt x.input (ip1 + 1) * 256 : Nat) : Int) from by omega] at hL
      csp_steps
      have hl := hB.load_input hnwI (i := ip1 + 2) (by omega)
      csp_assignop'
      csp_int
      dec_store m hL hB hbi hbo
      csp_steps
      csp_incr'
      dec_store m hL hB hbi hbo
      csp_steps
      csp_set'
      csp_int
      dec_store m hL hB hbi hbo
      dec2_vs at hL
      rw [show (((byteAt x.input (ip1 + 1) * 256 + byteAt x.input (ip1 + 2) : Nat) : Int)
            + 8191 + 1)
          = ((8192 + byteAt x.input (ip1 + 1) * 256 + byteAt x.input (ip1 + 2) : Nat) : Int)
        from by omega] at hL
      have hL := (hL.forget 11).forget 14
      dec2_vs at hL
      csp_step
      csp_step
      change Wp _ _ _ _ (CState.State _ dec2Copy _ _ _)
      exact dec2_copy (W := (L0 + 3) % 4294967296) S hS hq h_mv hok_mv hp hbi hbo hk
        ⟨hres, hfuel, by omega, hout, by omega, by omega,
         by rw [htok]; exact matchTail2_far h ⟨hc255, h31⟩ (by omega), hB, hL⟩ hnormal
    intro ho
    simp at ho
    csp_step
    change Wp _ _ _ _ (CState.State _ dec2Copy _ _ _)
    exact hcopyNear (by omega)
  intro hc
  simp at hc
  csp_step
  change Wp _ _ _ _ (CState.State _ dec2Copy _ _ _)
  exact hcopyNear (by omega)

end SafeCompCert.CsemDirect.FastLZ
