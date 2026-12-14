import SafeCompCert.CsemDirect.FastLZ.Dec2Inv

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP
open SafeCompCert.FastLZRef SafeCompCert.FastLZDec
open SafeCompCert.Testing.FastLZSrc (fn_fastlz2_decompress)

set_option maxRecDepth 100000

theorem dec2_tail (S : ExtSpec) (hS : LocalStore.ExtHides S) {q : CsyntaxProgram}
    (hq : LocalStore.checkProgram q = true) {e : CEnv} {m₀ : Mem} {args : List Val}
    {x : DecX} (hp : DecPre m₀ args x) (hbi : x.bi < m₀.nextblock)
    (hbo : x.bo < m₀.nextblock) {f ctrl : Nat} {s s' : DState} {m : Mem}
    {k : Cont} {n : Nat}
    (hP : Dec2Done (AnyClient.Ctx.ofClient S hS q hq).ge e m₀ x f ctrl s s' m)
    (hnormal : ∀ (m : Mem) (f' ctrl' : Nat) (s'' : DState),
      Dec2State (AnyClient.Ctx.ofClient S hS q hq).ge e m₀ x f' ctrl' s'' m →
      Wp (AnyClient.Ctx.ofClient S hS q hq)
        (fun t v m' => DecPost (decompress2 x.input x.maxout) x m₀ t v m') n E0
        (.State fn_fastlz2_decompress .Sskip k e m))
    (hbreak : ∀ m : Mem,
      Dec2Break (AnyClient.Ctx.ofClient S hS q hq).ge e m₀ x s' m →
      Wp (AnyClient.Ctx.ofClient S hS q hq)
        (fun t v m' => DecPost (decompress2 x.input x.maxout) x m₀ t v m') n E0
        (.State fn_fastlz2_decompress .Sbreak k e m)) :
    Wp (AnyClient.Ctx.ofClient S hS q hq)
      (fun t v m' => DecPost (decompress2 x.input x.maxout) x m₀ t v m') n E0
      (.State fn_fastlz2_decompress dec2Tail k e m) := by
  obtain ⟨hres, hfuel, htok, hB, hL⟩ := hP
  have hlen := hp.len_ge
  have hnwI := hp.nowrap_in
  have hip : s'.ip ≤ x.input.length := (token2_spec htok).ip_le
  have hout : s'.out.length ≤ x.maxout := (token2_spec htok).out_le_maxout
  unfold dec2Tail dec2LoopBody
  conv => arg 5; arg 2; unfold fn_fastlz2_decompress; dsimp only
  csp_steps
  have hw1 := hB.input_in.weakValid (i := s'.ip) (by omega) (by omega)
  have hw2 := hB.input_in.weakValid (i := x.input.length) (by omega) (by omega)
  csp_simple
  csp_int
  csp_steps
  ·
    intro h
    simp at h
    csp_steps
    exact hbreak m ⟨by rw [hres, decodeLoop2Aux_stop htok (by omega)], hB, hL⟩
  intro h
  simp at h
  csp_steps
  have hb : byteAt x.input s'.ip < 256 := byteAt_lt_256 hp.input_in.bytes _
  have hl := hB.load_input hnwI (i := s'.ip) (by omega)
  csp_set'
  dec_store m hL hB hbi hbo
  csp_steps
  csp_incr'
  dec_store m hL hB hbi hbo
  dec2_vs at hL
  csp_steps
  obtain ⟨f', hres', hfuel'⟩ := dec_cont_fuel hres hfuel (token2_spec htok).ip_lt
      (fun _ => decodeLoop2Aux_cont htok (by omega)) (by omega)
  exact hnormal m f' (byteAt x.input s'.ip) { s' with ip := s'.ip + 1 }
    ⟨hres', hfuel', hb, by dsimp only; omega, hout, hB, hL⟩

end SafeCompCert.CsemDirect.FastLZ
