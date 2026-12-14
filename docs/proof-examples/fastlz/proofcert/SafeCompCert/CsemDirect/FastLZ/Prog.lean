import SafeCompCert.CsemDirect.WP
import SafeCompCert.CsemDirect.AnyClient.Ctx
import SafeCompCert.CsemDirect.AnyClient.TCBAny
import SafeCompCert.Testing.FastLZProg
import SafeCompCert.LibcMemcpy
import SafeCompCert.LibcMemmove

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert SafeCompCert.Testing.FastLZSrc

set_option maxRecDepth 100000

abbrev p : CsyntaxProgram := SafeCompCert.Testing.FastLZ.p

abbrev ge : CGenv := globalenvC p

def fdC_fastlz1_compress : CFundefC := .Internal fn_fastlz1_compress
def fdC_fastlz2_compress : CFundefC := .Internal fn_fastlz2_compress
def fdC_fastlz_memmove : CFundefC := .Internal fn_fastlz_memmove
def fdC_fastlz_memcpy : CFundefC := .Internal fn_fastlz_memcpy
def fdC_fastlz1_decompress : CFundefC := .Internal fn_fastlz1_decompress
def fdC_fastlz2_decompress : CFundefC := .Internal fn_fastlz2_decompress
def fdC_fastlz_compress : CFundefC := .Internal fn_fastlz_compress
def fdC_fastlz_decompress : CFundefC := .Internal fn_fastlz_decompress
def fdC_fastlz_compress_level : CFundefC := .Internal fn_fastlz_compress_level
def fdC_main : CFundefC := .Internal fn_main

def fdC_memcpy : CFundefC :=
  .External (.EF_external "memcpy" LibcMemcpy.memcpySig) [T1, T1, T3] T1 ccDefault

def fdC_memmove : CFundefC :=
  .External (.EF_external "memmove" LibcMemmove.memmoveSig) [T1, T1, T3] T1 ccDefault

abbrev fastlz1_compress_blk : Block := 59
abbrev fastlz2_compress_blk : Block := 63
abbrev fastlz_memmove_blk : Block := 60
abbrev fastlz_memcpy_blk : Block := 61
abbrev fastlz1_decompress_blk : Block := 62
abbrev fastlz2_decompress_blk : Block := 64
abbrev fastlz_compress_blk : Block := 65
abbrev fastlz_decompress_blk : Block := 66
abbrev fastlz_compress_level_blk : Block := 67
abbrev main_blk : Block := 81
abbrev memcpy_blk : Block := 57
abbrev memmove_blk : Block := 58
abbrev fastlz_in1_blk : Block := 68
abbrev fastlz_out1_blk : Block := 69
abbrev fastlz_in2_blk : Block := 70
abbrev fastlz_out2_blk : Block := 71
abbrev fastlz_in3_blk : Block := 72
abbrev fastlz_out3_blk : Block := 73
abbrev fastlz_dec1_blk : Block := 74
abbrev fastlz_dec1_out_blk : Block := 75
abbrev fastlz_dec2_blk : Block := 76
abbrev fastlz_dec2_out_blk : Block := 77
abbrev fastlz_neg_out1_blk : Block := 78
abbrev fastlz_neg_out2_blk : Block := 79
abbrev fastlz_neg_out3_blk : Block := 80

theorem symb_fastlz1_compress :
    Genv.findSymbol ge.genvGenv 114436442996180704365318095503 = some fastlz1_compress_blk :=
  by with_unfolding_all rfl
theorem symb_fastlz2_compress :
    Genv.findSymbol ge.genvGenv 114436442996180704434037572239 = some fastlz2_compress_blk :=
  by with_unfolding_all rfl
theorem symb_fastlz_memmove :
    Genv.findSymbol ge.genvGenv 23722243495516877830341263 = some fastlz_memmove_blk :=
  by with_unfolding_all rfl
theorem symb_fastlz_memcpy :
    Genv.findSymbol ge.genvGenv 464650825145123922625167 = some fastlz_memcpy_blk :=
  by with_unfolding_all rfl
theorem symb_fastlz1_decompress :
    Genv.findSymbol ge.genvGenv 468731670512355303884293380883087 = some fastlz1_decompress_blk :=
  by with_unfolding_all rfl
theorem symb_fastlz2_decompress :
    Genv.findSymbol ge.genvGenv 468731670512355303884362100359823 = some fastlz2_decompress_blk :=
  by with_unfolding_all rfl
theorem symb_fastlz_compress :
    Genv.findSymbol ge.genvGenv 1788069421815323541982528143 = some fastlz_compress_blk :=
  by with_unfolding_all rfl
theorem symb_fastlz_decompress :
    Genv.findSymbol ge.genvGenv 7323932351755551623228358509199 = some fastlz_decompress_blk :=
  by with_unfolding_all rfl
theorem symb_fastlz_compress_level :
    Genv.findSymbol ge.genvGenv 113285281070486648171172679345535042191 =
      some fastlz_compress_level_blk :=
  by with_unfolding_all rfl
theorem symb_main :
    Genv.findSymbol ge.genvGenv 22880918 = some main_blk :=
  by with_unfolding_all rfl
theorem symb_memcpy :
    Genv.findSymbol ge.genvGenv 105649365910 = some memcpy_blk :=
  by with_unfolding_all rfl
theorem symb_memmove :
    Genv.findSymbol ge.genvGenv 5393813693334 = some memmove_blk :=
  by with_unfolding_all rfl
theorem symb_fastlz_in1 :
    Genv.findSymbol ge.genvGenv 1177493290966434447 = some fastlz_in1_blk :=
  by with_unfolding_all rfl
theorem symb_fastlz_out1 :
    Genv.findSymbol ge.genvGenv 75470869457186177679 = some fastlz_out1_blk :=
  by with_unfolding_all rfl
theorem symb_fastlz_in2 :
    Genv.findSymbol ge.genvGenv 1195507689475916431 = some fastlz_in2_blk :=
  by with_unfolding_all rfl
theorem symb_fastlz_out2 :
    Genv.findSymbol ge.genvGenv 76623790961793024655 = some fastlz_out2_blk :=
  by with_unfolding_all rfl
theorem symb_fastlz_in3 :
    Genv.findSymbol ge.genvGenv 1213522087985398415 = some fastlz_in3_blk :=
  by with_unfolding_all rfl
theorem symb_fastlz_out3 :
    Genv.findSymbol ge.genvGenv 77776712466399871631 = some fastlz_out3_blk :=
  by with_unfolding_all rfl
theorem symb_fastlz_dec1 :
    Genv.findSymbol ge.genvGenv 75160072704385991311 = some fastlz_dec1_blk :=
  by with_unfolding_all rfl
theorem symb_fastlz_dec1_out :
    Genv.findSymbol ge.genvGenv 1808066476194893491774800527 = some fastlz_dec1_out_blk :=
  by with_unfolding_all rfl
theorem symb_fastlz_dec2 :
    Genv.findSymbol ge.genvGenv 76312994208992838287 = some fastlz_dec2_blk :=
  by with_unfolding_all rfl
theorem symb_fastlz_dec2_out :
    Genv.findSymbol ge.genvGenv 1808066477347814996381647503 = some fastlz_dec2_out_blk :=
  by with_unfolding_all rfl
theorem symb_fastlz_neg_out1 :
    Genv.findSymbol ge.genvGenv 1266191078246747333752898191 = some fastlz_neg_out1_blk :=
  by with_unfolding_all rfl
theorem symb_fastlz_neg_out2 :
    Genv.findSymbol ge.genvGenv 1285533891360581400548197007 = some fastlz_neg_out2_blk :=
  by with_unfolding_all rfl
theorem symb_fastlz_neg_out3 :
    Genv.findSymbol ge.genvGenv 1304876704474415467343495823 = some fastlz_neg_out3_blk :=
  by with_unfolding_all rfl
theorem main_id : p.progMain = 22880918 := by with_unfolding_all rfl

theorem fptr_fastlz1_compress :
    Genv.findFunctPtr ge.genvGenv fastlz1_compress_blk = some fdC_fastlz1_compress :=
  by with_unfolding_all rfl
theorem fptr_fastlz2_compress :
    Genv.findFunctPtr ge.genvGenv fastlz2_compress_blk = some fdC_fastlz2_compress :=
  by with_unfolding_all rfl
theorem fptr_fastlz_memmove :
    Genv.findFunctPtr ge.genvGenv fastlz_memmove_blk = some fdC_fastlz_memmove :=
  by with_unfolding_all rfl
theorem fptr_fastlz_memcpy :
    Genv.findFunctPtr ge.genvGenv fastlz_memcpy_blk = some fdC_fastlz_memcpy :=
  by with_unfolding_all rfl
theorem fptr_fastlz1_decompress :
    Genv.findFunctPtr ge.genvGenv fastlz1_decompress_blk = some fdC_fastlz1_decompress :=
  by with_unfolding_all rfl
theorem fptr_fastlz2_decompress :
    Genv.findFunctPtr ge.genvGenv fastlz2_decompress_blk = some fdC_fastlz2_decompress :=
  by with_unfolding_all rfl
theorem fptr_fastlz_compress :
    Genv.findFunctPtr ge.genvGenv fastlz_compress_blk = some fdC_fastlz_compress :=
  by with_unfolding_all rfl
theorem fptr_fastlz_decompress :
    Genv.findFunctPtr ge.genvGenv fastlz_decompress_blk = some fdC_fastlz_decompress :=
  by with_unfolding_all rfl
theorem fptr_fastlz_compress_level :
    Genv.findFunctPtr ge.genvGenv fastlz_compress_level_blk = some fdC_fastlz_compress_level :=
  by with_unfolding_all rfl
theorem fptr_main :
    Genv.findFunctPtr ge.genvGenv main_blk = some fdC_main :=
  by with_unfolding_all rfl
theorem fptr_memcpy :
    Genv.findFunctPtr ge.genvGenv memcpy_blk = some fdC_memcpy :=
  by with_unfolding_all rfl
theorem fptr_memmove :
    Genv.findFunctPtr ge.genvGenv memmove_blk = some fdC_memmove :=
  by with_unfolding_all rfl

theorem findFunct_ptr {b : Block} {fd : CFundefC}
    (h : Genv.findFunctPtr ge.genvGenv b = some fd) :
    Genv.findFunct ge.genvGenv (.Vptr b Ptrofs.zero) = some fd := by
  simp only [Genv.findFunct]; exact h

theorem check_p : LocalStore.checkProgram p = true := by decide +kernel
theorem wf_p : VerifierWF.Wf firstUnused p := by decide +kernel

theorem accepted_p : AnyClient.TCB.SafeCAcceptedWF p := ⟨wf_p, check_p⟩

open WP in
macro_rules | `(tactic| csp_fact) => `(tactic| first
  | exact symb_fastlz1_compress
  | exact symb_fastlz2_compress
  | exact symb_fastlz_memmove
  | exact symb_fastlz_memcpy
  | exact symb_fastlz1_decompress
  | exact symb_fastlz2_decompress
  | exact symb_fastlz_compress
  | exact symb_fastlz_decompress
  | exact symb_fastlz_compress_level
  | exact symb_main
  | exact symb_memcpy
  | exact symb_memmove
  | exact symb_fastlz_in1
  | exact symb_fastlz_out1
  | exact symb_fastlz_in2
  | exact symb_fastlz_out2
  | exact symb_fastlz_in3
  | exact symb_fastlz_out3
  | exact symb_fastlz_dec1
  | exact symb_fastlz_dec1_out
  | exact symb_fastlz_dec2
  | exact symb_fastlz_dec2_out
  | exact symb_fastlz_neg_out1
  | exact symb_fastlz_neg_out2
  | exact symb_fastlz_neg_out3
  | exact findFunct_ptr fptr_fastlz1_compress
  | exact findFunct_ptr fptr_fastlz2_compress
  | exact findFunct_ptr fptr_fastlz_memmove
  | exact findFunct_ptr fptr_fastlz_memcpy
  | exact findFunct_ptr fptr_fastlz1_decompress
  | exact findFunct_ptr fptr_fastlz2_decompress
  | exact findFunct_ptr fptr_fastlz_compress
  | exact findFunct_ptr fptr_fastlz_decompress
  | exact findFunct_ptr fptr_fastlz_compress_level
  | exact findFunct_ptr fptr_main
  | exact findFunct_ptr fptr_memcpy
  | exact findFunct_ptr fptr_memmove)

theorem entry_fastlz1_compress : WP.entryCheck ge.genvCenv fn_fastlz1_compress = true := by decide
theorem entry_fastlz2_compress : WP.entryCheck ge.genvCenv fn_fastlz2_compress = true := by decide
theorem entry_fastlz_memmove : WP.entryCheck ge.genvCenv fn_fastlz_memmove = true := by decide
theorem entry_fastlz_memcpy : WP.entryCheck ge.genvCenv fn_fastlz_memcpy = true := by decide
theorem entry_fastlz1_decompress :
    WP.entryCheck ge.genvCenv fn_fastlz1_decompress = true :=
  by decide
theorem entry_fastlz2_decompress :
    WP.entryCheck ge.genvCenv fn_fastlz2_decompress = true :=
  by decide
theorem entry_fastlz_compress : WP.entryCheck ge.genvCenv fn_fastlz_compress = true := by decide
theorem entry_fastlz_decompress : WP.entryCheck ge.genvCenv fn_fastlz_decompress = true := by decide
theorem entry_fastlz_compress_level :
    WP.entryCheck ge.genvCenv fn_fastlz_compress_level = true :=
  by decide
theorem entry_main : WP.entryCheck ge.genvCenv fn_main = true := by decide
theorem frame_fastlz_memmove : WP.frameCheck ge.genvCenv fn_fastlz_memmove = true := by decide
theorem frame_fastlz_memcpy : WP.frameCheck ge.genvCenv fn_fastlz_memcpy = true := by decide
theorem frame_fastlz1_decompress :
    WP.frameCheck ge.genvCenv fn_fastlz1_decompress = true :=
  by decide
theorem frame_fastlz2_decompress :
    WP.frameCheck ge.genvCenv fn_fastlz2_decompress = true :=
  by decide
theorem frame_fastlz_compress : WP.frameCheck ge.genvCenv fn_fastlz_compress = true := by decide
theorem frame_fastlz_decompress : WP.frameCheck ge.genvCenv fn_fastlz_decompress = true := by decide
theorem frame_fastlz_compress_level :
    WP.frameCheck ge.genvCenv fn_fastlz_compress_level = true :=
  by decide
theorem frame_main : WP.frameCheck ge.genvCenv fn_main = true := by decide

theorem entry0_fastlz1_compress : WP.entryCheck PTree.empty fn_fastlz1_compress = true := by decide
theorem entry0_fastlz2_compress : WP.entryCheck PTree.empty fn_fastlz2_compress = true := by decide
theorem entry0_fastlz_memmove : WP.entryCheck PTree.empty fn_fastlz_memmove = true := by decide
theorem entry0_fastlz_memcpy : WP.entryCheck PTree.empty fn_fastlz_memcpy = true := by decide
theorem entry0_fastlz1_decompress :
    WP.entryCheck PTree.empty fn_fastlz1_decompress = true :=
  by decide
theorem entry0_fastlz2_decompress :
    WP.entryCheck PTree.empty fn_fastlz2_decompress = true :=
  by decide
theorem entry0_fastlz_compress : WP.entryCheck PTree.empty fn_fastlz_compress = true := by decide
theorem entry0_fastlz_decompress :
    WP.entryCheck PTree.empty fn_fastlz_decompress = true :=
  by decide
theorem entry0_fastlz_compress_level :
    WP.entryCheck PTree.empty fn_fastlz_compress_level = true :=
  by decide
theorem entry0_main : WP.entryCheck PTree.empty fn_main = true := by decide
theorem frame0_fastlz_memmove : WP.frameCheck PTree.empty fn_fastlz_memmove = true := by decide
theorem frame0_fastlz_memcpy : WP.frameCheck PTree.empty fn_fastlz_memcpy = true := by decide
theorem frame0_fastlz1_decompress :
    WP.frameCheck PTree.empty fn_fastlz1_decompress = true :=
  by decide
theorem frame0_fastlz2_decompress :
    WP.frameCheck PTree.empty fn_fastlz2_decompress = true :=
  by decide
theorem frame0_fastlz_compress : WP.frameCheck PTree.empty fn_fastlz_compress = true := by decide
theorem frame0_fastlz_decompress :
    WP.frameCheck PTree.empty fn_fastlz_decompress = true :=
  by decide
theorem frame0_fastlz_compress_level :
    WP.frameCheck PTree.empty fn_fastlz_compress_level = true :=
  by decide
theorem frame0_main : WP.frameCheck PTree.empty fn_main = true := by decide

theorem frame0_fastlz1_compress_false :
    WP.frameCheck PTree.empty fn_fastlz1_compress = false :=
  by decide
theorem frame0_fastlz2_compress_false :
    WP.frameCheck PTree.empty fn_fastlz2_compress = false :=
  by decide

theorem declTags_fastlz1_compress : AnyClient.declTags fn_fastlz1_compress = [] := by decide
theorem declTags_fastlz2_compress : AnyClient.declTags fn_fastlz2_compress = [] := by decide
theorem declTags_fastlz_memmove : AnyClient.declTags fn_fastlz_memmove = [] := by decide
theorem declTags_fastlz_memcpy : AnyClient.declTags fn_fastlz_memcpy = [] := by decide
theorem declTags_fastlz1_decompress : AnyClient.declTags fn_fastlz1_decompress = [] := by decide
theorem declTags_fastlz2_decompress : AnyClient.declTags fn_fastlz2_decompress = [] := by decide
theorem declTags_fastlz_compress : AnyClient.declTags fn_fastlz_compress = [] := by decide
theorem declTags_fastlz_decompress : AnyClient.declTags fn_fastlz_decompress = [] := by decide
theorem declTags_fastlz_compress_level :
    AnyClient.declTags fn_fastlz_compress_level = [] :=
  by decide
theorem declTags_main : AnyClient.declTags fn_main = [] := by decide

theorem ceAgree_of_declTags_nil {f : Function} (h : AnyClient.declTags f = [])
    {ce ce' : CompositeEnv} : AnyClient.CeAgree ce ce' (AnyClient.declTags f) := by
  rw [h]; exact AnyClient.ceAgree_nil _ _

theorem name_fastlz1_compress :
    NameIdent.ofString "fastlz1_compress" = 114436442996180704365318095503 :=
  by decide
theorem name_fastlz2_compress :
    NameIdent.ofString "fastlz2_compress" = 114436442996180704434037572239 :=
  by decide
theorem name_fastlz_memmove :
    NameIdent.ofString "fastlz_memmove" = 23722243495516877830341263 :=
  by decide
theorem name_fastlz_memcpy :
    NameIdent.ofString "fastlz_memcpy" = 464650825145123922625167 :=
  by decide
theorem name_fastlz1_decompress :
    NameIdent.ofString "fastlz1_decompress" = 468731670512355303884293380883087 :=
  by decide
theorem name_fastlz2_decompress :
    NameIdent.ofString "fastlz2_decompress" = 468731670512355303884362100359823 :=
  by decide
theorem name_fastlz_compress :
    NameIdent.ofString "fastlz_compress" = 1788069421815323541982528143 :=
  by decide
theorem name_fastlz_decompress :
    NameIdent.ofString "fastlz_decompress" = 7323932351755551623228358509199 :=
  by decide
theorem name_fastlz_compress_level :
    NameIdent.ofString "fastlz_compress_level" = 113285281070486648171172679345535042191 :=
  by decide
theorem name_memcpy : NameIdent.ofString "memcpy" = 105649365910 := by decide
theorem name_memmove : NameIdent.ofString "memmove" = 5393813693334 := by decide

theorem libCallee_p {name : String} {id : Ident} {blk : Block} {fd : CFundefC}
    (hn : NameIdent.ofString name = id)
    (hs : Genv.findSymbol ge.genvGenv id = some blk)
    (hf : Genv.findFunctPtr ge.genvGenv blk = some fd) :
    AnyClient.LibCallee p name fd :=
  ⟨blk, by rw [hn]; exact hs, hf⟩

theorem callee_p_fastlz1_compress :
    AnyClient.LibCallee p "fastlz1_compress" fdC_fastlz1_compress :=
  libCallee_p name_fastlz1_compress symb_fastlz1_compress fptr_fastlz1_compress
theorem callee_p_fastlz2_compress :
    AnyClient.LibCallee p "fastlz2_compress" fdC_fastlz2_compress :=
  libCallee_p name_fastlz2_compress symb_fastlz2_compress fptr_fastlz2_compress
theorem callee_p_fastlz_memmove :
    AnyClient.LibCallee p "fastlz_memmove" fdC_fastlz_memmove :=
  libCallee_p name_fastlz_memmove symb_fastlz_memmove fptr_fastlz_memmove
theorem callee_p_fastlz_memcpy :
    AnyClient.LibCallee p "fastlz_memcpy" fdC_fastlz_memcpy :=
  libCallee_p name_fastlz_memcpy symb_fastlz_memcpy fptr_fastlz_memcpy
theorem callee_p_fastlz1_decompress :
    AnyClient.LibCallee p "fastlz1_decompress" fdC_fastlz1_decompress :=
  libCallee_p name_fastlz1_decompress symb_fastlz1_decompress fptr_fastlz1_decompress
theorem callee_p_fastlz2_decompress :
    AnyClient.LibCallee p "fastlz2_decompress" fdC_fastlz2_decompress :=
  libCallee_p name_fastlz2_decompress symb_fastlz2_decompress fptr_fastlz2_decompress
theorem callee_p_fastlz_compress :
    AnyClient.LibCallee p "fastlz_compress" fdC_fastlz_compress :=
  libCallee_p name_fastlz_compress symb_fastlz_compress fptr_fastlz_compress
theorem callee_p_fastlz_decompress :
    AnyClient.LibCallee p "fastlz_decompress" fdC_fastlz_decompress :=
  libCallee_p name_fastlz_decompress symb_fastlz_decompress fptr_fastlz_decompress
theorem callee_p_fastlz_compress_level :
    AnyClient.LibCallee p "fastlz_compress_level" fdC_fastlz_compress_level :=
  libCallee_p name_fastlz_compress_level symb_fastlz_compress_level fptr_fastlz_compress_level
theorem callee_p_memcpy :
    AnyClient.LibCallee p "memcpy" fdC_memcpy :=
  libCallee_p name_memcpy symb_memcpy fptr_memcpy
theorem callee_p_memmove :
    AnyClient.LibCallee p "memmove" fdC_memmove :=
  libCallee_p name_memmove symb_memmove fptr_memmove

theorem fd_of_symb {id : Ident} {blk : Block} {fd : CFundefC}
    (hs : Genv.findSymbol ge.genvGenv id = some blk)
    (hf : Genv.findFunctPtr ge.genvGenv blk = some fd)
    {b : Block} {fd' : CFundefC} (hb : Genv.findSymbol ge.genvGenv id = some b)
    (hf' : Genv.findFunctPtr ge.genvGenv b = some fd') : fd' = fd := by
  rw [hs] at hb
  obtain rfl := Option.some.inj hb
  rw [hf] at hf'
  exact (Option.some.inj hf').symm

theorem fd_fastlz_compress {b : Block} {fd' : CFundefC}
    (hb : Genv.findSymbol ge.genvGenv (NameIdent.ofString "fastlz_compress") = some b)
    (hf : Genv.findFunctPtr ge.genvGenv b = some fd') : fd' = fdC_fastlz_compress :=
  fd_of_symb (name_fastlz_compress ▸ symb_fastlz_compress) fptr_fastlz_compress hb hf
theorem fd_fastlz_decompress {b : Block} {fd' : CFundefC}
    (hb : Genv.findSymbol ge.genvGenv (NameIdent.ofString "fastlz_decompress") = some b)
    (hf : Genv.findFunctPtr ge.genvGenv b = some fd') : fd' = fdC_fastlz_decompress :=
  fd_of_symb (name_fastlz_decompress ▸ symb_fastlz_decompress) fptr_fastlz_decompress hb hf
theorem fd_fastlz_compress_level {b : Block} {fd' : CFundefC}
    (hb : Genv.findSymbol ge.genvGenv (NameIdent.ofString "fastlz_compress_level") = some b)
    (hf : Genv.findFunctPtr ge.genvGenv b = some fd') : fd' = fdC_fastlz_compress_level :=
  fd_of_symb (name_fastlz_compress_level ▸ symb_fastlz_compress_level)
    fptr_fastlz_compress_level hb hf

end SafeCompCert.CsemDirect.FastLZ
