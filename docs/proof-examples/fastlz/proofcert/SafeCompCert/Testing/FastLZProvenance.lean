import SafeCompCert.Testing.ProvenanceCheck
import SafeCompCert.Testing.SamePreCheck
import SafeCompCert.Testing.PreReachedCheck
import SafeCompCert.Testing.PreCoversCheck
import SafeCompCert.Testing.AnyClientCheck
import SafeCompCert.Testing.FastLZCsem
import SafeCompCert.Testing.FastLZAnyClient
import SafeCompCert.Testing.FastLZNames
import SafeCompCert.CsemDirect.FastLZ.Reached
import SafeCompCert.CsemDirect.FastLZ.PreCover

open Lean Elab Command Meta SafeCompCert.Testing.ProvenanceCheck

namespace FastLZProvenance

def trustedMods : List Name := baseTrusted ++
  [`SafeCompCert.Testing.FastLZRef,
   `SafeCompCert.Testing.FastLZSpecBytes,
   `SafeCompCert.Testing.FastLZSpecGuards,
   `SafeCompCert.Testing.FastLZSpec,
   `SafeCompCert.Testing.FastLZDomSpec,
   `SafeCompCert.Testing.FastLZInternalSpec,
   `SafeCompCert.Testing.FastLZAnyClientSpec,
   `SafeCompCert.Testing.FastLZCsem,
   `SafeCompCert.Testing.FastLZAnyClient]

def trustedHere (m : Name) : Bool :=
  trustedMods.contains m ||
    SafeCompCert.Testing.ReturnsCheck.vocabModules.contains m

def config : SafeCompCert.Testing.ProvenanceCheck.Config where
  trustedModules := trustedMods
  allowedModule := fun m => m == `SafeCompCert.Testing.FastLZSrc
  allowedConsts := baseAllowedConsts ++
    programConsts `SafeCompCert.Testing.FastLZ ++
    [(`SafeCompCert.MemOldPerms, `SafeCompCert.MemOldPerms.OldPermsKept)]
  extraRoots := [`SafeCompCert.LibcSpecMay.libcMay,
    `SafeCompCert.Testing.FastLZ.p]
  namesCanonical := [`SafeCompCert.Testing.FastLZ]
  asciiTrusted := true
  coveredClients :=
    [(`SafeCompCert.Testing.FastLZ.p,
      `SafeCompCert.Testing.FastLZAnyClient.FastLZLib)]
  postChecks := do
    let env ← getEnv
    let csem : Name := `SafeCompCert.Testing.FastLZCsem
    let anyMod : Name := `SafeCompCert.Testing.FastLZAnyClient
    for e in definitionsOnlyErrors env
        ([`SafeCompCert.Testing.FastLZRef,
          `SafeCompCert.Testing.FastLZSpecBytes,
          `SafeCompCert.Testing.FastLZSpecGuards].contains ·) do
      logError m!"TCB PROVENANCE VIOLATION: {e}"
    let thms :=
      SafeCompCert.Testing.PreReachedCheck.theoremsOfModules env (· == csem)
    if thms.size != 45 then
      logError m!"FastLZProvenance: {thms.size} fixed statements, \
        expected 45"
    SafeCompCert.Testing.SamePreCheck.check "FastLZ"
      #[("FastLZ", thms)]
    let unfold : Option Name → Bool :=
      fun m => match m with | some m => trustedHere m | none => false
    let sel := SafeCompCert.Testing.PreReachedCheck.selectStmts env unfold
      (SafeCompCert.Testing.PreReachedCheck.constantsOfModules env (· == csem))
    if sel.size != 44 then
      logError m!"FastLZProvenance: {sel.size} fun statements, \
        expected 44"
    let cands := SafeCompCert.Testing.PreReachedCheck.theoremsOfModules env
      (fun m => !trustedHere m && !defaultStop m)

    SafeCompCert.Testing.PreReachedCheck.report "FastLZ" sel cands
      (nativePreReachedAxioms :=
        [`SafeCompCert.CsemDirect.FastLZ.Reached.reachedChain_ok._native.native_decide.ax_1_1])
    SafeCompCert.Testing.PreCoversCheck.report "FastLZ"
      (sel.map fun n => (n, "FastLZ")) cands
      (domOk := fun _ m => m == some `SafeCompCert.Testing.FastLZDomSpec)
      (domName := fun _ => `SafeCompCert.Testing.FastLZDomSpec)
    SafeCompCert.Testing.AnyClientCheck.anyClientCheck "FastLZ any-client"
      trustedHere defaultStop anyMod [csem] `SafeCompCert.Testing.FastLZ.p
    let nAny :=
      (SafeCompCert.Testing.PreReachedCheck.theoremsOfModules env
        (· == anyMod)).size
    if nAny != 44 then
      logError m!"FastLZProvenance: {nAny} any-client statements, \
        expected 44"

end FastLZProvenance

run_cmd SafeCompCert.Testing.ProvenanceCheck.check FastLZProvenance.config
