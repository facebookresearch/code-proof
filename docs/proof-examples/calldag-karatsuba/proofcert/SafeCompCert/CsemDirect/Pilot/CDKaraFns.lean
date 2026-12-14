import SafeCompCert.CsemDirect.Pilot.CDKaraKara
import SafeCompCert.CsemDirect.Pilot.CDKaraMain
import SafeCompCert.CsemDirect.WP.SpecImp

namespace SafeCompCert
namespace CsemDirect
namespace Pilot
namespace CDKara

open CompCert SafeCompCert.Testing.CDKaratsubaSrc
open WP

theorem karatsuba_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_karatsuba (karatsubaSpec.full ge fdC_karatsuba) :=
  WP.specOK_imp (karatsuba_okI_fixed S hS) (fun _ _ _ h => h)
    (fun _ _ _ _ _ _ _ hpost => hpost.1)

theorem main_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_main (mainSpec.full ge fdC_main) :=
  main_ok_of S hS (karatsuba_okI_fixed S hS)

end CDKara
end Pilot
end CsemDirect
end SafeCompCert
