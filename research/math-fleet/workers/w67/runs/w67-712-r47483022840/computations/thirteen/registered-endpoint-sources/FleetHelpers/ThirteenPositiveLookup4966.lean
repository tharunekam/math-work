import FleetHelpers.PredecessorRosters13
import FleetHelpers.PositiveLinks
import FleetHelpers.NativeMapsN13E174L1G0000

namespace FleetHelpers.ThirteenPositiveLookup4966
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
set_option Elab.async false

open FleetHelpers.PositiveLinks FleetHelpers.PredecessorRosters13

def links0 : List Nat := [8480078905178699612,8495833747164018524,21883692612861670012,22883768772842599292,22890489541945570140,25883997252785387132,25917739619652580956,34870886814053152348,34963246344853829244,35012751310416819804,59200788411247801212,59223271779046568796,59513752846910468956,67279969100045791868,67712313556171862652,67728041524529574492]
def indices0 : List Nat := [338,342,327,329,328,337,336,341,340,339,334,333,335,330,332,331]
theorem hit0 : ∀ a ∈ links0, ∃ r ∈ NativeMapsN13E174L1G0000.rows, r.base = 811423233517298710431725233691761314187677682416635133282625413054 ∧ r.link = a ∧
    PredecessorRosters13.native[r.childId]? = some r.target :=
  lookup_sound 811423233517298710431725233691761314187677682416635133282625413054 PredecessorRosters13.native NativeMapsN13E174L1G0000.rows links0 indices0 (by decide +kernel)

def links : List Nat := links0
theorem supported : ∀ a ∈ links, ∃ r ∈ NativeMapsN13E174L1G0000.rows, r.base = 811423233517298710431725233691761314187677682416635133282625413054 ∧ r.link = a ∧
    PredecessorRosters13.native[r.childId]? = some r.target := by
  intro a ha
  exact hit0 a ha

end FleetHelpers.ThirteenPositiveLookup4966
