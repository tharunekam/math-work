import FleetHelpers.PredecessorRosters13
import FleetHelpers.PositiveLinks
import FleetHelpers.NativeMapsN13E174L1G0000

namespace FleetHelpers.ThirteenPositiveLookup4967
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
set_option Elab.async false

open FleetHelpers.PositiveLinks FleetHelpers.PredecessorRosters13

def links0 : List Nat := [21883692612861670012,22883768772842599292,22890489541945570140,59200788411247801212,59223271779046568796,59513752846910468956,67279969100045791868,67712313556171862652,67728041524529574492,67728674566210187868,67728674567283929684,67728674567283929688]
def indices0 : List Nat := [352,354,353,351,350,348,349,347,346,345,343,344]
theorem hit0 : ∀ a ∈ links0, ∃ r ∈ NativeMapsN13E174L1G0000.rows, r.base = 811423233517298710431725233691761314187658339603521299765585928126 ∧ r.link = a ∧
    PredecessorRosters13.native[r.childId]? = some r.target :=
  lookup_sound 811423233517298710431725233691761314187658339603521299765585928126 PredecessorRosters13.native NativeMapsN13E174L1G0000.rows links0 indices0 (by decide +kernel)

def links : List Nat := links0
theorem supported : ∀ a ∈ links, ∃ r ∈ NativeMapsN13E174L1G0000.rows, r.base = 811423233517298710431725233691761314187658339603521299765585928126 ∧ r.link = a ∧
    PredecessorRosters13.native[r.childId]? = some r.target := by
  intro a ha
  exact hit0 a ha

end FleetHelpers.ThirteenPositiveLookup4967
