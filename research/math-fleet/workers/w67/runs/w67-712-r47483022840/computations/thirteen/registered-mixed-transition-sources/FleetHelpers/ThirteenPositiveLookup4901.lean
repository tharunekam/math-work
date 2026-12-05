import FleetHelpers.PredecessorRosters13
import FleetHelpers.PositiveLinks
import FleetHelpers.NativeMapsN13E174L1G0000

namespace FleetHelpers.ThirteenPositiveLookup4901
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
set_option Elab.async false

open FleetHelpers.PositiveLinks FleetHelpers.PredecessorRosters13

def links0 : List Nat := [44163703657240284397,44307818845315878125,44307818845316074733,53236412888606094780,53236412888606379453,53236412888606395821,53236412888606395836,53308468266441029052,53378275168800323068,53378345537544500668,53378345537544500716]
def indices0 : List Nat := [41,43,42,37,35,40,38,36,33,39,34]
theorem hit0 : ∀ a ∈ links0, ∃ r ∈ NativeMapsN13E174L1G0000.rows, r.base = 1234920329662561069594715025613435525834399619968888117917872070366 ∧ r.link = a ∧
    PredecessorRosters13.native[r.childId]? = some r.target :=
  lookup_sound 1234920329662561069594715025613435525834399619968888117917872070366 PredecessorRosters13.native NativeMapsN13E174L1G0000.rows links0 indices0 (by decide +kernel)

def links : List Nat := links0
theorem supported : ∀ a ∈ links, ∃ r ∈ NativeMapsN13E174L1G0000.rows, r.base = 1234920329662561069594715025613435525834399619968888117917872070366 ∧ r.link = a ∧
    PredecessorRosters13.native[r.childId]? = some r.target := by
  intro a ha
  exact hit0 a ha

end FleetHelpers.ThirteenPositiveLookup4901
