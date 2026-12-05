import FleetHelpers.PredecessorRosters13
import FleetHelpers.PositiveLinks
import FleetHelpers.NativeMapsN13E174L1G0000

namespace FleetHelpers.ThirteenPositiveLookup4951
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
set_option Elab.async false

open FleetHelpers.PositiveLinks FleetHelpers.PredecessorRosters13

def links0 : List Nat := [5761345939851605091,60489106340744950883,60489106340923210851]
def indices0 : List Nat := [239,241,240]
theorem hit0 : ∀ a ∈ links0, ∃ r ∈ NativeMapsN13E174L1G0000.rows, r.base = 730491248120368623885858698011280936092490266232484994916847164894 ∧ r.link = a ∧
    PredecessorRosters13.native[r.childId]? = some r.target :=
  lookup_sound 730491248120368623885858698011280936092490266232484994916847164894 PredecessorRosters13.native NativeMapsN13E174L1G0000.rows links0 indices0 (by decide +kernel)

def links : List Nat := links0
theorem supported : ∀ a ∈ links, ∃ r ∈ NativeMapsN13E174L1G0000.rows, r.base = 730491248120368623885858698011280936092490266232484994916847164894 ∧ r.link = a ∧
    PredecessorRosters13.native[r.childId]? = some r.target := by
  intro a ha
  exact hit0 a ha

end FleetHelpers.ThirteenPositiveLookup4951
