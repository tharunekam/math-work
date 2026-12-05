import FleetHelpers.PredecessorRosters13
import FleetHelpers.PositiveLinks
import FleetHelpers.NativeMapsN13E174L1G0000

namespace FleetHelpers.ThirteenPositiveLookup4932
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
set_option Elab.async false

open FleetHelpers.PositiveLinks FleetHelpers.PredecessorRosters13

def links0 : List Nat := [20748775675073032803,29812516215760548675,29819306799573660515,33201650873971276771,59489030009076743011,59500253823756335939,59500253823930397507,59641870921296673379,59641870921588175459,59644087537029804611,59644087537029805204,59644720857866482259]
def indices0 : List Nat := [161,160,159,158,155,156,152,157,153,154,151,150]
theorem hit0 : ∀ a ∈ links0, ∃ r ∈ NativeMapsN13E174L1G0000.rows, r.base = 1235318851072573721839297301612124845354370074989007497101266689758 ∧ r.link = a ∧
    PredecessorRosters13.native[r.childId]? = some r.target :=
  lookup_sound 1235318851072573721839297301612124845354370074989007497101266689758 PredecessorRosters13.native NativeMapsN13E174L1G0000.rows links0 indices0 (by decide +kernel)

def links : List Nat := links0
theorem supported : ∀ a ∈ links, ∃ r ∈ NativeMapsN13E174L1G0000.rows, r.base = 1235318851072573721839297301612124845354370074989007497101266689758 ∧ r.link = a ∧
    PredecessorRosters13.native[r.childId]? = some r.target := by
  intro a ha
  exact hit0 a ha

end FleetHelpers.ThirteenPositiveLookup4932
