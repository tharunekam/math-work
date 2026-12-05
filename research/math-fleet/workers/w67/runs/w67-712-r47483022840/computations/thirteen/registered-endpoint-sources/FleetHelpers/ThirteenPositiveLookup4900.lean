import FleetHelpers.PredecessorRosters13
import FleetHelpers.PositiveLinks
import FleetHelpers.NativeMapsN13E174L1G0000

namespace FleetHelpers.ThirteenPositiveLookup4900
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
set_option Elab.async false

open FleetHelpers.PositiveLinks FleetHelpers.PredecessorRosters13

def links0 : List Nat := [51475505434304515517,51475505434304531885,51475505434304531900]
def indices0 : List Nat := [32,30,31]
theorem hit0 : ∀ a ∈ links0, ∃ r ∈ NativeMapsN13E174L1G0000.rows, r.base = 730796746034448138279646871019793224461550105321500366871773093598 ∧ r.link = a ∧
    PredecessorRosters13.native[r.childId]? = some r.target :=
  lookup_sound 730796746034448138279646871019793224461550105321500366871773093598 PredecessorRosters13.native NativeMapsN13E174L1G0000.rows links0 indices0 (by decide +kernel)

def links : List Nat := links0
theorem supported : ∀ a ∈ links, ∃ r ∈ NativeMapsN13E174L1G0000.rows, r.base = 730796746034448138279646871019793224461550105321500366871773093598 ∧ r.link = a ∧
    PredecessorRosters13.native[r.childId]? = some r.target := by
  intro a ha
  exact hit0 a ha

end FleetHelpers.ThirteenPositiveLookup4900
