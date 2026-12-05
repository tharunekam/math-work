import FleetHelpers.PredecessorRosters13
import FleetHelpers.PositiveLinks
import FleetHelpers.NativeMapsN13E174L1G0000

namespace FleetHelpers.ThirteenPositiveLookup4915
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
set_option Elab.async false

open FleetHelpers.PositiveLinks FleetHelpers.PredecessorRosters13

def links0 : List Nat := [25360444101314376291,34424184642001892163,34430975225815004003,34430989235572661099,34430989244162530155,34430989244162591595,64100698435318086499,64111922249997679427,64111922250171740995,64253539347538016867,64253539347829518947,64255755963271148099]
def indices0 : List Nat := [67,70,71,68,72,69,78,76,77,74,75,73]
theorem hit0 : ∀ a ∈ links0, ∃ r ∈ NativeMapsN13E174L1G0000.rows, r.base = 1018009505914571010812687768766398696308118538821893239066017439454 ∧ r.link = a ∧
    PredecessorRosters13.native[r.childId]? = some r.target :=
  lookup_sound 1018009505914571010812687768766398696308118538821893239066017439454 PredecessorRosters13.native NativeMapsN13E174L1G0000.rows links0 indices0 (by decide +kernel)

def links : List Nat := links0
theorem supported : ∀ a ∈ links, ∃ r ∈ NativeMapsN13E174L1G0000.rows, r.base = 1018009505914571010812687768766398696308118538821893239066017439454 ∧ r.link = a ∧
    PredecessorRosters13.native[r.childId]? = some r.target := by
  intro a ha
  exact hit0 a ha

end FleetHelpers.ThirteenPositiveLookup4915
