import FleetHelpers.PredecessorRosters13
import FleetHelpers.PositiveLinks
import FleetHelpers.NativeMapsN13E174L1G0000

namespace FleetHelpers.ThirteenPositiveLookup4882
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
set_option Elab.async false

open FleetHelpers.PositiveLinks FleetHelpers.PredecessorRosters13

def links0 : List Nat := [5530059078575673005,5664881160148006844,5665444110101204909,5665444110101427644,5665444110101428140,9124067886366412589,14618046083904091580,14618046083904376253,14618046083904392621,14618046083904392636,14753431115429924525,14753431115430186669]
def indices0 : List Nat := [14,10,11,20,12,13,18,17,21,19,16,15]
theorem hit0 : ∀ a ∈ links0, ∃ r ∈ NativeMapsN13E174L1G0000.rows, r.base = 731928029657488690856160637191749326598327404857099151540159815390 ∧ r.link = a ∧
    PredecessorRosters13.native[r.childId]? = some r.target :=
  lookup_sound 731928029657488690856160637191749326598327404857099151540159815390 PredecessorRosters13.native NativeMapsN13E174L1G0000.rows links0 indices0 (by decide +kernel)

def links : List Nat := links0
theorem supported : ∀ a ∈ links, ∃ r ∈ NativeMapsN13E174L1G0000.rows, r.base = 731928029657488690856160637191749326598327404857099151540159815390 ∧ r.link = a ∧
    PredecessorRosters13.native[r.childId]? = some r.target := by
  intro a ha
  exact hit0 a ha

end FleetHelpers.ThirteenPositiveLookup4882
