import FleetHelpers.PredecessorRosters13
import FleetHelpers.PositiveLinks
import FleetHelpers.NativeMapsN13E174L1G0000

namespace FleetHelpers.ThirteenPositiveLookup4942
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
set_option Elab.async false

open FleetHelpers.PositiveLinks FleetHelpers.PredecessorRosters13

def links0 : List Nat := [34395509447311654243,48777880339065929155,52265810498341731683,52308559510050108739,52308559510412918083,52698154954467802467]
def indices0 : List Nat := [221,223,219,224,222,220]
theorem hit0 : ∀ a ∈ links0, ∃ r ∈ NativeMapsN13E174L1G0000.rows, r.base = 1438781151787117599548846326432707467646591112110540302825036619230 ∧ r.link = a ∧
    PredecessorRosters13.native[r.childId]? = some r.target :=
  lookup_sound 1438781151787117599548846326432707467646591112110540302825036619230 PredecessorRosters13.native NativeMapsN13E174L1G0000.rows links0 indices0 (by decide +kernel)

def links : List Nat := links0
theorem supported : ∀ a ∈ links, ∃ r ∈ NativeMapsN13E174L1G0000.rows, r.base = 1438781151787117599548846326432707467646591112110540302825036619230 ∧ r.link = a ∧
    PredecessorRosters13.native[r.childId]? = some r.target := by
  intro a ha
  exact hit0 a ha

end FleetHelpers.ThirteenPositiveLookup4942
