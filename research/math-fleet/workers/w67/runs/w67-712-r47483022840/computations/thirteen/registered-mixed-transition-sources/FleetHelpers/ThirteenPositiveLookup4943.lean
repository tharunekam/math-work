import FleetHelpers.PredecessorRosters13
import FleetHelpers.PositiveLinks
import FleetHelpers.NativeMapsN13E174L1G0000

namespace FleetHelpers.ThirteenPositiveLookup4943
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
set_option Elab.async false

open FleetHelpers.PositiveLinks FleetHelpers.PredecessorRosters13

def links0 : List Nat := [42510724127086562415,42654829695509359719,42654839241074170987,42654839315162156143,42654839315162352751,52878281190745533799,52878282249454910819,52878282290257096039,52878282290257153383,52878287463545265515,52878287472135134571,52878287472135196011,52878287511727328621,52878287511863643503]
def indices0 : List Nat := [236,238,237,235,234,232,233,230,231,229,227,228,226,225]
theorem hit0 : ∀ a ∈ links0, ∃ r ∈ NativeMapsN13E174L1G0000.rows, r.base = 1519515503899635826375102792575876443114010828070245295007724183006 ∧ r.link = a ∧
    PredecessorRosters13.native[r.childId]? = some r.target :=
  lookup_sound 1519515503899635826375102792575876443114010828070245295007724183006 PredecessorRosters13.native NativeMapsN13E174L1G0000.rows links0 indices0 (by decide +kernel)

def links : List Nat := links0
theorem supported : ∀ a ∈ links, ∃ r ∈ NativeMapsN13E174L1G0000.rows, r.base = 1519515503899635826375102792575876443114010828070245295007724183006 ∧ r.link = a ∧
    PredecessorRosters13.native[r.childId]? = some r.target := by
  intro a ha
  exact hit0 a ha

end FleetHelpers.ThirteenPositiveLookup4943
