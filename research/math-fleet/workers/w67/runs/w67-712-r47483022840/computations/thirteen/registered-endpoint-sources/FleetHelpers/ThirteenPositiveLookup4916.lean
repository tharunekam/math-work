import FleetHelpers.PredecessorRosters13
import FleetHelpers.PositiveLinks
import FleetHelpers.NativeMapsN13E174L1G0000

namespace FleetHelpers.ThirteenPositiveLookup4916
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
set_option Elab.async false

open FleetHelpers.PositiveLinks FleetHelpers.PredecessorRosters13

def links0 : List Nat := [59489012417427569507,59849290532815334247,59849299279515712355,59849299328907832167,59849299328908348263,59849305532988611435,59849305601707563883,59849305601708084075,59849305650026466159,60997857939163282403,60997860121006668771,60997860137112796131]
def indices0 : List Nat := [89,88,90,86,87,85,83,84,82,81,80,79]
theorem hit0 : ∀ a ∈ links0, ∃ r ∈ NativeMapsN13E174L1G0000.rows, r.base = 1500415215865413752746132806224476910513783214745133458633880542942 ∧ r.link = a ∧
    PredecessorRosters13.native[r.childId]? = some r.target :=
  lookup_sound 1500415215865413752746132806224476910513783214745133458633880542942 PredecessorRosters13.native NativeMapsN13E174L1G0000.rows links0 indices0 (by decide +kernel)

def links : List Nat := links0
theorem supported : ∀ a ∈ links, ∃ r ∈ NativeMapsN13E174L1G0000.rows, r.base = 1500415215865413752746132806224476910513783214745133458633880542942 ∧ r.link = a ∧
    PredecessorRosters13.native[r.childId]? = some r.target := by
  intro a ha
  exact hit0 a ha

end FleetHelpers.ThirteenPositiveLookup4916
