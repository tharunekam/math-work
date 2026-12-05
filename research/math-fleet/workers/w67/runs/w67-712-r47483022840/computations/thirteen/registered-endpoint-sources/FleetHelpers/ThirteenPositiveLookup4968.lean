import FleetHelpers.PredecessorRosters13
import FleetHelpers.PositiveLinks
import FleetHelpers.NativeMapsN13E174L1G0000

namespace FleetHelpers.ThirteenPositiveLookup4968
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
set_option Elab.async false

open FleetHelpers.PositiveLinks FleetHelpers.PredecessorRosters13

def links0 : List Nat := [23631089268549857916,34819130189336655480,34819147916814169716,34819148056400606832,34854016045092287068,34854050675413594748,34854050678634820216,34854050951365243508,34855124215374132828,34855124351739344472,34855141533756012116,34928361177333150332,35469901302899455612,35469901434969699960,35469918071525521012,35503643669783426652]
def indices0 : List Nat := [355,358,374,359,357,365,361,364,373,360,372,356,371,362,370,369]
theorem hit0 : ∀ a ∈ links0, ∃ r ∈ NativeMapsN13E174L1G0000.rows, r.base = 1524861228844775224869716935211435826113138395858320526509932969918 ∧ r.link = a ∧
    PredecessorRosters13.native[r.childId]? = some r.target :=
  lookup_sound 1524861228844775224869716935211435826113138395858320526509932969918 PredecessorRosters13.native NativeMapsN13E174L1G0000.rows links0 indices0 (by decide +kernel)

def links1 : List Nat := [60489656789231842940,60489656861172545144,60489665861276513908,60507636557420017244]
def indices1 : List Nat := [368,363,367,366]
theorem hit1 : ∀ a ∈ links1, ∃ r ∈ NativeMapsN13E174L1G0000.rows, r.base = 1524861228844775224869716935211435826113138395858320526509932969918 ∧ r.link = a ∧
    PredecessorRosters13.native[r.childId]? = some r.target :=
  lookup_sound 1524861228844775224869716935211435826113138395858320526509932969918 PredecessorRosters13.native NativeMapsN13E174L1G0000.rows links1 indices1 (by decide +kernel)

def links : List Nat := (links0 ++ links1)
theorem supported : ∀ a ∈ links, ∃ r ∈ NativeMapsN13E174L1G0000.rows, r.base = 1524861228844775224869716935211435826113138395858320526509932969918 ∧ r.link = a ∧
    PredecessorRosters13.native[r.childId]? = some r.target := by
  intro a ha
  rcases List.mem_append.mp ha with part | ha
  · exact hit0 a part
  exact hit1 a ha

end FleetHelpers.ThirteenPositiveLookup4968
