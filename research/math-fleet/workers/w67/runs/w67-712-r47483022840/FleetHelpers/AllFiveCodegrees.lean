prelude
import Init
import FleetHelpers.FiveCodegreeRows00
import FleetHelpers.FiveCodegreeRows01
import FleetHelpers.FiveCodegreeRows02
import FleetHelpers.FiveCodegreeRows03
import FleetHelpers.FiveCodegreeRows04
import FleetHelpers.FiveCodegreeRows05
import FleetHelpers.FiveCodegreeRows06
import FleetHelpers.FiveCodegreeRows07
import FleetHelpers.FiveCodegreeRows08
import FleetHelpers.FiveCodegreeRows09
import FleetHelpers.FiveCodegreeRows10
import FleetHelpers.FiveCodegreeRows11

namespace FleetHelpers.AllFiveCodegrees
open FleetHelpers.FiveCodegrees

def roster : List Nat :=
  FleetHelpers.FiveCodegreeRows00.roster ++
  FleetHelpers.FiveCodegreeRows01.roster ++
  FleetHelpers.FiveCodegreeRows02.roster ++
  FleetHelpers.FiveCodegreeRows03.roster ++
  FleetHelpers.FiveCodegreeRows04.roster ++
  FleetHelpers.FiveCodegreeRows05.roster ++
  FleetHelpers.FiveCodegreeRows06.roster ++
  FleetHelpers.FiveCodegreeRows07.roster ++
  FleetHelpers.FiveCodegreeRows08.roster ++
  FleetHelpers.FiveCodegreeRows09.roster ++
  FleetHelpers.FiveCodegreeRows10.roster ++
  FleetHelpers.FiveCodegreeRows11.roster

theorem length_roster : roster.length = 958 := by decide +kernel

theorem all_checked : roster.all five = true := by
  simp only [roster, List.all_append, FleetHelpers.FiveCodegreeRows00.certified, FleetHelpers.FiveCodegreeRows01.certified, FleetHelpers.FiveCodegreeRows02.certified, FleetHelpers.FiveCodegreeRows03.certified, FleetHelpers.FiveCodegreeRows04.certified, FleetHelpers.FiveCodegreeRows05.certified, FleetHelpers.FiveCodegreeRows06.certified, FleetHelpers.FiveCodegreeRows07.certified, FleetHelpers.FiveCodegreeRows08.certified, FleetHelpers.FiveCodegreeRows09.certified, FleetHelpers.FiveCodegreeRows10.certified, FleetHelpers.FiveCodegreeRows11.certified, Bool.true_and]

theorem pair_degree {w : Nat} (hw : w ∈ roster) {a b : Nat} (hab : a < b) (hb : b < 16) :
    5 ≤ ((incidentRanks a b).filter w.testBit).length :=
  criterion w a b hab hb (List.all_eq_true.mp all_checked w hw)

end FleetHelpers.AllFiveCodegrees
