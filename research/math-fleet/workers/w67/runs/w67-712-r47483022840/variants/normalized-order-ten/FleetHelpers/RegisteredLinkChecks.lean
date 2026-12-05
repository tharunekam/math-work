import FleetHelpers.RegisteredCase0
import FleetHelpers.RegisteredCase1
import FleetHelpers.RegisteredCase2
import FleetHelpers.RegisteredCase3
import FleetHelpers.RegisteredCase4
import FleetHelpers.RegisteredCase5
import FleetHelpers.RegisteredCase6
import FleetHelpers.RegisteredCase7
import FleetHelpers.RegisteredCase8
import FleetHelpers.RegisteredCase9
import FleetHelpers.RegisteredCase10
import FleetHelpers.RegisteredCase11
import FleetHelpers.RegisteredCase12

namespace FleetHelpers.RegisteredLinks
open FleetHelpers.LinkCases

theorem registered (id : CaseID) : Registered (stage id) := by
  cases id with
  | c0 => exact Check0.result
  | c1 => exact Check1.result
  | c2 => exact Check2.result
  | c3 => exact Check3.result
  | c4 => exact Check4.result
  | c5 => exact Check5.result
  | c6 => exact Check6.result
  | c7 => exact Check7.result
  | c8 => exact Check8.result
  | c9 => exact Check9.result
  | c10 => exact Check10.result
  | c11 => exact Check11.result
  | c12 => exact Check12.result

#print axioms registered
end FleetHelpers.RegisteredLinks
