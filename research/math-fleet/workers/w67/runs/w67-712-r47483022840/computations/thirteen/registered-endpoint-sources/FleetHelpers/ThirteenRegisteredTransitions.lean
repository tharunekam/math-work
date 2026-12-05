import FleetHelpers.PositiveRegistration
import FleetHelpers.ThirteenPositiveRows
import FleetHelpers.ThirteenRosterAlignment

namespace FleetHelpers.ThirteenRegisteredTransitions

theorem registered : OrderThirteenAssembly.RegisteredPositives ThirteenE174Classification.rows
    PredecessorRosters13.mixed :=
  PositiveRegistration.change_roster
    (PositiveRegistration.registered_of_supported ThirteenPositiveRows.checked NativeMapsN13E174L1G0000.checked)
    ThirteenRosterAlignment.checked

#print axioms registered
end FleetHelpers.ThirteenRegisteredTransitions
