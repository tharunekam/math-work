import FleetHelpers.PredecessorRosters13
import FleetHelpers.Fourteen174Frontier

namespace FleetHelpers.ThirteenTerminalRoster
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem mixed_eq_terminal : PredecessorRosters13.mixed = Fourteen174Frontier.bases := rfl

end FleetHelpers.ThirteenTerminalRoster
