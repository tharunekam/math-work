import FleetHelpers.RegistrationOrder9
import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenMaps30Part00

namespace FleetHelpers.ElevenBroadCases.Check30
open FleetHelpers.RegistrationBasis FleetHelpers.RegisteredLinks FleetHelpers.StageExtension
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

theorem aligned : Aligned (stage .c30) := by decide +kernel
theorem registered : Registered (stage .c30) :=
  assemble _ Order9.certificate (every_cons row0 (every_cons row1 (every_cons row2 every_nil)))
end FleetHelpers.ElevenBroadCases.Check30
