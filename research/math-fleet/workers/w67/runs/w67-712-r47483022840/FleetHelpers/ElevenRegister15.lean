import FleetHelpers.RegistrationOrder9
import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenMaps15Part00

namespace FleetHelpers.ElevenBroadCases.Check15
open FleetHelpers.RegistrationBasis FleetHelpers.RegisteredLinks FleetHelpers.StageExtension
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

theorem aligned : Aligned (stage .c15) := by decide +kernel
theorem registered : Registered (stage .c15) :=
  assemble _ Order9.certificate (every_cons row0 every_nil)
end FleetHelpers.ElevenBroadCases.Check15
