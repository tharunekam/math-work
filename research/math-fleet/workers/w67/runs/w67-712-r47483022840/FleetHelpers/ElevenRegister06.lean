import FleetHelpers.RegistrationOrder9
import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenMaps06Part00

namespace FleetHelpers.ElevenBroadCases.Check6
open FleetHelpers.RegistrationBasis FleetHelpers.RegisteredLinks FleetHelpers.StageExtension
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

theorem aligned : Aligned (stage .c6) := by decide +kernel
theorem registered : Registered (stage .c6) :=
  assemble _ Order9.certificate (every_cons row0 (every_cons row1 (every_cons row2 (every_cons row3 (every_cons row4 (every_cons row5 (every_cons row6 (every_cons row7 every_nil))))))))
end FleetHelpers.ElevenBroadCases.Check6
