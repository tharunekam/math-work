import FleetHelpers.RegistrationOrder9
import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenMaps10Part00

namespace FleetHelpers.ElevenBroadCases.Check10
open FleetHelpers.RegistrationBasis FleetHelpers.RegisteredLinks FleetHelpers.StageExtension
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

theorem aligned : Aligned (stage .c10) := by decide +kernel
theorem registered : Registered (stage .c10) :=
  assemble _ Order9.certificate (every_cons row0 every_nil)
end FleetHelpers.ElevenBroadCases.Check10
