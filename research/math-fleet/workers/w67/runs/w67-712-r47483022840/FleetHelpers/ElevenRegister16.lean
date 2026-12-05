import FleetHelpers.RegistrationOrder9
import FleetHelpers.ElevenRegistrationSupport

namespace FleetHelpers.ElevenBroadCases.Check16
open FleetHelpers.RegistrationBasis FleetHelpers.RegisteredLinks FleetHelpers.StageExtension
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

theorem aligned : Aligned (stage .c16) := by decide +kernel
theorem registered : Registered (stage .c16) :=
  assemble _ Order9.certificate every_nil
end FleetHelpers.ElevenBroadCases.Check16
