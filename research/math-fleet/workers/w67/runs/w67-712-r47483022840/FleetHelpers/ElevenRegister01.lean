import FleetHelpers.RegistrationOrder8
import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenMaps01Part00

namespace FleetHelpers.ElevenBroadCases.Check1
open FleetHelpers.RegistrationBasis FleetHelpers.RegisteredLinks FleetHelpers.StageExtension
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

theorem aligned : Aligned (stage .c1) := by decide +kernel
theorem registered : Registered (stage .c1) :=
  assemble _ Order8.certificate (every_cons row0 (every_cons row1 (every_cons row2 (every_cons row3 (every_cons row4 (every_cons row5 every_nil))))))
end FleetHelpers.ElevenBroadCases.Check1
