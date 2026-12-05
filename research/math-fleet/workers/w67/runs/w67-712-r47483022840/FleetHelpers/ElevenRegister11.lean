import FleetHelpers.RegistrationOrder9
import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenMaps11Part00
import FleetHelpers.ElevenMaps11Part01

namespace FleetHelpers.ElevenBroadCases.Check11
open FleetHelpers.RegistrationBasis FleetHelpers.RegisteredLinks FleetHelpers.StageExtension
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

theorem aligned : Aligned (stage .c11) := by decide +kernel
theorem registered : Registered (stage .c11) :=
  assemble _ Order9.certificate (every_cons row0 (every_cons row1 (every_cons row2 (every_cons row3 (every_cons row4 (every_cons row5 (every_cons row6 (every_cons row7 (every_cons row8 (every_cons row9 (every_cons row10 (every_cons row11 (every_cons row12 (every_cons row13 (every_cons row14 every_nil)))))))))))))))
end FleetHelpers.ElevenBroadCases.Check11
