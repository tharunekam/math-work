import FleetHelpers.RegistrationOrder8
import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenMaps00Part00
import FleetHelpers.ElevenMaps00Part01
import FleetHelpers.ElevenMaps00Part02
import FleetHelpers.ElevenMaps00Part03
import FleetHelpers.ElevenMaps00Part04
import FleetHelpers.ElevenMaps00Part05

namespace FleetHelpers.ElevenBroadCases.Check0
open FleetHelpers.RegistrationBasis FleetHelpers.RegisteredLinks FleetHelpers.StageExtension
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

theorem aligned : Aligned (stage .c0) := by decide +kernel
theorem registered : Registered (stage .c0) :=
  assemble _ Order8.certificate (every_cons row0 (every_cons row1 (every_cons row2 (every_cons row3 (every_cons row4 (every_cons row5 (every_cons row6 (every_cons row7 (every_cons row8 (every_cons row9 (every_cons row10 (every_cons row11 (every_cons row12 (every_cons row13 (every_cons row14 (every_cons row15 (every_cons row16 (every_cons row17 (every_cons row18 (every_cons row19 (every_cons row20 (every_cons row21 (every_cons row22 (every_cons row23 (every_cons row24 (every_cons row25 (every_cons row26 (every_cons row27 (every_cons row28 (every_cons row29 (every_cons row30 (every_cons row31 (every_cons row32 (every_cons row33 (every_cons row34 (every_cons row35 (every_cons row36 (every_cons row37 (every_cons row38 (every_cons row39 (every_cons row40 (every_cons row41 (every_cons row42 (every_cons row43 (every_cons row44 every_nil)))))))))))))))))))))))))))))))))))))))))))))
end FleetHelpers.ElevenBroadCases.Check0
