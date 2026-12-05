import FleetHelpers.RegistrationOrder9
import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenMaps32Part00
import FleetHelpers.ElevenMaps32Part01
import FleetHelpers.ElevenMaps32Part02
import FleetHelpers.ElevenMaps32Part03
import FleetHelpers.ElevenMaps32Part04
import FleetHelpers.ElevenMaps32Part05
import FleetHelpers.ElevenMaps32Part06
import FleetHelpers.ElevenMaps32Part07
import FleetHelpers.ElevenMaps32Part08
import FleetHelpers.ElevenMaps32Part09
import FleetHelpers.ElevenMaps32Part10
import FleetHelpers.ElevenMaps32Part11

namespace FleetHelpers.ElevenBroadCases.Check32
open FleetHelpers.RegistrationBasis FleetHelpers.RegisteredLinks FleetHelpers.StageExtension
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

theorem aligned : Aligned (stage .c32) := by decide +kernel
theorem registered : Registered (stage .c32) :=
  assemble _ Order9.certificate (every_cons row0 (every_cons row1 (every_cons row2 (every_cons row3 (every_cons row4 (every_cons row5 (every_cons row6 (every_cons row7 (every_cons row8 (every_cons row9 (every_cons row10 (every_cons row11 (every_cons row12 (every_cons row13 (every_cons row14 (every_cons row15 (every_cons row16 (every_cons row17 (every_cons row18 (every_cons row19 (every_cons row20 (every_cons row21 (every_cons row22 (every_cons row23 (every_cons row24 (every_cons row25 (every_cons row26 (every_cons row27 (every_cons row28 (every_cons row29 (every_cons row30 (every_cons row31 (every_cons row32 (every_cons row33 (every_cons row34 (every_cons row35 (every_cons row36 (every_cons row37 (every_cons row38 (every_cons row39 (every_cons row40 (every_cons row41 (every_cons row42 (every_cons row43 (every_cons row44 (every_cons row45 (every_cons row46 (every_cons row47 (every_cons row48 (every_cons row49 (every_cons row50 (every_cons row51 (every_cons row52 (every_cons row53 (every_cons row54 (every_cons row55 (every_cons row56 (every_cons row57 (every_cons row58 (every_cons row59 (every_cons row60 (every_cons row61 (every_cons row62 (every_cons row63 (every_cons row64 (every_cons row65 (every_cons row66 (every_cons row67 (every_cons row68 (every_cons row69 (every_cons row70 (every_cons row71 (every_cons row72 (every_cons row73 (every_cons row74 (every_cons row75 (every_cons row76 (every_cons row77 (every_cons row78 (every_cons row79 (every_cons row80 (every_cons row81 (every_cons row82 (every_cons row83 (every_cons row84 (every_cons row85 (every_cons row86 (every_cons row87 (every_cons row88 (every_cons row89 (every_cons row90 (every_cons row91 (every_cons row92 every_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end FleetHelpers.ElevenBroadCases.Check32
