import FleetHelpers.FourteenPilotData

namespace FleetHelpers.FourteenPilot
open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate FleetHelpers.DegreeCertificate
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

theorem v23 : check cx23 t23 = true := by decide +kernel
end FleetHelpers.FourteenPilot
