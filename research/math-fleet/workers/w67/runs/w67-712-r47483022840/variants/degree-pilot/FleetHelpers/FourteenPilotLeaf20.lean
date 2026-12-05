import FleetHelpers.FourteenPilotData

namespace FleetHelpers.FourteenPilot
open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate FleetHelpers.DegreeCertificate
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

theorem v20 : check cx20 t20 = true := by decide +kernel
end FleetHelpers.FourteenPilot
