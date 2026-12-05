import MathFleet.W114.PowerRadix

namespace MathFleet.W114.PowerRadix

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem checkedRadix256 : check 256 16 = true := by decide +kernel

end MathFleet.W114.PowerRadix
