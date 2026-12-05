prelude
import Cells0_0
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G0
def rows := r0 ++ r1 ++ []
theorem checked : Good rows m0 m2 52 := (Good.append ok0 (Good.append ok1 (Good.empty m2)))
end MO460505.Ambient.G0
