prelude
import Cells10_0
import Cells10_1
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G10
def rows := r74 ++ r75 ++ r76 ++ []
theorem checked : Good rows m74 m77 82 := (Good.append ok74 (Good.append ok75 (Good.append ok76 (Good.empty m77))))
end MO460505.Ambient.G10
