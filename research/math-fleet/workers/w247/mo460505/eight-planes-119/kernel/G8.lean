prelude
import Cells8_0
import Cells8_1
import Cells8_2
import Cells8_3
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G8
def rows := r64 ++ r65 ++ r66 ++ r67 ++ r68 ++ r69 ++ r70 ++ []
theorem checked : Good rows m64 m71 222 := (Good.append ok64 (Good.append ok65 (Good.append ok66 (Good.append ok67 (Good.append ok68 (Good.append ok69 (Good.append ok70 (Good.empty m71))))))))
end MO460505.Ambient.G8
