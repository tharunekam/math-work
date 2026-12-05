prelude
import Cells1_0
import Cells1_1
import Cells1_2
import Cells1_3
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G1
def rows := r2 ++ r3 ++ r4 ++ r5 ++ r6 ++ r7 ++ r8 ++ r9 ++ []
theorem checked : Good rows m2 m10 288 := (Good.append ok2 (Good.append ok3 (Good.append ok4 (Good.append ok5 (Good.append ok6 (Good.append ok7 (Good.append ok8 (Good.append ok9 (Good.empty m10)))))))))
end MO460505.Ambient.G1
