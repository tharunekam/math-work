prelude
import Cells2_0
import Cells2_1
import Cells2_2
import Cells2_3
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G2
def rows := r10 ++ r11 ++ r12 ++ r13 ++ r14 ++ r15 ++ r16 ++ r17 ++ []
theorem checked : Good rows m10 m18 288 := (Good.append ok10 (Good.append ok11 (Good.append ok12 (Good.append ok13 (Good.append ok14 (Good.append ok15 (Good.append ok16 (Good.append ok17 (Good.empty m18)))))))))
end MO460505.Ambient.G2
