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
def rows := r8 ++ r9 ++ r10 ++ r11 ++ r12 ++ r13 ++ r14 ++ r15 ++ []
theorem checked : Good rows m8 m16 288 := (Good.append ok8 (Good.append ok9 (Good.append ok10 (Good.append ok11 (Good.append ok12 (Good.append ok13 (Good.append ok14 (Good.append ok15 (Good.empty m16)))))))))
end MO460505.Ambient.G1
