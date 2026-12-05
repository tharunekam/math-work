prelude
import Cells7_0
import Cells7_1
import Cells7_2
import Cells7_3
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G7
def rows := r56 ++ r57 ++ r58 ++ r59 ++ r60 ++ r61 ++ r62 ++ r63 ++ []
theorem checked : Good rows m56 m64 288 := (Good.append ok56 (Good.append ok57 (Good.append ok58 (Good.append ok59 (Good.append ok60 (Good.append ok61 (Good.append ok62 (Good.append ok63 (Good.empty m64)))))))))
end MO460505.Ambient.G7
