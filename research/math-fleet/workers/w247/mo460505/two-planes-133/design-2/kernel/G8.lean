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
def rows := r58 ++ r59 ++ r60 ++ r61 ++ r62 ++ r63 ++ r64 ++ r65 ++ []
theorem checked : Good rows m58 m66 288 := (Good.append ok58 (Good.append ok59 (Good.append ok60 (Good.append ok61 (Good.append ok62 (Good.append ok63 (Good.append ok64 (Good.append ok65 (Good.empty m66)))))))))
end MO460505.Ambient.G8
