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
def rows := r50 ++ r51 ++ r52 ++ r53 ++ r54 ++ r55 ++ r56 ++ r57 ++ []
theorem checked : Good rows m50 m58 288 := (Good.append ok50 (Good.append ok51 (Good.append ok52 (Good.append ok53 (Good.append ok54 (Good.append ok55 (Good.append ok56 (Good.append ok57 (Good.empty m58)))))))))
end MO460505.Ambient.G7
