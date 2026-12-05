prelude
import Cells6_0
import Cells6_1
import Cells6_2
import Cells6_3
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G6
def rows := r48 ++ r49 ++ r50 ++ r51 ++ r52 ++ r53 ++ r54 ++ r55 ++ []
theorem checked : Good rows m48 m56 288 := (Good.append ok48 (Good.append ok49 (Good.append ok50 (Good.append ok51 (Good.append ok52 (Good.append ok53 (Good.append ok54 (Good.append ok55 (Good.empty m56)))))))))
end MO460505.Ambient.G6
