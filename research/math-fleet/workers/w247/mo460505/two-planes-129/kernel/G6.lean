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
def rows := r42 ++ r43 ++ r44 ++ r45 ++ r46 ++ r47 ++ r48 ++ r49 ++ []
theorem checked : Good rows m42 m50 288 := (Good.append ok42 (Good.append ok43 (Good.append ok44 (Good.append ok45 (Good.append ok46 (Good.append ok47 (Good.append ok48 (Good.append ok49 (Good.empty m50)))))))))
end MO460505.Ambient.G6
