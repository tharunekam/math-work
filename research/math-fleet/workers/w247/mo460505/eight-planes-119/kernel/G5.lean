prelude
import Cells5_0
import Cells5_1
import Cells5_2
import Cells5_3
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G5
def rows := r40 ++ r41 ++ r42 ++ r43 ++ r44 ++ r45 ++ r46 ++ r47 ++ []
theorem checked : Good rows m40 m48 288 := (Good.append ok40 (Good.append ok41 (Good.append ok42 (Good.append ok43 (Good.append ok44 (Good.append ok45 (Good.append ok46 (Good.append ok47 (Good.empty m48)))))))))
end MO460505.Ambient.G5
