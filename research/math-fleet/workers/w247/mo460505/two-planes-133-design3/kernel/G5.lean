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
def rows := r34 ++ r35 ++ r36 ++ r37 ++ r38 ++ r39 ++ r40 ++ r41 ++ []
theorem checked : Good rows m34 m42 288 := (Good.append ok34 (Good.append ok35 (Good.append ok36 (Good.append ok37 (Good.append ok38 (Good.append ok39 (Good.append ok40 (Good.append ok41 (Good.empty m42)))))))))
end MO460505.Ambient.G5
