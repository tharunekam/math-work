prelude
import Cells4_0
import Cells4_1
import Cells4_2
import Cells4_3
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G4
def rows := r32 ++ r33 ++ r34 ++ r35 ++ r36 ++ r37 ++ r38 ++ r39 ++ []
theorem checked : Good rows m32 m40 288 := (Good.append ok32 (Good.append ok33 (Good.append ok34 (Good.append ok35 (Good.append ok36 (Good.append ok37 (Good.append ok38 (Good.append ok39 (Good.empty m40)))))))))
end MO460505.Ambient.G4
