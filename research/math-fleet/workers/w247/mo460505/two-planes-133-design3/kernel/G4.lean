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
def rows := r26 ++ r27 ++ r28 ++ r29 ++ r30 ++ r31 ++ r32 ++ r33 ++ []
theorem checked : Good rows m26 m34 288 := (Good.append ok26 (Good.append ok27 (Good.append ok28 (Good.append ok29 (Good.append ok30 (Good.append ok31 (Good.append ok32 (Good.append ok33 (Good.empty m34)))))))))
end MO460505.Ambient.G4
