prelude
import Cells3_0
import Cells3_1
import Cells3_2
import Cells3_3
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G3
def rows := r24 ++ r25 ++ r26 ++ r27 ++ r28 ++ r29 ++ r30 ++ r31 ++ []
theorem checked : Good rows m24 m32 288 := (Good.append ok24 (Good.append ok25 (Good.append ok26 (Good.append ok27 (Good.append ok28 (Good.append ok29 (Good.append ok30 (Good.append ok31 (Good.empty m32)))))))))
end MO460505.Ambient.G3
