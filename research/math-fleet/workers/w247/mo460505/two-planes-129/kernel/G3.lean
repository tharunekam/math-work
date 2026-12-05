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
def rows := r18 ++ r19 ++ r20 ++ r21 ++ r22 ++ r23 ++ r24 ++ r25 ++ []
theorem checked : Good rows m18 m26 288 := (Good.append ok18 (Good.append ok19 (Good.append ok20 (Good.append ok21 (Good.append ok22 (Good.append ok23 (Good.append ok24 (Good.append ok25 (Good.empty m26)))))))))
end MO460505.Ambient.G3
