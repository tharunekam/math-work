prelude
import Cells2_0
import Cells2_1
import Cells2_2
import Cells2_3
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G2
def rows := r16 ++ r17 ++ r18 ++ r19 ++ r20 ++ r21 ++ r22 ++ r23 ++ []
theorem checked : Good rows m16 m24 288 := (Good.append ok16 (Good.append ok17 (Good.append ok18 (Good.append ok19 (Good.append ok20 (Good.append ok21 (Good.append ok22 (Good.append ok23 (Good.empty m24)))))))))
end MO460505.Ambient.G2
