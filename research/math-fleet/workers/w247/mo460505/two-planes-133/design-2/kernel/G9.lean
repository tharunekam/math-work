prelude
import Cells9_0
import Cells9_1
import Cells9_2
import Cells9_3
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G9
def rows := r66 ++ r67 ++ r68 ++ r69 ++ r70 ++ r71 ++ r72 ++ r73 ++ []
theorem checked : Good rows m66 m74 288 := (Good.append ok66 (Good.append ok67 (Good.append ok68 (Good.append ok69 (Good.append ok70 (Good.append ok71 (Good.append ok72 (Good.append ok73 (Good.empty m74)))))))))
end MO460505.Ambient.G9
