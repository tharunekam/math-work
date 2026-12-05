prelude
import Plane0
import Plane1
import Plane2
import Plane3
import Plane4
import Plane5
import Plane6
import Plane7
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G0
def rows := r0 ++ r1 ++ r2 ++ r3 ++ r4 ++ r5 ++ r6 ++ r7 ++ []
theorem checked : Good rows m0 m8 208 := (Good.append ok0 (Good.append ok1 (Good.append ok2 (Good.append ok3 (Good.append ok4 (Good.append ok5 (Good.append ok6 (Good.append ok7 (Good.empty m8)))))))))
end MO460505.Ambient.G0
