prelude
import Support26407FirstValues

namespace Support26407FirstX0
open Support26407FirstCheck Support26407FirstValues
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

def row18 : Row := { mask := 18, prices := [17955712037, 102928251992, 10498442715, 89948263890, 10782583094, 50211988586], divisors := [3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 43, 61, 67, 83, 109, 163, 239, 773, 1559, 1667, 3917, 9241, 25189, 25523, 47977, 71719, 198571], trials := [(10747903,6),(13520383,6),(13770751,12),(16777183,4),(33554167,4),(90424351,14),(2147483647,90),(7414796863,6)] }
private theorem good18 : valid .x row18 = true := by decide +kernel

def row20 : Row := { mask := 20, prices := [21042208020, 55927225070, 106014747975, 13584938698, 14053272672, 53298484569], divisors := [3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 43, 61, 67, 83, 109, 163, 239, 397, 773, 1531, 1559, 1667, 3917, 9241, 25189, 25523, 47977, 71719, 198571], trials := [(10747903,6),(13520383,6),(13770751,12),(27538141,4),(33554167,4),(90424351,14),(2147483647,90),(7414796863,6)] }
private theorem good20 : valid .x row20 = true := by decide +kernel

def rows := [row18,row20]

theorem checked : rows.all (valid .x) = true := by
  simp only [rows,List.all_cons,List.all_nil,good18,good20,Bool.true_and]
#print axioms checked
end Support26407FirstX0
