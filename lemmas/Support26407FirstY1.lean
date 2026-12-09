prelude
import Support26407FirstValues

namespace Support26407FirstY1
open Support26407FirstCheck Support26407FirstValues
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

def row13 : Row := { mask := 13, prices := [8245178779, 16639566904, 1595543598, 14333273865, 1473868709, 868552327, 773935473, 1255144735, 1270757222], divisors := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 61, 67, 79, 83, 101, 109, 229, 263, 499, 1013, 1447, 1667, 1811, 1889, 3989, 4073, 9241, 18671, 25189, 25523, 47977, 71719, 198571], trials := [(69291967,14),(85983067,10),(90424351,14),(141108223,14),(2147483647,90),(7414796863,6)] }
private theorem good13 : valid .y row13 = true := by decide +kernel

def row46 : Row := { mask := 46, prices := [7973542754, 1323907573, 14061637840, 1202232684, 10662905069, 983508711, 999121197, 1463209986], divisors := [3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 43, 61, 67, 83, 101, 109, 263, 499, 1667, 1889, 3989, 4073, 4787, 9241, 18671, 25189, 25523, 28669, 47977, 71719, 198571], trials := [(85983067,10),(90424351,14),(108163063,14),(141108223,16),(1073733343,4),(1375555903,4),(2147483647,90),(7414796863,6)] }
private theorem good46 : valid .y row46 = true := by decide +kernel

def rows := [row13,row46]

theorem checked : rows.all (valid .y) = true := by
  simp only [rows,List.all_cons,List.all_nil,good13,good46,Bool.true_and]
#print axioms checked
end Support26407FirstY1
