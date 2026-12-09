prelude
import Support26407FirstValues

namespace Support26407FirstY3
open Support26407FirstCheck Support26407FirstValues
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

def row57 : Row := { mask := 57, prices := [981219373, 8028355457, 16422743582, 1378720276, 1257045387, 557112151, 1053933900, 922020535, 1518022689], divisors := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 53, 61, 67, 79, 83, 101, 109, 173, 251, 263, 293, 499, 1013, 1667, 1811, 1889, 9241, 11149, 25189, 25523, 28669, 47977, 71719, 198571], trials := [(69291967,16),(90424351,14),(141108223,16),(1073733343,4),(1375555903,4),(2147483647,90),(7414796863,6)] }
private theorem good57 : valid .y row57 = true := by decide +kernel

def row60 : Row := { mask := 60, prices := [9338982887, 17733371012, 2689347706, 2567672817, 2348948843, 2364561330, 2232647965, 2828650119], divisors := [3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 43, 61, 67, 79, 83, 101, 109, 263, 499, 1013, 1447, 1667, 1889, 3989, 9241, 25189, 25523, 47977, 71719, 198571], trials := [(69291967,10),(90424351,14),(141108223,8),(2147483647,90),(7414796863,6)] }
private theorem good60 : valid .y row60 = true := by decide +kernel

def rows := [row57,row60]

theorem checked : rows.all (valid .y) = true := by
  simp only [rows,List.all_cons,List.all_nil,good57,good60,Bool.true_and]
#print axioms checked
end Support26407FirstY3
