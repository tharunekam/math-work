prelude
import Support26407FirstValues

namespace Support26407FirstY2
open Support26407FirstCheck Support26407FirstValues
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

def row51 : Row := { mask := 51, prices := [1353852259, 8400988343, 1751353162, 1629678273, 929745037, 11090350658, 1294653421, 1890655575], divisors := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 53, 61, 67, 83, 101, 109, 173, 251, 263, 293, 499, 1667, 1811, 4787, 9241, 11149, 25189, 25523, 47977, 71719, 198571], trials := [(90424351,14),(108163063,12),(141108223,12),(2147483647,90),(7414796863,6)] }
private theorem good51 : valid .y row51 = true := by decide +kernel

def row53 : Row := { mask := 53, prices := [8093551640, 16487939765, 1443916459, 1322241570, 622308334, 1103517596, 987216718, 1583218872], divisors := [3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 43, 61, 67, 79, 83, 101, 109, 263, 499, 1013, 1667, 1811, 3989, 9241, 25189, 25523, 47977, 71719, 198571], trials := [(69291967,16),(90424351,14),(141108223,16),(1073733343,4),(1375555903,4),(2147483647,90),(7414796863,6)] }
private theorem good53 : valid .y row53 = true := by decide +kernel

def rows := [row51,row53]

theorem checked : rows.all (valid .y) = true := by
  simp only [rows,List.all_cons,List.all_nil,good51,good53,Bool.true_and]
#print axioms checked
end Support26407FirstY2
