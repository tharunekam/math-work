prelude
import Support26407FirstValues

namespace Support26407FirstY0
open Support26407FirstCheck Support26407FirstValues
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

def row7 : Row := { mask := 7, prices := [8644914582, 1995279401, 14733009668, 1873604512, 1268288130, 1173671276, 11334276897, 1654880539], divisors := [3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 43, 61, 67, 83, 101, 109, 229, 263, 499, 1447, 1667, 1811, 3989, 4073, 4787, 9241, 18671, 25189, 25523, 47977, 71719, 198571], trials := [(85983067,8),(90424351,14),(108163063,10),(141108223,10),(2147483647,90),(7414796863,6)] }
private theorem good7 : valid .y row7 = true := by decide +kernel

def row11 : Row := { mask := 11, prices := [1471319766, 8518455850, 1868820669, 14606550936, 1747145780, 1141829398, 1047212544, 11207818165, 1544034293], divisors := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 53, 61, 67, 83, 101, 109, 173, 229, 251, 263, 293, 499, 1447, 1667, 1811, 1889, 4073, 4787, 9241, 11149, 18671, 25189, 25523, 47977, 71719, 198571], trials := [(85983067,8),(90424351,14),(108163063,10),(141108223,10),(2147483647,90),(7414796863,6)] }
private theorem good11 : valid .y row11 = true := by decide +kernel

def rows := [row7,row11]

theorem checked : rows.all (valid .y) = true := by
  simp only [rows,List.all_cons,List.all_nil,good7,good11,Bool.true_and]
#print axioms checked
end Support26407FirstY0
