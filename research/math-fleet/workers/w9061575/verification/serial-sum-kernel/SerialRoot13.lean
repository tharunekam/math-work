import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p13 := Packet 13806887

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h13_0 : p13 0 17 1151058 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h13_1 : p13 0 25 1283107 := extend 8 132049 h13_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h13_2 : p13 0 33 1366588 := extend 8 83481 h13_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h13_3 : p13 0 42 1434385 := extend 9 67797 h13_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h13_4 : p13 0 106 1679515 := extend 64 245130 h13_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h13_5 : p13 0 170 1796839 := extend 64 117324 h13_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h13_6 : p13 0 234 1868646 := extend 64 71807 h13_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h13_7 : p13 0 298 1915479 := extend 64 46833 h13_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h13_8 : p13 0 362 1945576 := extend 64 30097 h13_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h13_9 : p13 0 426 1963138 := extend 64 17562 h13_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h13_10 : p13 0 490 1970567 := extend 64 7429 h13_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h13_11 : p13 0 513 1971117 := extend 23 550 h13_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_13806887 : prime 898363 = 13806887 :=
  ranked 513 13806887 898363 1971117 (certify 13806887 (by decide +kernel)) (by decide +kernel)
    h13_11 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
