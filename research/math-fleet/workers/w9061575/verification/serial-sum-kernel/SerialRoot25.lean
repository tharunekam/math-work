import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p25 := Packet 32609327

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_0 : p25 0 16 2666470 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_1 : p25 0 20 2853688 := extend 4 187218 h25_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_2 : p25 0 25 3033794 := extend 5 180106 h25_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_3 : p25 0 30 3167087 := extend 5 133293 h25_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_4 : p25 0 36 3293074 := extend 6 125987 h25_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_5 : p25 0 42 3394615 := extend 6 101541 h25_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_6 : p25 0 48 3477101 := extend 6 82486 h25_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_7 : p25 0 53 3536686 := extend 5 59585 h25_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_8 : p25 0 58 3590413 := extend 5 53727 h25_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_9 : p25 0 122 4017111 := extend 64 426698 h25_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_10 : p25 0 186 4248866 := extend 64 231755 h25_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_11 : p25 0 250 4402500 := extend 64 153634 h25_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_12 : p25 0 314 4513075 := extend 64 110575 h25_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_13 : p25 0 378 4594869 := extend 64 81794 h25_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_14 : p25 0 442 4656239 := extend 64 61370 h25_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_15 : p25 0 506 4701315 := extend 64 45076 h25_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_16 : p25 0 570 4733383 := extend 64 32068 h25_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_17 : p25 0 634 4754261 := extend 64 20878 h25_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_18 : p25 0 698 4765245 := extend 64 10984 h25_17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h25_19 : p25 0 746 4767620 := extend 48 2375 h25_18 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_32609327 : prime 2009095 = 32609327 :=
  ranked 746 32609327 2009095 4767620 (certify 32609327 (by decide +kernel)) (by decide +kernel)
    h25_19 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
