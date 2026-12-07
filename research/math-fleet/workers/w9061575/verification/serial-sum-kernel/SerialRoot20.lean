import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p20 := Packet 28361147

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_0 : p20 0 16 2319168 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_1 : p20 0 21 2515583 := extend 5 196415 h20_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_2 : p20 0 26 2663556 := extend 5 147973 h20_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_3 : p20 0 32 2793462 := extend 6 129906 h20_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_4 : p20 0 38 2894398 := extend 6 100936 h20_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_5 : p20 0 44 2976206 := extend 6 81808 h20_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_6 : p20 0 50 3044639 := extend 6 68433 h20_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_7 : p20 0 56 3104164 := extend 6 59525 h20_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_8 : p20 0 120 3489694 := extend 64 385530 h20_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_9 : p20 0 184 3696186 := extend 64 206492 h20_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_10 : p20 0 248 3831767 := extend 64 135581 h20_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_11 : p20 0 312 3928336 := extend 64 96569 h20_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_12 : p20 0 376 3998706 := extend 64 70370 h20_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_13 : p20 0 440 4050625 := extend 64 51919 h20_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_14 : p20 0 504 4087197 := extend 64 36572 h20_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_15 : p20 0 568 4112015 := extend 64 24818 h20_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_16 : p20 0 632 4126357 := extend 64 14342 h20_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_17 : p20 0 696 4131397 := extend 64 5040 h20_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h20_18 : p20 0 700 4131417 := extend 4 20 h20_17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_28361147 : prime 1762512 = 28361147 :=
  ranked 700 28361147 1762512 4131417 (certify 28361147 (by decide +kernel)) (by decide +kernel)
    h20_18 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
