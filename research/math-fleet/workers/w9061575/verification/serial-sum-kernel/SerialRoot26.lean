import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p26 := Packet 35409089

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_0 : p26 0 16 2895364 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_1 : p26 0 20 3098715 := extend 4 203351 h26_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_2 : p26 0 24 3258461 := extend 4 159746 h26_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_3 : p26 0 29 3413476 := extend 5 155015 h26_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_4 : p26 0 34 3534500 := extend 5 121024 h26_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_5 : p26 0 39 3634170 := extend 5 99670 h26_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_6 : p26 0 44 3717904 := extend 5 83734 h26_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_7 : p26 0 49 3789996 := extend 5 72092 h26_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_8 : p26 0 54 3853155 := extend 5 63159 h26_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_9 : p26 0 59 3909907 := extend 5 56752 h26_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_10 : p26 0 123 4364270 := extend 64 454363 h26_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_11 : p26 0 187 4612682 := extend 64 248412 h26_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_12 : p26 0 251 4778258 := extend 64 165576 h26_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_13 : p26 0 315 4897896 := extend 64 119638 h26_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_14 : p26 0 379 4987222 := extend 64 89326 h26_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_15 : p26 0 443 5054925 := extend 64 67703 h26_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_16 : p26 0 507 5105494 := extend 64 50569 h26_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_17 : p26 0 571 5142416 := extend 64 36922 h26_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_18 : p26 0 635 5167527 := extend 64 25111 h26_17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_19 : p26 0 699 5182366 := extend 64 14839 h26_18 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_20 : p26 0 763 5188047 := extend 64 5681 h26_19 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h26_21 : p26 0 775 5188192 := extend 12 145 h26_20 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_35409089 : prime 2170320 = 35409089 :=
  ranked 775 35409089 2170320 5188192 (certify 35409089 (by decide +kernel)) (by decide +kernel)
    h26_21 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
