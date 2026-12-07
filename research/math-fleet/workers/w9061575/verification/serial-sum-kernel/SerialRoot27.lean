import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p27 := Packet 41601071

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_0 : p27 0 16 3401540 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_1 : p27 0 20 3640564 := extend 4 239024 h27_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_2 : p27 0 24 3828499 := extend 4 187935 h27_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_3 : p27 0 28 3977947 := extend 4 149448 h27_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_4 : p27 0 33 4127299 := extend 5 149352 h27_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_5 : p27 0 38 4249194 := extend 5 121895 h27_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_6 : p27 0 43 4351679 := extend 5 102485 h27_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_7 : p27 0 48 4438479 := extend 5 86800 h27_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_8 : p27 0 53 4514242 := extend 5 75763 h27_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_9 : p27 0 58 4582195 := extend 5 67953 h27_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_10 : p27 0 63 4642670 := extend 5 60475 h27_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_11 : p27 0 127 5143646 := extend 64 500976 h27_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_12 : p27 0 191 5424021 := extend 64 280375 h27_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_13 : p27 0 255 5613237 := extend 64 189216 h27_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_14 : p27 0 319 5751569 := extend 64 138332 h27_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_15 : p27 0 383 5856267 := extend 64 104698 h27_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_16 : p27 0 447 5937170 := extend 64 80903 h27_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_17 : p27 0 511 5998819 := extend 64 61649 h27_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_18 : p27 0 575 6045945 := extend 64 47126 h27_17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_19 : p27 0 639 6080108 := extend 64 34163 h27_18 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_20 : p27 0 703 6102921 := extend 64 22813 h27_19 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_21 : p27 0 767 6115959 := extend 64 13038 h27_20 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_22 : p27 0 831 6120251 := extend 64 4292 h27_21 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h27_23 : p27 0 832 6120253 := extend 1 2 h27_22 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_41601071 : prime 2524962 = 41601071 :=
  ranked 832 41601071 2524962 6120253 (certify 41601071 (by decide +kernel)) (by decide +kernel)
    h27_23 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
