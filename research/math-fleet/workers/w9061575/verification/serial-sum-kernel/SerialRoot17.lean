import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p17 := Packet 25860797

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_0 : p17 0 16 2114741 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_1 : p17 0 21 2293726 := extend 5 178985 h17_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_2 : p17 0 27 2450563 := extend 6 156837 h17_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_3 : p17 0 33 2563492 := extend 6 112929 h17_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_4 : p17 0 39 2652185 := extend 6 88693 h17_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_5 : p17 0 45 2724271 := extend 6 72086 h17_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_6 : p17 0 51 2785222 := extend 6 60951 h17_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_7 : p17 0 68 2921692 := extend 17 136470 h17_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_8 : p17 0 132 3227849 := extend 64 306157 h17_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_9 : p17 0 196 3401022 := extend 64 173173 h17_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_10 : p17 0 260 3516741 := extend 64 115719 h17_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_11 : p17 0 324 3598851 := extend 64 82110 h17_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_12 : p17 0 388 3658341 := extend 64 59490 h17_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_13 : p17 0 452 3701156 := extend 64 42815 h17_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_14 : p17 0 516 3730373 := extend 64 29217 h17_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_15 : p17 0 580 3748644 := extend 64 18271 h17_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_16 : p17 0 644 3757092 := extend 64 8448 h17_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h17_17 : p17 0 674 3757994 := extend 30 902 h17_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_25860797 : prime 1616355 = 25860797 :=
  ranked 674 25860797 1616355 3757994 (certify 25860797 (by decide +kernel)) (by decide +kernel)
    h17_17 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
