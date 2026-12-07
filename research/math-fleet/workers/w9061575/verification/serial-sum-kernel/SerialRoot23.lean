import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p23 := Packet 30824681

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_0 : p23 0 16 2520574 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_1 : p23 0 20 2697490 := extend 4 176916 h23_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_2 : p23 0 25 2867634 := extend 5 170144 h23_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_3 : p23 0 31 3015538 := extend 6 147904 h23_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_4 : p23 0 37 3129926 := extend 6 114388 h23_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_5 : p23 0 43 3222049 := extend 6 92123 h23_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_6 : p23 0 49 3298190 := extend 6 76141 h23_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_7 : p23 0 55 3363769 := extend 6 65579 h23_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_8 : p23 0 119 3785597 := extend 64 421828 h23_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_9 : p23 0 183 4010535 := extend 64 224938 h23_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_10 : p23 0 247 4158487 := extend 64 147952 h23_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_11 : p23 0 311 4264383 := extend 64 105896 h23_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_12 : p23 0 375 4342203 := extend 64 77820 h23_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_13 : p23 0 439 4400228 := extend 64 58025 h23_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_14 : p23 0 503 4442190 := extend 64 41962 h23_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_15 : p23 0 567 4471603 := extend 64 29413 h23_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_16 : p23 0 631 4490110 := extend 64 18507 h23_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_17 : p23 0 695 4498951 := extend 64 8841 h23_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h23_18 : p23 0 727 4500020 := extend 32 1069 h23_17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_30824681 : prime 1905840 = 30824681 :=
  ranked 727 30824681 1905840 4500020 (certify 30824681 (by decide +kernel)) (by decide +kernel)
    h23_18 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
