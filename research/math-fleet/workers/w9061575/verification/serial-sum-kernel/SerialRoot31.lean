import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p31 := Packet 66613289

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_0 : p31 0 15 5329210 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_1 : p31 0 19 5745227 := extend 4 416017 h31_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_2 : p31 0 22 5985826 := extend 3 240599 h31_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_3 : p31 0 25 6199178 := extend 3 213352 h31_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_4 : p31 0 28 6371614 := extend 3 172436 h31_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_5 : p31 0 31 6522668 := extend 3 151054 h31_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_6 : p31 0 34 6655264 := extend 3 132596 h31_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_7 : p31 0 38 6809625 := extend 4 154361 h31_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_8 : p31 0 42 6945296 := extend 4 135671 h31_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_9 : p31 0 46 7061031 := extend 4 115735 h31_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_10 : p31 0 50 7165533 := extend 4 104502 h31_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_11 : p31 0 54 7259172 := extend 4 93639 h31_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_12 : p31 0 58 7344714 := extend 4 85542 h31_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_13 : p31 0 62 7421948 := extend 4 77234 h31_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_14 : p31 0 66 7492215 := extend 4 70267 h31_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_15 : p31 0 70 7557783 := extend 4 65568 h31_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_16 : p31 0 74 7619484 := extend 4 61701 h31_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_17 : p31 0 138 8300875 := extend 64 681391 h31_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_18 : p31 0 202 8703353 := extend 64 402478 h31_17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_19 : p31 0 266 8983663 := extend 64 280310 h31_18 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_20 : p31 0 330 9193650 := extend 64 209987 h31_19 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_21 : p31 0 394 9357833 := extend 64 164183 h31_20 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_22 : p31 0 458 9489457 := extend 64 131624 h31_21 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_23 : p31 0 522 9595337 := extend 64 105880 h31_22 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_24 : p31 0 586 9681556 := extend 64 86219 h31_23 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_25 : p31 0 650 9750472 := extend 64 68916 h31_24 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_26 : p31 0 714 9804952 := extend 64 54480 h31_25 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_27 : p31 0 778 9846806 := extend 64 41854 h31_26 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_28 : p31 0 842 9877754 := extend 64 30948 h31_27 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_29 : p31 0 906 9898601 := extend 64 20847 h31_28 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_30 : p31 0 970 9909783 := extend 64 11182 h31_29 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h31_31 : p31 0 1019 9912405 := extend 49 2622 h31_30 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_66613289 : prime 3930340 = 66613289 :=
  ranked 1019 66613289 3930340 9912405 (certify 66613289 (by decide +kernel)) (by decide +kernel)
    h31_31 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
