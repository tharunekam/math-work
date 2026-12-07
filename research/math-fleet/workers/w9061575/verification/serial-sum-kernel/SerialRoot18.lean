import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p18 := Packet 26347247

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_0 : p18 0 16 2154530 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_1 : p18 0 21 2336895 := extend 5 182365 h18_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_2 : p18 0 27 2496743 := extend 6 159848 h18_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_3 : p18 0 33 2611826 := extend 6 115083 h18_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_4 : p18 0 39 2702227 := extend 6 90401 h18_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_5 : p18 0 45 2775652 := extend 6 73425 h18_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_6 : p18 0 51 2837716 := extend 6 62064 h18_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_7 : p18 0 68 2976544 := extend 17 138828 h18_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_8 : p18 0 132 3287967 := extend 64 311423 h18_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_9 : p18 0 196 3464236 := extend 64 176269 h18_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_10 : p18 0 260 3582129 := extend 64 117893 h18_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_11 : p18 0 324 3665970 := extend 64 83841 h18_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_12 : p18 0 388 3726795 := extend 64 60825 h18_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_13 : p18 0 452 3770789 := extend 64 43994 h18_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_14 : p18 0 516 3800969 := extend 64 30180 h18_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_15 : p18 0 580 3820134 := extend 64 19165 h18_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_16 : p18 0 644 3829397 := extend 64 9263 h18_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h18_17 : p18 0 680 3830640 := extend 36 1243 h18_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_26347247 : prime 1644797 = 26347247 :=
  ranked 680 26347247 1644797 3830640 (certify 26347247 (by decide +kernel)) (by decide +kernel)
    h18_17 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
