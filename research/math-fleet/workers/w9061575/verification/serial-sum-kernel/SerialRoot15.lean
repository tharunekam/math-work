import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p15 := Packet 17534729

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h15_0 : p15 0 16 1433935 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h15_1 : p15 0 23 1594025 := extend 7 160090 h15_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h15_2 : p15 0 30 1701059 := extend 7 107034 h15_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h15_3 : p15 0 38 1787346 := extend 8 86287 h15_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h15_4 : p15 0 45 1845615 := extend 7 58269 h15_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h15_5 : p15 0 109 2136716 := extend 64 291101 h15_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h15_6 : p15 0 173 2280228 := extend 64 143512 h15_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h15_7 : p15 0 237 2370110 := extend 64 89882 h15_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h15_8 : p15 0 301 2430938 := extend 64 60828 h15_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h15_9 : p15 0 365 2472143 := extend 64 41205 h15_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h15_10 : p15 0 429 2499179 := extend 64 27036 h15_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h15_11 : p15 0 493 2514523 := extend 64 15344 h15_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h15_12 : p15 0 557 2520504 := extend 64 5981 h15_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h15_13 : p15 0 569 2520684 := extend 12 180 h15_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_17534729 : prime 1123470 = 17534729 :=
  ranked 569 17534729 1123470 2520684 (certify 17534729 (by decide +kernel)) (by decide +kernel)
    h15_13 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
