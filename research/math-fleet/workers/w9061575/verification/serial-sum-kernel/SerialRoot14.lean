import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p14 := Packet 14310557

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h14_0 : p14 0 17 1193070 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h14_1 : p14 0 25 1330010 := extend 8 136940 h14_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h14_2 : p14 0 33 1416583 := extend 8 86573 h14_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h14_3 : p14 0 41 1480033 := extend 8 63450 h14_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h14_4 : p14 0 105 1737631 := extend 64 257598 h14_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h14_5 : p14 0 169 1860110 := extend 64 122479 h14_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h14_6 : p14 0 233 1935149 := extend 64 75039 h14_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h14_7 : p14 0 297 1984346 := extend 64 49197 h14_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h14_8 : p14 0 361 2016314 := extend 64 31968 h14_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h14_9 : p14 0 425 2035402 := extend 64 19088 h14_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h14_10 : p14 0 489 2044133 := extend 64 8731 h14_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h14_11 : p14 0 521 2045214 := extend 32 1081 h14_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_14310557 : prime 928935 = 14310557 :=
  ranked 521 14310557 928935 2045214 (certify 14310557 (by decide +kernel)) (by decide +kernel)
    h14_11 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
