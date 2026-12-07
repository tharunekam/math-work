import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p12 := Packet 10416347

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h12_0 : p12 0 18 883811 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h12_1 : p12 0 28 993650 := extend 10 109839 h12_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h12_2 : p12 0 38 1060524 := extend 10 66874 h12_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h12_3 : p12 0 102 1263588 := extend 64 203064 h12_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h12_4 : p12 0 166 1356332 := extend 64 92744 h12_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h12_5 : p12 0 230 1411104 := extend 64 54772 h12_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h12_6 : p12 0 294 1445036 := extend 64 33932 h12_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h12_7 : p12 0 358 1464634 := extend 64 19598 h12_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h12_8 : p12 0 422 1473541 := extend 64 8907 h12_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h12_9 : p12 0 451 1474480 := extend 29 939 h12_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_10416347 : prime 690410 = 10416347 :=
  ranked 451 10416347 690410 1474480 (certify 10416347 (by decide +kernel)) (by decide +kernel)
    h12_9 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
