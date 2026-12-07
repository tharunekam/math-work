import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p4 := Packet 666529

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h4_0 : p4 0 64 77563 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h4_1 : p4 0 128 84488 := extend 64 6925 h4_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h4_2 : p4 0 136 84580 := extend 8 92 h4_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_666529 : prime 54060 = 666529 :=
  ranked 136 666529 54060 84580 (certify 666529 (by decide +kernel)) (by decide +kernel)
    h4_2 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
