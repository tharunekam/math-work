import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p2 := Packet 412589

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h2_0 : p2 0 64 48292 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h2_1 : p2 0 111 51032 := extend 47 2740 h2_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_412589 : prime 34816 = 412589 :=
  ranked 111 412589 34816 51032 (certify 412589 (by decide +kernel)) (by decide +kernel)
    h2_1 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
