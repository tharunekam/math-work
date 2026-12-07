import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p3 := Packet 645083

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h3_0 : p3 0 64 75102 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h3_1 : p3 0 128 81669 := extend 64 6567 h3_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h3_2 : p3 0 134 81725 := extend 6 56 h3_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_645083 : prime 52456 = 645083 :=
  ranked 134 645083 52456 81725 (certify 645083 (by decide +kernel)) (by decide +kernel)
    h3_2 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
