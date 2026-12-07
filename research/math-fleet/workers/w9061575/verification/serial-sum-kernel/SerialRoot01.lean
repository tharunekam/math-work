import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p1 := Packet 304009

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h1_0 : p1 0 64 35631 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h1_1 : p1 0 96 36949 := extend 32 1318 h1_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_304009 : prime 26322 = 304009 :=
  ranked 96 304009 26322 36949 (certify 304009 (by decide +kernel)) (by decide +kernel)
    h1_1 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
