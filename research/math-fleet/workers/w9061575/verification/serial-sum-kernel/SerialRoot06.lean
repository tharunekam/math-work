import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p6 := Packet 2675039

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h6_0 : p6 0 28 254449 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h6_1 : p6 0 92 325170 := extend 64 70721 h6_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h6_2 : p6 0 156 350486 := extend 64 25316 h6_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h6_3 : p6 0 220 360126 := extend 64 9640 h6_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h6_4 : p6 0 253 361172 := extend 33 1046 h6_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_2675039 : prime 194938 = 2675039 :=
  ranked 253 2675039 194938 361172 (certify 2675039 (by decide +kernel)) (by decide +kernel)
    h6_4 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
