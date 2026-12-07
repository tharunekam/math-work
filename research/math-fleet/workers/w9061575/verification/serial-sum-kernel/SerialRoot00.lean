import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p0 := Packet 219187

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h0_0 : p0 0 64 25616 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h0_1 : p0 0 86 26092 := extend 22 476 h0_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_219187 : prime 19544 = 219187 :=
  ranked 86 219187 19544 26092 (certify 219187 (by decide +kernel)) (by decide +kernel)
    h0_1 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
