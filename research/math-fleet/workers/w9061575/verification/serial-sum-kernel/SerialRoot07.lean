import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p7 := Packet 3379289

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h7_0 : p7 0 27 318763 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h7_1 : p7 0 91 408539 := extend 64 89776 h7_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h7_2 : p7 0 155 441813 := extend 64 33274 h7_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h7_3 : p7 0 219 456539 := extend 64 14726 h7_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h7_4 : p7 0 277 460307 := extend 58 3768 h7_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_3379289 : prime 242164 = 3379289 :=
  ranked 277 3379289 242164 460307 (certify 3379289 (by decide +kernel)) (by decide +kernel)
    h7_4 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
