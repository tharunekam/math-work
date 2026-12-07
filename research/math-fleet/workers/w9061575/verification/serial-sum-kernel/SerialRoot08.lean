import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p8 := Packet 3810269

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h8_0 : p8 0 25 352993 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h8_1 : p8 0 89 458112 := extend 64 105119 h8_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h8_2 : p8 0 153 496872 := extend 64 38760 h8_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h8_3 : p8 0 217 515032 := extend 64 18160 h8_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h8_4 : p8 0 281 521243 := extend 64 6211 h8_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h8_5 : p8 0 292 521377 := extend 11 134 h8_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_3810269 : prime 270664 = 3810269 :=
  ranked 292 3810269 270664 521377 (certify 3810269 (by decide +kernel)) (by decide +kernel)
    h8_5 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
