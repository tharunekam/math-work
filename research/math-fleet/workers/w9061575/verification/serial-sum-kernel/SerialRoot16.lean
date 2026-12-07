import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p16 := Packet 20305541

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h16_0 : p16 0 16 1660508 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h16_1 : p16 0 22 1824063 := extend 6 163555 h16_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h16_2 : p16 0 29 1955767 := extend 7 131704 h16_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h16_3 : p16 0 36 2048307 := extend 7 92540 h16_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h16_4 : p16 0 43 2120354 := extend 7 72047 h16_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h16_5 : p16 0 50 2178660 := extend 7 58306 h16_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h16_6 : p16 0 114 2487406 := extend 64 308746 h16_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h16_7 : p16 0 178 2645562 := extend 64 158156 h16_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h16_8 : p16 0 242 2746607 := extend 64 101045 h16_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h16_9 : p16 0 306 2816173 := extend 64 69566 h16_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h16_10 : p16 0 370 2864630 := extend 64 48457 h16_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h16_11 : p16 0 434 2897781 := extend 64 33151 h16_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h16_12 : p16 0 498 2918505 := extend 64 20724 h16_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h16_13 : p16 0 562 2929117 := extend 64 10612 h16_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h16_14 : p16 0 605 2931205 := extend 43 2088 h16_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_20305541 : prime 1288737 = 20305541 :=
  ranked 605 20305541 1288737 2931205 (certify 20305541 (by decide +kernel)) (by decide +kernel)
    h16_14 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
