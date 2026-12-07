import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p9 := Packet 3973691

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h9_0 : p9 0 25 368161 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h9_1 : p9 0 89 477457 := extend 64 109296 h9_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h9_2 : p9 0 153 517957 := extend 64 40500 h9_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h9_3 : p9 0 217 537221 := extend 64 19264 h9_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h9_4 : p9 0 281 544269 := extend 64 7048 h9_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h9_5 : p9 0 296 544554 := extend 15 285 h9_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_3973691 : prime 281448 = 3973691 :=
  ranked 296 3973691 281448 544554 (certify 3973691 (by decide +kernel)) (by decide +kernel)
    h9_5 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
