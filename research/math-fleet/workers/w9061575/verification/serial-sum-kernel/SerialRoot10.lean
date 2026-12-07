import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p10 := Packet 6015017

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h10_0 : p10 0 21 532537 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h10_1 : p10 0 34 598035 := extend 13 65498 h10_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h10_2 : p10 0 98 730102 := extend 64 132067 h10_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h10_3 : p10 0 162 786179 := extend 64 56077 h10_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h10_4 : p10 0 226 816279 := extend 64 30100 h10_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h10_5 : p10 0 290 831601 := extend 64 15322 h10_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h10_6 : p10 0 354 836384 := extend 64 4783 h10_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h10_7 : p10 0 358 836405 := extend 4 21 h10_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_6015017 : prime 413832 = 6015017 :=
  ranked 358 6015017 413832 836405 (certify 6015017 (by decide +kernel)) (by decide +kernel)
    h10_7 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
