import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p29 := Packet 50816627

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_0 : p29 0 15 4065661 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_1 : p29 0 19 4383101 := extend 4 317440 h29_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_2 : p29 0 22 4566462 := extend 3 183361 h29_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_3 : p29 0 25 4728844 := extend 3 162382 h29_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_4 : p29 0 29 4900529 := extend 4 171685 h29_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_5 : p29 0 33 5043045 := extend 4 142516 h29_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_6 : p29 0 37 5165096 := extend 4 122051 h29_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_7 : p29 0 41 5271316 := extend 4 106220 h29_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_8 : p29 0 45 5361982 := extend 4 90666 h29_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_9 : p29 0 50 5462774 := extend 5 100792 h29_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_10 : p29 0 55 5551131 := extend 5 88357 h29_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_11 : p29 0 60 5629748 := extend 5 78617 h29_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_12 : p29 0 65 5699720 := extend 5 69972 h29_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_13 : p29 0 129 6287474 := extend 64 587754 h29_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_14 : p29 0 193 6620377 := extend 64 332903 h29_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_15 : p29 0 257 6847169 := extend 64 226792 h29_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_16 : p29 0 321 7014674 := extend 64 167505 h29_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_17 : p29 0 385 7142878 := extend 64 128204 h29_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_18 : p29 0 449 7244002 := extend 64 101124 h29_17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_19 : p29 0 513 7323110 := extend 64 79108 h29_18 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_20 : p29 0 577 7385407 := extend 64 62297 h29_19 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_21 : p29 0 641 7433136 := extend 64 47729 h29_20 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_22 : p29 0 705 7468548 := extend 64 35412 h29_21 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_23 : p29 0 769 7492836 := extend 64 24288 h29_22 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_24 : p29 0 833 7507336 := extend 64 14500 h29_23 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_25 : p29 0 897 7512900 := extend 64 5564 h29_24 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h29_26 : p29 0 908 7513039 := extend 11 139 h29_25 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_50816627 : prime 3047172 = 50816627 :=
  ranked 908 50816627 3047172 7513039 (certify 50816627 (by decide +kernel)) (by decide +kernel)
    h29_26 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
