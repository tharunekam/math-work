import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p19 := Packet 27785969

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_0 : p19 0 16 2272141 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_1 : p19 0 21 2464538 := extend 5 192397 h19_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_2 : p19 0 26 2609473 := extend 5 144935 h19_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_3 : p19 0 32 2736708 := extend 6 127235 h19_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_4 : p19 0 38 2835569 := extend 6 98861 h19_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_5 : p19 0 44 2915727 := extend 6 80158 h19_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_6 : p19 0 50 2982776 := extend 6 67049 h19_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_7 : p19 0 56 3041166 := extend 6 58390 h19_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_8 : p19 0 120 3419537 := extend 64 378371 h19_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_9 : p19 0 184 3622121 := extend 64 202584 h19_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_10 : p19 0 248 3754971 := extend 64 132850 h19_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_11 : p19 0 312 3849501 := extend 64 94530 h19_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_12 : p19 0 376 3918206 := extend 64 68705 h19_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_13 : p19 0 440 3968723 := extend 64 50517 h19_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_14 : p19 0 504 4004119 := extend 64 35396 h19_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_15 : p19 0 568 4027864 := extend 64 23745 h19_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_16 : p19 0 632 4041283 := extend 64 13419 h19_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h19_17 : p19 0 693 4045425 := extend 61 4142 h19_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_27785969 : prime 1728980 = 27785969 :=
  ranked 693 27785969 1728980 4045425 (certify 27785969 (by decide +kernel)) (by decide +kernel)
    h19_17 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
