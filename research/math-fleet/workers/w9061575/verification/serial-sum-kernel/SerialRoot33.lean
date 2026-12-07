import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p33 := Packet 72430157

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_0 : p33 0 15 5794525 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_1 : p33 0 19 6246841 := extend 4 452316 h33_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_2 : p33 0 22 6508516 := extend 3 261675 h33_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_3 : p33 0 25 6740588 := extend 3 232072 h33_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_4 : p33 0 28 6928244 := extend 3 187656 h33_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_5 : p33 0 31 7092670 := extend 3 164426 h33_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_6 : p33 0 34 7237053 := extend 3 144383 h33_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_7 : p33 0 37 7365828 := extend 3 128775 h33_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_8 : p33 0 40 7481341 := extend 3 115513 h33_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_9 : p33 0 44 7617100 := extend 4 135759 h33_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_10 : p33 0 48 7737684 := extend 4 120584 h33_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_11 : p33 0 52 7844594 := extend 4 106910 h33_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_12 : p33 0 56 7942673 := extend 4 98079 h33_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_13 : p33 0 60 8030460 := extend 4 87787 h33_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_14 : p33 0 64 8110195 := extend 4 79735 h33_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_15 : p33 0 68 8183925 := extend 4 73730 h33_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_16 : p33 0 72 8252766 := extend 4 68841 h33_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_17 : p33 0 98 8620279 := extend 26 367513 h33_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_18 : p33 0 162 9205637 := extend 64 585358 h33_17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_19 : p33 0 226 9580747 := extend 64 375110 h33_18 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_20 : p33 0 290 9852036 := extend 64 271289 h33_19 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_21 : p33 0 354 10059105 := extend 64 207069 h33_20 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_22 : p33 0 418 10223714 := extend 64 164609 h33_21 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_23 : p33 0 482 10356243 := extend 64 132529 h33_22 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_24 : p33 0 546 10464386 := extend 64 108143 h33_23 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_25 : p33 0 610 10552831 := extend 64 88445 h33_24 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_26 : p33 0 674 10624143 := extend 64 71312 h33_25 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_27 : p33 0 738 10681026 := extend 64 56883 h33_26 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_28 : p33 0 802 10725233 := extend 64 44207 h33_27 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_29 : p33 0 866 10758284 := extend 64 33051 h33_28 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_30 : p33 0 930 10781270 := extend 64 22986 h33_29 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_31 : p33 0 994 10794587 := extend 64 13317 h33_30 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h33_32 : p33 0 1055 10798899 := extend 61 4312 h33_31 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_72430157 : prime 4252584 = 72430157 :=
  ranked 1055 72430157 4252584 10798899 (certify 72430157 (by decide +kernel)) (by decide +kernel)
    h33_32 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
