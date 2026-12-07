import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p37 := Packet 128315177

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_0 : p37 0 13 9778109 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_1 : p37 0 16 10489602 := extend 3 711493 h37_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_2 : p37 0 19 11065276 := extend 3 575674 h37_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_3 : p37 0 21 11380024 := extend 2 314748 h37_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_4 : p37 0 23 11671005 := extend 2 290981 h37_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_5 : p37 0 24 11809112 := extend 1 138107 h37_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_6 : p37 0 26 12057351 := extend 2 248239 h37_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_7 : p37 0 28 12275082 := extend 2 217731 h37_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_8 : p37 0 30 12474473 := extend 2 199391 h37_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_9 : p37 0 32 12657782 := extend 2 183309 h37_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_10 : p37 0 34 12826177 := extend 2 168395 h37_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_11 : p37 0 36 12981727 := extend 2 155550 h37_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_12 : p37 0 38 13126851 := extend 2 145124 h37_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_13 : p37 0 40 13263291 := extend 2 136440 h37_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_14 : p37 0 42 13391434 := extend 2 128143 h37_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_15 : p37 0 44 13506490 := extend 2 115056 h37_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_16 : p37 0 46 13617248 := extend 2 110758 h37_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_17 : p37 0 48 13722619 := extend 2 105371 h37_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_18 : p37 0 51 13868128 := extend 3 145509 h37_17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_19 : p37 0 54 14003235 := extend 3 135107 h37_18 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_20 : p37 0 57 14130176 := extend 3 126941 h37_19 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_21 : p37 0 60 14245318 := extend 3 115142 h37_20 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_22 : p37 0 63 14352875 := extend 3 107557 h37_21 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_23 : p37 0 66 14452716 := extend 3 99841 h37_22 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_24 : p37 0 69 14547156 := extend 3 94440 h37_23 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_25 : p37 0 72 14636599 := extend 3 89443 h37_24 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_26 : p37 0 75 14721278 := extend 3 84679 h37_25 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_27 : p37 0 78 14801255 := extend 3 79977 h37_26 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_28 : p37 0 81 14878247 := extend 3 76992 h37_27 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_29 : p37 0 84 14952172 := extend 3 73925 h37_28 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_30 : p37 0 87 15023814 := extend 3 71642 h37_29 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_31 : p37 0 90 15092230 := extend 3 68416 h37_30 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_32 : p37 0 93 15158339 := extend 3 66109 h37_31 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_33 : p37 0 96 15221498 := extend 3 63159 h37_32 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_34 : p37 0 99 15281985 := extend 3 60487 h37_33 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_35 : p37 0 102 15340972 := extend 3 58987 h37_34 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_36 : p37 0 105 15398203 := extend 3 57231 h37_35 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_37 : p37 0 108 15454174 := extend 3 55971 h37_36 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_38 : p37 0 149 16089057 := extend 41 634883 h37_37 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_39 : p37 0 213 16776919 := extend 64 687862 h37_38 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_40 : p37 0 277 17268675 := extend 64 491756 h37_39 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_41 : p37 0 341 17646003 := extend 64 377328 h37_40 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_42 : p37 0 405 17949113 := extend 64 303110 h37_41 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_43 : p37 0 469 18198769 := extend 64 249656 h37_42 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_44 : p37 0 533 18407927 := extend 64 209158 h37_43 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_45 : p37 0 597 18585239 := extend 64 177312 h37_44 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_46 : p37 0 661 18735859 := extend 64 150620 h37_45 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_47 : p37 0 725 18864545 := extend 64 128686 h37_46 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_48 : p37 0 789 18974406 := extend 64 109861 h37_47 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_49 : p37 0 853 19067538 := extend 64 93132 h37_48 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_50 : p37 0 917 19146121 := extend 64 78583 h37_49 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_51 : p37 0 981 19211170 := extend 64 65049 h37_50 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_52 : p37 0 1045 19264289 := extend 64 53119 h37_51 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_53 : p37 0 1109 19305825 := extend 64 41536 h37_52 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_54 : p37 0 1173 19337399 := extend 64 31574 h37_53 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_55 : p37 0 1237 19359585 := extend 64 22186 h37_54 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_56 : p37 0 1301 19372422 := extend 64 12837 h37_55 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h37_57 : p37 0 1364 19376390 := extend 63 3968 h37_56 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_128315177 : prime 7287872 = 128315177 :=
  ranked 1364 128315177 7287872 19376390 (certify 128315177 (by decide +kernel)) (by decide +kernel)
    h37_57 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
