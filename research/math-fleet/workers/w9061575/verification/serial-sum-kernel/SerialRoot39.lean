import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p39 := Packet 138074411

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_0 : p39 0 13 10521751 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_1 : p39 0 16 11287301 := extend 3 765550 h39_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_2 : p39 0 19 11906671 := extend 3 619370 h39_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_3 : p39 0 21 12245322 := extend 2 338651 h39_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_4 : p39 0 23 12558437 := extend 2 313115 h39_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_5 : p39 0 24 12707060 := extend 1 148623 h39_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_6 : p39 0 26 12974225 := extend 2 267165 h39_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_7 : p39 0 28 13208598 := extend 2 234373 h39_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_8 : p39 0 30 13423290 := extend 2 214692 h39_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_9 : p39 0 32 13620696 := extend 2 197406 h39_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_10 : p39 0 34 13802081 := extend 2 181385 h39_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_11 : p39 0 36 13969640 := extend 2 167559 h39_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_12 : p39 0 38 14125990 := extend 2 156350 h39_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_13 : p39 0 40 14272982 := extend 2 146992 h39_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_14 : p39 0 42 14411044 := extend 2 138062 h39_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_15 : p39 0 44 14535041 := extend 2 123997 h39_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_16 : p39 0 46 14654401 := extend 2 119360 h39_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_17 : p39 0 48 14767929 := extend 2 113528 h39_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_18 : p39 0 50 14873973 := extend 2 106044 h39_17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_19 : p39 0 53 15022909 := extend 3 148936 h39_18 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_20 : p39 0 56 15162942 := extend 3 140033 h39_19 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_21 : p39 0 58 15249114 := extend 2 86172 h39_20 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_22 : p39 0 60 15331215 := extend 2 82101 h39_21 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_23 : p39 0 63 15447072 := extend 3 115857 h39_22 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_24 : p39 0 66 15554576 := extend 3 107504 h39_23 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_25 : p39 0 69 15656174 := extend 3 101598 h39_24 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_26 : p39 0 72 15752378 := extend 3 96204 h39_25 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_27 : p39 0 75 15843452 := extend 3 91074 h39_26 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_28 : p39 0 78 15929448 := extend 3 85996 h39_27 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_29 : p39 0 81 16012107 := extend 3 82659 h39_28 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_30 : p39 0 84 16091348 := extend 3 79241 h39_29 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_31 : p39 0 87 16168064 := extend 3 76716 h39_30 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_32 : p39 0 90 16241328 := extend 3 73264 h39_31 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_33 : p39 0 93 16312035 := extend 3 70707 h39_32 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_34 : p39 0 96 16379590 := extend 3 67555 h39_33 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_35 : p39 0 99 16444247 := extend 3 64657 h39_34 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_36 : p39 0 102 16507323 := extend 3 63076 h39_35 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_37 : p39 0 105 16568561 := extend 3 61238 h39_36 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_38 : p39 0 108 16628413 := extend 3 59852 h39_37 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_39 : p39 0 111 16686689 := extend 3 58276 h39_38 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_40 : p39 0 114 16743546 := extend 3 56857 h39_39 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_41 : p39 0 117 16799056 := extend 3 55510 h39_40 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_42 : p39 0 181 17710064 := extend 64 911008 h39_41 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_43 : p39 0 245 18324497 := extend 64 614433 h39_42 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_44 : p39 0 309 18783824 := extend 64 459327 h39_43 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_45 : p39 0 373 19145472 := extend 64 361648 h39_44 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_46 : p39 0 437 19440642 := extend 64 295170 h39_45 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_47 : p39 0 501 19685426 := extend 64 244784 h39_46 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_48 : p39 0 565 19893588 := extend 64 208162 h39_47 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_49 : p39 0 629 20070585 := extend 64 176997 h39_48 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_50 : p39 0 693 20222067 := extend 64 151482 h39_49 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_51 : p39 0 757 20352013 := extend 64 129946 h39_50 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_52 : p39 0 821 20463672 := extend 64 111659 h39_51 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_53 : p39 0 885 20558727 := extend 64 95055 h39_52 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_54 : p39 0 949 20638953 := extend 64 80226 h39_53 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_55 : p39 0 1013 20706128 := extend 64 67175 h39_54 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_56 : p39 0 1077 20761001 := extend 64 54873 h39_55 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_57 : p39 0 1141 20804906 := extend 64 43905 h39_56 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_58 : p39 0 1205 20838348 := extend 64 33442 h39_57 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_59 : p39 0 1269 20862373 := extend 64 24025 h39_58 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_60 : p39 0 1333 20877120 := extend 64 14747 h39_59 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_61 : p39 0 1397 20882681 := extend 64 5561 h39_60 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h39_62 : p39 0 1404 20882736 := extend 7 55 h39_61 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_138074411 : prime 7809460 = 138074411 :=
  ranked 1404 138074411 7809460 20882736 (certify 138074411 (by decide +kernel)) (by decide +kernel)
    h39_62 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
