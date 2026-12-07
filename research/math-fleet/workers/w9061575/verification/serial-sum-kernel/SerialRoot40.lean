import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p40 := Packet 145499897

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_0 : p40 0 13 11087587 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_1 : p40 0 16 11894259 := extend 3 806672 h40_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_2 : p40 0 18 12345353 := extend 2 451094 h40_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_3 : p40 0 20 12729800 := extend 2 384447 h40_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_4 : p40 0 22 13072640 := extend 2 342840 h40_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_5 : p40 0 24 13390291 := extend 2 317651 h40_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_6 : p40 0 25 13539963 := extend 1 149672 h40_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_7 : p40 0 27 13798692 := extend 2 258729 h40_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_8 : p40 0 29 14036500 := extend 2 237808 h40_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_9 : p40 0 31 14251759 := extend 2 215259 h40_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_10 : p40 0 33 14450537 := extend 2 198778 h40_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_11 : p40 0 35 14634830 := extend 2 184293 h40_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_12 : p40 0 37 14806322 := extend 2 171492 h40_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_13 : p40 0 39 14964820 := extend 2 158498 h40_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_14 : p40 0 41 15116504 := extend 2 151684 h40_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_15 : p40 0 43 15253090 := extend 2 136586 h40_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_16 : p40 0 45 15381380 := extend 2 128290 h40_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_17 : p40 0 47 15503910 := extend 2 122530 h40_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_18 : p40 0 49 15620127 := extend 2 116217 h40_17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_19 : p40 0 51 15728784 := extend 2 108657 h40_18 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_20 : p40 0 53 15832325 := extend 2 103541 h40_19 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_21 : p40 0 55 15931527 := extend 2 99202 h40_20 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_22 : p40 0 58 16070982 := extend 3 139455 h40_21 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_23 : p40 0 60 16157518 := extend 2 86536 h40_22 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_24 : p40 0 62 16240216 := extend 2 82698 h40_23 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_25 : p40 0 65 16355724 := extend 3 115508 h40_24 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_26 : p40 0 68 16465159 := extend 3 109435 h40_25 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_27 : p40 0 71 16568191 := extend 3 103032 h40_26 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_28 : p40 0 74 16665937 := extend 3 97746 h40_27 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_29 : p40 0 77 16758249 := extend 3 92312 h40_28 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_30 : p40 0 80 16846248 := extend 3 87999 h40_29 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_31 : p40 0 83 16930875 := extend 3 84627 h40_30 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_32 : p40 0 86 17012615 := extend 3 81740 h40_31 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_33 : p40 0 89 17090557 := extend 3 77942 h40_32 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_34 : p40 0 92 17165787 := extend 3 75230 h40_33 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_35 : p40 0 95 17237730 := extend 3 71943 h40_34 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_36 : p40 0 98 17306377 := extend 3 68647 h40_35 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_37 : p40 0 100 17351091 := extend 2 44714 h40_36 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_38 : p40 0 103 17416514 := extend 3 65423 h40_37 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_39 : p40 0 106 17480247 := extend 3 63733 h40_38 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_40 : p40 0 109 17542659 := extend 3 62412 h40_39 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_41 : p40 0 112 17603110 := extend 3 60451 h40_40 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_42 : p40 0 114 17642726 := extend 2 39616 h40_41 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_43 : p40 0 116 17681789 := extend 2 39063 h40_42 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_44 : p40 0 118 17720058 := extend 2 38269 h40_43 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_45 : p40 0 120 17757721 := extend 2 37663 h40_44 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_46 : p40 0 123 17812522 := extend 3 54801 h40_45 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_47 : p40 0 187 18727553 := extend 64 915031 h40_46 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_48 : p40 0 251 19352880 := extend 64 625327 h40_47 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_49 : p40 0 315 19823577 := extend 64 470697 h40_48 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_50 : p40 0 379 20195851 := extend 64 372274 h40_49 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_51 : p40 0 443 20501163 := extend 64 305312 h40_50 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_52 : p40 0 507 20755180 := extend 64 254017 h40_51 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_53 : p40 0 571 20971626 := extend 64 216446 h40_52 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_54 : p40 0 635 21156297 := extend 64 184671 h40_53 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_55 : p40 0 699 21314715 := extend 64 158418 h40_54 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_56 : p40 0 763 21451078 := extend 64 136363 h40_55 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_57 : p40 0 827 21568986 := extend 64 117908 h40_56 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_58 : p40 0 891 21669744 := extend 64 100758 h40_57 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_59 : p40 0 955 21755155 := extend 64 85411 h40_58 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_60 : p40 0 1019 21827275 := extend 64 72120 h40_59 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_61 : p40 0 1083 21886676 := extend 64 59401 h40_60 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_62 : p40 0 1147 21935155 := extend 64 48479 h40_61 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_63 : p40 0 1211 21973043 := extend 64 37888 h40_62 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_64 : p40 0 1275 22000869 := extend 64 27826 h40_63 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_65 : p40 0 1339 22019351 := extend 64 18482 h40_64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_66 : p40 0 1403 22028730 := extend 64 9379 h40_65 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h40_67 : p40 0 1439 22030067 := extend 36 1337 h40_66 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_145499897 : prime 8205120 = 145499897 :=
  ranked 1439 145499897 8205120 22030067 (certify 145499897 (by decide +kernel)) (by decide +kernel)
    h40_67 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
