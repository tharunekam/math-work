import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p41 := Packet 149862551

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_0 : p41 0 13 11420035 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_1 : p41 0 16 12250852 := extend 3 830817 h41_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_2 : p41 0 18 12715463 := extend 2 464611 h41_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_3 : p41 0 20 13111407 := extend 2 395944 h41_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_4 : p41 0 22 13464501 := extend 2 353094 h41_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_5 : p41 0 24 13791699 := extend 2 327198 h41_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_6 : p41 0 25 13945871 := extend 1 154172 h41_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_7 : p41 0 26 14081777 := extend 1 135906 h41_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_8 : p41 0 28 14336269 := extend 2 254492 h41_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_9 : p41 0 30 14569400 := extend 2 233131 h41_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_10 : p41 0 32 14783817 := extend 2 214417 h41_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_11 : p41 0 34 14980874 := extend 2 197057 h41_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_12 : p41 0 36 15162940 := extend 2 182066 h41_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_13 : p41 0 38 15332873 := extend 2 169933 h41_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_14 : p41 0 40 15492639 := extend 2 159766 h41_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_15 : p41 0 42 15642703 := extend 2 150064 h41_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_16 : p41 0 44 15777479 := extend 2 134776 h41_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_17 : p41 0 46 15907203 := extend 2 129724 h41_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_18 : p41 0 48 16030632 := extend 2 123429 h41_17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_19 : p41 0 50 16145912 := extend 2 115280 h41_18 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_20 : p41 0 52 16254772 := extend 2 108860 h41_19 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_21 : p41 0 54 16359386 := extend 2 104614 h41_20 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_22 : p41 0 56 16460055 := extend 2 100669 h41_21 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_23 : p41 0 58 16553731 := extend 2 93676 h41_22 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_24 : p41 0 60 16642946 := extend 2 89215 h41_23 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_25 : p41 0 62 16728160 := extend 2 85214 h41_24 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_26 : p41 0 64 16808218 := extend 2 80058 h41_25 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_27 : p41 0 66 16885607 := extend 2 77389 h41_26 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_28 : p41 0 69 16995901 := extend 3 110294 h41_27 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_29 : p41 0 72 17100272 := extend 3 104371 h41_28 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_30 : p41 0 75 17199021 := extend 3 98749 h41_29 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_31 : p41 0 78 17292240 := extend 3 93219 h41_30 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_32 : p41 0 81 17381850 := extend 3 89610 h41_31 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_33 : p41 0 84 17467714 := extend 3 85864 h41_32 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_34 : p41 0 87 17550720 := extend 3 83006 h41_33 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_35 : p41 0 90 17629787 := extend 3 79067 h41_34 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_36 : p41 0 93 17706019 := extend 3 76232 h41_35 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_37 : p41 0 96 17778849 := extend 3 72830 h41_36 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_38 : p41 0 99 17848540 := extend 3 69691 h41_37 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_39 : p41 0 101 17894174 := extend 2 45634 h41_38 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_40 : p41 0 103 17938687 := extend 2 44513 h41_39 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_41 : p41 0 106 18004198 := extend 3 65511 h41_40 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_42 : p41 0 109 18068315 := extend 3 64117 h41_41 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_43 : p41 0 112 18130400 := extend 3 62085 h41_42 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_44 : p41 0 114 18171128 := extend 2 40728 h41_43 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_45 : p41 0 116 18211264 := extend 2 40136 h41_44 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_46 : p41 0 118 18250577 := extend 2 39313 h41_45 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_47 : p41 0 120 18289246 := extend 2 38669 h41_46 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_48 : p41 0 122 18327030 := extend 2 37784 h41_47 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_49 : p41 0 124 18363924 := extend 2 36894 h41_48 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_50 : p41 0 126 18400215 := extend 2 36291 h41_49 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_51 : p41 0 190 19320888 := extend 64 920673 h41_50 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_52 : p41 0 254 19954365 := extend 64 633477 h41_51 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_53 : p41 0 318 20432280 := extend 64 477915 h41_52 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_54 : p41 0 382 20811171 := extend 64 378891 h41_53 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_55 : p41 0 446 21122707 := extend 64 311536 h41_54 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_56 : p41 0 510 21382382 := extend 64 259675 h41_55 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_57 : p41 0 574 21603819 := extend 64 221437 h41_56 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_58 : p41 0 638 21793202 := extend 64 189383 h41_57 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_59 : p41 0 702 21955791 := extend 64 162589 h41_58 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_60 : p41 0 766 22096083 := extend 64 140292 h41_59 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_61 : p41 0 830 22217607 := extend 64 121524 h41_60 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_62 : p41 0 894 22321855 := extend 64 104248 h41_61 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_63 : p41 0 958 22410462 := extend 64 88607 h41_62 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_64 : p41 0 1022 22485430 := extend 64 74968 h41_63 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_65 : p41 0 1086 22547671 := extend 64 62241 h41_64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_66 : p41 0 1150 22598669 := extend 64 50998 h41_65 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_67 : p41 0 1214 22639239 := extend 64 40570 h41_66 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_68 : p41 0 1278 22669438 := extend 64 30199 h41_67 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_69 : p41 0 1342 22690143 := extend 64 20705 h41_68 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_70 : p41 0 1406 22701726 := extend 64 11583 h41_69 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h41_71 : p41 0 1458 22704620 := extend 52 2894 h41_70 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_149862551 : prime 8437113 = 149862551 :=
  ranked 1458 149862551 8437113 22704620 (certify 149862551 (by decide +kernel)) (by decide +kernel)
    h41_71 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
