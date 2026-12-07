import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p36 := Packet 127987787

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_0 : p36 0 13 9753162 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_1 : p36 0 16 10462843 := extend 3 709681 h36_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_2 : p36 0 19 11037041 := extend 3 574198 h36_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_3 : p36 0 21 11350998 := extend 2 313957 h36_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_4 : p36 0 23 11641234 := extend 2 290236 h36_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_5 : p36 0 25 11910608 := extend 2 269374 h36_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_6 : p36 0 27 12138068 := extend 2 227460 h36_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_7 : p36 0 29 12347076 := extend 2 209008 h36_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_8 : p36 0 31 12536197 := extend 2 189121 h36_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_9 : p36 0 33 12710785 := extend 2 174588 h36_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_10 : p36 0 35 12872638 := extend 2 161853 h36_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_11 : p36 0 37 13023192 := extend 2 150554 h36_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_12 : p36 0 39 13162311 := extend 2 139119 h36_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_13 : p36 0 41 13295422 := extend 2 133111 h36_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_14 : p36 0 43 13415291 := extend 2 119869 h36_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_15 : p36 0 45 13527847 := extend 2 112556 h36_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_16 : p36 0 47 13635345 := extend 2 107498 h36_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_17 : p36 0 50 13785694 := extend 3 150349 h36_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_18 : p36 0 53 13923512 := extend 3 137818 h36_17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_19 : p36 0 56 14053117 := extend 3 129605 h36_18 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_20 : p36 0 59 14171100 := extend 3 117983 h36_19 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_21 : p36 0 62 14281496 := extend 3 110396 h36_20 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_22 : p36 0 65 14383009 := extend 3 101513 h36_21 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_23 : p36 0 68 14479251 := extend 3 96242 h36_22 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_24 : p36 0 71 14569949 := extend 3 90698 h36_23 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_25 : p36 0 74 14656036 := extend 3 86087 h36_24 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_26 : p36 0 77 14737335 := extend 3 81299 h36_25 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_27 : p36 0 80 14814939 := extend 3 77604 h36_26 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_28 : p36 0 83 14889697 := extend 3 74758 h36_27 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_29 : p36 0 86 14962077 := extend 3 72380 h36_28 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_30 : p36 0 89 15031226 := extend 3 69149 h36_29 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_31 : p36 0 92 15098063 := extend 3 66837 h36_30 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_32 : p36 0 95 15162017 := extend 3 63954 h36_31 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_33 : p36 0 98 15223087 := extend 3 61070 h36_32 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_34 : p36 0 101 15282505 := extend 3 59418 h36_33 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_35 : p36 0 104 15340007 := extend 3 57502 h36_34 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_36 : p36 0 107 15396305 := extend 3 56298 h36_35 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_37 : p36 0 151 16074035 := extend 44 677730 h36_36 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_38 : p36 0 215 16752026 := extend 64 677991 h36_37 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_39 : p36 0 279 17238186 := extend 64 486160 h36_38 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_40 : p36 0 343 17611869 := extend 64 373683 h36_39 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_41 : p36 0 407 17912365 := extend 64 300496 h36_40 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_42 : p36 0 471 18159887 := extend 64 247522 h36_41 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_43 : p36 0 535 18367371 := extend 64 207484 h36_42 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_44 : p36 0 599 18543307 := extend 64 175936 h36_43 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_45 : p36 0 663 18692751 := extend 64 149444 h36_44 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_46 : p36 0 727 18820440 := extend 64 127689 h36_45 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_47 : p36 0 791 18929343 := extend 64 108903 h36_46 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_48 : p36 0 855 19021644 := extend 64 92301 h36_47 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_49 : p36 0 919 19099510 := extend 64 77866 h36_48 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_50 : p36 0 983 19163878 := extend 64 64368 h36_49 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_51 : p36 0 1047 19216362 := extend 64 52484 h36_50 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_52 : p36 0 1111 19257305 := extend 64 40943 h36_51 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_53 : p36 0 1175 19288354 := extend 64 31049 h36_52 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_54 : p36 0 1239 19310013 := extend 64 21659 h36_53 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_55 : p36 0 1303 19322340 := extend 64 12327 h36_54 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h36_56 : p36 0 1362 19325864 := extend 59 3524 h36_55 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_127987787 : prime 7270366 = 127987787 :=
  ranked 1362 127987787 7270366 19325864 (certify 127987787 (by decide +kernel)) (by decide +kernel)
    h36_56 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
