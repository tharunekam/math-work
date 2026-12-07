import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p42 := Packet 153324671

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_0 : p42 0 13 11683853 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_1 : p42 0 16 12533851 := extend 3 849998 h42_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_2 : p42 0 18 13009164 := extend 2 475313 h42_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_3 : p42 0 20 13414230 := extend 2 405066 h42_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_4 : p42 0 22 13775483 := extend 2 361253 h42_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_5 : p42 0 23 13945175 := extend 1 169692 h42_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_6 : p42 0 24 14110220 := extend 1 165045 h42_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_7 : p42 0 25 14267964 := extend 1 157744 h42_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_8 : p42 0 26 14407020 := extend 1 139056 h42_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_9 : p42 0 28 14667440 := extend 2 260420 h42_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_10 : p42 0 30 14906026 := extend 2 238586 h42_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_11 : p42 0 32 15125457 := extend 2 219431 h42_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_12 : p42 0 34 15327116 := extend 2 201659 h42_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_13 : p42 0 36 15513432 := extend 2 186316 h42_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_14 : p42 0 38 15687345 := extend 2 173913 h42_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_15 : p42 0 40 15850875 := extend 2 163530 h42_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_16 : p42 0 42 16004483 := extend 2 153608 h42_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_17 : p42 0 44 16142446 := extend 2 137963 h42_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_18 : p42 0 46 16275239 := extend 2 132793 h42_17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_19 : p42 0 48 16401557 := extend 2 126318 h42_18 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_20 : p42 0 50 16519561 := extend 2 118004 h42_19 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_21 : p42 0 52 16630993 := extend 2 111432 h42_20 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_22 : p42 0 54 16738067 := extend 2 107074 h42_21 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_23 : p42 0 56 16841073 := extend 2 103006 h42_22 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_24 : p42 0 58 16936983 := extend 2 95910 h42_23 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_25 : p42 0 60 17028281 := extend 2 91298 h42_24 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_26 : p42 0 62 17115472 := extend 2 87191 h42_25 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_27 : p42 0 64 17197384 := extend 2 81912 h42_26 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_28 : p42 0 66 17276613 := extend 2 79229 h42_27 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_29 : p42 0 68 17352664 := extend 2 76051 h42_28 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_30 : p42 0 71 17461267 := extend 3 108603 h42_29 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_31 : p42 0 73 17530472 := extend 2 69205 h42_30 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_32 : p42 0 76 17629455 := extend 3 98983 h42_31 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_33 : p42 0 79 17723578 := extend 3 94123 h42_32 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_34 : p42 0 82 17813960 := extend 3 90382 h42_33 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_35 : p42 0 85 17900741 := extend 3 86781 h42_34 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_36 : p42 0 88 17984143 := extend 3 83402 h42_35 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_37 : p42 0 91 18064057 := extend 3 79914 h42_36 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_38 : p42 0 94 18140946 := extend 3 76889 h42_37 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_39 : p42 0 97 18213874 := extend 3 72928 h42_38 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_40 : p42 0 100 18284527 := extend 3 70653 h42_39 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_41 : p42 0 102 18330533 := extend 2 46006 h42_40 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_42 : p42 0 104 18375563 := extend 2 45030 h42_41 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_43 : p42 0 106 18420044 := extend 2 44481 h42_42 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_44 : p42 0 108 18463799 := extend 2 43755 h42_43 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_45 : p42 0 111 18527931 := extend 3 64132 h42_44 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_46 : p42 0 113 18569777 := extend 2 41846 h42_45 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_47 : p42 0 115 18611004 := extend 2 41227 h42_46 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_48 : p42 0 117 18651612 := extend 2 40608 h42_47 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_49 : p42 0 119 18691488 := extend 2 39876 h42_48 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_50 : p42 0 121 18730511 := extend 2 39023 h42_49 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_51 : p42 0 123 18768633 := extend 2 38122 h42_50 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_52 : p42 0 125 18805989 := extend 2 37356 h42_51 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_53 : p42 0 127 18842816 := extend 2 36827 h42_52 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_54 : p42 0 129 18879057 := extend 2 36241 h42_53 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_55 : p42 0 193 19799919 := extend 64 920862 h42_54 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_56 : p42 0 257 20437623 := extend 64 637704 h42_55 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_57 : p42 0 321 20920165 := extend 64 482542 h42_56 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_58 : p42 0 385 21303413 := extend 64 383248 h42_57 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_59 : p42 0 449 21619279 := extend 64 315866 h42_58 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_60 : p42 0 513 21882972 := extend 64 263693 h42_59 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_61 : p42 0 577 22107992 := extend 64 225020 h42_60 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_62 : p42 0 641 22300711 := extend 64 192719 h42_61 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_63 : p42 0 705 22466312 := extend 64 165601 h42_62 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_64 : p42 0 769 22609571 := extend 64 143259 h42_63 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_65 : p42 0 833 22733761 := extend 64 124190 h42_64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_66 : p42 0 897 22840576 := extend 64 106815 h42_65 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_67 : p42 0 961 22931566 := extend 64 90990 h42_66 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_68 : p42 0 1025 23008595 := extend 64 77029 h42_67 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_69 : p42 0 1089 23073048 := extend 64 64453 h42_68 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_70 : p42 0 1153 23125923 := extend 64 52875 h42_69 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_71 : p42 0 1217 23168460 := extend 64 42537 h42_70 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_72 : p42 0 1281 23200558 := extend 64 32098 h42_71 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_73 : p42 0 1345 23222856 := extend 64 22298 h42_72 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_74 : p42 0 1409 23236019 := extend 64 13163 h42_73 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h42_75 : p42 0 1473 23240446 := extend 64 4427 h42_74 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_153324671 : prime 8620703 = 153324671 :=
  ranked 1473 153324671 8620703 23240446 (certify 153324671 (by decide +kernel)) (by decide +kernel)
    h42_75 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
