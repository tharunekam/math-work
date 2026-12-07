import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p35 := Packet 101667029

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_0 : p35 0 14 7947324 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_1 : p35 0 18 8626820 := extend 4 679496 h35_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_2 : p35 0 20 8895588 := extend 2 268768 h35_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_3 : p35 0 22 9135156 := extend 2 239568 h35_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_4 : p35 0 24 9356992 := extend 2 221836 h35_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_5 : p35 0 26 9553480 := extend 2 196488 h35_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_6 : p35 0 28 9725687 := extend 2 172207 h35_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_7 : p35 0 30 9883326 := extend 2 157639 h35_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_8 : p35 0 32 10028166 := extend 2 144840 h35_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_9 : p35 0 35 10223855 := extend 3 195689 h35_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_10 : p35 0 38 10398523 := extend 3 174668 h35_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_11 : p35 0 41 10558402 := extend 3 159879 h35_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_12 : p35 0 44 10698036 := extend 3 139634 h35_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_13 : p35 0 47 10827244 := extend 3 129208 h35_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_14 : p35 0 50 10946079 := extend 3 118835 h35_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_15 : p35 0 53 11055067 := extend 3 108988 h35_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_16 : p35 0 56 11157658 := extend 3 102591 h35_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_17 : p35 0 59 11251114 := extend 3 93456 h35_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_18 : p35 0 62 11338631 := extend 3 87517 h35_17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_19 : p35 0 65 11419169 := extend 3 80538 h35_18 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_20 : p35 0 68 11495656 := extend 3 76487 h35_19 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_21 : p35 0 71 11567862 := extend 3 72206 h35_20 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_22 : p35 0 74 11636530 := extend 3 68668 h35_21 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_23 : p35 0 77 11701580 := extend 3 65050 h35_22 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_24 : p35 0 80 11763883 := extend 3 62303 h35_23 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_25 : p35 0 83 11824057 := extend 3 60174 h35_24 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_26 : p35 0 86 11882454 := extend 3 58397 h35_25 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_27 : p35 0 89 11938431 := extend 3 55977 h35_26 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_28 : p35 0 153 12803412 := extend 64 864981 h35_27 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_29 : p35 0 217 13345204 := extend 64 541792 h35_28 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_30 : p35 0 281 13733846 := extend 64 388642 h35_29 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_31 : p35 0 345 14031522 := extend 64 297676 h35_30 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_32 : p35 0 409 14270103 := extend 64 238581 h35_31 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_33 : p35 0 473 14464916 := extend 64 194813 h35_32 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_34 : p35 0 537 14626813 := extend 64 161897 h35_33 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_35 : p35 0 601 14762853 := extend 64 136040 h35_34 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_36 : p35 0 665 14876413 := extend 64 113560 h35_35 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_37 : p35 0 729 14971422 := extend 64 95009 h35_36 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_38 : p35 0 793 15050694 := extend 64 79272 h35_37 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_39 : p35 0 857 15116113 := extend 64 65419 h35_38 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_40 : p35 0 921 15168559 := extend 64 52446 h35_39 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_41 : p35 0 985 15209511 := extend 64 40952 h35_40 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_42 : p35 0 1049 15239730 := extend 64 30219 h35_41 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_43 : p35 0 1113 15260017 := extend 64 20287 h35_42 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_44 : p35 0 1177 15271627 := extend 64 11610 h35_43 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h35_45 : p35 0 1232 15274964 := extend 55 3337 h35_44 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_101667029 : prime 5851889 = 101667029 :=
  ranked 1232 101667029 5851889 15274964 (certify 101667029 (by decide +kernel)) (by decide +kernel)
    h35_45 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
