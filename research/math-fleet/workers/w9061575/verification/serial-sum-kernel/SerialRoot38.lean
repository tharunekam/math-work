import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p38 := Packet 134361629

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_0 : p38 0 13 10238838 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_1 : p38 0 16 10983824 := extend 3 744986 h38_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_2 : p38 0 19 11586574 := extend 3 602750 h38_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_3 : p38 0 21 11916126 := extend 2 329552 h38_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_4 : p38 0 23 12220818 := extend 2 304692 h38_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_5 : p38 0 24 12365435 := extend 1 144617 h38_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_6 : p38 0 26 12625420 := extend 2 259985 h38_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_7 : p38 0 28 12853472 := extend 2 228052 h38_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_8 : p38 0 30 13062348 := extend 2 208876 h38_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_9 : p38 0 32 13254388 := extend 2 192040 h38_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_10 : p38 0 34 13430826 := extend 2 176438 h38_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_11 : p38 0 36 13593790 := extend 2 162964 h38_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_12 : p38 0 38 13745866 := extend 2 152076 h38_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_13 : p38 0 40 13888847 := extend 2 142981 h38_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_14 : p38 0 42 14023162 := extend 2 134315 h38_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_15 : p38 0 44 14143749 := extend 2 120587 h38_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_16 : p38 0 46 14259841 := extend 2 116092 h38_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_17 : p38 0 48 14370236 := extend 2 110395 h38_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_18 : p38 0 50 14473382 := extend 2 103146 h38_17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_19 : p38 0 53 14618236 := extend 3 144854 h38_18 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_20 : p38 0 56 14754416 := extend 3 136180 h38_19 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_21 : p38 0 58 14838243 := extend 2 83827 h38_20 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_22 : p38 0 60 14918064 := extend 2 79821 h38_21 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_23 : p38 0 63 15030774 := extend 3 112710 h38_22 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_24 : p38 0 66 15135347 := extend 3 104573 h38_23 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_25 : p38 0 69 15234216 := extend 3 98869 h38_24 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_26 : p38 0 72 15327850 := extend 3 93634 h38_25 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_27 : p38 0 75 15416514 := extend 3 88664 h38_26 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_28 : p38 0 78 15500197 := extend 3 83683 h38_27 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_29 : p38 0 81 15580692 := extend 3 80495 h38_28 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_30 : p38 0 84 15657891 := extend 3 77199 h38_29 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_31 : p38 0 87 15732682 := extend 3 74791 h38_30 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_32 : p38 0 90 15804114 := extend 3 71432 h38_31 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_33 : p38 0 93 15873051 := extend 3 68937 h38_32 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_34 : p38 0 96 15938941 := extend 3 65890 h38_33 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_35 : p38 0 99 16001984 := extend 3 63043 h38_34 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_36 : p38 0 102 16063534 := extend 3 61550 h38_35 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_37 : p38 0 105 16123235 := extend 3 59701 h38_36 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_38 : p38 0 108 16181600 := extend 3 58365 h38_37 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_39 : p38 0 111 16238443 := extend 3 56843 h38_38 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_40 : p38 0 114 16293863 := extend 3 55420 h38_39 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_41 : p38 0 178 17202694 := extend 64 908831 h38_40 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_42 : p38 0 242 17811520 := extend 64 608826 h38_41 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_43 : p38 0 306 18264958 := extend 64 453438 h38_42 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_44 : p38 0 370 18620934 := extend 64 355976 h38_43 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_45 : p38 0 434 18910876 := extend 64 289942 h38_44 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_46 : p38 0 498 19151033 := extend 64 240157 h38_45 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_47 : p38 0 562 19354849 := extend 64 203816 h38_46 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_48 : p38 0 626 19527997 := extend 64 173148 h38_47 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_49 : p38 0 690 19675897 := extend 64 147900 h38_48 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_50 : p38 0 754 19802568 := extend 64 126671 h38_49 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_51 : p38 0 818 19911061 := extend 64 108493 h38_50 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_52 : p38 0 882 20003232 := extend 64 92171 h38_51 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_53 : p38 0 946 20080893 := extend 64 77661 h38_52 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_54 : p38 0 1010 20145479 := extend 64 64586 h38_53 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_55 : p38 0 1074 20198053 := extend 64 52574 h38_54 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_56 : p38 0 1138 20239563 := extend 64 41510 h38_55 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_57 : p38 0 1202 20270941 := extend 64 31378 h38_56 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_58 : p38 0 1266 20292969 := extend 64 22028 h38_57 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_59 : p38 0 1330 20305673 := extend 64 12704 h38_58 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h38_60 : p38 0 1389 20309396 := extend 59 3723 h38_59 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_134361629 : prime 7611296 = 134361629 :=
  ranked 1389 134361629 7611296 20309396 (certify 134361629 (by decide +kernel)) (by decide +kernel)
    h38_60 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
