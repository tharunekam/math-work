import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p43 := Packet 221057231

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_0 : p43 0 13 16845264 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_1 : p43 0 15 17683110 := extend 2 837846 h43_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_2 : p43 0 17 18423287 := extend 2 740177 h43_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_3 : p43 0 19 19061077 := extend 2 637790 h43_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_4 : p43 0 21 19602822 := extend 2 541745 h43_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_5 : p43 0 22 19859278 := extend 1 256456 h43_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_6 : p43 0 23 20103859 := extend 1 244581 h43_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_7 : p43 0 24 20341784 := extend 1 237925 h43_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_8 : p43 0 25 20569245 := extend 1 227461 h43_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_9 : p43 0 26 20769850 := extend 1 200605 h43_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_10 : p43 0 27 20962781 := extend 1 192931 h43_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_11 : p43 0 28 21145799 := extend 1 183018 h43_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_12 : p43 0 29 21324821 := extend 1 179022 h43_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_13 : p43 0 30 21490523 := extend 1 165702 h43_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_14 : p43 0 31 21652831 := extend 1 162308 h43_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_15 : p43 0 32 21807775 := extend 1 154944 h43_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_16 : p43 0 33 21955939 := extend 1 148164 h43_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_17 : p43 0 34 22099543 := extend 1 143604 h43_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_18 : p43 0 35 22237198 := extend 1 137655 h43_17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_19 : p43 0 36 22369312 := extend 1 132114 h43_18 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_20 : p43 0 37 22499128 := extend 1 129816 h43_19 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_21 : p43 0 38 22621259 := extend 1 122131 h43_20 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_22 : p43 0 39 22741367 := extend 1 120108 h43_21 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_23 : p43 0 41 22973318 := extend 2 231951 h43_22 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_24 : p43 0 43 23182315 := extend 2 208997 h43_23 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_25 : p43 0 45 23378727 := extend 2 196412 h43_24 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_26 : p43 0 47 23566351 := extend 2 187624 h43_25 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_27 : p43 0 49 23744367 := extend 2 178016 h43_26 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_28 : p43 0 51 23910857 := extend 2 166490 h43_27 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_29 : p43 0 53 24069485 := extend 2 158628 h43_28 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_30 : p43 0 55 24221448 := extend 2 151963 h43_29 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_31 : p43 0 57 24367236 := extend 2 145788 h43_30 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_32 : p43 0 59 24501682 := extend 2 134446 h43_31 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_33 : p43 0 61 24632413 := extend 2 130731 h43_32 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_34 : p43 0 63 24754572 := extend 2 122159 h43_33 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_35 : p43 0 65 24870854 := extend 2 116282 h43_34 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_36 : p43 0 67 24983673 := extend 2 112819 h43_35 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_37 : p43 0 69 25091371 := extend 2 107698 h43_36 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_38 : p43 0 71 25195212 := extend 2 103841 h43_37 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_39 : p43 0 73 25295193 := extend 2 99981 h43_38 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_40 : p43 0 75 25391628 := extend 2 96435 h43_39 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_41 : p43 0 77 25484076 := extend 2 92448 h43_40 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_42 : p43 0 79 25573452 := extend 2 89376 h43_41 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_43 : p43 0 81 25660569 := extend 2 87117 h43_42 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_44 : p43 0 83 25744976 := extend 2 84407 h43_43 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_45 : p43 0 85 25827385 := extend 2 82409 h43_44 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_46 : p43 0 87 25907546 := extend 2 80161 h43_45 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_47 : p43 0 89 25984861 := extend 2 77315 h43_46 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_48 : p43 0 91 26060122 := extend 2 75261 h43_47 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_49 : p43 0 93 26133180 := extend 2 73058 h43_48 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_50 : p43 0 95 26203771 := extend 2 70591 h43_49 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_51 : p43 0 97 26271776 := extend 2 68005 h43_50 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_52 : p43 0 99 26338065 := extend 2 66289 h43_51 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_53 : p43 0 101 26403392 := extend 2 65327 h43_52 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_54 : p43 0 103 26466996 := extend 2 63604 h43_53 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_55 : p43 0 105 26529618 := extend 2 62622 h43_54 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_56 : p43 0 107 26591272 := extend 2 61654 h43_55 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_57 : p43 0 109 26652202 := extend 2 60930 h43_56 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_58 : p43 0 111 26711540 := extend 2 59338 h43_57 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_59 : p43 0 113 26770110 := extend 2 58570 h43_58 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_60 : p43 0 115 26827788 := extend 2 57678 h43_59 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_61 : p43 0 117 26884587 := extend 2 56799 h43_60 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_62 : p43 0 119 26940366 := extend 2 55779 h43_61 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_63 : p43 0 121 26994937 := extend 2 54571 h43_62 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_64 : p43 0 123 27048229 := extend 2 53292 h43_63 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_65 : p43 0 125 27100429 := extend 2 52200 h43_64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_66 : p43 0 127 27151909 := extend 2 51480 h43_65 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_67 : p43 0 129 27202597 := extend 2 50688 h43_66 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_68 : p43 0 131 27252623 := extend 2 50026 h43_67 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_69 : p43 0 133 27301774 := extend 2 49151 h43_68 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_70 : p43 0 135 27349636 := extend 2 47862 h43_69 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_71 : p43 0 137 27396800 := extend 2 47164 h43_70 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_72 : p43 0 139 27443459 := extend 2 46659 h43_71 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_73 : p43 0 141 27489638 := extend 2 46179 h43_72 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_74 : p43 0 143 27534785 := extend 2 45147 h43_73 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_75 : p43 0 145 27579652 := extend 2 44867 h43_74 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_76 : p43 0 147 27623668 := extend 2 44016 h43_75 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_77 : p43 0 149 27667414 := extend 2 43746 h43_76 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_78 : p43 0 151 27710077 := extend 2 42663 h43_77 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_79 : p43 0 153 27752079 := extend 2 42002 h43_78 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_80 : p43 0 155 27793490 := extend 2 41411 h43_79 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_81 : p43 0 157 27834476 := extend 2 40986 h43_80 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_82 : p43 0 159 27874706 := extend 2 40230 h43_81 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_83 : p43 0 161 27914511 := extend 2 39805 h43_82 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_84 : p43 0 163 27953800 := extend 2 39289 h43_83 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_85 : p43 0 165 27992462 := extend 2 38662 h43_84 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_86 : p43 0 167 28030805 := extend 2 38343 h43_85 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_87 : p43 0 169 28068750 := extend 2 37945 h43_86 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_88 : p43 0 171 28106299 := extend 2 37549 h43_87 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_89 : p43 0 173 28143453 := extend 2 37154 h43_88 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_90 : p43 0 175 28180257 := extend 2 36804 h43_89 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_91 : p43 0 177 28216345 := extend 2 36088 h43_90 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_92 : p43 0 179 28252249 := extend 2 35904 h43_91 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_93 : p43 0 243 29211180 := extend 64 958931 h43_92 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_94 : p43 0 307 29929556 := extend 64 718376 h43_93 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_95 : p43 0 371 30497623 := extend 64 568067 h43_94 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_96 : p43 0 435 30965035 := extend 64 467412 h43_95 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_97 : p43 0 499 31356429 := extend 64 391394 h43_96 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_98 : p43 0 563 31693518 := extend 64 337089 h43_97 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_99 : p43 0 627 31984858 := extend 64 291340 h43_98 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_100 : p43 0 691 32239053 := extend 64 254195 h43_99 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_101 : p43 0 755 32461818 := extend 64 222765 h43_100 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_102 : p43 0 819 32658911 := extend 64 197093 h43_101 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_103 : p43 0 883 32832975 := extend 64 174064 h43_102 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_104 : p43 0 947 32986250 := extend 64 153275 h43_103 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_105 : p43 0 1011 33121533 := extend 64 135283 h43_104 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_106 : p43 0 1075 33240052 := extend 64 118519 h43_105 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_107 : p43 0 1139 33344136 := extend 64 104084 h43_106 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_108 : p43 0 1203 33434725 := extend 64 90589 h43_107 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_109 : p43 0 1267 33512626 := extend 64 77901 h43_108 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_110 : p43 0 1331 33578299 := extend 64 65673 h43_109 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_111 : p43 0 1395 33632370 := extend 64 54071 h43_110 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_112 : p43 0 1459 33676157 := extend 64 43787 h43_111 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_113 : p43 0 1523 33710167 := extend 64 34010 h43_112 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_114 : p43 0 1587 33734943 := extend 64 24776 h43_113 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_115 : p43 0 1651 33750889 := extend 64 15946 h43_114 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_116 : p43 0 1715 33757734 := extend 64 6845 h43_115 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h43_117 : p43 0 1736 33758186 := extend 21 452 h43_116 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_221057231 : prime 12177525 = 221057231 :=
  ranked 1736 221057231 12177525 33758186 (certify 221057231 (by decide +kernel)) (by decide +kernel)
    h43_117 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
