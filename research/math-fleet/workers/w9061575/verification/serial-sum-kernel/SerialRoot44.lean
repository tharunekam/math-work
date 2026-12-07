import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p44 := Packet 224620271

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_0 : p44 0 13 17116783 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_1 : p44 0 15 17968134 := extend 2 851351 h44_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_2 : p44 0 17 18720243 := extend 2 752109 h44_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_3 : p44 0 19 19368288 := extend 2 648045 h44_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_4 : p44 0 21 19918738 := extend 2 550450 h44_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_5 : p44 0 22 20179333 := extend 1 260595 h44_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_6 : p44 0 23 20427849 := extend 1 248516 h44_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_7 : p44 0 24 20669603 := extend 1 241754 h44_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_8 : p44 0 25 20900714 := extend 1 231111 h44_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_9 : p44 0 26 21104557 := extend 1 203843 h44_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_10 : p44 0 27 21300606 := extend 1 196049 h44_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_11 : p44 0 28 21486582 := extend 1 185976 h44_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_12 : p44 0 29 21668485 := extend 1 181903 h44_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_13 : p44 0 30 21836871 := extend 1 168386 h44_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_14 : p44 0 31 22001817 := extend 1 164946 h44_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_15 : p44 0 32 22159261 := extend 1 157444 h44_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_16 : p44 0 33 22309842 := extend 1 150581 h44_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_17 : p44 0 34 22455779 := extend 1 145937 h44_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_18 : p44 0 35 22595670 := extend 1 139891 h44_17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_19 : p44 0 36 22729941 := extend 1 134271 h44_18 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_20 : p44 0 37 22861852 := extend 1 131911 h44_19 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_21 : p44 0 38 22985990 := extend 1 124138 h44_20 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_22 : p44 0 39 23108072 := extend 1 122082 h44_21 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_23 : p44 0 40 23226896 := extend 1 118824 h44_22 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_24 : p44 0 42 23453291 := extend 2 226395 h44_23 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_25 : p44 0 44 23656725 := extend 2 203434 h44_24 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_26 : p44 0 46 23852649 := extend 2 195924 h44_25 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_27 : p44 0 48 24039098 := extend 2 186449 h44_26 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_28 : p44 0 50 24213259 := extend 2 174161 h44_27 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_29 : p44 0 52 24377785 := extend 2 164526 h44_28 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_30 : p44 0 54 24535895 := extend 2 158110 h44_29 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_31 : p44 0 56 24687970 := extend 2 152075 h44_30 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_32 : p44 0 58 24829520 := extend 2 141550 h44_31 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_33 : p44 0 60 24964273 := extend 2 134753 h44_32 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_34 : p44 0 62 25092912 := extend 2 128639 h44_33 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_35 : p44 0 64 25213662 := extend 2 120750 h44_34 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_36 : p44 0 66 25330376 := extend 2 116714 h44_35 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_37 : p44 0 68 25442413 := extend 2 112037 h44_36 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_38 : p44 0 70 25549734 := extend 2 107321 h44_37 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_39 : p44 0 72 25653555 := extend 2 103821 h44_38 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_40 : p44 0 74 25753312 := extend 2 99757 h44_39 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_41 : p44 0 76 25848894 := extend 2 95582 h44_40 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_42 : p44 0 78 25941278 := extend 2 92384 h44_41 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_43 : p44 0 80 26031056 := extend 2 89778 h44_42 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_44 : p44 0 82 26118385 := extend 2 87329 h44_43 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_45 : p44 0 84 26202824 := extend 2 84439 h44_44 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_46 : p44 0 86 26285828 := extend 2 83004 h44_45 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_47 : p44 0 88 26365442 := extend 2 79614 h44_46 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_48 : p44 0 90 26442919 := extend 2 77477 h44_47 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_49 : p44 0 92 26518524 := extend 2 75605 h44_48 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_50 : p44 0 94 26591618 := extend 2 73094 h44_49 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_51 : p44 0 96 26661698 := extend 2 70080 h44_50 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_52 : p44 0 98 26729752 := extend 2 68054 h44_51 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_53 : p44 0 100 26796589 := extend 2 66837 h44_52 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_54 : p44 0 102 26862002 := extend 2 65413 h44_53 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_55 : p44 0 104 26925932 := extend 2 63930 h44_54 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_56 : p44 0 106 26989053 := extend 2 63121 h44_55 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_57 : p44 0 108 27051155 := extend 2 62102 h44_56 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_58 : p44 0 110 27112355 := extend 2 61200 h44_57 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_59 : p44 0 112 27172046 := extend 2 59691 h44_58 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_60 : p44 0 114 27231064 := extend 2 59018 h44_59 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_61 : p44 0 116 27289249 := extend 2 58185 h44_60 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_62 : p44 0 118 27346258 := extend 2 57009 h44_61 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_63 : p44 0 120 27402341 := extend 2 56083 h44_62 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_64 : p44 0 122 27457079 := extend 2 54738 h44_63 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_65 : p44 0 124 27510531 := extend 2 53452 h44_64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_66 : p44 0 126 27563117 := extend 2 52586 h44_65 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_67 : p44 0 128 27614967 := extend 2 51850 h44_66 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_68 : p44 0 130 27666078 := extend 2 51111 h44_67 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_69 : p44 0 132 27716475 := extend 2 50397 h44_68 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_70 : p44 0 134 27765660 := extend 2 49185 h44_69 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_71 : p44 0 136 27813839 := extend 2 48179 h44_70 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_72 : p44 0 138 27861365 := extend 2 47526 h44_71 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_73 : p44 0 140 27908577 := extend 2 47212 h44_72 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_74 : p44 0 142 27954847 := extend 2 46270 h44_73 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_75 : p44 0 144 28000497 := extend 2 45650 h44_74 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_76 : p44 0 146 28045593 := extend 2 45096 h44_75 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_77 : p44 0 148 28090115 := extend 2 44522 h44_76 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_78 : p44 0 150 28133950 := extend 2 43835 h44_77 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_79 : p44 0 152 28176980 := extend 2 43030 h44_78 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_80 : p44 0 154 28219235 := extend 2 42255 h44_79 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_81 : p44 0 156 28261034 := extend 2 41799 h44_80 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_82 : p44 0 158 28302216 := extend 2 41182 h44_81 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_83 : p44 0 160 28342865 := extend 2 40649 h44_82 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_84 : p44 0 162 28382993 := extend 2 40128 h44_83 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_85 : p44 0 164 28422531 := extend 2 39538 h44_84 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_86 : p44 0 166 28461602 := extend 2 39071 h44_85 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_87 : p44 0 168 28500314 := extend 2 38712 h44_86 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_88 : p44 0 170 28538675 := extend 2 38361 h44_87 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_89 : p44 0 172 28576569 := extend 2 37894 h44_88 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_90 : p44 0 174 28614086 := extend 2 37517 h44_89 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_91 : p44 0 176 28651070 := extend 2 36984 h44_90 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_92 : p44 0 178 28687590 := extend 2 36520 h44_91 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_93 : p44 0 180 28723863 := extend 2 36273 h44_92 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_94 : p44 0 182 28759748 := extend 2 35885 h44_93 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_95 : p44 0 246 29717600 := extend 64 957852 h44_94 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_96 : p44 0 310 30437838 := extend 64 720238 h44_95 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_97 : p44 0 374 31008737 := extend 64 570899 h44_96 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_98 : p44 0 438 31479442 := extend 64 470705 h44_97 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_99 : p44 0 502 31873873 := extend 64 394431 h44_98 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_100 : p44 0 566 32214021 := extend 64 340148 h44_99 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_101 : p44 0 630 32508195 := extend 64 294174 h44_100 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_102 : p44 0 694 32764985 := extend 64 256790 h44_101 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_103 : p44 0 758 32990348 := extend 64 225363 h44_102 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_104 : p44 0 822 33189813 := extend 64 199465 h44_103 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_105 : p44 0 886 33366208 := extend 64 176395 h44_104 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_106 : p44 0 950 33521492 := extend 64 155284 h44_105 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_107 : p44 0 1014 33658840 := extend 64 137348 h44_106 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_108 : p44 0 1078 33779246 := extend 64 120406 h44_107 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_109 : p44 0 1142 33885071 := extend 64 105825 h44_108 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_110 : p44 0 1206 33977532 := extend 64 92461 h44_109 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_111 : p44 0 1270 34057187 := extend 64 79655 h44_110 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_112 : p44 0 1334 34124393 := extend 64 67206 h44_111 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_113 : p44 0 1398 34180031 := extend 64 55638 h44_112 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_114 : p44 0 1462 34225142 := extend 64 45111 h44_113 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_115 : p44 0 1526 34260618 := extend 64 35476 h44_114 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_116 : p44 0 1590 34286684 := extend 64 26066 h44_115 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_117 : p44 0 1654 34303831 := extend 64 17147 h44_116 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_118 : p44 0 1718 34312022 := extend 64 8191 h44_117 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h44_119 : p44 0 1749 34312947 := extend 31 925 h44_118 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_224620271 : prime 12363148 = 224620271 :=
  ranked 1749 224620271 12363148 34312947 (certify 224620271 (by decide +kernel)) (by decide +kernel)
    h44_119 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
