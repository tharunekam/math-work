import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p45 := Packet 227803907

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_0 : p45 0 13 17359381 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_1 : p45 0 15 18222773 := extend 2 863392 h45_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_2 : p45 0 17 18985527 := extend 2 762754 h45_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_3 : p45 0 19 19642746 := extend 2 657219 h45_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_4 : p45 0 21 20200972 := extend 2 558226 h45_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_5 : p45 0 22 20465246 := extend 1 264274 h45_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_6 : p45 0 23 20717274 := extend 1 252028 h45_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_7 : p45 0 24 20962446 := extend 1 245172 h45_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_8 : p45 0 25 21196842 := extend 1 234396 h45_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_9 : p45 0 26 21403566 := extend 1 206724 h45_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_10 : p45 0 27 21602390 := extend 1 198824 h45_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_11 : p45 0 28 21791013 := extend 1 188623 h45_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_12 : p45 0 29 21975515 := extend 1 184502 h45_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_13 : p45 0 30 22146307 := extend 1 170792 h45_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_14 : p45 0 31 22313612 := extend 1 167305 h45_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_15 : p45 0 32 22473318 := extend 1 159706 h45_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_16 : p45 0 33 22626042 := extend 1 152724 h45_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_17 : p45 0 34 22774059 := extend 1 148017 h45_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_18 : p45 0 35 22915945 := extend 1 141886 h45_17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_19 : p45 0 36 23052149 := extend 1 136204 h45_18 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_20 : p45 0 37 23185956 := extend 1 133807 h45_19 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_21 : p45 0 38 23311893 := extend 1 125937 h45_20 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_22 : p45 0 39 23435745 := extend 1 123852 h45_21 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_23 : p45 0 40 23556273 := extend 1 120528 h45_22 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_24 : p45 0 41 23674855 := extend 1 118582 h45_23 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_25 : p45 0 43 23890340 := extend 2 215485 h45_24 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_26 : p45 0 45 24092804 := extend 2 202464 h45_25 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_27 : p45 0 47 24286245 := extend 2 193441 h45_26 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_28 : p45 0 49 24469801 := extend 2 183556 h45_27 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_29 : p45 0 51 24641470 := extend 2 171669 h45_28 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_30 : p45 0 53 24805041 := extend 2 163571 h45_29 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_31 : p45 0 55 24961746 := extend 2 156705 h45_30 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_32 : p45 0 57 25112077 := extend 2 150331 h45_31 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_33 : p45 0 59 25250733 := extend 2 138656 h45_32 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_34 : p45 0 61 25385555 := extend 2 134822 h45_33 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_35 : p45 0 63 25511524 := extend 2 125969 h45_34 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_36 : p45 0 65 25631389 := extend 2 119865 h45_35 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_37 : p45 0 67 25747677 := extend 2 116288 h45_36 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_38 : p45 0 69 25858738 := extend 2 111061 h45_37 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_39 : p45 0 71 25965797 := extend 2 107059 h45_38 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_40 : p45 0 73 26068882 := extend 2 103085 h45_39 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_41 : p45 0 75 26168263 := extend 2 99381 h45_40 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_42 : p45 0 77 26263536 := extend 2 95273 h45_41 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_43 : p45 0 79 26355670 := extend 2 92134 h45_42 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_44 : p45 0 81 26445459 := extend 2 89789 h45_43 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_45 : p45 0 83 26532451 := extend 2 86992 h45_44 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_46 : p45 0 85 26617351 := extend 2 84900 h45_45 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_47 : p45 0 87 26699947 := extend 2 82596 h45_46 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_48 : p45 0 89 26779534 := extend 2 79587 h45_47 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_49 : p45 0 91 26857024 := extend 2 77490 h45_48 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_50 : p45 0 93 26932262 := extend 2 75238 h45_49 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_51 : p45 0 95 27004972 := extend 2 72710 h45_50 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_52 : p45 0 97 27074946 := extend 2 69974 h45_51 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_53 : p45 0 99 27143173 := extend 2 68227 h45_52 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_54 : p45 0 101 27210412 := extend 2 67239 h45_53 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_55 : p45 0 103 27275823 := extend 2 65411 h45_54 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_56 : p45 0 105 27340183 := extend 2 64360 h45_55 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_57 : p45 0 107 27403543 := extend 2 63360 h45_56 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_58 : p45 0 109 27466174 := extend 2 62631 h45_57 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_59 : p45 0 111 27527182 := extend 2 61008 h45_58 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_60 : p45 0 113 27587407 := extend 2 60225 h45_59 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_61 : p45 0 115 27646686 := extend 2 59279 h45_60 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_62 : p45 0 117 27705077 := extend 2 58391 h45_61 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_63 : p45 0 119 27762427 := extend 2 57350 h45_62 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_64 : p45 0 121 27818559 := extend 2 56132 h45_63 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_65 : p45 0 123 27873361 := extend 2 54802 h45_64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_66 : p45 0 125 27927031 := extend 2 53670 h45_65 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_67 : p45 0 127 27979974 := extend 2 52943 h45_66 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_68 : p45 0 129 28032050 := extend 2 52076 h45_67 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_69 : p45 0 131 28083435 := extend 2 51385 h45_68 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_70 : p45 0 133 28133935 := extend 2 50500 h45_69 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_71 : p45 0 135 28183133 := extend 2 49198 h45_70 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_72 : p45 0 137 28231597 := extend 2 48464 h45_71 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_73 : p45 0 139 28279575 := extend 2 47978 h45_72 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_74 : p45 0 141 28327074 := extend 2 47499 h45_73 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_75 : p45 0 143 28373476 := extend 2 46402 h45_74 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_76 : p45 0 145 28419576 := extend 2 46100 h45_75 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_77 : p45 0 147 28464820 := extend 2 45244 h45_76 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_78 : p45 0 149 28509776 := extend 2 44956 h45_77 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_79 : p45 0 151 28553651 := extend 2 43875 h45_78 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_80 : p45 0 153 28596855 := extend 2 43204 h45_79 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_81 : p45 0 155 28639413 := extend 2 42558 h45_80 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_82 : p45 0 157 28681504 := extend 2 42091 h45_81 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_83 : p45 0 159 28722855 := extend 2 41351 h45_82 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_84 : p45 0 161 28763793 := extend 2 40938 h45_83 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_85 : p45 0 163 28804191 := extend 2 40398 h45_84 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_86 : p45 0 165 28843950 := extend 2 39759 h45_85 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_87 : p45 0 167 28883387 := extend 2 39437 h45_86 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_88 : p45 0 169 28922394 := extend 2 39007 h45_87 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_89 : p45 0 171 28960968 := extend 2 38574 h45_88 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_90 : p45 0 173 28999146 := extend 2 38178 h45_89 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_91 : p45 0 175 29036999 := extend 2 37853 h45_90 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_92 : p45 0 177 29074113 := extend 2 37114 h45_91 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_93 : p45 0 179 29111028 := extend 2 36915 h45_92 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_94 : p45 0 181 29147590 := extend 2 36562 h45_93 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_95 : p45 0 183 29183728 := extend 2 36138 h45_94 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_96 : p45 0 247 30149034 := extend 64 965306 h45_95 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_97 : p45 0 311 30875912 := extend 64 726878 h45_96 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_98 : p45 0 375 31452468 := extend 64 576556 h45_97 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_99 : p45 0 439 31928197 := extend 64 475729 h45_98 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_100 : p45 0 503 32327045 := extend 64 398848 h45_99 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_101 : p45 0 567 32671179 := extend 64 344134 h45_100 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_102 : p45 0 631 32968936 := extend 64 297757 h45_101 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_103 : p45 0 695 33228889 := extend 64 259953 h45_102 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_104 : p45 0 759 33457368 := extend 64 228479 h45_103 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_105 : p45 0 823 33659616 := extend 64 202248 h45_104 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_106 : p45 0 887 33838630 := extend 64 179014 h45_105 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_107 : p45 0 951 33996346 := extend 64 157716 h45_106 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_108 : p45 0 1015 34135952 := extend 64 139606 h45_107 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_109 : p45 0 1079 34258466 := extend 64 122514 h45_108 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_110 : p45 0 1143 34366208 := extend 64 107742 h45_109 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_111 : p45 0 1207 34460655 := extend 64 94447 h45_110 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_112 : p45 0 1271 34542147 := extend 64 81492 h45_111 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_113 : p45 0 1335 34611078 := extend 64 68931 h45_112 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_114 : p45 0 1399 34668434 := extend 64 57356 h45_113 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_115 : p45 0 1463 34714919 := extend 64 46485 h45_114 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_116 : p45 0 1527 34751969 := extend 64 37050 h45_115 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_117 : p45 0 1591 34779487 := extend 64 27518 h45_116 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_118 : p45 0 1655 34797918 := extend 64 18431 h45_117 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_119 : p45 0 1719 34807502 := extend 64 9584 h45_118 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h45_120 : p45 0 1758 34809204 := extend 39 1702 h45_119 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_227803907 : prime 12528435 = 227803907 :=
  ranked 1758 227803907 12528435 34809204 (certify 227803907 (by decide +kernel)) (by decide +kernel)
    h45_120 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
