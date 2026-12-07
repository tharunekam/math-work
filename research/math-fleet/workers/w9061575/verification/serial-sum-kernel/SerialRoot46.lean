import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private abbrev p46 := Packet 258678281

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_0 : p46 0 13 19712113 := tested (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_1 : p46 0 15 20692440 := extend 2 980327 h46_0 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_2 : p46 0 17 21558439 := extend 2 865999 h46_1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_3 : p46 0 19 22304564 := extend 2 746125 h46_2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_4 : p46 0 20 22629405 := extend 1 324841 h46_3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_5 : p46 0 21 22938309 := extend 1 308904 h46_4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_6 : p46 0 22 23238328 := extend 1 300019 h46_5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_7 : p46 0 23 23524444 := extend 1 286116 h46_6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_8 : p46 0 24 23802775 := extend 1 278331 h46_7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_9 : p46 0 25 24068901 := extend 1 266126 h46_8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_10 : p46 0 26 24303673 := extend 1 234772 h46_9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_11 : p46 0 27 24529474 := extend 1 225801 h46_10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_12 : p46 0 28 24743737 := extend 1 214263 h46_11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_13 : p46 0 29 24953326 := extend 1 209589 h46_12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_14 : p46 0 30 25147336 := extend 1 194010 h46_13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_15 : p46 0 31 25337422 := extend 1 190086 h46_14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_16 : p46 0 32 25518915 := extend 1 181493 h46_15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_17 : p46 0 33 25692492 := extend 1 173577 h46_16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_18 : p46 0 34 25860741 := extend 1 168249 h46_17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_19 : p46 0 35 26022037 := extend 1 161296 h46_18 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_20 : p46 0 36 26176861 := extend 1 154824 h46_19 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_21 : p46 0 37 26328989 := extend 1 152128 h46_20 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_22 : p46 0 38 26472177 := extend 1 143188 h46_21 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_23 : p46 0 39 26613013 := extend 1 140836 h46_22 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_24 : p46 0 40 26750117 := extend 1 137104 h46_23 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_25 : p46 0 41 26885021 := extend 1 134904 h46_24 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_26 : p46 0 42 27011397 := extend 1 126376 h46_25 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_27 : p46 0 43 27130185 := extend 1 118788 h46_26 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_28 : p46 0 44 27246215 := extend 1 116030 h46_27 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_29 : p46 0 45 27360600 := extend 1 114385 h46_28 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_30 : p46 0 46 27472391 := extend 1 111791 h46_29 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_31 : p46 0 47 27580734 := extend 1 108343 h46_30 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_32 : p46 0 49 27789624 := extend 2 208890 h46_31 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_33 : p46 0 51 27985009 := extend 2 195385 h46_32 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_34 : p46 0 53 28171182 := extend 2 186173 h46_33 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_35 : p46 0 55 28349573 := extend 2 178391 h46_34 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_36 : p46 0 57 28520753 := extend 2 171180 h46_35 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_37 : p46 0 59 28678610 := extend 2 157857 h46_36 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_38 : p46 0 61 28832112 := extend 2 153502 h46_37 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_39 : p46 0 63 28975514 := extend 2 143402 h46_38 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_40 : p46 0 65 29111979 := extend 2 136465 h46_39 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_41 : p46 0 67 29244349 := extend 2 132370 h46_40 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_42 : p46 0 69 29370702 := extend 2 126353 h46_41 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_43 : p46 0 71 29492517 := extend 2 121815 h46_42 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_44 : p46 0 73 29609764 := extend 2 117247 h46_43 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_45 : p46 0 75 29722785 := extend 2 113021 h46_44 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_46 : p46 0 77 29831110 := extend 2 108325 h46_45 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_47 : p46 0 79 29935796 := extend 2 104686 h46_46 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_48 : p46 0 81 30037799 := extend 2 102003 h46_47 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_49 : p46 0 83 30136561 := extend 2 98762 h46_48 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_50 : p46 0 85 30232939 := extend 2 96378 h46_49 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_51 : p46 0 87 30326676 := extend 2 93737 h46_50 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_52 : p46 0 89 30416997 := extend 2 90321 h46_51 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_53 : p46 0 91 30504811 := extend 2 87814 h46_52 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_54 : p46 0 93 30589987 := extend 2 85176 h46_53 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_55 : p46 0 95 30672238 := extend 2 82251 h46_54 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_56 : p46 0 97 30751331 := extend 2 79093 h46_55 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_57 : p46 0 99 30828369 := extend 2 77038 h46_56 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_58 : p46 0 101 30904245 := extend 2 75876 h46_57 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_59 : p46 0 103 30978049 := extend 2 73804 h46_58 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_60 : p46 0 105 31050549 := extend 2 72500 h46_59 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_61 : p46 0 107 31121853 := extend 2 71304 h46_60 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_62 : p46 0 109 31192238 := extend 2 70385 h46_61 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_63 : p46 0 111 31260741 := extend 2 68503 h46_62 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_64 : p46 0 113 31328380 := extend 2 67639 h46_63 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_65 : p46 0 115 31394979 := extend 2 66599 h46_64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_66 : p46 0 117 31460551 := extend 2 65572 h46_65 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_67 : p46 0 119 31524960 := extend 2 64409 h46_66 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_68 : p46 0 121 31588022 := extend 2 63062 h46_67 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_69 : p46 0 123 31649646 := extend 2 61624 h46_68 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_70 : p46 0 125 31710039 := extend 2 60393 h46_69 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_71 : p46 0 127 31769588 := extend 2 59549 h46_70 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_72 : p46 0 129 31828184 := extend 2 58596 h46_71 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_73 : p46 0 131 31885999 := extend 2 57815 h46_72 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_74 : p46 0 133 31942796 := extend 2 56797 h46_73 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_75 : p46 0 135 31998077 := extend 2 55281 h46_74 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_76 : p46 0 137 32052521 := extend 2 54444 h46_75 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_77 : p46 0 139 32106401 := extend 2 53880 h46_76 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_78 : p46 0 141 32159735 := extend 2 53334 h46_77 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_79 : p46 0 143 32211849 := extend 2 52114 h46_78 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_80 : p46 0 145 32263624 := extend 2 51775 h46_79 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_81 : p46 0 147 32314441 := extend 2 50817 h46_80 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_82 : p46 0 149 32364954 := extend 2 50513 h46_81 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_83 : p46 0 151 32414257 := extend 2 49303 h46_82 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_84 : p46 0 153 32462811 := extend 2 48554 h46_83 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_85 : p46 0 155 32510655 := extend 2 47844 h46_84 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_86 : p46 0 157 32557997 := extend 2 47342 h46_85 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_87 : p46 0 159 32604456 := extend 2 46459 h46_86 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_88 : p46 0 161 32650415 := extend 2 45959 h46_87 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_89 : p46 0 163 32695795 := extend 2 45380 h46_88 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_90 : p46 0 165 32740484 := extend 2 44689 h46_89 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_91 : p46 0 167 32784793 := extend 2 44309 h46_90 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_92 : p46 0 169 32828628 := extend 2 43835 h46_91 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_93 : p46 0 171 32872000 := extend 2 43372 h46_92 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_94 : p46 0 173 32914900 := extend 2 42900 h46_93 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_95 : p46 0 175 32957429 := extend 2 42529 h46_94 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_96 : p46 0 177 32999114 := extend 2 41685 h46_95 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_97 : p46 0 179 33040597 := extend 2 41483 h46_96 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_98 : p46 0 181 33081711 := extend 2 41114 h46_97 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_99 : p46 0 183 33122377 := extend 2 40666 h46_98 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_100 : p46 0 185 33162356 := extend 2 39979 h46_99 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_101 : p46 0 187 33201760 := extend 2 39404 h46_100 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_102 : p46 0 189 33240598 := extend 2 38838 h46_101 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_103 : p46 0 191 33278999 := extend 2 38401 h46_102 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_104 : p46 0 193 33316916 := extend 2 37917 h46_103 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_105 : p46 0 195 33354469 := extend 2 37553 h46_104 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_106 : p46 0 197 33391740 := extend 2 37271 h46_105 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_107 : p46 0 199 33428617 := extend 2 36877 h46_106 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_108 : p46 0 201 33464821 := extend 2 36204 h46_107 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_109 : p46 0 203 33500686 := extend 2 35865 h46_108 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_110 : p46 0 212 33659220 := extend 9 158534 h46_109 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_111 : p46 0 276 34605456 := extend 64 946236 h46_110 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_112 : p46 0 340 35336217 := extend 64 730761 h46_111 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_113 : p46 0 404 35929807 := extend 64 593590 h46_112 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_114 : p46 0 468 36424813 := extend 64 495006 h46_113 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_115 : p46 0 532 36846232 := extend 64 421419 h46_114 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_116 : p46 0 596 37211908 := extend 64 365676 h46_115 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_117 : p46 0 660 37530179 := extend 64 318271 h46_116 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_118 : p46 0 724 37809977 := extend 64 279798 h46_117 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_119 : p46 0 788 38058385 := extend 64 248408 h46_118 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_120 : p46 0 852 38279011 := extend 64 220626 h46_119 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_121 : p46 0 916 38475517 := extend 64 196506 h46_120 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_122 : p46 0 980 38650257 := extend 64 174740 h46_121 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_123 : p46 0 1044 38805309 := extend 64 155052 h46_122 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_124 : p46 0 1108 38943006 := extend 64 137697 h46_123 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_125 : p46 0 1172 39065271 := extend 64 122265 h46_124 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_126 : p46 0 1236 39173422 := extend 64 108151 h46_125 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_127 : p46 0 1300 39268120 := extend 64 94698 h46_126 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_128 : p46 0 1364 39349953 := extend 64 81833 h46_127 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_129 : p46 0 1428 39419431 := extend 64 69478 h46_128 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_130 : p46 0 1492 39477604 := extend 64 58173 h46_129 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_131 : p46 0 1556 39525711 := extend 64 48107 h46_130 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_132 : p46 0 1620 39563643 := extend 64 37932 h46_131 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_133 : p46 0 1684 39592408 := extend 64 28765 h46_132 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_134 : p46 0 1748 39611761 := extend 64 19353 h46_133 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_135 : p46 0 1812 39622553 := extend 64 10792 h46_134 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem h46_136 : p46 0 1866 39625473 := extend 54 2920 h46_135 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem ranked_258678281 : prime 14127728 = 258678281 :=
  ranked 1866 258678281 14127728 39625473 (certify 258678281 (by decide +kernel)) (by decide +kernel)
    h46_136 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
