import Case9Part000
import Case9Part001
import Case9Part002
import Case9Part003
import Case9Part004
import Case9Part005
import Case9Part006
import Case9Part007
import Case9Part008
import Case9Part009
import Case9Part010
import Case9Part011
import Case9Part012
import Case9Part013
import Case9Part014
import Case9Part015
import Case9Part016
import Case9Part017
import Case9Part018
import Case9Part019
import Case9Part020
import Case9Part021
import Case9Part022
import Case9Part023
import Case9Part024
import Case9Part025
import Case9Part026
import Case9Part027
import Case9Part028
import Case9Part029
import Case9Part030
import Case9Part031

namespace Fleet687.Component.Case9
open Fleet687.Component
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem bounded262 : Bounded primes 9 3454 domain262 := by
  exact bounded_residues (p := 19) (by decide +kernel) (Fin.cases bounded263 (Fin.cases bounded264 (Fin.cases bounded265 (Fin.cases bounded266 (Fin.cases bounded267 (Fin.cases bounded268 (Fin.cases bounded269 (Fin.cases bounded270 (Fin.cases bounded271 (Fin.cases bounded272 (Fin.cases bounded273 (Fin.cases bounded274 (Fin.cases bounded275 (Fin.cases bounded276 (Fin.cases bounded277 (Fin.cases bounded278 (Fin.cases bounded279 (Fin.cases bounded280 (Fin.cases bounded281 (fun impossible => Fin.elim0 impossible))))))))))))))))))))

private theorem bounded260 : Bounded primes 9 3454 domain260 := by
  apply bounded_cut (cut := 13592)
  · have checked : domain260.all (fun n => decide (n ≤ 13592 ∨ 13592+9 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded261
  · exact bounded262

private theorem bounded237 : Bounded primes 9 3454 domain237 := by
  exact bounded_residues (p := 19) (by decide +kernel) (Fin.cases bounded238 (Fin.cases bounded239 (Fin.cases bounded240 (Fin.cases bounded241 (Fin.cases bounded242 (Fin.cases bounded243 (Fin.cases bounded244 (Fin.cases bounded245 (Fin.cases bounded246 (Fin.cases bounded247 (Fin.cases bounded248 (Fin.cases bounded249 (Fin.cases bounded250 (Fin.cases bounded251 (Fin.cases bounded252 (Fin.cases bounded253 (Fin.cases bounded254 (Fin.cases bounded255 (Fin.cases bounded256 (fun impossible => Fin.elim0 impossible))))))))))))))))))))

private theorem bounded236 : Bounded primes 9 3454 domain236 := by
  apply bounded_cut (cut := 16427)
  · have checked : domain236.all (fun n => decide (n ≤ 16427 ∨ 16427+9 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded237
  · exact bounded257

private theorem bounded193 : Bounded primes 9 3454 domain193 := by
  exact bounded_residues (p := 23) (by decide +kernel) (Fin.cases bounded194 (Fin.cases bounded195 (Fin.cases bounded196 (Fin.cases bounded197 (Fin.cases bounded198 (Fin.cases bounded199 (Fin.cases bounded200 (Fin.cases bounded201 (Fin.cases bounded202 (Fin.cases bounded203 (Fin.cases bounded204 (Fin.cases bounded205 (Fin.cases bounded206 (Fin.cases bounded207 (Fin.cases bounded208 (Fin.cases bounded209 (Fin.cases bounded210 (Fin.cases bounded211 (Fin.cases bounded212 (Fin.cases bounded213 (Fin.cases bounded214 (Fin.cases bounded215 (Fin.cases bounded216 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))

private theorem bounded192 : Bounded primes 9 3454 domain192 := by
  apply bounded_cut (cut := 17327)
  · have checked : domain192.all (fun n => decide (n ≤ 17327 ∨ 17327+9 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded193
  · exact bounded217

private theorem bounded190 : Bounded primes 9 3454 domain190 := by
  apply bounded_cut (cut := 12692)
  · have checked : domain190.all (fun n => decide (n ≤ 12692 ∨ 12692+9 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded191
  · exact bounded192

private theorem bounded184 : Bounded primes 9 3454 domain184 := by
  exact bounded_residues (p := 19) (by decide +kernel) (Fin.cases bounded185 (Fin.cases bounded186 (Fin.cases bounded187 (Fin.cases bounded188 (Fin.cases bounded189 (Fin.cases bounded190 (Fin.cases bounded218 (Fin.cases bounded219 (Fin.cases bounded220 (Fin.cases bounded221 (Fin.cases bounded222 (Fin.cases bounded223 (Fin.cases bounded224 (Fin.cases bounded225 (Fin.cases bounded226 (Fin.cases bounded227 (Fin.cases bounded228 (Fin.cases bounded229 (Fin.cases bounded230 (fun impossible => Fin.elim0 impossible))))))))))))))))))))

private theorem bounded145 : Bounded primes 9 3454 domain145 := by
  exact bounded_residues (p := 23) (by decide +kernel) (Fin.cases bounded146 (Fin.cases bounded147 (Fin.cases bounded148 (Fin.cases bounded149 (Fin.cases bounded150 (Fin.cases bounded151 (Fin.cases bounded152 (Fin.cases bounded153 (Fin.cases bounded154 (Fin.cases bounded155 (Fin.cases bounded156 (Fin.cases bounded157 (Fin.cases bounded158 (Fin.cases bounded159 (Fin.cases bounded160 (Fin.cases bounded161 (Fin.cases bounded162 (Fin.cases bounded163 (Fin.cases bounded164 (Fin.cases bounded165 (Fin.cases bounded166 (Fin.cases bounded167 (Fin.cases bounded168 (fun impossible => Fin.elim0 impossible))))))))))))))))))))))))

private theorem bounded144 : Bounded primes 9 3454 domain144 := by
  apply bounded_cut (cut := 17327)
  · have checked : domain144.all (fun n => decide (n ≤ 17327 ∨ 17327+9 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded145
  · exact bounded169

private theorem bounded142 : Bounded primes 9 3454 domain142 := by
  apply bounded_cut (cut := 12692)
  · have checked : domain142.all (fun n => decide (n ≤ 12692 ∨ 12692+9 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded143
  · exact bounded144

private theorem bounded136 : Bounded primes 9 3454 domain136 := by
  exact bounded_residues (p := 19) (by decide +kernel) (Fin.cases bounded137 (Fin.cases bounded138 (Fin.cases bounded139 (Fin.cases bounded140 (Fin.cases bounded141 (Fin.cases bounded142 (Fin.cases bounded170 (Fin.cases bounded171 (Fin.cases bounded172 (Fin.cases bounded173 (Fin.cases bounded174 (Fin.cases bounded175 (Fin.cases bounded176 (Fin.cases bounded177 (Fin.cases bounded178 (Fin.cases bounded179 (Fin.cases bounded180 (Fin.cases bounded181 (Fin.cases bounded182 (fun impossible => Fin.elim0 impossible))))))))))))))))))))

private theorem bounded132 : Bounded primes 9 3454 domain132 := by
  exact bounded_residues (p := 17) (by decide +kernel) (Fin.cases bounded133 (Fin.cases bounded134 (Fin.cases bounded135 (Fin.cases bounded136 (Fin.cases bounded183 (Fin.cases bounded184 (Fin.cases bounded231 (Fin.cases bounded232 (Fin.cases bounded233 (Fin.cases bounded234 (Fin.cases bounded235 (Fin.cases bounded236 (Fin.cases bounded258 (Fin.cases bounded259 (Fin.cases bounded260 (Fin.cases bounded282 (Fin.cases bounded283 (fun impossible => Fin.elim0 impossible))))))))))))))))))

private theorem bounded128 : Bounded primes 9 3454 domain128 := by
  apply bounded_cut (cut := 8237)
  · have checked : domain128.all (fun n => decide (n ≤ 8237 ∨ 8237+9 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded129
  · exact bounded130

private theorem bounded106 : Bounded primes 9 3454 domain106 := by
  exact bounded_residues (p := 19) (by decide +kernel) (Fin.cases bounded107 (Fin.cases bounded108 (Fin.cases bounded109 (Fin.cases bounded110 (Fin.cases bounded111 (Fin.cases bounded112 (Fin.cases bounded113 (Fin.cases bounded114 (Fin.cases bounded115 (Fin.cases bounded116 (Fin.cases bounded117 (Fin.cases bounded118 (Fin.cases bounded119 (Fin.cases bounded120 (Fin.cases bounded121 (Fin.cases bounded122 (Fin.cases bounded123 (Fin.cases bounded124 (Fin.cases bounded125 (fun impossible => Fin.elim0 impossible))))))))))))))))))))

private theorem bounded105 : Bounded primes 9 3454 domain105 := by
  apply bounded_cut (cut := 7607)
  · have checked : domain105.all (fun n => decide (n ≤ 7607 ∨ 7607+9 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded106
  · exact bounded126

private theorem bounded104 : Bounded primes 9 3454 domain104 := by
  apply bounded_cut (cut := 8597)
  · have checked : domain104.all (fun n => decide (n ≤ 8597 ∨ 8597+9 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded105
  · exact bounded127

private theorem bounded83 : Bounded primes 9 3454 domain83 := by
  exact bounded_residues (p := 19) (by decide +kernel) (Fin.cases bounded84 (Fin.cases bounded85 (Fin.cases bounded86 (Fin.cases bounded87 (Fin.cases bounded88 (Fin.cases bounded89 (Fin.cases bounded90 (Fin.cases bounded91 (Fin.cases bounded92 (Fin.cases bounded93 (Fin.cases bounded94 (Fin.cases bounded95 (Fin.cases bounded96 (Fin.cases bounded97 (Fin.cases bounded98 (Fin.cases bounded99 (Fin.cases bounded100 (Fin.cases bounded101 (Fin.cases bounded102 (fun impossible => Fin.elim0 impossible))))))))))))))))))))

private theorem bounded82 : Bounded primes 9 3454 domain82 := by
  apply bounded_cut (cut := 8761)
  · have checked : domain82.all (fun n => decide (n ≤ 8761 ∨ 8761+9 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded83
  · exact bounded103

private theorem bounded80 : Bounded primes 9 3454 domain80 := by
  apply bounded_cut (cut := 4294)
  · have checked : domain80.all (fun n => decide (n ≤ 4294 ∨ 4294+9 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded81
  · exact bounded82

private theorem bounded55 : Bounded primes 9 3454 domain55 := by
  exact bounded_residues (p := 19) (by decide +kernel) (Fin.cases bounded56 (Fin.cases bounded57 (Fin.cases bounded58 (Fin.cases bounded59 (Fin.cases bounded60 (Fin.cases bounded61 (Fin.cases bounded62 (Fin.cases bounded63 (Fin.cases bounded64 (Fin.cases bounded65 (Fin.cases bounded66 (Fin.cases bounded67 (Fin.cases bounded68 (Fin.cases bounded69 (Fin.cases bounded70 (Fin.cases bounded71 (Fin.cases bounded72 (Fin.cases bounded73 (Fin.cases bounded74 (fun impossible => Fin.elim0 impossible))))))))))))))))))))

private theorem bounded54 : Bounded primes 9 3454 domain54 := by
  apply bounded_cut (cut := 10711)
  · have checked : domain54.all (fun n => decide (n ≤ 10711 ∨ 10711+9 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded55
  · exact bounded75

private theorem bounded52 : Bounded primes 9 3454 domain52 := by
  apply bounded_cut (cut := 6242)
  · have checked : domain52.all (fun n => decide (n ≤ 6242 ∨ 6242+9 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded53
  · exact bounded54

private theorem bounded32 : Bounded primes 9 3454 domain32 := by
  exact bounded_residues (p := 19) (by decide +kernel) (Fin.cases bounded33 (Fin.cases bounded34 (Fin.cases bounded35 (Fin.cases bounded36 (Fin.cases bounded37 (Fin.cases bounded38 (Fin.cases bounded39 (Fin.cases bounded40 (Fin.cases bounded41 (Fin.cases bounded42 (Fin.cases bounded43 (Fin.cases bounded44 (Fin.cases bounded45 (Fin.cases bounded46 (Fin.cases bounded47 (Fin.cases bounded48 (Fin.cases bounded49 (Fin.cases bounded50 (Fin.cases bounded51 (fun impossible => Fin.elim0 impossible))))))))))))))))))))

private theorem bounded30 : Bounded primes 9 3454 domain30 := by
  apply bounded_cut (cut := 7396)
  · have checked : domain30.all (fun n => decide (n ≤ 7396 ∨ 7396+9 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded31
  · exact bounded32

private theorem bounded27 : Bounded primes 9 3454 domain27 := by
  apply bounded_cut (cut := 8599)
  · have checked : domain27.all (fun n => decide (n ≤ 8599 ∨ 8599+9 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded28
  · exact bounded29

private theorem bounded4 : Bounded primes 9 3454 domain4 := by
  exact bounded_residues (p := 19) (by decide +kernel) (Fin.cases bounded5 (Fin.cases bounded6 (Fin.cases bounded7 (Fin.cases bounded8 (Fin.cases bounded9 (Fin.cases bounded10 (Fin.cases bounded11 (Fin.cases bounded12 (Fin.cases bounded13 (Fin.cases bounded14 (Fin.cases bounded15 (Fin.cases bounded16 (Fin.cases bounded17 (Fin.cases bounded18 (Fin.cases bounded19 (Fin.cases bounded20 (Fin.cases bounded21 (Fin.cases bounded22 (Fin.cases bounded23 (fun impossible => Fin.elim0 impossible))))))))))))))))))))

private theorem bounded1 : Bounded primes 9 3454 domain1 := by
  exact bounded_residues (p := 17) (by decide +kernel) (Fin.cases bounded2 (Fin.cases bounded3 (Fin.cases bounded4 (Fin.cases bounded24 (Fin.cases bounded25 (Fin.cases bounded26 (Fin.cases bounded27 (Fin.cases bounded30 (Fin.cases bounded52 (Fin.cases bounded76 (Fin.cases bounded77 (Fin.cases bounded78 (Fin.cases bounded79 (Fin.cases bounded80 (Fin.cases bounded104 (Fin.cases bounded128 (Fin.cases bounded131 (fun impossible => Fin.elim0 impossible))))))))))))))))))

private theorem bounded0 : Bounded primes 9 3454 domain0 := by
  apply bounded_cut (cut := 12227)
  · have checked : domain0.all (fun n => decide (n ≤ 12227 ∨ 12227+9 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded1
  · exact bounded132

theorem upper_in_normalized_period : Bounded primes 9 3454 support :=
  bounded0

private def tail : List Nat := [1,3,9,13,15,21,24,25,28,30,34,43,46,48,55,63,69,73,76,81,84,90,94,99,100,106,111,118,120,123,129,135,141,144,150,151,154,160,163,165,168,169,171,175,183,184,189,195,204,213,219,220,223,226,228,234,240,249,256,265,268,274,276,279,286,289,298,300,301,304,310,315,318,319,328,333,339,343,351,354,358,360,366,370,378,381,384,388,391,393,394,396,399,403,408,415,420,421,424,429,430,435,436,441,450,451,459,466,468,471,480,483,484,486,490,493,496,505,513,519,526,534,535,538,540,541,546,553,559,561,564,568,571,573,574,580,583,585,589,591,598,603,606,613,619,625,630,633,640,645,646,648,651,658,661,664,666,675,678,679,681,688,690,693,696,700,706,714,715,721,724,730,739,741,744,745,750,756,759,765,769,774,778,780,783,784,793,798,799,801,804,811,814,820,826,828,834,835,840,849,850,858,861,864,865,871,876,879,883,886,888,889,891,898,906,909,913,921,925,928,930,931,939,948,954,960,966,969,970,979,988,990,991,994,1003,1005,1008,1015,1018,1021,1023,1029,1036,1038,1044,1051,1059,1065,1074,1075,1080,1084,1086,1093,1095,1098,1101,1108,1113,1114,1119,1126,1134,1143,1144,1150,1156,1159,1161,1165,1170,1173,1176,1183,1189,1194,1198,1200,1201,1210,1218,1221,1224,1225,1228,1231,1240,1249,1254,1255,1263,1269,1273,1276,1285,1288,1291,1296,1305,1308,1311,1320,1324,1330,1333,1338,1339,1341,1345,1348,1350,1351,1353,1359,1360,1365,1371,1378,1386,1389,1393,1395,1404,1408,1416,1420,1428,1431,1438,1441,1443,1450,1455,1456,1464,1465,1471,1480,1486,1491,1495,1498,1504,1509,1516,1521,1525,1528,1530,1539,1543,1549,1558,1561,1563,1569,1575,1576,1579,1588,1590,1599,1606,1614,1618,1620,1623,1624,1630,1639,1645,1654,1663,1668,1675,1681,1683,1684,1686,1693,1695,1701,1704,1705,1708,1716,1725,1728,1729,1735,1744,1746,1749,1753,1758,1759,1764,1768,1773,1780,1786,1788,1794,1801,1803,1806,1813,1816,1819,1824,1828,1836,1840,1845,1851,1855,1863,1866,1870,1879,1885,1890,1894,1896,1899,1903,1905,1906,1911,1914,1915,1920,1924,1929,1933,1935,1936,1939,1948,1953,1954,1956,1959,1968,1969,1975,1980,1989,1990,1998,2001,2004,2005,2008,2010,2016,2023,2031,2034,2043,2044,2053,2055,2058,2061,2068,2071,2074,2083,2089,2094,2101,2104,2109,2110,2118,2121,2124,2125,2130,2136,2145,2146,2149,2151,2158,2160,2163,2164,2166,2169,2170,2176,2179,2188,2193,2200,2206,2208,2209,2215,2218,2221,2223,2229,2235,2239,2241,2248,2253,2254,2256,2265,2269,2274,2275,2278,2281,2290,2296,2299,2305,2310,2316,2319,2323,2328,2331,2338,2346,2349,2355,2356,2358,2365,2373,2380,2383,2388,2395,2398,2404,2409,2416,2418,2419,2424,2430,2431,2440,2445,2451,2460,2461,2470,2475,2481,2485,2494,2503,2508,2514,2520,2523,2526,2533,2536,2538,2541,2544,2551,2559,2563,2566,2575,2578,2583,2589,2593,2598,2605,2611,2613,2614,2619,2620,2625,2626,2628,2635,2638,2646,2650,2655,2664,2671,2673,2676,2680,2685,2691,2694,2698,2704,2706,2713,2715,2716,2718,2719,2725,2731,2736,2739,2745,2746,2748,2751,2754,2761,2764,2773,2775,2776,2785,2790,2796,2803,2808,2809,2815,2820,2823,2829,2835,2836,2839,2841,2848,2850,2853,2859,2860,2863,2871,2874,2881,2884,2890,2899,2901,2905,2908,2911,2919,2923,2926,2928,2929,2934,2940,2941,2944,2946,2950,2955,2958,2965,2970,2976,2983,2989,2995,3003,3004,3006,3010,3016,3018,3021,3024,3025,3034,3040,3048,3051,3058,3061,3069,3070,3075,3079,3081,3084,3093,3094,3103,3105,3108,3109,3111,3114,3115,3121,3124,3126,3133,3136,3138,3144,3150,3153,3154,3163,3165,3171,3178,3181,3186,3193,3201,3210,3216,3223,3229,3231,3235,3244,3249,3258,3265,3268,3271,3279,3280,3285,3291,3300,3306,3310,3315,3318,3319,3328,3331,3334,3336,3339,3340,3343,3345,3354,3363,3366,3373,3375,3384,3385,3388,3394,3396,3405,3409,3411,3418,3424,3430,3433,3436,3438,3439,3444,3451,3453,3454]
private def omitted : List Nat := [0,0,0,2,0,2,0,5,0,2,0,5,0,10,0,2,0,6,0,7,0,2,0,18,0,2,0,2,0,27,0,4,0,2,0,2,0,31,0,2,0,16,0,35,0,2,0,11,0,5,0,2,0,18,0,2,0,2,0,19,0,26,0,2,0,2,0,40,0,2,0,32,0,40,0,2,0,5,0,51,0,2,0,72,0,2,0,2,0,20,0,5,0,2,0,2,0,39,0,2,0,44,0,5,0,2,0,93,0,79,0,2,0,79,0,2,0,2,0,5,0,5,0,2,0,2,0,91,0,2,0,115,0,5,0,2,0,53,0,93,0,2,0,5,0,2,0,2,0,51,0,70,0,2,0,2,0,149,0,2,0,5,0,22,0,2,0,140,0,10,0,2,0,108,0,2,0,2,0,42,0,11,0,2,0,2,0,5,0,2,0,170,0,132,0,2,0,4,0,58,0,2,0,5,0,2,0,2,0,5,0,133,0,2,0,2,0,4,0,2,0,6,0,65,0,2,0,2,0,2,0,2,0,139,0,2,0,2,0,53,0,12,0,2,0,2,0,7,0,2,0,20,0,5,0,2,0,51,0,5,0,2,0,237,0,2,0,2,0,88,0,74,0,2,0,2,0,88,0,2,0,92,0,107,0,2,0,5,0,6,0,2,0,31,0,2,0,2,0,10,0,5,0,2,0,2,0,6,0,2,0,136,0,60,0,2,0,36,0,5,0,2,0,6,0,2,0,2,0,5,0,64,0,2,0,2,0,53,0,2,0,4,0,5,0,2,0,8,0,6,0,2,0,2,0,2,0,2,0,17,0,7,0,2,0,2,0,2,0,2,0,5,0,45,0,2,0,6,0,67,0,2,0,2,0,2,0,2,0,17,0,6,0,2,0,2,0,8,0,2,0,4,0,4,0,2,0,5,0,5,0,2,0,4,0,2,0,2,0,4,0,27,0,2,0,2,0,5,0,2,0,16,0,19,0,2,0,7,0,18,0,2,0,11,0,2,0,2,0,14,0,5,0,2,0,2,0,10,0,2,0,16,0,10,0,2,0,8,0,5,0,2,0,5,0,2,0,2,0,39,0,10,0,2,0,2,0,23,0,2,0,10,0,6,0,2,0,5,0,4,0,2,0,14,0,2,0,2,0,2,0,5,0,2,0,2,0,5,0,2,0,4,0,8,0,2,0,4,0,18,0,2,0,10,0,2,0,2,0,5,0,17,0,2,0,2,0,2,0,2,0,7,0,5,0,2,0,6,0,10,0,2,0,32,0,2,0,2,0,7,0,11,0,2,0,2,0,10,0,2,0,5,0,5,0,2,0,14,0,4,0,2,0,2,0,2,0,2,0,5,0,4,0,2,0,2,0,8,0,2,0,4,0,7,0,2,0,5,0,4,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,5,0,2,0,8,0,12,0,2,0,6,0,5,0,2,0,4,0,2,0,2,0,4,0,4,0,2,0,2,0,2,0,2,0,2,0,11,0,2,0,14,0,4,0,2,0,2,0,2,0,2,0,2,0,6,0,2,0,2,0,4,0,2,0,8,0,4,0,2,0,5,0,4,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,6,0,4,0,2,0,5,0,7,0,2,0,8,0,2,0,2,0,2,0,4,0,2,0,2,0,5,0,2,0,2,0,5,0,2,0,6,0,2,0,2,0,6,0,2,0,2,0,2,0,4,0,2,0,2,0,7,0,2,0,4,0,7,0,2,0,6,0,4,0,2,0,2,0,2,0,2,0,7,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,5,0,4,0,2,0,5,0,2,0,2,0,2,0,5,0,2,0,2,0,4,0,2,0,4,0,14,0,2,0,6,0,4,0,2,0,5,0,2,0,2,0,5,0,10,0,2,0,2,0,8,0,2,0,4,0,4,0,2,0,5,0,5,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,7,0,2,0,4,0,4,0,2,0,5,0,5,0,2,0,10,0,2,0,2,0,4,0,2,0,2,0,2,0,6,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,5,0,4,0,2,0,2,0,6,0,2,0,2,0,5,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,5,0,6,0,2,0,5,0,2,0,2,0,4,0,2,0,2,0,7,0,4,0,2,0,2,0,5,0,2,0,2,0,7,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,4,0,2,0,2,0,5,0,2,0,5,0,5,0,2,0,4,0,2,0,2,0,6,0,2,0,2,0,4,0,10,0,2,0,2,0,12,0,2,0,5,0,4,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,5,0,2,0,5,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,6,0,4,0,2,0,4,0,2,0,2,0,2,0,6,0,2,0,2,0,5,0,2,0,4,0,2,0,2,0,4,0,4,0,2,0,4,0,2,0,2,0,4,0,4,0,2,0,2,0,6,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,6,0,5,0,2,0,2,0,5,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,5,0,4,0,2,0,4,0,2,0,2,0,5,0,5,0,2,0,2,0,6,0,2,0,2,0,4,0,2,0,6,0,4,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,5,0,5,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,6,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,5,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,5,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,5,0,4,0,2,0,4,0,2,0,2,0,2,0,5,0,2,0,2,0,5,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,5,0,5,0,2,0,2,0,5,0,2,0,6,0,5,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,4,0,4,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,4,0,2,0,4,0,4,0,2,0,4,0,2,0,2,0,6,0,6,0,2,0,2,0,2,0,2,0,5,0,4,0,2,0,5,0,4,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,6,0,2,0,5,0,4,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,5,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,6,0,4,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,6,0,4,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,5,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,5,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,5,0,4,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,5,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,6,0,4,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,5,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,6,0,4,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,6,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,5,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,5,0,4,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,5,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,5,0,4,0,2,0,5,0,4,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,5,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,5,0,4,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,5,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,5,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,5,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,6,0,4,0,2,0,2]

theorem attainable : ∃ xs : List Nat, Walk 9 0 xs ∧ 3454 ∈ 0 :: xs ∧ AvoidsOdd (0 :: xs) := by
  refine ⟨tail, walk_of_check (by decide +kernel), by decide +kernel, ?_⟩
  exact avoidsOdd_of_check (d := 3454) (omitted := omitted) (by decide +kernel)

theorem upper {x : Nat} {xs : List Nat} (w : Walk 9 x xs) (adm : Admissible primes (x::xs)) :
    ∀ n ∈ x::xs, n-x ≤ 3454 := by
  obtain ⟨r3, missing3⟩ := adm 3 (by decide +kernel)
  obtain ⟨r5, missing5⟩ := adm 5 (by decide +kernel)
  obtain ⟨r7, missing7⟩ := adm 7 (by decide +kernel)
  obtain ⟨r11, missing11⟩ := adm 11 (by decide +kernel)
  obtain ⟨r13, missing13⟩ := adm 13 (by decide +kernel)
  let translation : Nat := 12227 + 5005*(3-r3.val) + 6006*(5-r5.val) + 10725*(7-r7.val) + 1365*(11-r11.val) + 6930*(13-r13.val)
  have shift3 : (2788+translation)%3 = (3-r3.val)%3 := by
    have eq : 2788+translation = (3-r3.val)+3*(5005 + 1668*(3-r3.val) + 2002*(5-r5.val) + 3575*(7-r7.val) + 455*(11-r11.val) + 2310*(13-r13.val)) := by
      dsimp only [translation]
      omega
    rw [eq, Nat.add_mod] <;> simp
  have shift5 : (2788+translation)%5 = (5-r5.val)%5 := by
    have eq : 2788+translation = (5-r5.val)+5*(3003 + 1001*(3-r3.val) + 1201*(5-r5.val) + 2145*(7-r7.val) + 273*(11-r11.val) + 1386*(13-r13.val)) := by
      dsimp only [translation]
      omega
    rw [eq, Nat.add_mod] <;> simp
  have shift7 : (2788+translation)%7 = (7-r7.val)%7 := by
    have eq : 2788+translation = (7-r7.val)+7*(2145 + 715*(3-r3.val) + 858*(5-r5.val) + 1532*(7-r7.val) + 195*(11-r11.val) + 990*(13-r13.val)) := by
      dsimp only [translation]
      omega
    rw [eq, Nat.add_mod] <;> simp
  have shift11 : (2788+translation)%11 = (11-r11.val)%11 := by
    have eq : 2788+translation = (11-r11.val)+11*(1365 + 455*(3-r3.val) + 546*(5-r5.val) + 975*(7-r7.val) + 124*(11-r11.val) + 630*(13-r13.val)) := by
      dsimp only [translation]
      omega
    rw [eq, Nat.add_mod] <;> simp
  have shift13 : (2788+translation)%13 = (13-r13.val)%13 := by
    have eq : 2788+translation = (13-r13.val)+13*(1155 + 385*(3-r3.val) + 462*(5-r5.val) + 825*(7-r7.val) + 105*(11-r11.val) + 533*(13-r13.val)) := by
      dsimp only [translation]
      omega
    rw [eq, Nat.add_mod] <;> simp
  apply bounded_rotated upper_in_normalized_period w adm translation (origin := 2788) (period := 15015)
  · intro n hn
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨_, List.mem_range.mpr (Nat.mod_lt _ (by decide)), rfl⟩, ?_⟩
    apply List.all_eq_true.mpr
    intro p hp
    simp [wheel] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact bne_iff_ne.mpr (wheel_residue (by decide) shift3 r3.isLt (missing3 n hn))
    · exact bne_iff_ne.mpr (wheel_residue (by decide) shift5 r5.isLt (missing5 n hn))
    · exact bne_iff_ne.mpr (wheel_residue (by decide) shift7 r7.isLt (missing7 n hn))
    · exact bne_iff_ne.mpr (wheel_residue (by decide) shift11 r11.isLt (missing11 n hn))
    · exact bne_iff_ne.mpr (wheel_residue (by decide) shift13 r13.isLt (missing13 n hn))
  · have checkBarrier : support.all (fun n => decide (n+9 < 2788+15015)) = true := by decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checkBarrier n hn)

#print axioms upper

#print axioms upper_in_normalized_period
#print axioms attainable

end Fleet687.Component.Case9
