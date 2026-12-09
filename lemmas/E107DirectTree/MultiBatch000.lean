import DirectTree

/-! Direct contradictions from the selected Erdős 107 rows and fixed sign words. -/
namespace E107.DirectTree
open Fleet107 E107.PackedUnitCases
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private def case504_rootY : Tree := .leaf [7035,3916,413,1267,4350,2184,7383,5797,2915,3550,6378,3657,3601,3691,6830,3578,6853,6839,3643,9552,8738,1894,6870,7016,7011,6372,6913,3653,3912,3,2910,5684,5286,9550,9547,9546,9543,9540,9539,9538,9535,9534]
private theorem case504_rootY_valid : case504_rootY.Valid 7016 [(499,true)] := by
  unfold case504_rootY Tree.Valid
  decide +kernel
private def case504_rootNY : Tree := .leaf [4348,411,346,7214,7213,3955,13,667,1611,5431,5375,1302,3918,7047,431,1934,5775,5840,2100,1237,5224,4788,3173,6555,6399,2926,2194,1267,9553,5821,9552,4422,2287,7487,5916,3914,8818,8778,3804,3740,3134,7024,7017,7016,7012,6371,6959,6913,6467,2030,1553,3912,3,2910,5684,5286,9550,9549,9547,9546,9543,9540,9539,9538,9535,9534]
private theorem case504_rootNY_valid : case504_rootNY.Valid 7016 [(499,false),(199,true)] := by
  unfold case504_rootNY Tree.Valid
  decide +kernel
private def case504_rootNN : Tree := .leaf [5224,3173,1237,6555,2100,6399,5840,2926,5775,4352,2179,413,7037,7035,3916,9553,7410,9552,3914,1894,3740,3134,7024,7011,6913,6467,2030,3912,3,5684,9550,9549,9547,9546,9543,9540,9539,9538,9535,9534]
private theorem case504_rootNN_valid : case504_rootNN.Valid 7016 [(499,false),(199,false)] := by
  unfold case504_rootNN Tree.Valid
  decide +kernel
private def case504_rootN : Tree := .split 199 case504_rootNY case504_rootNN
private theorem case504_rootN_valid : case504_rootN.Valid 7016 [(499,false)] := ⟨case504_rootNY_valid, case504_rootNN_valid⟩
private def case504_root : Tree := .split 499 case504_rootY case504_rootN
private theorem case504_root_valid : case504_root.Valid 7016 [] := ⟨case504_rootY_valid, case504_rootN_valid⟩
theorem excludes_case504 (v : Nat → Bool)
    (base : ∀ i, i < 9538 → (baseAt i).Holds v)
    (bits : ∀ j, j < 14 → v (unitIndex j) = (7016 : Nat).testBit j) : False :=
  refute 7016 case504_root case504_root_valid v base bits
#print axioms excludes_case504

private def case033_rootYY : Tree := .leaf [3501,6771,5349,9394,1576,7305,4272,4263,392,3955,7023,13,3914,568,1226,9553,5187,2447,6042,8928,9552,7354,561,4527,7555,7215,3,9551,9550,9549,9543,9542,9539,9538,9536]
private theorem case033_rootYY_valid : case033_rootYY.Valid 1352 [(361,true),(286,true)] := by
  unfold case033_rootYY Tree.Valid
  decide +kernel
private def case033_rootYN : Tree := .leaf [6997,3875,9530,6873,6693,3659,3419,3423,5311,6695,1277,6720,3916,2235,9358,3328,7037,2982,5690,5686,2028,2041,2031,2029,9553,6493,5707,3578,5775,5383,1934,1468,9552,3938,7147,5924,1947,5985,5808,2012,3626,2894,8606,8566,6841,6346,7019,7015,7012,8,9470,9136,3912,563,3,9551,9550,9549,9547,9546,9543,9540,9539,9538]
private theorem case033_rootYN_valid : case033_rootYN.Valid 1352 [(361,true),(286,false)] := by
  unfold case033_rootYN Tree.Valid
  decide +kernel
private def case033_rootY : Tree := .split 286 case033_rootYY case033_rootYN
private theorem case033_rootY_valid : case033_rootY.Valid 1352 [(361,true)] := ⟨case033_rootYY_valid, case033_rootYN_valid⟩
private def case033_rootNY : Tree := .leaf [3875,6997,6873,9530,3659,9028,6233,6231,2728,5379,1302,3918,7047,431,4424,2291,3294,6659,9553,9552,5924,5985,9034,2012,7500,2894,561,6346,4527,7015,9136,7555,3912,3,9551,9550,9549,9547,9546,9540,9539,9538,9535]
private theorem case033_rootNY_valid : case033_rootNY.Valid 1352 [(361,false),(535,true)] := by
  unfold case033_rootNY Tree.Valid
  decide +kernel
private def case033_rootNN : Tree := .leaf [7047,3918,431,1302,4422,2287,7490,5922,9521,6975,5383,3831,3578,9553,9552,3292,6647,3805,8808,6960,6841,7019,9514,9470,3912,3,9551,9550,9549,9540,9539,9538,9535]
private theorem case033_rootNN_valid : case033_rootNN.Valid 1352 [(361,false),(535,false)] := by
  unfold case033_rootNN Tree.Valid
  decide +kernel
private def case033_rootN : Tree := .split 535 case033_rootNY case033_rootNN
private theorem case033_rootN_valid : case033_rootN.Valid 1352 [(361,false)] := ⟨case033_rootNY_valid, case033_rootNN_valid⟩
private def case033_root : Tree := .split 361 case033_rootY case033_rootN
private theorem case033_root_valid : case033_root.Valid 1352 [] := ⟨case033_rootY_valid, case033_rootN_valid⟩
theorem excludes_case033 (v : Nat → Bool)
    (base : ∀ i, i < 9538 → (baseAt i).Holds v)
    (bits : ∀ j, j < 14 → v (unitIndex j) = (1352 : Nat).testBit j) : False :=
  refute 1352 case033_root case033_root_valid v base bits
#print axioms excludes_case033

private def case063_rootY : Tree := .leaf [3501,6771,5349,9394,1576,7305,4272,4263,392,3955,7023,13,3914,568,1226,9552,7354,5187,561,2447,4527,6042,7555,8929,7215,3,9551,9550,9549,9546,9543,9542,9539,9538,9536]
private theorem case063_rootY_valid : case063_rootY.Valid 1608 [(286,true)] := by
  unfold case063_rootY Tree.Valid
  decide +kernel
private def case063_rootNY : Tree := .leaf [7047,3918,434,1306,4436,2305,3088,6531,9553,5390,1940,5485,5790,1785,5898,1791,2335,5512,1325,3831,5438,6975,3367,9520,6656,2079,1271,6642,6720,5795,3916,9334,3328,3302,7037,5690,5686,5685,2028,2031,2029,9552,1686,5961,5435,5985,8310,2012,7529,3944,3626,2894,561,7177,8606,8728,8566,8556,6841,6346,4527,1999,7019,7015,7014,7012,8,9470,9136,7555,6686,5952,3912,563,3,3363,9551,9550,9549,9548,9546,9543,9540,9539,9538,9536]
private theorem case063_rootNY_valid : case063_rootNY.Valid 1608 [(286,false),(545,true)] := by
  unfold case063_rootNY Tree.Valid
  decide +kernel
private def case063_rootNN : Tree := .leaf [7047,3918,434,1306,4434,2301,7519,5959,9530,6997,3875,9553,5390,1940,5485,5790,1785,5898,1791,2335,5512,1325,3831,5438,6975,3367,9520,6656,1271,6642,6720,3916,9334,3328,3302,7037,5690,5686,5685,2028,2031,2029,9552,1686,5435,8310,3944,3626,7177,8808,8606,8566,8556,6841,1999,7019,7015,7014,7012,8,9470,6686,5952,3912,563,3,3363,9551,9550,9549,9548,9546,9543,9540,9539,9538,9536]
private theorem case063_rootNN_valid : case063_rootNN.Valid 1608 [(286,false),(545,false)] := by
  unfold case063_rootNN Tree.Valid
  decide +kernel
private def case063_rootN : Tree := .split 545 case063_rootNY case063_rootNN
private theorem case063_rootN_valid : case063_rootN.Valid 1608 [(286,false)] := ⟨case063_rootNY_valid, case063_rootNN_valid⟩
private def case063_root : Tree := .split 286 case063_rootY case063_rootN
private theorem case063_root_valid : case063_root.Valid 1608 [] := ⟨case063_rootY_valid, case063_rootN_valid⟩
theorem excludes_case063 (v : Nat → Bool)
    (base : ∀ i, i < 9538 → (baseAt i).Holds v)
    (bits : ∀ j, j < 14 → v (unitIndex j) = (1608 : Nat).testBit j) : False :=
  refute 1608 case063_root case063_root_valid v base bits
#print axioms excludes_case063

private def case194_rootY : Tree := .leaf [5902,8729,1982,1256,2845,5262,6303,3964,3886,13,7002,1224,656,6992,6780,2031,1554,3853,9409,7274,5686,5288,9244,3347,6557,8572,8222,6392,3327,3011,3625,3487,6836,6748,6791,6666,3515,3369,2799,6266,9552,576,2919,4751,4571,6390,2943,2204,2921,1962,6753,6417,5844,9317,4538,4536,9387,9156,8675,6634,565,3509,3363,9551,9550,9549,9548,9547,9546,9543,9540,9539,9538,9537,9536]
private theorem case194_rootY_valid : case194_rootY.Valid 3158 [(538,true)] := by
  unfold case194_rootY Tree.Valid
  decide +kernel
private def case194_rootNY : Tree := .leaf [3586,3296,6858,6667,9479,5715,8225,2040,5288,1564,1554,656,9553,1227,570,4555,2100,2520,6176,3369,6670,9552,4751,5186,2444,2943,8123,1901,6417,5844,5312,9317,5694,4532,6632,9387,9156,8675,8315,6634,8619,565,3363,9551,9547,9546,9543,9542,9540,9539,9536,9535]
private theorem case194_rootNY_valid : case194_rootNY.Valid 3158 [(538,false),(108,true)] := by
  unfold case194_rootNY Tree.Valid
  decide +kernel
private def case194_rootNN : Tree := .leaf [2179,1268,5784,5287,3586,3308,6858,3089,9479,6536,3115,9289,6581,7277,1593,3964,3956,13,9553,8366,5390,5489,5485,1512,3789,2841,6779,9402,6392,9244,3853,6992,7002,3886,3794,635,3663,4716,6968,3369,1993,6981,6972,6670,5938,3839,9552,576,7230,4571,6390,8210,6698,6293,2204,2921,564,3591,6984,5844,9317,4538,4528,9387,8857,6817,3842,8675,6634,565,3509,3363,9551,9549,9548,9547,9546,9543,9540,9539,9538,9537,9536,9535]
private theorem case194_rootNN_valid : case194_rootNN.Valid 3158 [(538,false),(108,false)] := by
  unfold case194_rootNN Tree.Valid
  decide +kernel
private def case194_rootN : Tree := .split 108 case194_rootNY case194_rootNN
private theorem case194_rootN_valid : case194_rootN.Valid 3158 [(538,false)] := ⟨case194_rootNY_valid, case194_rootNN_valid⟩
private def case194_root : Tree := .split 538 case194_rootY case194_rootN
private theorem case194_root_valid : case194_root.Valid 3158 [] := ⟨case194_rootY_valid, case194_rootN_valid⟩
theorem excludes_case194 (v : Nat → Bool)
    (base : ∀ i, i < 9538 → (baseAt i).Holds v)
    (bits : ∀ j, j < 14 → v (unitIndex j) = (3158 : Nat).testBit j) : False :=
  refute 3158 case194_root case194_root_valid v base bits
#print axioms excludes_case194

private def case060_rootYY : Tree := .leaf [3875,6997,6293,9530,2684,1913,5959,2247,5724,2243,5961,2993,5985,5191,8811,8731,2314,8143,7056,7052,3990,3918,24,8118,7727,5186,4750,1388,917,1420,1418,937,9553,856,4878,5017,1144,54,684,1147,13,4094,4835,5042,3367,3955,1289,6584,3831,6656,1576,5349,3022,6975,6720,5598,3501,9520,3916,3328,8516,7354,6771,6642,7037,3626,2429,561,7382,9394,9334,1892,1846,1,6841,6015,4527,3302,8479,8475,8474,6032,1852,5588,3910,9470,8857,7555,6686,6519,7215,5589,2443,2440,1848,3,3363,9551,9550,9549,9548,9546,9543,9542,9541,9539,9538,9536]
private theorem case060_rootYY_valid : case060_rootYY.Valid 1604 [(362,true),(347,true)] := by
  unfold case060_rootYY Tree.Valid
  decide +kernel
private def case060_rootYN : Tree := .leaf [3875,6997,5542,9530,1766,7519,4436,4434,365,3990,7141,24,3938,624,8,613,1388,5186,8118,1306,3918,7052,2314,5985,5668,1884,9553,1474,9552,4647,5390,1860,5485,5622,1785,3142,1791,6493,5512,3367,3831,6656,6975,6720,9520,3328,7529,6642,3626,561,7382,9334,6841,4527,3302,8479,8475,8474,9470,7555,6686,8619,5589,1848,3,3363,9551,9550,9549,9548,9546,9543,9542,9541,9539,9538,9536]
private theorem case060_rootYN_valid : case060_rootYN.Valid 1604 [(362,true),(347,false)] := by
  unfold case060_rootYN Tree.Valid
  decide +kernel
private def case060_rootY : Tree := .split 347 case060_rootYY case060_rootYN
private theorem case060_rootY_valid : case060_rootY.Valid 1604 [(362,true)] := ⟨case060_rootYY_valid, case060_rootYN_valid⟩
private def case060_rootN : Tree := .leaf [3875,6997,6531,9530,3088,8737,5797,5795,1941,9552,8744,5609,2429,8561,6015,3302,8474,1854,1852,8857,6686,5589,2440,1848,9551,9550,9549,9548,9543,9542,9541]
private theorem case060_rootN_valid : case060_rootN.Valid 1604 [(362,false)] := by
  unfold case060_rootN Tree.Valid
  decide +kernel
private def case060_root : Tree := .split 362 case060_rootY case060_rootN
private theorem case060_root_valid : case060_root.Valid 1604 [] := ⟨case060_rootY_valid, case060_rootN_valid⟩
theorem excludes_case060 (v : Nat → Bool)
    (base : ∀ i, i < 9538 → (baseAt i).Holds v)
    (bits : ∀ j, j < 14 → v (unitIndex j) = (1604 : Nat).testBit j) : False :=
  refute 1604 case060_root case060_root_valid v base bits
#print axioms excludes_case060

private def case049_rootYY : Tree := .leaf [1992,5937,1522,3586,5518,6858,5573,9479,1734,3115,3501,6579,6771,6578,9396,3018,7344,3978,1729,5556,5509,1519,1989,1199,2497,5143,3980,5089,5375,18,8050,1668,690,9553,635,4710,2541,2543,5093,8066,1750,5491,3197,3659,6873,9552,6528,6554,6139,3010,8382,7354,5927,3626,3488,1841,561,8,3578,6841,6753,5578,4527,8042,3935,6373,6372,6370,9470,9387,8473,7555,7119,5087,1171,1175,1172,2910,4844,9551,9550,9549,9546,9543,9542,9541,9540,9538,9535,9534]
private theorem case049_rootYY_valid : case049_rootYY.Valid 1378 [(545,true),(230,true)] := by
  unfold case049_rootYY Tree.Valid
  decide +kernel
private def case049_rootYN : Tree := .leaf [3644,6858,5820,9479,2193,7399,4352,4351,255,7212,4085,4065,54,50,45,788,4644,7640,18,3971,9553,4047,1193,817,5132,830,2795,1244,3143,5241,2520,2556,5091,5093,8058,8262,8066,1737,1750,4800,5491,3197,3659,6873,9552,7301,6528,6490,2920,6554,6391,3010,8382,8338,7409,6256,3626,3488,1841,561,3578,6841,6753,5578,4527,8042,6372,6370,9470,9387,8473,7555,6170,2030,1010,5087,1175,1172,2910,5684,4844,9551,9550,9549,9546,9543,9542,9541,9540,9538,9537,9535,9534]
private theorem case049_rootYN_valid : case049_rootYN.Valid 1378 [(545,true),(230,false)] := by
  unfold case049_rootYN Tree.Valid
  decide +kernel
private def case049_rootY : Tree := .split 230 case049_rootYY case049_rootYN
private theorem case049_rootY_valid : case049_rootY.Valid 1378 [(545,true)] := ⟨case049_rootYY_valid, case049_rootYN_valid⟩
private def case049_rootN : Tree := .leaf [8050,5089,1672,2491,5395,3084,8374,6526,9530,2610,6997,6127,3875,3608,9552,5103,8123,2920,6391,3626,1181,9261,3546,6841,1846,8046,6371,9470,2030,5087,1175,2910,5684,9551,9550,9549,9547,9543,9542,9541,9540,9535,9534]
private theorem case049_rootN_valid : case049_rootN.Valid 1378 [(545,false)] := by
  unfold case049_rootN Tree.Valid
  decide +kernel
private def case049_root : Tree := .split 545 case049_rootY case049_rootN
private theorem case049_root_valid : case049_root.Valid 1378 [] := ⟨case049_rootY_valid, case049_rootN_valid⟩
theorem excludes_case049 (v : Nat → Bool)
    (base : ∀ i, i < 9538 → (baseAt i).Holds v)
    (bits : ∀ j, j < 14 → v (unitIndex j) = (1378 : Nat).testBit j) : False :=
  refute 1378 case049_root case049_root_valid v base bits
#print axioms excludes_case049
end E107.DirectTree
