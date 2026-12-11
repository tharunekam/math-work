import CoreRows
import CoreChoices

namespace OMA.E107CompactProof
open OMA.E107ReachBridge OMA.E107ReachCNF OMA.E107TraceSolver Fleet107

private structure Signs where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  b8 : Bool
  b9 : Bool
  b10 : Bool
  b11 : Bool
  b12 : Bool
  b13 : Bool

private def fromTable (h : Table) : Signs :=
  ⟨h 0 1 2, h 1 2 3, h 2 3 4, h 3 4 5, h 4 5 6, h 5 6 7, h 6 7 8, h 7 8 9, h 8 9 10, h 9 10 11, h 10 11 12, h 11 12 13, h 12 13 14, h 13 14 15⟩

private def Allowed (b : Signs) : Prop :=
  b.b6 = true ∧
  b.b7 = false ∧
  ¬ (b.b0 = true ∧ b.b1 = true ∧ b.b2 = true) ∧
  ¬ (b.b1 = true ∧ b.b2 = true ∧ b.b3 = true) ∧
  ¬ (b.b2 = true ∧ b.b3 = true ∧ b.b4 = true) ∧
  ¬ (b.b3 = true ∧ b.b4 = true ∧ b.b5 = true) ∧
  ¬ (b.b4 = true ∧ b.b5 = true ∧ b.b6 = true) ∧
  ¬ (b.b5 = true ∧ b.b6 = true ∧ b.b7 = true) ∧
  ¬ (b.b6 = true ∧ b.b7 = true ∧ b.b8 = true) ∧
  ¬ (b.b7 = true ∧ b.b8 = true ∧ b.b9 = true) ∧
  ¬ (b.b8 = true ∧ b.b9 = true ∧ b.b10 = true) ∧
  ¬ (b.b9 = true ∧ b.b10 = true ∧ b.b11 = true) ∧
  ¬ (b.b10 = true ∧ b.b11 = true ∧ b.b12 = true) ∧
  ¬ (b.b11 = true ∧ b.b12 = true ∧ b.b13 = true) ∧
  ¬ (b.b0 = false ∧ b.b1 = false ∧ b.b2 = false ∧ b.b3 = false) ∧
  ¬ (b.b1 = false ∧ b.b2 = false ∧ b.b3 = false ∧ b.b4 = false) ∧
  ¬ (b.b2 = false ∧ b.b3 = false ∧ b.b4 = false ∧ b.b5 = false) ∧
  ¬ (b.b3 = false ∧ b.b4 = false ∧ b.b5 = false ∧ b.b6 = false) ∧
  ¬ (b.b4 = false ∧ b.b5 = false ∧ b.b6 = false ∧ b.b7 = false) ∧
  ¬ (b.b5 = false ∧ b.b6 = false ∧ b.b7 = false ∧ b.b8 = false) ∧
  ¬ (b.b6 = false ∧ b.b7 = false ∧ b.b8 = false ∧ b.b9 = false) ∧
  ¬ (b.b7 = false ∧ b.b8 = false ∧ b.b9 = false ∧ b.b10 = false) ∧
  ¬ (b.b8 = false ∧ b.b9 = false ∧ b.b10 = false ∧ b.b11 = false) ∧
  ¬ (b.b9 = false ∧ b.b10 = false ∧ b.b11 = false ∧ b.b12 = false) ∧
  ¬ (b.b10 = false ∧ b.b11 = false ∧ b.b12 = false ∧ b.b13 = false)

set_option synthInstance.maxSize 2048 in
private instance (b : Signs) : Decidable (Allowed b) := by
  unfold Allowed
  infer_instance

private def numericWord (b : Signs) : Nat :=
  (if b.b0 then 1 else 0) + (if b.b1 then 2 else 0) + (if b.b2 then 4 else 0) + (if b.b3 then 8 else 0) + (if b.b4 then 16 else 0) + (if b.b5 then 32 else 0) + (if b.b6 then 64 else 0) + (if b.b7 then 128 else 0) + (if b.b8 then 256 else 0) + (if b.b9 then 512 else 0) + (if b.b10 then 1024 else 0) + (if b.b11 then 2048 else 0) + (if b.b12 then 4096 else 0) + (if b.b13 then 8192 else 0)

private def validWords : Array Nat := #[1092,1093,1094,1096,1097,1098,1099,1100,1101,1105,1106,1107,1108,1109,1110,1112,1113,1114,1115,1122,1123,1124,1125,1126,1128,1129,1130,1131,1132,1133,1348,1349,1350,1352,1353,1354,1355,1356,1357,1361,1362,1363,1364,1365,1366,1368,1369,1370,1371,1378,1379,1380,1381,1382,1384,1385,1386,1387,1388,1389,1604,1605,1606,1608,1609,1610,1611,1612,1613,1617,1618,1619,1620,1621,1622,1624,1625,1626,1627,1634,1635,1636,1637,1638,1640,1641,1642,1643,1644,1645,2372,2373,2374,2376,2377,2378,2379,2380,2381,2385,2386,2387,2388,2389,2390,2392,2393,2394,2395,2402,2403,2404,2405,2406,2408,2409,2410,2411,2412,2413,2628,2629,2630,2632,2633,2634,2635,2636,2637,2641,2642,2643,2644,2645,2646,2648,2649,2650,2651,2658,2659,2660,2661,2662,2664,2665,2666,2667,2668,2669,2884,2885,2886,2888,2889,2890,2891,2892,2893,2897,2898,2899,2900,2901,2902,2904,2905,2906,2907,2914,2915,2916,2917,2918,2920,2921,2922,2923,2924,2925,3140,3141,3142,3144,3145,3146,3147,3148,3149,3153,3154,3155,3156,3157,3158,3160,3161,3162,3163,3170,3171,3172,3173,3174,3176,3177,3178,3179,3180,3181,3396,3397,3398,3400,3401,3402,3403,3404,3405,3409,3410,3411,3412,3413,3414,3416,3417,3418,3419,3426,3427,3428,3429,3430,3432,3433,3434,3435,3436,3437,4420,4421,4422,4424,4425,4426,4427,4428,4429,4433,4434,4435,4436,4437,4438,4440,4441,4442,4443,4450,4451,4452,4453,4454,4456,4457,4458,4459,4460,4461,4676,4677,4678,4680,4681,4682,4683,4684,4685,4689,4690,4691,4692,4693,4694,4696,4697,4698,4699,4706,4707,4708,4709,4710,4712,4713,4714,4715,4716,4717,4932,4933,4934,4936,4937,4938,4939,4940,4941,4945,4946,4947,4948,4949,4950,4952,4953,4954,4955,4962,4963,4964,4965,4966,4968,4969,4970,4971,4972,4973,5188,5189,5190,5192,5193,5194,5195,5196,5197,5201,5202,5203,5204,5205,5206,5208,5209,5210,5211,5218,5219,5220,5221,5222,5224,5225,5226,5227,5228,5229,5444,5445,5446,5448,5449,5450,5451,5452,5453,5457,5458,5459,5460,5461,5462,5464,5465,5466,5467,5474,5475,5476,5477,5478,5480,5481,5482,5483,5484,5485,5700,5701,5702,5704,5705,5706,5707,5708,5709,5713,5714,5715,5716,5717,5718,5720,5721,5722,5723,5730,5731,5732,5733,5734,5736,5737,5738,5739,5740,5741,6468,6469,6470,6472,6473,6474,6475,6476,6477,6481,6482,6483,6484,6485,6486,6488,6489,6490,6491,6498,6499,6500,6501,6502,6504,6505,6506,6507,6508,6509,6724,6725,6726,6728,6729,6730,6731,6732,6733,6737,6738,6739,6740,6741,6742,6744,6745,6746,6747,6754,6755,6756,6757,6758,6760,6761,6762,6763,6764,6765,6980,6981,6982,6984,6985,6986,6987,6988,6989,6993,6994,6995,6996,6997,6998,7000,7001,7002,7003,7010,7011,7012,7013,7014,7016,7017,7018,7019,7020,7021,8772,8773,8774,8776,8777,8778,8779,8780,8781,8785,8786,8787,8788,8789,8790,8792,8793,8794,8795,8802,8803,8804,8805,8806,8808,8809,8810,8811,8812,8813,9028,9029,9030,9032,9033,9034,9035,9036,9037,9041,9042,9043,9044,9045,9046,9048,9049,9050,9051,9058,9059,9060,9061,9062,9064,9065,9066,9067,9068,9069,9284,9285,9286,9288,9289,9290,9291,9292,9293,9297,9298,9299,9300,9301,9302,9304,9305,9306,9307,9314,9315,9316,9317,9318,9320,9321,9322,9323,9324,9325,9540,9541,9542,9544,9545,9546,9547,9548,9549,9553,9554,9555,9556,9557,9558,9560,9561,9562,9563,9570,9571,9572,9573,9574,9576,9577,9578,9579,9580,9581,9796,9797,9798,9800,9801,9802,9803,9804,9805,9809,9810,9811,9812,9813,9814,9816,9817,9818,9819,9826,9827,9828,9829,9830,9832,9833,9834,9835,9836,9837,10564,10565,10566,10568,10569,10570,10571,10572,10573,10577,10578,10579,10580,10581,10582,10584,10585,10586,10587,10594,10595,10596,10597,10598,10600,10601,10602,10603,10604,10605,10820,10821,10822,10824,10825,10826,10827,10828,10829,10833,10834,10835,10836,10837,10838,10840,10841,10842,10843,10850,10851,10852,10853,10854,10856,10857,10858,10859,10860,10861,11076,11077,11078,11080,11081,11082,11083,11084,11085,11089,11090,11091,11092,11093,11094,11096,11097,11098,11099,11106,11107,11108,11109,11110,11112,11113,11114,11115,11116,11117,11332,11333,11334,11336,11337,11338,11339,11340,11341,11345,11346,11347,11348,11349,11350,11352,11353,11354,11355,11362,11363,11364,11365,11366,11368,11369,11370,11371,11372,11373,11588,11589,11590,11592,11593,11594,11595,11596,11597,11601,11602,11603,11604,11605,11606,11608,11609,11610,11611,11618,11619,11620,11621,11622,11624,11625,11626,11627,11628,11629,12612,12613,12614,12616,12617,12618,12619,12620,12621,12625,12626,12627,12628,12629,12630,12632,12633,12634,12635,12642,12643,12644,12645,12646,12648,12649,12650,12651,12652,12653,12868,12869,12870,12872,12873,12874,12875,12876,12877,12881,12882,12883,12884,12885,12886,12888,12889,12890,12891,12898,12899,12900,12901,12902,12904,12905,12906,12907,12908,12909,13124,13125,13126,13128,13129,13130,13131,13132,13133,13137,13138,13139,13140,13141,13142,13144,13145,13146,13147,13154,13155,13156,13157,13158,13160,13161,13162,13163,13164,13165,13380,13381,13382,13384,13385,13386,13387,13388,13389,13393,13394,13395,13396,13397,13398,13400,13401,13402,13403,13410,13411,13412,13413,13414,13416,13417,13418,13419,13420,13421,13636,13637,13638,13640,13641,13642,13643,13644,13645,13649,13650,13651,13652,13653,13654,13656,13657,13658,13659,13666,13667,13668,13669,13670,13672,13673,13674,13675,13676,13677,13892,13893,13894,13896,13897,13898,13899,13900,13901,13905,13906,13907,13908,13909,13910,13912,13913,13914,13915,13922,13923,13924,13925,13926,13928,13929,13930,13931,13932,13933]

private def choicesFor (b : Signs) := validWords.toList.idxOf (numericWord b)

private def unitsAt (j : Nat) : List Nat :=
  let w := validWords[j]?.getD 0
  [if w.testBit 0 then 2 else 3,
   if w.testBit 1 then 212 else 213,
   if w.testBit 2 then 394 else 395,
   if w.testBit 3 then 550 else 551,
   if w.testBit 4 then 682 else 683,
   if w.testBit 5 then 792 else 793,
   if w.testBit 6 then 882 else 883,
   if w.testBit 7 then 954 else 955,
   if w.testBit 8 then 1010 else 1011,
   if w.testBit 9 then 1052 else 1053,
   if w.testBit 10 then 1082 else 1083,
   if w.testBit 11 then 1102 else 1103,
   if w.testBit 12 then 1114 else 1115,
   if w.testBit 13 then 1120 else 1121]

private def declared (b : Signs) : List (Nat × Bool) :=
  [(1,b.b0),(106,b.b1),(197,b.b2),(275,b.b3),(341,b.b4),(396,b.b5),(441,b.b6),(477,b.b7),(505,b.b8),(526,b.b9),(541,b.b10),(551,b.b11),(557,b.b12),(560,b.b13)]

private def unitsOf (b : Signs) : List Nat :=
  (declared b).map (fun p => code p.1 p.2)

private def signsFromWord (w : Nat) : Signs :=
  ⟨w.testBit 0, w.testBit 1, w.testBit 2, w.testBit 3, w.testBit 4, w.testBit 5,
   w.testBit 6, w.testBit 7, w.testBit 8, w.testBit 9, w.testBit 10, w.testBit 11,
   w.testBit 12, w.testBit 13⟩

private def wordAllowed (w : Nat) : Bool := decide (Allowed (signsFromWord w))

private def lowHalfAllowed (w : Nat) : Prop :=
  ¬ (w.testBit 0 = true ∧ w.testBit 1 = true ∧ w.testBit 2 = true) ∧
  ¬ (w.testBit 1 = true ∧ w.testBit 2 = true ∧ w.testBit 3 = true) ∧
  ¬ (w.testBit 2 = true ∧ w.testBit 3 = true ∧ w.testBit 4 = true) ∧
  ¬ (w.testBit 3 = true ∧ w.testBit 4 = true ∧ w.testBit 5 = true) ∧
  ¬ (w.testBit 4 = true ∧ w.testBit 5 = true) ∧
  ¬ (w.testBit 0 = false ∧ w.testBit 1 = false ∧ w.testBit 2 = false ∧ w.testBit 3 = false) ∧
  ¬ (w.testBit 1 = false ∧ w.testBit 2 = false ∧ w.testBit 3 = false ∧ w.testBit 4 = false) ∧
  ¬ (w.testBit 2 = false ∧ w.testBit 3 = false ∧ w.testBit 4 = false ∧ w.testBit 5 = false)

private instance (w : Nat) : Decidable (lowHalfAllowed w) := by
  unfold lowHalfAllowed
  infer_instance

def lowWords : List Nat := [4,5,6,8,9,10,11,12,13,17,18,19,20,21,22,24,25,26,27,34,35,36,37,38,40,41,42,43,44,45]

private def highHalfAllowed (w : Nat) : Prop :=
  ¬ (w.testBit 0 = true ∧ w.testBit 1 = true ∧ w.testBit 2 = true) ∧
  ¬ (w.testBit 1 = true ∧ w.testBit 2 = true ∧ w.testBit 3 = true) ∧
  ¬ (w.testBit 2 = true ∧ w.testBit 3 = true ∧ w.testBit 4 = true) ∧
  ¬ (w.testBit 3 = true ∧ w.testBit 4 = true ∧ w.testBit 5 = true) ∧
  ¬ (w.testBit 0 = false ∧ w.testBit 1 = false ∧ w.testBit 2 = false) ∧
  ¬ (w.testBit 0 = false ∧ w.testBit 1 = false ∧ w.testBit 2 = false ∧ w.testBit 3 = false) ∧
  ¬ (w.testBit 1 = false ∧ w.testBit 2 = false ∧ w.testBit 3 = false ∧ w.testBit 4 = false) ∧
  ¬ (w.testBit 2 = false ∧ w.testBit 3 = false ∧ w.testBit 4 = false ∧ w.testBit 5 = false)

private instance (w : Nat) : Decidable (highHalfAllowed w) := by
  unfold highHalfAllowed
  infer_instance

def highWords : List Nat := [4,5,6,9,10,11,12,13,17,18,19,20,21,22,25,26,27,34,35,36,37,38,41,42,43,44,45,49,50,51,52,53,54]

private theorem low_checked :
    (List.range 64).filter (fun w => decide (lowHalfAllowed w)) = lowWords := by decide +kernel

private theorem high_checked :
    (List.range 64).filter (fun w => decide (highHalfAllowed w)) = highWords := by decide +kernel

private theorem low_bit (w i : Nat) (h : i < 6) : (w%64).testBit i = w.testBit i := by
  change (w%2^6).testBit i = _
  rw [Nat.testBit_mod_two_pow]
  simp [h]

private theorem high_bit (w i : Nat) : (w/256).testBit i = w.testBit (i+8) :=
  Nat.testBit_div_two_pow (n := 8) w i

private theorem word_parts {w : Nat} (ok : Allowed (signsFromWord w)) :
    w = 256*(w/256) + 64 + w%64 := by
  have b6 : w.testBit 6 = true := ok.1
  have b7 : w.testBit 7 = false := ok.2.1
  rw [Nat.testBit_eq_decide_div_mod_eq] at b6 b7
  have d6 : w / 64 % 2 = 1 := of_decide_eq_true b6
  have not1 : ¬ w / 128 % 2 = 1 := of_decide_eq_false b7
  have d7 : w / 128 % 2 = 0 := (Nat.mod_two_eq_zero_or_one _).resolve_right not1
  have cut6 : w/64/2 = w/128 := by rw [Nat.div_div_eq_div_mul]
  have cut7 : w/128/2 = w/256 := by rw [Nat.div_div_eq_div_mul]
  have q6 := Nat.mod_add_div (w/64) 2
  have q7 := Nat.mod_add_div (w/128) 2
  rw [d6,cut6] at q6
  rw [d7,cut7] at q7
  calc
    w = w%64 + 64*(w/64) := (Nat.mod_add_div w 64).symm
    _ = 256*(w/256) + 64 + w%64 := by rw [← q6, ← q7]; omega

private theorem allowed_halves {w : Nat} (ok : Allowed (signsFromWord w)) :
    lowHalfAllowed (w%64) ∧ highHalfAllowed (w/256) := by
  obtain ⟨b6,b7,t0,t1,t2,t3,t4,_,_,_,t8,t9,t10,t11,f0,f1,f2,_,_,_,_,f7,f8,f9,f10⟩ := ok
  constructor
  · unfold lowHalfAllowed
    rw [low_bit w 0 (by decide),low_bit w 1 (by decide),low_bit w 2 (by decide),
        low_bit w 3 (by decide),low_bit w 4 (by decide),low_bit w 5 (by decide)]
    exact ⟨t0,t1,t2,t3,fun pair => t4 ⟨pair.1,pair.2,b6⟩,f0,f1,f2⟩
  · unfold highHalfAllowed
    rw [high_bit w 0,high_bit w 1,high_bit w 2,high_bit w 3,high_bit w 4,high_bit w 5]
    exact ⟨t8,t9,t10,t11,fun triple => f7 ⟨b7,triple⟩,f8,f9,f10⟩

/- The original 990 entries, in order, as 33 blocks with the same 30 low digits. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem validWords_ordered_product :
    highWords.length = 33 ∧ lowWords.length = 30 ∧ validWords.size = 990 ∧
    validWords.toList = highWords.flatMap (fun hi => lowWords.map (fun lo => 256*hi + 64 + lo)) := by
  decide +kernel

theorem word_mem_of_allowed {w : Nat} (hw : w < 16384) (ha : wordAllowed w = true) :
    w ∈ validWords.toList := by
  have ok : Allowed (signsFromWord w) := of_decide_eq_true ha
  obtain ⟨lo,hi⟩ := allowed_halves ok
  have lowmem : w%64 ∈ lowWords := by
    rw [← low_checked]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)), decide_eq_true lo⟩
  have highmem : w/256 ∈ highWords := by
    rw [← high_checked]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true hi⟩
  rw [validWords_ordered_product.2.2.2]
  exact List.mem_flatMap.mpr ⟨w/256,highmem,List.mem_map.mpr ⟨w%64,lowmem,(word_parts ok).symm⟩⟩

private def pushSign (b : Bool) (n : Nat) : Nat := b.toNat + 2*n
private theorem sign_weight (b : Bool) (k : Nat) : (if b then k else 0) = k * b.toNat := by
  cases b <;> simp

private theorem pushSign_zero (b : Bool) (n : Nat) : (pushSign b n).testBit 0 = b := by
  cases b <;> simp [pushSign, Nat.testBit_zero, Nat.add_mod]

private theorem pushSign_succ (b : Bool) (n i : Nat) :
    (pushSign b n).testBit (i + 1) = n.testBit i := by
  have hd : pushSign b n / 2 = n := by
    cases b <;> simp only [pushSign, Bool.toNat_false, Bool.toNat_true] <;> omega
  rw [Nat.testBit_succ, hd]

private theorem pushSign_lt (b : Bool) {n k : Nat} (hn : n < k) : pushSign b n < 2*k := by
  cases b <;> simp only [pushSign, Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem numericWord_pack (b : Signs) : numericWord b = pushSign b.b0 (pushSign b.b1 (pushSign b.b2 (pushSign b.b3 (pushSign b.b4 (pushSign b.b5 (pushSign b.b6 (pushSign b.b7 (pushSign b.b8 (pushSign b.b9 (pushSign b.b10 (pushSign b.b11 (pushSign b.b12 (pushSign b.b13 (0)))))))))))))) := by
  simp only [numericWord, pushSign, sign_weight]
  omega

private theorem numericWord_bound (b : Signs) : numericWord b < 16384 := by
  rw [numericWord_pack]
  exact pushSign_lt b.b0 (pushSign_lt b.b1 (pushSign_lt b.b2 (pushSign_lt b.b3 (pushSign_lt b.b4 (pushSign_lt b.b5 (pushSign_lt b.b6 (pushSign_lt b.b7 (pushSign_lt b.b8 (pushSign_lt b.b9 (pushSign_lt b.b10 (pushSign_lt b.b11 (pushSign_lt b.b12 (pushSign_lt b.b13 (by decide : 0 < 1))))))))))))))

private theorem signs_numericWord (b : Signs) : signsFromWord (numericWord b) = b := by
  have h0 : (numericWord b).testBit 0 = b.b0 := by
    rw [numericWord_pack]
    exact pushSign_zero _ _
  have h1 : (numericWord b).testBit 1 = b.b1 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 0).trans (pushSign_zero _ _)
  have h2 : (numericWord b).testBit 2 = b.b2 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _))
  have h3 : (numericWord b).testBit 3 = b.b3 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 2).trans ((pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _)))
  have h4 : (numericWord b).testBit 4 = b.b4 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 3).trans ((pushSign_succ _ _ 2).trans ((pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _))))
  have h5 : (numericWord b).testBit 5 = b.b5 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 4).trans ((pushSign_succ _ _ 3).trans ((pushSign_succ _ _ 2).trans ((pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _)))))
  have h6 : (numericWord b).testBit 6 = b.b6 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 5).trans ((pushSign_succ _ _ 4).trans ((pushSign_succ _ _ 3).trans ((pushSign_succ _ _ 2).trans ((pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _))))))
  have h7 : (numericWord b).testBit 7 = b.b7 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 6).trans ((pushSign_succ _ _ 5).trans ((pushSign_succ _ _ 4).trans ((pushSign_succ _ _ 3).trans ((pushSign_succ _ _ 2).trans ((pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _)))))))
  have h8 : (numericWord b).testBit 8 = b.b8 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 7).trans ((pushSign_succ _ _ 6).trans ((pushSign_succ _ _ 5).trans ((pushSign_succ _ _ 4).trans ((pushSign_succ _ _ 3).trans ((pushSign_succ _ _ 2).trans ((pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _))))))))
  have h9 : (numericWord b).testBit 9 = b.b9 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 8).trans ((pushSign_succ _ _ 7).trans ((pushSign_succ _ _ 6).trans ((pushSign_succ _ _ 5).trans ((pushSign_succ _ _ 4).trans ((pushSign_succ _ _ 3).trans ((pushSign_succ _ _ 2).trans ((pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _)))))))))
  have h10 : (numericWord b).testBit 10 = b.b10 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 9).trans ((pushSign_succ _ _ 8).trans ((pushSign_succ _ _ 7).trans ((pushSign_succ _ _ 6).trans ((pushSign_succ _ _ 5).trans ((pushSign_succ _ _ 4).trans ((pushSign_succ _ _ 3).trans ((pushSign_succ _ _ 2).trans ((pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _))))))))))
  have h11 : (numericWord b).testBit 11 = b.b11 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 10).trans ((pushSign_succ _ _ 9).trans ((pushSign_succ _ _ 8).trans ((pushSign_succ _ _ 7).trans ((pushSign_succ _ _ 6).trans ((pushSign_succ _ _ 5).trans ((pushSign_succ _ _ 4).trans ((pushSign_succ _ _ 3).trans ((pushSign_succ _ _ 2).trans ((pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _)))))))))))
  have h12 : (numericWord b).testBit 12 = b.b12 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 11).trans ((pushSign_succ _ _ 10).trans ((pushSign_succ _ _ 9).trans ((pushSign_succ _ _ 8).trans ((pushSign_succ _ _ 7).trans ((pushSign_succ _ _ 6).trans ((pushSign_succ _ _ 5).trans ((pushSign_succ _ _ 4).trans ((pushSign_succ _ _ 3).trans ((pushSign_succ _ _ 2).trans ((pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _))))))))))))
  have h13 : (numericWord b).testBit 13 = b.b13 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 12).trans ((pushSign_succ _ _ 11).trans ((pushSign_succ _ _ 10).trans ((pushSign_succ _ _ 9).trans ((pushSign_succ _ _ 8).trans ((pushSign_succ _ _ 7).trans ((pushSign_succ _ _ 6).trans ((pushSign_succ _ _ 5).trans ((pushSign_succ _ _ 4).trans ((pushSign_succ _ _ 3).trans ((pushSign_succ _ _ 2).trans ((pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _)))))))))))))
  unfold signsFromWord
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

private theorem classify_of_mem (b : Signs) (hm : numericWord b ∈ validWords.toList) :
    choicesFor b < 990 ∧ unitsAt (choicesFor b) = unitsOf b := by
  have hi := List.idxOf_lt_length_of_mem hm
  have hn : validWords.size = 990 := by decide +kernel
  have hj : choicesFor b < validWords.size := by simpa [choicesFor] using hi
  have hv : validWords[choicesFor b] = numericWord b := by
    exact List.getElem_idxOf hi
  have hw : validWords[choicesFor b]?.getD 0 = numericWord b := by
    rw [Array.getElem?_eq_getElem hj, Option.getD_some, hv]
  refine ⟨hn ▸ hj, ?_⟩
  have e0 : (numericWord b).testBit 0 = b.b0 := congrArg Signs.b0 (signs_numericWord b)
  have e1 : (numericWord b).testBit 1 = b.b1 := congrArg Signs.b1 (signs_numericWord b)
  have e2 : (numericWord b).testBit 2 = b.b2 := congrArg Signs.b2 (signs_numericWord b)
  have e3 : (numericWord b).testBit 3 = b.b3 := congrArg Signs.b3 (signs_numericWord b)
  have e4 : (numericWord b).testBit 4 = b.b4 := congrArg Signs.b4 (signs_numericWord b)
  have e5 : (numericWord b).testBit 5 = b.b5 := congrArg Signs.b5 (signs_numericWord b)
  have e6 : (numericWord b).testBit 6 = b.b6 := congrArg Signs.b6 (signs_numericWord b)
  have e7 : (numericWord b).testBit 7 = b.b7 := congrArg Signs.b7 (signs_numericWord b)
  have e8 : (numericWord b).testBit 8 = b.b8 := congrArg Signs.b8 (signs_numericWord b)
  have e9 : (numericWord b).testBit 9 = b.b9 := congrArg Signs.b9 (signs_numericWord b)
  have e10 : (numericWord b).testBit 10 = b.b10 := congrArg Signs.b10 (signs_numericWord b)
  have e11 : (numericWord b).testBit 11 = b.b11 := congrArg Signs.b11 (signs_numericWord b)
  have e12 : (numericWord b).testBit 12 = b.b12 := congrArg Signs.b12 (signs_numericWord b)
  have e13 : (numericWord b).testBit 13 = b.b13 := congrArg Signs.b13 (signs_numericWord b)
  simp only [unitsAt, hw, unitsOf, declared, List.map_cons, List.map_nil, code, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13]

private theorem classify_given_table (mem : ∀ {w : Nat}, w < 16384 → wordAllowed w = true → w ∈ validWords.toList)
    (b : Signs) (ok : Allowed b) : choicesFor b < 990 ∧ unitsAt (choicesFor b) = unitsOf b := by
  apply classify_of_mem b
  apply mem (numericWord_bound b)
  simpa [wordAllowed, signs_numericWord] using ok

private theorem classify (b : Signs) (ok : Allowed b) :
    choicesFor b < 990 ∧ unitsAt (choicesFor b) = unitsOf b :=
  classify_given_table word_mem_of_allowed b ok

private theorem noThree {h : Table} (L : RowLaws h) {a b c d e : Point}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) :
    ¬ (h a b c = true ∧ h b c d = true ∧ h c d e = true) := by
  rintro ⟨p,q,r⟩
  have z := L.uStop (L.uIntro ab bc cd p q) de
  simp [r] at z

private theorem noFour {h : Table} (L : RowLaws h) {a b c d e f : Point}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f) :
    ¬ (h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) := by
  rintro ⟨p,q,r,t⟩
  have z := L.zStop (L.vGrow (L.vIntro ab bc cd p q) de r) ef
  simp [t] at z

private theorem allowed (h : Table) (L : RowLaws h) : Allowed (fromTable h) := by
  obtain ⟨p,_,_,q⟩ := L.central
  exact ⟨p,q,
noThree L (by decide : (0 : Point) < 1) (by decide : (1 : Point) < 2) (by decide : (2 : Point) < 3) (by decide : (3 : Point) < 4),
    noThree L (by decide : (1 : Point) < 2) (by decide : (2 : Point) < 3) (by decide : (3 : Point) < 4) (by decide : (4 : Point) < 5),
    noThree L (by decide : (2 : Point) < 3) (by decide : (3 : Point) < 4) (by decide : (4 : Point) < 5) (by decide : (5 : Point) < 6),
    noThree L (by decide : (3 : Point) < 4) (by decide : (4 : Point) < 5) (by decide : (5 : Point) < 6) (by decide : (6 : Point) < 7),
    noThree L (by decide : (4 : Point) < 5) (by decide : (5 : Point) < 6) (by decide : (6 : Point) < 7) (by decide : (7 : Point) < 8),
    noThree L (by decide : (5 : Point) < 6) (by decide : (6 : Point) < 7) (by decide : (7 : Point) < 8) (by decide : (8 : Point) < 9),
    noThree L (by decide : (6 : Point) < 7) (by decide : (7 : Point) < 8) (by decide : (8 : Point) < 9) (by decide : (9 : Point) < 10),
    noThree L (by decide : (7 : Point) < 8) (by decide : (8 : Point) < 9) (by decide : (9 : Point) < 10) (by decide : (10 : Point) < 11),
    noThree L (by decide : (8 : Point) < 9) (by decide : (9 : Point) < 10) (by decide : (10 : Point) < 11) (by decide : (11 : Point) < 12),
    noThree L (by decide : (9 : Point) < 10) (by decide : (10 : Point) < 11) (by decide : (11 : Point) < 12) (by decide : (12 : Point) < 13),
    noThree L (by decide : (10 : Point) < 11) (by decide : (11 : Point) < 12) (by decide : (12 : Point) < 13) (by decide : (13 : Point) < 14),
    noThree L (by decide : (11 : Point) < 12) (by decide : (12 : Point) < 13) (by decide : (13 : Point) < 14) (by decide : (14 : Point) < 15),
    noFour L (by decide : (0 : Point) < 1) (by decide : (1 : Point) < 2) (by decide : (2 : Point) < 3) (by decide : (3 : Point) < 4) (by decide : (4 : Point) < 5),
    noFour L (by decide : (1 : Point) < 2) (by decide : (2 : Point) < 3) (by decide : (3 : Point) < 4) (by decide : (4 : Point) < 5) (by decide : (5 : Point) < 6),
    noFour L (by decide : (2 : Point) < 3) (by decide : (3 : Point) < 4) (by decide : (4 : Point) < 5) (by decide : (5 : Point) < 6) (by decide : (6 : Point) < 7),
    noFour L (by decide : (3 : Point) < 4) (by decide : (4 : Point) < 5) (by decide : (5 : Point) < 6) (by decide : (6 : Point) < 7) (by decide : (7 : Point) < 8),
    noFour L (by decide : (4 : Point) < 5) (by decide : (5 : Point) < 6) (by decide : (6 : Point) < 7) (by decide : (7 : Point) < 8) (by decide : (8 : Point) < 9),
    noFour L (by decide : (5 : Point) < 6) (by decide : (6 : Point) < 7) (by decide : (7 : Point) < 8) (by decide : (8 : Point) < 9) (by decide : (9 : Point) < 10),
    noFour L (by decide : (6 : Point) < 7) (by decide : (7 : Point) < 8) (by decide : (8 : Point) < 9) (by decide : (9 : Point) < 10) (by decide : (10 : Point) < 11),
    noFour L (by decide : (7 : Point) < 8) (by decide : (8 : Point) < 9) (by decide : (9 : Point) < 10) (by decide : (10 : Point) < 11) (by decide : (11 : Point) < 12),
    noFour L (by decide : (8 : Point) < 9) (by decide : (9 : Point) < 10) (by decide : (10 : Point) < 11) (by decide : (11 : Point) < 12) (by decide : (12 : Point) < 13),
    noFour L (by decide : (9 : Point) < 10) (by decide : (10 : Point) < 11) (by decide : (11 : Point) < 12) (by decide : (12 : Point) < 13) (by decide : (13 : Point) < 14),
    noFour L (by decide : (10 : Point) < 11) (by decide : (11 : Point) < 12) (by decide : (12 : Point) < 13) (by decide : (13 : Point) < 14) (by decide : (14 : Point) < 15)⟩

private theorem table_units (h : Table) (L : RowLaws h) :
    Valid (valuation h) (caseDB base (unitsOf (fromTable h))) := by
  apply valid_more base (valid_of_rows h L)
  intro p hp
  simp only [declared, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lookup_value h (x := .orient 0 1 2) (by decide)
  · exact lookup_value h (x := .orient 1 2 3) (by decide)
  · exact lookup_value h (x := .orient 2 3 4) (by decide)
  · exact lookup_value h (x := .orient 3 4 5) (by decide)
  · exact lookup_value h (x := .orient 4 5 6) (by decide)
  · exact lookup_value h (x := .orient 5 6 7) (by decide)
  · exact lookup_value h (x := .orient 6 7 8) (by decide)
  · exact lookup_value h (x := .orient 7 8 9) (by decide)
  · exact lookup_value h (x := .orient 8 9 10) (by decide)
  · exact lookup_value h (x := .orient 9 10 11) (by decide)
  · exact lookup_value h (x := .orient 10 11 12) (by decide)
  · exact lookup_value h (x := .orient 11 12 13) (by decide)
  · exact lookup_value h (x := .orient 12 13 14) (by decide)
  · exact lookup_value h (x := .orient 13 14 15) (by decide)

private def selectedMask : Nat := 0x1e3fe3ffffff83403cd3c1000000fdfbf7efdfbf7efdfbf3efdf807cfcfcfcfcfcfcfcfcfcfcbc9c8cf88000000000007eff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfcfe7f3f9fc80000000000000007effbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfcffbfeffbfee00000fbbeefbbeffa7effbfeffbfeff0000007effdffbff7feffdffbff7feffdffbff7feffdffbff7fcffdff3ff7fef000fbdf7bef7defbff5feffdffbff7feffdff80087ef7dffbff7feffdffac087e0000000fdf000fdffdf000fdffdffdf000fdffdffdffdf000fdffdffdffdffdf0000007df7df7df7dffd7000fdffdffdffdffdffd70200007dffdffdffdffdffd7020fcf000800fdffdffdffdffd71f0feffc800000020000008007efc001000fdffefc001000fdffefff7e0008007efff7ffbffdf8000000fbf7dfbefdf7ffaf0004003f7ffbffdffefff5e0400004003f7ffbffdffefff5e040fcf8002001fbffdffefff7ffaf1f07f7ff2e0008006003f7ffbffdffebc7c1fdffcc7f6000000020000002000c0000008003000fdfc0008003000fdfff7f0002000c003f7ffdfff7f00000004001f7f7dfdf7ffd7c0008003000fdfff7ffdfff5f02000008003000fdfff7ffdfff5f0203f3f0002000c003f7ffdfff7ffd7c7c0fefff2f0002000c003f7ffdfff7ffd7c7c0fefff37fefc0008003000fdfff7ffdfff5f0f03fbffceffbffee0301cfbf0f0fcfffcfbfc3cff3fc77fdff7f7fdfffe14d4d5155cbfffefffbaebffd2aaaaa8aa828a8aa2aa0aa02ffffffffffffffcfffffffffeffffffffffffc011515455455500002efffffffffffffefffffffffcfffffffffffff219fdfb7ff7feaaa80d1f3fcffefff955501550263f8fffebfffffebffffffffcbffffffffffff219ffff7ff7fffffe831ffffffffffdfffd1ff8002777cdfcdff33ff05ffb2aa86223b8fffe3fffffe3ffffffffe3ffffffffffff059ddff7ff7ffffffa2fffffffffffffffd1ffb40e7f7fdffdfff3ffb7ffbaaa86809b3fcdfceff3fff35ffceffec6ffeec00741c7f061fdfb061fdff7ff069fdff7ff7ffc10777ddffdfff7ffe021fdff7ff7ffdfffc7fed021fdff7ff7ffcfffd7fef2aa1a020edfb7ff3ffdfffd7ffb3ffbf3ffbb000232ecfccffb7ffb1ffccbfec4bfee02ffff40000002000081ff001c1ff7ff001e1ff7fb7fec00505cd7ed7ff7ffa00081ff7ff7ffdfffc7fef001c1f37fb7ffc7ffd7fef2aa1a000c1f97fb3ffdfffd7fff3ffbf1ffbbc00202ccfccffb7ffb1ffecbfefcbfeef2ffffc00080a12f33fccbfcc5ff32ffb32ffb8cbffff0bffffc0000002000080a000080a02aa001c1f07fa7fec00505417c15f357f200080aa7fb7fedfffc7fe100081f07f37fcc7fcd5fe52aa1a00081f07f13fedffed7ff73ffbb3ffbbc0020280fc4ffb7ffb17fdcbfefcbfeef2fffff00080a02f13fecbfcc5ff72ffbf0ffbbcbffffcbffffe00080a12b12fccbfcc1ff32ffb32ffb8caffeecaffefd2bffffc26e93d0433f03c0e0311f0333ccf61c8f33f0300c0311f0311c03c0ccf33f0311c0361c0713d8723c0fc0f0300c0300c0300c0340c0300f0300c0301c4740f0311d03c0f01204034048311f0120c4761d8521c47334cfc0c0300c03c0c0300f0300c87c0c0b00e0300c8bc0c0b23f03c08020088a22882c088a229868288a229862388c00802008020088a0080280a02008022188e2380280a0280a0280c0300c0300c0300e0300c03c0c0300c0300c03c0c0300f03c0c0300c0300c0380c0300f03c0c4700f03c0f02008030080300d8600c0361f0200c0332ccf3380200a0280a0280c0300e0b00e0bc148b22ccf3348b32ccf33f0100501405014050000401004010040000c0300c0380c0300c0300c03c0c0300e0300c03c0c0300f03c0c0300e0300c03c0c0300f03c0c0302f03c0f00000030080300f0200c03c0f0200c0340d8761c4700d0741f03c0c0300e0302c03c088b02f03c088b22d8761f0322c8b23d8761f000080360d87c08cc20c0300c0300c03c0c0300d83c080300c8733ccc00c0310e4b61cce00c0320ccf33cce22c8922ccf33f136544501c02000038080000c0000c03c080000e0000c03c080300f03c080000c0000c03c080300f03c080300f03c0f00000030000300f0000c0340f0000c0340f03c004700f03c0f03c080200e0200c038080302e03c080322f03c0e0222c8321f03c0f000080300c83c0f002000000c0000c03c000300d036080300c87c0ccc00c0310e4b92e4a00c0312d8361f022208b22ccb32d87c04450100200e0200c0b2080300c872380300c8b21ccc00c0320ccf31cce0080300cc733f039608922ccf33ccf61f033300a02c0b33ccf33ccfc0d840080000e02000030000300f00000030000300f0000c03c0f02000030000300f0000c0380f0000c03c0f03c000000c0000c034000300d03c000100f0340f000040340f03c0f00008030080300e0200c0382f0200c0320c87c080300c83c0f03c000000c0380e0b82082000030000300c0000c0300e0000c0300d079200200c03c0e4b9200300d03c0f03c08882288320d8761d8511406000030000300c8200c0320e0a00c0360e0b9380200c8390d873300300c0332ccfc0f0200c0322cc333d8761ccc08c0300ccf31ccf33f032300000c0000c032200300e032100200c8b22cc400c0320c8332cc40000300c0331ccf9080300c8322dcf33e4b3300200c0322c8733ccf33c8c00c0322ccf33ccf33ccf33f000000000c00000020000000e00000020000000e000000380e00000020000000e000000380e000000300c038000000000004030000100c030000100c0300d000040300c43c0f00000020000200e000000380e000000380e038000200e0380f03c000000c0300c0340080000010000000c000040300e000040300c036100000c0320d873300100c4310f03c09800080320c83c0f0111404000020000200e000080380e000000380e03c000200c0360f03c000000c0330ccbc0ccc0080320c8330f0392ccc0000300c8330ccf33f038200000c00008038000200c8bc000200c8322f000080320e0330f000000300c8330e433300200cc330ccb33e4b6100000c0330cc733cc761e080080322ccf31ccf33ccf33e48000020000300e000084320c880080382e032000210c8b80c873300000c0310c4330d840080330cc392f03c0c4c0080320c8331cc332d87c000000c8331ccf33ccf33e4b3300000c8b33ccf33ccf33ccf33d8c00000000000000000000008000000000000008000000200c0000000000000080000002008000000300c038000000000000000000000000000000040300c000000100c0300c000000000000008000000200e0000002008038000000a0380e03800000000200c030008000000000000080000002008000000300c03000000000200c03000000040100c03408000000200e0380e01114040000000000008000000200c000000200e03800000080380e03800000040300c0380e000000200e0380f03c0d000000100c0380f03c0d038000000000000020000000802800000080300c000000200c0380f000000100c0300d03000000088380e03c0f03c00000000300c03c0f0340f000000300c0380f03c0f03c0f000000000000008800000200e000000200e03800000080300e03800000000200c03c0e000000200e0380f03c0c400000200c0380f03c0d038000000c0380e03c0f0390f03c00000080320c8b40f0390f03c0f000000000000008800000200e400000230cc3300000088330cc3900000000310e4390e000000220e4330ccb32d000000320cc330cc330cc7820000088330cc332cc331ccf610000088332cc332ccb31ccf33f000000220ccb32ccb22ccf33ccf61d8400000000000000000000008000000000000008000000200800000000000000800000020080000002008828000000000000000000000000000000000000000000010040300c0000000000000080000002008000000200802800000080200a03800000000000802000800000000000008000000200800000020080200000000000000000000004010040300800000020080380e01004040000000000008000000200800000020080200000008020080200000004010040300c00000020080380e0380c400000000c0300c0300d038000000000000020000000802000000080200800000020088200c80000000040100c03000000080280a0380f03100000000300c0300c0340e000000200c0300e0320d03c0f000000000000008000000200800000020080200000008020080320000000000040300c00000020088380e0380c40000000040300c0300d03800000080320c0380e0340f03c00000080200c8300c0340f03c0f000000000000008000000200800000020080220000008020088300000000000040100c00000020088280e0380c00000020080300c0300d03800000080200c8320e0340f03c00000080220c8380e0300f03c0f00000020088300c8320d0360d8360f000000000000008000000200880000020088280000008022088320000000000000100c00000020088220c8b82c00000020080200c8300c4380000008022088320c8310e0361000008022088322c8300e0361d84000020088320c8322c4333cc360d840000200c0320c8b22c4333ccb92e4bc0
private def selectedBase := E107VerifiedSelection.select selectedMask base
private def selectedRaw := E107VerifiedSelection.select selectedMask raw

private def complete (i : Fin 990) : Prop :=
  caseResult selectedBase selectedRaw (unitsAt i.val) (OMA.E107ReachChoices.branchLiterals i.val) = empty

private instance (i : Fin 990) : Decidable (complete i) := by
  unfold complete
  infer_instance

theorem target_from_checks (allCases : ∀ i : Fin 990, complete i) :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  apply target_of_rows
  intro h L
  let b := fromTable h
  obtain ⟨bound,eq⟩ := classify b (allowed h L)
  let i : Fin 990 := ⟨choicesFor b,bound⟩
  have invalid := case_unsat (v := valuation h) selectedBase selectedRaw (unitsAt i.val)
    (OMA.E107ReachChoices.branchLiterals i.val) (allCases i)
  apply invalid
  change Valid (valuation h) (caseDB selectedBase (unitsAt (choicesFor b)))
  rw [eq]
  exact E107VerifiedSelection.all_selected_append (table_units h L) selectedMask


#print axioms target_from_checks
end OMA.E107CompactProof
