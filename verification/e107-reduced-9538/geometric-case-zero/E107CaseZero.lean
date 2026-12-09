import Init

namespace OMA.E107ReachBridge

abbrev Point := Fin 16
abbrev Small := Fin 15
abbrev Table := Point → Point → Point → Bool
abbrev Prefix := Small → Small → Small → Bool
abbrev Pair := Small × Small

def Packet (x y z w : Bool) : Prop :=
  (x = y ∧ y = z) ∨ (x = y ∧ z = w) ∨ (y = z ∧ z = w)
def Quad (h : Table) (s : Bool) (a c d : Point) : Prop :=
  ∃ b, a < b ∧ b < c ∧ c < d ∧ h a b c = s ∧ h b c d = s

def Five (h : Table) (s : Bool) (a d e : Point) : Prop :=
  ∃ b c, a < b ∧ b < c ∧ c < d ∧ d < e ∧ h a b c = s ∧ h b c d = s ∧ h c d e = s

def Six (h : Table) (s : Bool) (a e f : Point) : Prop :=
  ∃ b c d, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    h a b c = s ∧ h b c d = s ∧ h c d e = s ∧ h d e f = s

structure Laws (h : Table) : Prop where
  packet {a b c d : Point} : a < b → b < c → c < d →
    Packet (h a b c) (h a b d) (h a c d) (h b c d)
  noPos {a d e : Point} : Five h true a d e → False
  noNeg {a e f : Point} : Six h false a e f → False
  apart44 {a c d z : Point} : Quad h true a c z → Quad h false a d z → False
  apart35 {a b d z : Point} : a < b → b < z → h a b z = true → Five h false a d z → False
  central : h 6 7 8 = true ∧ h 6 7 9 = true ∧ h 6 8 9 = false ∧ h 7 8 9 = false
def NonAlternating (x y z : Bool) : Prop :=
  (x = false ∨ y = true ∨ z = false) ∧ (x = true ∨ y = false ∨ z = true)

structure RowLaws (h : Table) : Prop where
  packet {a b c d : Point} : a < b → b < c → c < d →
    NonAlternating (h a b d) (h a c d) (h b c d) ∧
    NonAlternating (h a b c) (h a c d) (h b c d) ∧
    NonAlternating (h a b c) (h a b d) (h b c d) ∧
    NonAlternating (h a b c) (h a b d) (h a c d)
  uIntro {a b c d : Point} : a < b → b < c → c < d →
    h a b c = true → h b c d = true → Quad h true a c d
  vIntro {a b c d : Point} : a < b → b < c → c < d →
    h a b c = false → h b c d = false → Quad h false a c d
  uFlag {a c d : Point} : Quad h true a c d → ∃ i, Quad h true a i d
  vNoFlag {a c d : Point} : Quad h false a c d → ¬ ∃ i, Quad h true a i d
  uTurn {a c d : Point} : Quad h true a c d → h a c d = true
  vTurn {a c d : Point} : Quad h false a c d → h a c d = false
  uStop {a c d e : Point} : Quad h true a c d → d < e → h c d e = false
  vGrow {a c d e : Point} : Quad h false a c d → d < e → h c d e = false → Five h false a d e
  zNoTurn {a b d e : Point} : Five h false a d e → a < b → b < e → h a b e = false
  zStop {a d e f : Point} : Five h false a d e → e < f → h d e f = true
  central : h 6 7 8 = true ∧ h 6 7 9 = true ∧ h 6 8 9 = false ∧ h 7 8 9 = false

end OMA.E107ReachBridge

namespace OMA.E107ReachCNF
open OMA.E107ReachBridge
inductive Atom where
  | unused
  | orient (a b c : Point)
  | upper (a c d : Point)
  | lower (a c d : Point)
  | endpoint (a d : Point)
  | five (a d e : Point)
  deriving Inhabited, DecidableEq
private def pairs (n : Nat) := n * (n-1) / 2
private def triples (n : Nat) := n * (n-1) * (n-2) / 6

private def lexTriple (n a b c : Nat) : Nat :=
  triples n - triples (n-a) + (pairs (n-1-a) - pairs (n-b)) + (c-b)

private def shortChainId (a c d : Point) :=
  561 + 2 * (lexTriple 15 a.val (c.val-1) (d.val-1) - 1)

private def endpointId (a d : Point) :=
  1471 + (455 - triples (15-a.val)) + (pairs (14-a.val) - pairs (17-d.val))

def Atom.index : Atom → Nat
  | .unused => 0
  | .orient a b c => lexTriple 16 a.val b.val c.val
  | .upper a c d => shortChainId a c d
  | .lower a c d => shortChainId a c d + 1
  | .endpoint a d => endpointId a d
  | .five a d e => endpointId a d + (e.val-d.val)
private inductive Row where
  | packet (a b c d : Point) («omit» : Fin 4) (s : Bool)
  | start (a b c d : Point) (s : Bool)
  | flag (a c d : Point) (s : Bool)
  | turn (a c d : Point) (s : Bool)
  | extend (a c d e : Point) (s : Bool)
  | avoid (a d e b : Point)
  | stop (a d e f : Point)
  | central (i : Fin 4)

private abbrev Lit := Atom × Bool
private def chainAtom (s : Bool) (a c d : Point) : Atom :=
  if s then .upper a c d else .lower a c d

private def Row.lits : Row → List Lit
  | .packet a b c d «omit» s =>
    let x := Atom.orient a b c
    let y := Atom.orient a b d
    let z := Atom.orient a c d
    let w := Atom.orient b c d
    match «omit».val with
    | 0 => [(y,s),(z,!s),(w,s)]
    | 1 => [(x,s),(z,!s),(w,s)]
    | 2 => [(x,s),(y,!s),(w,s)]
    | _ => [(x,s),(y,!s),(z,s)]
  | .start a b c d s =>
    [(.orient a b c,!s),(.orient b c d,!s),(chainAtom s a c d,true)]
  | .flag a c d s => [(chainAtom s a c d,false),(.endpoint a d,s)]
  | .turn a c d s => [(chainAtom s a c d,false),(.orient a c d,s)]
  | .extend a c d e true => [(.upper a c d,false),(.orient c d e,false)]
  | .extend a c d e false => [(.lower a c d,false),(.orient c d e,true),(.five a d e,true)]
  | .avoid a d e b => [(.five a d e,false),(.orient a b e,false)]
  | .stop a d e f => [(.five a d e,false),(.orient d e f,true)]
  | .central i => match i.val with
    | 0 => [(.orient 6 7 8,true)]
    | 1 => [(.orient 6 7 9,true)]
    | 2 => [(.orient 6 8 9,false)]
    | _ => [(.orient 7 8 9,false)]

end OMA.E107ReachCNF

namespace OMA.E107TraceSolver
def code (i : Nat) (b : Bool) := if b then 2*i else 2*i+1

end OMA.E107TraceSolver

namespace OMA.E107CompactProof
open OMA.E107ReachBridge OMA.E107TraceSolver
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

private def validWords : Array Nat := #[1092,1093,1094,1096,1097,1098,1099,1100,1101,1105,1106,1107,1108,1109,1110,1112,1113,1114,1115,1122,1123,1124,1125,1126,1128,1129,1130,1131,1132,1133,1348,1349,1350,1352,1353,1354,1355,1356,1357,1361,1362,1363,1364,1365,1366,1368,1369,1370,1371,1378,1379,1380,1381,1382,1384,1385,1386,1387,1388,1389,1604,1605,1606,1608,1609,1610,1611,1612,1613,1617,1618,1619,1620,1621,1622,1624,1625,1626,1627,1634,1635,1636,1637,1638,1640,1641,1642,1643,1644,1645,2372,2373,2374,2376,2377,2378,2379,2380,2381,2385,2386,2387,2388,2389,2390,2392,2393,2394,2395,2402,2403,2404,2405,2406,2408,2409,2410,2411,2412,2413,2628,2629,2630,2632,2633,2634,2635,2636,2637,2641,2642,2643,2644,2645,2646,2648,2649,2650,2651,2658,2659,2660,2661,2662,2664,2665,2666,2667,2668,2669,2884,2885,2886,2888,2889,2890,2891,2892,2893,2897,2898,2899,2900,2901,2902,2904,2905,2906,2907,2914,2915,2916,2917,2918,2920,2921,2922,2923,2924,2925,3140,3141,3142,3144,3145,3146,3147,3148,3149,3153,3154,3155,3156,3157,3158,3160,3161,3162,3163,3170,3171,3172,3173,3174,3176,3177,3178,3179,3180,3181,3396,3397,3398,3400,3401,3402,3403,3404,3405,3409,3410,3411,3412,3413,3414,3416,3417,3418,3419,3426,3427,3428,3429,3430,3432,3433,3434,3435,3436,3437,4420,4421,4422,4424,4425,4426,4427,4428,4429,4433,4434,4435,4436,4437,4438,4440,4441,4442,4443,4450,4451,4452,4453,4454,4456,4457,4458,4459,4460,4461,4676,4677,4678,4680,4681,4682,4683,4684,4685,4689,4690,4691,4692,4693,4694,4696,4697,4698,4699,4706,4707,4708,4709,4710,4712,4713,4714,4715,4716,4717,4932,4933,4934,4936,4937,4938,4939,4940,4941,4945,4946,4947,4948,4949,4950,4952,4953,4954,4955,4962,4963,4964,4965,4966,4968,4969,4970,4971,4972,4973,5188,5189,5190,5192,5193,5194,5195,5196,5197,5201,5202,5203,5204,5205,5206,5208,5209,5210,5211,5218,5219,5220,5221,5222,5224,5225,5226,5227,5228,5229,5444,5445,5446,5448,5449,5450,5451,5452,5453,5457,5458,5459,5460,5461,5462,5464,5465,5466,5467,5474,5475,5476,5477,5478,5480,5481,5482,5483,5484,5485,5700,5701,5702,5704,5705,5706,5707,5708,5709,5713,5714,5715,5716,5717,5718,5720,5721,5722,5723,5730,5731,5732,5733,5734,5736,5737,5738,5739,5740,5741,6468,6469,6470,6472,6473,6474,6475,6476,6477,6481,6482,6483,6484,6485,6486,6488,6489,6490,6491,6498,6499,6500,6501,6502,6504,6505,6506,6507,6508,6509,6724,6725,6726,6728,6729,6730,6731,6732,6733,6737,6738,6739,6740,6741,6742,6744,6745,6746,6747,6754,6755,6756,6757,6758,6760,6761,6762,6763,6764,6765,6980,6981,6982,6984,6985,6986,6987,6988,6989,6993,6994,6995,6996,6997,6998,7000,7001,7002,7003,7010,7011,7012,7013,7014,7016,7017,7018,7019,7020,7021,8772,8773,8774,8776,8777,8778,8779,8780,8781,8785,8786,8787,8788,8789,8790,8792,8793,8794,8795,8802,8803,8804,8805,8806,8808,8809,8810,8811,8812,8813,9028,9029,9030,9032,9033,9034,9035,9036,9037,9041,9042,9043,9044,9045,9046,9048,9049,9050,9051,9058,9059,9060,9061,9062,9064,9065,9066,9067,9068,9069,9284,9285,9286,9288,9289,9290,9291,9292,9293,9297,9298,9299,9300,9301,9302,9304,9305,9306,9307,9314,9315,9316,9317,9318,9320,9321,9322,9323,9324,9325,9540,9541,9542,9544,9545,9546,9547,9548,9549,9553,9554,9555,9556,9557,9558,9560,9561,9562,9563,9570,9571,9572,9573,9574,9576,9577,9578,9579,9580,9581,9796,9797,9798,9800,9801,9802,9803,9804,9805,9809,9810,9811,9812,9813,9814,9816,9817,9818,9819,9826,9827,9828,9829,9830,9832,9833,9834,9835,9836,9837,10564,10565,10566,10568,10569,10570,10571,10572,10573,10577,10578,10579,10580,10581,10582,10584,10585,10586,10587,10594,10595,10596,10597,10598,10600,10601,10602,10603,10604,10605,10820,10821,10822,10824,10825,10826,10827,10828,10829,10833,10834,10835,10836,10837,10838,10840,10841,10842,10843,10850,10851,10852,10853,10854,10856,10857,10858,10859,10860,10861,11076,11077,11078,11080,11081,11082,11083,11084,11085,11089,11090,11091,11092,11093,11094,11096,11097,11098,11099,11106,11107,11108,11109,11110,11112,11113,11114,11115,11116,11117,11332,11333,11334,11336,11337,11338,11339,11340,11341,11345,11346,11347,11348,11349,11350,11352,11353,11354,11355,11362,11363,11364,11365,11366,11368,11369,11370,11371,11372,11373,11588,11589,11590,11592,11593,11594,11595,11596,11597,11601,11602,11603,11604,11605,11606,11608,11609,11610,11611,11618,11619,11620,11621,11622,11624,11625,11626,11627,11628,11629,12612,12613,12614,12616,12617,12618,12619,12620,12621,12625,12626,12627,12628,12629,12630,12632,12633,12634,12635,12642,12643,12644,12645,12646,12648,12649,12650,12651,12652,12653,12868,12869,12870,12872,12873,12874,12875,12876,12877,12881,12882,12883,12884,12885,12886,12888,12889,12890,12891,12898,12899,12900,12901,12902,12904,12905,12906,12907,12908,12909,13124,13125,13126,13128,13129,13130,13131,13132,13133,13137,13138,13139,13140,13141,13142,13144,13145,13146,13147,13154,13155,13156,13157,13158,13160,13161,13162,13163,13164,13165,13380,13381,13382,13384,13385,13386,13387,13388,13389,13393,13394,13395,13396,13397,13398,13400,13401,13402,13403,13410,13411,13412,13413,13414,13416,13417,13418,13419,13420,13421,13636,13637,13638,13640,13641,13642,13643,13644,13645,13649,13650,13651,13652,13653,13654,13656,13657,13658,13659,13666,13667,13668,13669,13670,13672,13673,13674,13675,13676,13677,13892,13893,13894,13896,13897,13898,13899,13900,13901,13905,13906,13907,13908,13909,13910,13912,13913,13914,13915,13922,13923,13924,13925,13926,13928,13929,13930,13931,13932,13933]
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
private def selectedMask : Nat := 0x1e3fe3ffffff83403cd3c1000000fdfbf7efdfbf7efdfbf3efdf807cfcfcfcfcfcfcfcfcfcfcbc9c8cf88000000000007eff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfcfe7f3f9fc80000000000000007effbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfcffbfeffbfee00000fbbeefbbeffa7effbfeffbfeff0000007effdffbff7feffdffbff7feffdffbff7feffdffbff7fcffdff3ff7fef000fbdf7bef7defbff5feffdffbff7feffdff80087ef7dffbff7feffdffac087e0000000fdf000fdffdf000fdffdffdf000fdffdffdffdf000fdffdffdffdffdf0000007df7df7df7dffd7000fdffdffdffdffdffd70200007dffdffdffdffdffd7020fcf000800fdffdffdffdffd71f0feffc800000020000008007efc001000fdffefc001000fdffefff7e0008007efff7ffbffdf8000000fbf7dfbefdf7ffaf0004003f7ffbffdffefff5e0400004003f7ffbffdffefff5e040fcf8002001fbffdffefff7ffaf1f07f7ff2e0008006003f7ffbffdffebc7c1fdffcc7f6000000020000002000c0000008003000fdfc0008003000fdfff7f0002000c003f7ffdfff7f00000004001f7f7dfdf7ffd7c0008003000fdfff7ffdfff5f02000008003000fdfff7ffdfff5f0203f3f0002000c003f7ffdfff7ffd7c7c0fefff2f0002000c003f7ffdfff7ffd7c7c0fefff37fefc0008003000fdfff7ffdfff5f0f03fbffceffbffee0301cfbf0f0fcfffcfbfc3cff3fc77fdff7f7fdfffe14d4d5155cbfffefffbaebffd2aaaaa8aa828a8aa2aa0aa02ffffffffffffffcfffffffffeffffffffffffc011515455455500002efffffffffffffefffffffffcfffffffffffff219fdfb7ff7feaaa80d1f3fcffefff955501550263f8fffebfffffebffffffffcbffffffffffff219ffff7ff7fffffe831ffffffffffdfffd1ff8002777cdfcdff33ff05ffb2aa86223b8fffe3fffffe3ffffffffe3ffffffffffff059ddff7ff7ffffffa2fffffffffffffffd1ffb40e7f7fdffdfff3ffb7ffbaaa86809b3fcdfceff3fff35ffceffec6ffeec00741c7f061fdfb061fdff7ff069fdff7ff7ffc10777ddffdfff7ffe021fdff7ff7ffdfffc7fed021fdff7ff7ffcfffd7fef2aa1a020edfb7ff3ffdfffd7ffb3ffbf3ffbb000232ecfccffb7ffb1ffccbfec4bfee02ffff40000002000081ff001c1ff7ff001e1ff7fb7fec00505cd7ed7ff7ffa00081ff7ff7ffdfffc7fef001c1f37fb7ffc7ffd7fef2aa1a000c1f97fb3ffdfffd7fff3ffbf1ffbbc00202ccfccffb7ffb1ffecbfefcbfeef2ffffc00080a12f33fccbfcc5ff32ffb32ffb8cbffff0bffffc0000002000080a000080a02aa001c1f07fa7fec00505417c15f357f200080aa7fb7fedfffc7fe100081f07f37fcc7fcd5fe52aa1a00081f07f13fedffed7ff73ffbb3ffbbc0020280fc4ffb7ffb17fdcbfefcbfeef2fffff00080a02f13fecbfcc5ff72ffbf0ffbbcbffffcbffffe00080a12b12fccbfcc1ff32ffb32ffb8caffeecaffefd2bffffc26e93d0433f03c0e0311f0333ccf61c8f33f0300c0311f0311c03c0ccf33f0311c0361c0713d8723c0fc0f0300c0300c0300c0340c0300f0300c0301c4740f0311d03c0f01204034048311f0120c4761d8521c47334cfc0c0300c03c0c0300f0300c87c0c0b00e0300c8bc0c0b23f03c08020088a22882c088a229868288a229862388c00802008020088a0080280a02008022188e2380280a0280a0280c0300c0300c0300e0300c03c0c0300c0300c03c0c0300f03c0c0300c0300c0380c0300f03c0c4700f03c0f02008030080300d8600c0361f0200c0332ccf3380200a0280a0280c0300e0b00e0bc148b22ccf3348b32ccf33f0100501405014050000401004010040000c0300c0380c0300c0300c03c0c0300e0300c03c0c0300f03c0c0300e0300c03c0c0300f03c0c0302f03c0f00000030080300f0200c03c0f0200c0340d8761c4700d0741f03c0c0300e0302c03c088b02f03c088b22d8761f0322c8b23d8761f000080360d87c08cc20c0300c0300c03c0c0300d83c080300c8733ccc00c0310e4b61cce00c0320ccf33cce22c8922ccf33f136544501c02000038080000c0000c03c080000e0000c03c080300f03c080000c0000c03c080300f03c080300f03c0f00000030000300f0000c0340f0000c0340f03c004700f03c0f03c080200e0200c038080302e03c080322f03c0e0222c8321f03c0f000080300c83c0f002000000c0000c03c000300d036080300c87c0ccc00c0310e4b92e4a00c0312d8361f022208b22ccb32d87c04450100200e0200c0b2080300c872380300c8b21ccc00c0320ccf31cce0080300cc733f039608922ccf33ccf61f033300a02c0b33ccf33ccfc0d840080000e02000030000300f00000030000300f0000c03c0f02000030000300f0000c0380f0000c03c0f03c000000c0000c034000300d03c000100f0340f000040340f03c0f00008030080300e0200c0382f0200c0320c87c080300c83c0f03c000000c0380e0b82082000030000300c0000c0300e0000c0300d079200200c03c0e4b9200300d03c0f03c08882288320d8761d8511406000030000300c8200c0320e0a00c0360e0b9380200c8390d873300300c0332ccfc0f0200c0322cc333d8761ccc08c0300ccf31ccf33f032300000c0000c032200300e032100200c8b22cc400c0320c8332cc40000300c0331ccf9080300c8322dcf33e4b3300200c0322c8733ccf33c8c00c0322ccf33ccf33ccf33f000000000c00000020000000e00000020000000e000000380e00000020000000e000000380e000000300c038000000000004030000100c030000100c0300d000040300c43c0f00000020000200e000000380e000000380e038000200e0380f03c000000c0300c0340080000010000000c000040300e000040300c036100000c0320d873300100c4310f03c09800080320c83c0f0111404000020000200e000080380e000000380e03c000200c0360f03c000000c0330ccbc0ccc0080320c8330f0392ccc0000300c8330ccf33f038200000c00008038000200c8bc000200c8322f000080320e0330f000000300c8330e433300200cc330ccb33e4b6100000c0330cc733cc761e080080322ccf31ccf33ccf33e48000020000300e000084320c880080382e032000210c8b80c873300000c0310c4330d840080330cc392f03c0c4c0080320c8331cc332d87c000000c8331ccf33ccf33e4b3300000c8b33ccf33ccf33ccf33d8c00000000000000000000008000000000000008000000200c0000000000000080000002008000000300c038000000000000000000000000000000040300c000000100c0300c000000000000008000000200e0000002008038000000a0380e03800000000200c030008000000000000080000002008000000300c03000000000200c03000000040100c03408000000200e0380e01114040000000000008000000200c000000200e03800000080380e03800000040300c0380e000000200e0380f03c0d000000100c0380f03c0d038000000000000020000000802800000080300c000000200c0380f000000100c0300d03000000088380e03c0f03c00000000300c03c0f0340f000000300c0380f03c0f03c0f000000000000008800000200e000000200e03800000080300e03800000000200c03c0e000000200e0380f03c0c400000200c0380f03c0d038000000c0380e03c0f0390f03c00000080320c8b40f0390f03c0f000000000000008800000200e400000230cc3300000088330cc3900000000310e4390e000000220e4330ccb32d000000320cc330cc330cc7820000088330cc332cc331ccf610000088332cc332ccb31ccf33f000000220ccb32ccb22ccf33ccf61d8400000000000000000000008000000000000008000000200800000000000000800000020080000002008828000000000000000000000000000000000000000000010040300c0000000000000080000002008000000200802800000080200a03800000000000802000800000000000008000000200800000020080200000000000000000000004010040300800000020080380e01004040000000000008000000200800000020080200000008020080200000004010040300c00000020080380e0380c400000000c0300c0300d038000000000000020000000802000000080200800000020088200c80000000040100c03000000080280a0380f03100000000300c0300c0340e000000200c0300e0320d03c0f000000000000008000000200800000020080200000008020080320000000000040300c00000020088380e0380c40000000040300c0300d03800000080320c0380e0340f03c00000080200c8300c0340f03c0f000000000000008000000200800000020080220000008020088300000000000040100c00000020088280e0380c00000020080300c0300d03800000080200c8320e0340f03c00000080220c8380e0300f03c0f00000020088300c8320d0360d8360f000000000000008000000200880000020088280000008022088320000000000000100c00000020088220c8b82c00000020080200c8300c4380000008022088320c8310e0361000008022088322c8300e0361d84000020088320c8322c4333cc360d840000200c0320c8b22c4333ccb92e4bc0

end OMA.E107CompactProof

namespace OMA.E107CaseZero
open OMA.E107ReachBridge

/-- The five unit assumptions consumed by the case-zero proof. -/
def FiveFalse (h : Table) : Prop :=
  h 3 4 5 = false ∧ h 4 5 6 = false ∧ h 5 6 7 = false ∧
  h 8 9 10 = false ∧ h 9 10 11 = false

/-- A negative five-chain ending in (d,e) and one starting at d and ending
at a later f force opposite signs on the shared triple (d,e,f). -/
theorem incompatible_fives_of_laws {h : Table} (L : Laws h) {a d e t f : Point}
    (first : Five h false a d e) (second : Five h false d t f) (hef : e < f) : False := by
  obtain ⟨b,c,hab,hbc,hcd,hde,h₁,h₂,h₃⟩ := first
  cases pivot : h d e f with
  | false => exact L.noNeg (show Six h false a e f from
      ⟨b,c,d,hab,hbc,hcd,hde,hef,h₁,h₂,h₃,pivot⟩)
  | true => exact L.apart35 hde hef pivot second

theorem incompatible_fives_of_row_laws {h : Table} (L : RowLaws h) {a d e t f : Point}
    (first : Five h false a d e) (second : Five h false d t f) (hef : e < f) : False := by
  have trueSign := L.zStop first hef
  obtain ⟨_,_,_,_,_,hde,_⟩ := first
  have falseSign := L.zNoTurn second hde hef
  exact Bool.noConfusion (trueSign.symm.trans falseSign)

private theorem chains_of_five_false {h : Table} (central : h 6 8 9 = false)
    (hs : FiveFalse h) : Five h false 3 6 7 ∧ Five h false 6 10 11 := by
  obtain ⟨s3, s4, s5, s8, s9⟩ := hs
  exact ⟨⟨4,5,by decide,by decide,by decide,by decide,s3,s4,s5⟩,
    ⟨8,9,by decide,by decide,by decide,by decide,central,s8,s9⟩⟩

theorem laws_refute {h : Table} (L : Laws h) (hs : FiveFalse h) : False := by
  obtain ⟨left,right⟩ := chains_of_five_false L.central.2.2.1 hs
  exact incompatible_fives_of_laws L left right (by decide)

theorem row_laws_refute {h : Table} (L : RowLaws h) (hs : FiveFalse h) : False := by
  obtain ⟨left,right⟩ := chains_of_five_false L.central.2.2.1 hs
  exact incompatible_fives_of_row_laws L left right (by decide)

/-- The seven original signed DIMACS clauses are individually explicit. -/
theorem seven_clauses_refute (v : Nat → Prop)
    (avoid : ¬ v 1850 ∨ ¬ v 444)
    (stop : ¬ v 1707 ∨ v 444)
    (extendR : ¬ v 1318 ∨ v 526 ∨ v 1850)
    (extendL : ¬ v 1032 ∨ v 396 ∨ v 1707)
    (startR : v 449 ∨ v 505 ∨ v 1318)
    (startL : v 275 ∨ v 341 ∨ v 1032)
    (central : ¬ v 449)
    (u3 : ¬ v 275) (u4 : ¬ v 341) (u5 : ¬ v 396) (u8 : ¬ v 505) (u9 : ¬ v 526) :
    False := by
  have left := (startL.resolve_left u3).resolve_left u4
  have right := (startR.resolve_left central).resolve_left u8
  have grownL := (extendL.resolve_left (fun hn => hn left)).resolve_left u5
  have grownR := (extendR.resolve_left (fun hn => hn right)).resolve_left u9
  exact (avoid.resolve_left (fun hn => hn grownR)) (stop.resolve_left (fun hn => hn grownL))

end OMA.E107CaseZero

namespace OMA.E107ReachCNF

/-- The original row constructors, literal signs and atom index function give precisely
the seven signed clauses used by the resolution proof. A pair is (variable, polarity). -/
theorem caseZero_raw_literals :
    ([Row.avoid 6 10 11 7, .stop 3 6 7 11, .extend 6 9 10 11 false,
      .extend 3 5 6 7 false, .start 6 8 9 10 false, .start 3 4 5 6 false,
      .central 2].map fun r => r.lits.map fun p => (p.1.index, p.2)) =
    [[(1850,false),(444,false)],[(1707,false),(444,true)],
     [(1318,false),(526,true),(1850,true)],[(1032,false),(396,true),(1707,true)],
     [(449,true),(505,true),(1318,true)],[(275,true),(341,true),(1032,true)],[(449,false)]] := by
  decide +kernel

end OMA.E107ReachCNF

namespace OMA.E107CompactProof
open OMA.E107ReachBridge OMA.E107CaseZero

def caseZeroCases : List (Nat × Nat) :=
  [(0,1092),(1,1093),(2,1094),(180,3140),(181,3141),(182,3142),
   (330,5188),(331,5189),(332,5190),(570,9284),(571,9285),(572,9286),
   (750,11332),(751,11333),(752,11334),(900,13380),(901,13381),(902,13382)]

/-- Five consecutive-triple signs used in the proof, read at the specified bit positions. -/
def fiveWordBits (w : Nat) : Bool :=
  !(w.testBit 3 || w.testBit 4 || w.testBit 5 || w.testBit 8 || w.testBit 9)

def matchesWord (h : Table) (w : Nat) : Prop :=
  h 3 4 5 = w.testBit 3 ∧ h 4 5 6 = w.testBit 4 ∧ h 5 6 7 = w.testBit 5 ∧
  h 8 9 10 = w.testBit 8 ∧ h 9 10 11 = w.testBit 9

/-- Filter the copied table in a single traversal. Pairs have the form (case,word). -/
private def matchingFrom : List Nat → Nat → List (Nat × Nat)
  | [], _ => []
  | w :: ws, j =>
    if fiveWordBits w then (j,w) :: matchingFrom ws (j+1) else matchingFrom ws (j+1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem caseZero_exact_coverage :
    validWords.size = 990 ∧ matchingFrom validWords.toList 0 = caseZeroCases := by
  decide +kernel

private theorem matching_mem_zip {ws : List Nat} {j w start : Nat}
    (hm : (j,w) ∈ matchingFrom ws start) : (w,j) ∈ ws.zipIdx start := by
  induction ws generalizing start with
  | nil => simp [matchingFrom] at hm
  | cons x xs ih =>
    simp only [matchingFrom] at hm
    rw [List.zipIdx_cons]
    split at hm
    · rcases List.mem_cons.mp hm with pair | tail
      · cases pair
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih tail)
    · exact List.mem_cons_of_mem _ (ih hm)

private theorem caseZero_word_lookups :
    caseZeroCases.all (fun c => validWords[c.1]? == some c.2) = true := by
  apply List.all_eq_true.mpr
  intro ⟨j,w⟩ hc
  have found : (j,w) ∈ matchingFrom validWords.toList 0 := by
    rwa [caseZero_exact_coverage.2]
  have mem := matching_mem_zip found
  have lookup : validWords[j]? = some w := by
    simpa using List.mk_mem_zipIdx_iff_getElem?.mp mem
  exact beq_iff_eq.mpr lookup

private theorem caseZero_word_bits :
    caseZeroCases.all (fun c => fiveWordBits c.2) = true := by
  decide +kernel

/-- This includes the bounds check, the candidate's actual sign word, and its unit clauses. -/
theorem caseZero_case_checks :
    caseZeroCases.all (fun c => (validWords[c.1]? == some c.2) && fiveWordBits c.2 &&
      ([3,4,5,8,9].map (fun k => (unitsAt c.1)[k]?)) ==
        [some 551,some 683,some 793,some 1011,some 1053]) = true := by
  apply List.all_eq_true.mpr
  intro ⟨j,w⟩ hc
  have lookup := List.all_eq_true.mp caseZero_word_lookups (j,w) hc
  have bits := List.all_eq_true.mp caseZero_word_bits (j,w) hc
  simp only [Bool.and_eq_true]
  refine ⟨⟨lookup,bits⟩,?_⟩
  have eqw : validWords[j]? = some w := beq_iff_eq.mp lookup
  change fiveWordBits w = true at bits
  simp [fiveWordBits] at bits
  rcases bits with ⟨⟨⟨⟨b3,b4⟩,b5⟩,b8⟩,b9⟩
  change (([3,4,5,8,9].map fun k => (unitsAt j)[k]?) == _) = true
  simp [unitsAt,eqw,b3,b4,b5,b8,b9]

/-- The seven zero-based original row numbers are included by the candidate's exact bitmask. -/
theorem caseZero_selected_bits :
    [26515,25366,22237,20885,16389,11059,26847].all selectedMask.testBit = true := by
  decide +kernel

private theorem caseZero_table_signs {j w : Nat} (hc : (j,w) ∈ caseZeroCases) {h : Table}
    (hw : matchesWord h w) : FiveFalse h := by
  have hi := List.all_eq_true.mp caseZero_case_checks (j,w) hc
  simp only [Bool.and_eq_true] at hi
  have hb := hi.1.2
  simp [fiveWordBits] at hb
  obtain ⟨b3,b4,b5,b8,b9⟩ := hw
  rcases hb with ⟨⟨⟨⟨h3,h4⟩,h5⟩,h8⟩,h9⟩
  exact ⟨b3.trans h3,b4.trans h4,b5.trans h5,b8.trans h8,b9.trans h9⟩

theorem caseZero_cases_impossible {j w : Nat} (hc : (j,w) ∈ caseZeroCases) {h : Table}
    (L : Laws h) (hw : matchesWord h w) : False :=
  laws_refute L (caseZero_table_signs hc hw)

theorem caseZero_cases_impossible_row_laws {j w : Nat} (hc : (j,w) ∈ caseZeroCases) {h : Table}
    (L : RowLaws h) (hw : matchesWord h w) : False :=
  row_laws_refute L (caseZero_table_signs hc hw)


/-- The original classifier supplies the final equality as its second conclusion.
This connects the geometric theorem directly to the candidate's concrete case index. -/
theorem caseZero_classified_index_impossible {j w : Nat} (hc : (j,w) ∈ caseZeroCases)
    {h : Table} (L : RowLaws h) (link : unitsAt j = unitsOf (fromTable h)) : False := by
  have hi := List.all_eq_true.mp caseZero_case_checks (j,w) hc
  simp only [Bool.and_eq_true] at hi
  have codes := beq_iff_eq.mp hi.2
  change [3,4,5,8,9].map (fun k => (unitsAt j)[k]?) = _ at codes
  rw [link] at codes
  change [some (OMA.E107TraceSolver.code 275 (h 3 4 5)),some (OMA.E107TraceSolver.code 341 (h 4 5 6)),
    some (OMA.E107TraceSolver.code 396 (h 5 6 7)),some (OMA.E107TraceSolver.code 505 (h 8 9 10)),
    some (OMA.E107TraceSolver.code 526 (h 9 10 11))] = _ at codes
  simp only [List.cons.injEq, Option.some.injEq, and_true] at codes
  have clearBit (n : Nat) (b : Bool) (eqn : OMA.E107TraceSolver.code n b = 2*n+1) :
      b = false := by
    cases b with
    | false => rfl
    | true =>
      simp only [OMA.E107TraceSolver.code, ↓reduceIte] at eqn
      omega
  exact row_laws_refute L ⟨clearBit 275 _ codes.1, clearBit 341 _ codes.2.1,
    clearBit 396 _ codes.2.2.1, clearBit 505 _ codes.2.2.2.1, clearBit 526 _ codes.2.2.2.2⟩

end OMA.E107CompactProof
