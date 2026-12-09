import MovingOffsets
import RangeSixteen

/-! A kernel certificate for the all-size obstruction with the 25 registered
masks. The original verified 10^16 bitmap gives all small inputs. Only its
old certificate tree and lookup soundness are used, not the decompositions. -/
namespace Sierpinski.MaskedMoving
open MovingOffsets
open SierpinskiFiniteRange16
open SierpinskiBitmapRange16

private structure Row where
  scale : ℕ
  primes : List ℕ
  ds : List ℕ

private def products : List ℕ → List ℕ
  | [] => [1]
  | p::ps => let tail := products ps; tail ++ tail.map (p*·)

private theorem mem_products (L : List ℕ) (pr : ∀ p∈L, p.Prime) {a : ℕ} (ha : a∣L.prod) :
    a∈products L := by
  induction L generalizing a with
  | nil =>
    have eq := Nat.eq_one_of_dvd_one (by simpa using ha)
    simp [products,eq]
  | cons p tail ih =>
    have hp := pr p (by simp)
    have ht : ∀ t∈tail, t.Prime := fun t h => pr t (List.mem_cons_of_mem p h)
    have div : a∣tail.prod*p := by simpa only [List.prod_cons,Nat.mul_comm] using ha
    rcases divisor_split hp div with h | ⟨d,hd,rfl⟩
    · exact List.mem_append.mpr (Or.inl (ih ht h))
    · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨d,ih ht hd,rfl⟩))

private def Row.constant (r : Row) : ℕ := (278460+r.scale)/5
private def Row.weight (r : Row) : ℕ := 1+278460/r.scale
private def Row.limit (r : Row) : ℕ := 278460*((r.weight+1)*r.constant)+1
private def Row.reps (r : Row) : List ℕ := r.ds ++ r.ds.map (r.scale*·)
private def Row.valid (r : Row) : Bool :=
  (decide (r.primes.prod=r.constant) && r.primes.all (fun p => decide p.Prime)) &&
  (products r.primes).all (fun d => decide (d∈r.ds))

private theorem ds_complete {r : Row} (ok : r.valid=true) {d : ℕ} (hd : d∣r.constant) :
    d∈r.ds := by
  simp only [Row.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have prim : ∀ p∈r.primes, p.Prime := fun p hp => of_decide_eq_true (List.all_eq_true.mp ok.1.2 p hp)
  have div : d∣r.primes.prod := ok.1.1.symm ▸ hd
  exact of_decide_eq_true (List.all_eq_true.mp ok.2 d (mem_products r.primes prim div))

private def smallTest (r : Row) (n : ℕ) : Bool :=
  let k := n/278460
  let m := r.scale*k-1
  if k<2 then true else
    r.reps.all (fun A => r.reps.all (fun B =>
      decide (¬m∣A+B) && decide (¬m∣A+r.weight*B)))

private def below (limit : ℕ) (test : ℕ → Bool) : CertTree → Bool
  | .empty => true
  | .node key _ l r =>
    if limit<key then below limit test l else (test key && below limit test l) && below limit test r

private theorem below_sound {limit n : ℕ} {test : ℕ → Bool} (hn : n≤limit) (t : CertTree) :
    below limit test t=true → find n t ≠ (0,0,0,0) → test n=true := by
  induction t with
  | empty => simp [find]
  | node key v l r il ir =>
    intro ok known
    by_cases outer : limit<key
    · have hlt : n<key := by omega
      have hne := Nat.ne_of_lt hlt
      exact il (by simpa [below,outer] using ok) (by simpa [find,hne,hlt] using known)
    · simp only [below,if_neg outer,Bool.and_eq_true] at ok
      by_cases same : n=key
      · simpa only [same] using ok.1.1
      · by_cases hlt : n<key
        · exact il ok.1.2 (by simpa [find,same,hlt] using known)
        · exact ir ok.2 (by simpa [find,same,hlt] using known)

private def checked (r : Row) : Bool := below r.limit (smallTest r) certificates
private def row5 : Row := ⟨5,[11,61,83],[1,11,61,83,671,913,5063,55693]⟩
private def row10 : Row := ⟨10,[2,27847],[1,2,27847,55694]⟩
private def row15 : Row := ⟨15,[3,5,47,79],[1,3,5,15,47,79,141,235,237,395,705,1185,3713,11139,18565,55695]⟩
private def row20 : Row := ⟨20,[2,2,2,2,59,59],[1,2,4,8,16,59,118,236,472,944,3481,6962,13924,27848,55696]⟩
private def row30 : Row := ⟨30,[2,3,9283],[1,2,3,6,9283,18566,27849,55698]⟩
private def row35 : Row := ⟨35,[7,73,109],[1,7,73,109,511,763,7957,55699]⟩
private def row45 : Row := ⟨45,[3,3,3,2063],[1,3,9,27,2063,6189,18567,55701]⟩
private def row60 : Row := ⟨60,[2,2,2,3,11,211],[1,2,3,4,6,8,11,12,22,24,33,44,66,88,132,211,264,422,633,844,1266,1688,2321,2532,4642,5064,6963,9284,13926,18568,27852,55704]⟩
private def row65 : Row := ⟨65,[5,13,857],[1,5,13,65,857,4285,11141,55705]⟩
private def row70 : Row := ⟨70,[2,7,23,173],[1,2,7,14,23,46,161,173,322,346,1211,2422,3979,7958,27853,55706]⟩
private def row85 : Row := ⟨85,[17,29,113],[1,17,29,113,493,1921,3277,55709]⟩
private def row90 : Row := ⟨90,[2,3,3,5,619],[1,2,3,5,6,9,10,15,18,30,45,90,619,1238,1857,3095,3714,5571,6190,9285,11142,18570,27855,55710]⟩
private def row105 : Row := ⟨105,[3,7,7,379],[1,3,7,21,49,147,379,1137,2653,7959,18571,55713]⟩
private def row130 : Row := ⟨130,[2,13,2143],[1,2,13,26,2143,4286,27859,55718]⟩
private def row140 : Row := ⟨140,[2,2,2,5,7,199],[1,2,4,5,7,8,10,14,20,28,35,40,56,70,140,199,280,398,796,995,1393,1592,1990,2786,3980,5572,6965,7960,11144,13930,27860,55720]⟩
private def row170 : Row := ⟨170,[2,11,17,149],[1,2,11,17,22,34,149,187,298,374,1639,2533,3278,5066,27863,55726]⟩
private def row180 : Row := ⟨180,[2,2,2,2,3,3,3,3,43],[1,2,3,4,6,8,9,12,16,18,24,27,36,43,48,54,72,81,86,108,129,144,162,172,216,258,324,344,387,432,516,648,688,774,1032,1161,1296,1548,2064,2322,3096,3483,4644,6192,6966,9288,13932,18576,27864,55728]⟩
private def row195 : Row := ⟨195,[3,13,1429],[1,3,13,39,1429,4287,18577,55731]⟩
private def row210 : Row := ⟨210,[2,3,7,1327],[1,2,3,6,7,14,21,42,1327,2654,3981,7962,9289,18578,27867,55734]⟩
private def row255 : Row := ⟨255,[3,17,1093],[1,3,17,51,1093,3279,18581,55743]⟩
private def row260 : Row := ⟨260,[2,2,2,2,2,2,13,67],[1,2,4,8,13,16,26,32,52,64,67,104,134,208,268,416,536,832,871,1072,1742,2144,3484,4288,6968,13936,27872,55744]⟩
private def row315 : Row := ⟨315,[3,3,3,5,7,59],[1,3,5,7,9,15,21,27,35,45,59,63,105,135,177,189,295,315,413,531,885,945,1239,1593,2065,2655,3717,6195,7965,11151,18585,55755]⟩
private def row340 : Row := ⟨340,[2,2,2,2,5,17,41],[1,2,4,5,8,10,16,17,20,34,40,41,68,80,82,85,136,164,170,205,272,328,340,410,656,680,697,820,1360,1394,1640,2788,3280,3485,5576,6970,11152,13940,27880,55760]⟩
private def row390 : Row := ⟨390,[2,3,5,11,13,13],[1,2,3,5,6,10,11,13,15,22,26,30,33,39,55,65,66,78,110,130,143,165,169,195,286,330,338,390,429,507,715,845,858,1014,1430,1690,1859,2145,2535,3718,4290,5070,5577,9295,11154,18590,27885,55770]⟩
private def row420 : Row := ⟨420,[2,2,2,2,2,3,7,83],[1,2,3,4,6,7,8,12,14,16,21,24,28,32,42,48,56,83,84,96,112,166,168,224,249,332,336,498,581,664,672,996,1162,1328,1743,1992,2324,2656,3486,3984,4648,6972,7968,9296,13944,18592,27888,55776]⟩
private def row455 : Row := ⟨455,[7,13,613],[1,7,13,91,613,4291,7969,55783]⟩
private def row510 : Row := ⟨510,[2,3,17,547],[1,2,3,6,17,34,51,102,547,1094,1641,3282,9299,18598,27897,55794]⟩
private def row585 : Row := ⟨585,[3,3,3,3,13,53],[1,3,9,13,27,39,53,81,117,159,351,477,689,1053,1431,2067,4293,6201,18603,55809]⟩
private def row595 : Row := ⟨595,[7,7,17,67],[1,7,17,49,67,119,469,833,1139,3283,7973,55811]⟩
private def row630 : Row := ⟨630,[2,3,3,7,443],[1,2,3,6,7,9,14,18,21,42,63,126,443,886,1329,2658,3101,3987,6202,7974,9303,18606,27909,55818]⟩
private def row765 : Row := ⟨765,[3,3,5,17,73],[1,3,5,9,15,17,45,51,73,85,153,219,255,365,657,765,1095,1241,3285,3723,6205,11169,18615,55845]⟩
private def row780 : Row := ⟨780,[2,2,2,3,13,179],[1,2,3,4,6,8,12,13,24,26,39,52,78,104,156,179,312,358,537,716,1074,1432,2148,2327,4296,4654,6981,9308,13962,18616,27924,55848]⟩
private def row910 : Row := ⟨910,[2,7,13,307],[1,2,7,13,14,26,91,182,307,614,2149,3991,4298,7982,27937,55874]⟩
private def row1020 : Row := ⟨1020,[2,2,2,3,17,137],[1,2,3,4,6,8,12,17,24,34,51,68,102,136,137,204,274,408,411,548,822,1096,1644,2329,3288,4658,6987,9316,13974,18632,27948,55896]⟩
private def row1105 : Row := ⟨1105,[11,13,17,23],[1,11,13,17,23,143,187,221,253,299,391,2431,3289,4301,5083,55913]⟩
private def row1170 : Row := ⟨1170,[2,3,3,13,239],[1,2,3,6,9,13,18,26,39,78,117,234,239,478,717,1434,2151,3107,4302,6214,9321,18642,27963,55926]⟩
private def row1190 : Row := ⟨1190,[2,5,7,17,47],[1,2,5,7,10,14,17,34,35,47,70,85,94,119,170,235,238,329,470,595,658,799,1190,1598,1645,3290,3995,5593,7990,11186,27965,55930]⟩
private def row1260 : Row := ⟨1260,[2,2,2,3,3,3,7,37],[1,2,3,4,6,7,8,9,12,14,18,21,24,27,28,36,37,42,54,56,63,72,74,84,108,111,126,148,168,189,216,222,252,259,296,333,378,444,504,518,666,756,777,888,999,1036,1332,1512,1554,1998,2072,2331,2664,3108,3996,4662,6216,6993,7992,9324,13986,18648,27972,55944]⟩
private def row1365 : Row := ⟨1365,[3,5,7,13,41],[1,3,5,7,13,15,21,35,39,41,65,91,105,123,195,205,273,287,455,533,615,861,1365,1435,1599,2665,3731,4305,7995,11193,18655,55965]⟩
private def row1530 : Row := ⟨1530,[2,3,3,3,17,61],[1,2,3,6,9,17,18,27,34,51,54,61,102,122,153,183,306,366,459,549,918,1037,1098,1647,2074,3111,3294,6222,9333,18666,27999,55998]⟩
private def row1785 : Row := ⟨1785,[3,7,17,157],[1,3,7,17,21,51,119,157,357,471,1099,2669,3297,8007,18683,56049]⟩
private def row1820 : Row := ⟨1820,[2,2,2,7,7,11,13],[1,2,4,7,8,11,13,14,22,26,28,44,49,52,56,77,88,91,98,104,143,154,182,196,286,308,364,392,539,572,616,637,728,1001,1078,1144,1274,2002,2156,2548,4004,4312,5096,7007,8008,14014,28028,56056]⟩
private def row2210 : Row := ⟨2210,[2,13,17,127],[1,2,13,17,26,34,127,221,254,442,1651,2159,3302,4318,28067,56134]⟩
private def row2340 : Row := ⟨2340,[2,2,2,2,2,3,3,3,5,13],[1,2,3,4,5,6,8,9,10,12,13,15,16,18,20,24,26,27,30,32,36,39,40,45,48,52,54,60,65,72,78,80,90,96,104,108,117,120,130,135,144,156,160,180,195,208,216,234,240,260,270,288,312,351,360,390,416,432,468,480,520,540,585,624,702,720,780,864,936,1040,1080,1170,1248,1404,1440,1560,1755,1872,2080,2160,2340,2808,3120,3510,3744,4320,4680,5616,6240,7020,9360,11232,14040,18720,28080,56160]⟩
private def row2380 : Row := ⟨2380,[2,2,2,7,17,59],[1,2,4,7,8,14,17,28,34,56,59,68,118,119,136,236,238,413,472,476,826,952,1003,1652,2006,3304,4012,7021,8024,14042,28084,56168]⟩
private def row2730 : Row := ⟨2730,[2,3,7,13,103],[1,2,3,6,7,13,14,21,26,39,42,78,91,103,182,206,273,309,546,618,721,1339,1442,2163,2678,4017,4326,8034,9373,18746,28119,56238]⟩
private def row3060 : Row := ⟨3060,[2,2,2,2,3,3,17,23],[1,2,3,4,6,8,9,12,16,17,18,23,24,34,36,46,48,51,68,69,72,92,102,136,138,144,153,184,204,207,272,276,306,368,391,408,414,552,612,782,816,828,1104,1173,1224,1564,1656,2346,2448,3128,3312,3519,4692,6256,7038,9384,14076,18768,28152,56304]⟩
private def row3315 : Row := ⟨3315,[3,5,13,17,17],[1,3,5,13,15,17,39,51,65,85,195,221,255,289,663,867,1105,1445,3315,3757,4335,11271,18785,56355]⟩
private def row3570 : Row := ⟨3570,[2,3,7,17,79],[1,2,3,6,7,14,17,21,34,42,51,79,102,119,158,237,238,357,474,553,714,1106,1343,1659,2686,3318,4029,8058,9401,18802,28203,56406]⟩
private def row4095 : Row := ⟨4095,[3,3,3,7,13,23],[1,3,7,9,13,21,23,27,39,63,69,91,117,161,189,207,273,299,351,483,621,819,897,1449,2093,2457,2691,4347,6279,8073,18837,56511]⟩
private def row4420 : Row := ⟨4420,[2,2,2,2,2,2,2,2,13,17],[1,2,4,8,13,16,17,26,32,34,52,64,68,104,128,136,208,221,256,272,416,442,544,832,884,1088,1664,1768,2176,3328,3536,4352,7072,14144,28288,56576]⟩
private def row5355 : Row := ⟨5355,[3,3,7,17,53],[1,3,7,9,17,21,51,53,63,119,153,159,357,371,477,901,1071,1113,2703,3339,6307,8109,18921,56763]⟩
private def row5460 : Row := ⟨5460,[2,2,2,2,3,7,13,13],[1,2,3,4,6,7,8,12,13,14,16,21,24,26,28,39,42,48,52,56,78,84,91,104,112,156,168,169,182,208,273,312,336,338,364,507,546,624,676,728,1014,1092,1183,1352,1456,2028,2184,2366,2704,3549,4056,4368,4732,7098,8112,9464,14196,18928,28392,56784]⟩
private def row6630 : Row := ⟨6630,[2,3,13,17,43],[1,2,3,6,13,17,26,34,39,43,51,78,86,102,129,221,258,442,559,663,731,1118,1326,1462,1677,2193,3354,4386,9503,19006,28509,57018]⟩
private def row7140 : Row := ⟨7140,[2,2,2,2,2,3,5,7,17],[1,2,3,4,5,6,7,8,10,12,14,15,16,17,20,21,24,28,30,32,34,35,40,42,48,51,56,60,68,70,80,84,85,96,102,105,112,119,120,136,140,160,168,170,204,210,224,238,240,255,272,280,336,340,357,408,420,476,480,510,544,560,595,672,680,714,816,840,952,1020,1120,1190,1360,1428,1632,1680,1785,1904,2040,2380,2720,2856,3360,3570,3808,4080,4760,5712,7140,8160,9520,11424,14280,19040,28560,57120]⟩
private def row7735 : Row := ⟨7735,[7,13,17,37],[1,7,13,17,37,91,119,221,259,481,629,1547,3367,4403,8177,57239]⟩
private def row8190 : Row := ⟨8190,[2,3,3,5,7,7,13],[1,2,3,5,6,7,9,10,13,14,15,18,21,26,30,35,39,42,45,49,63,65,70,78,90,91,98,105,117,126,130,147,182,195,210,234,245,273,294,315,390,441,455,490,546,585,630,637,735,819,882,910,1170,1274,1365,1470,1638,1911,2205,2730,3185,3822,4095,4410,5733,6370,8190,9555,11466,19110,28665,57330]⟩
private def row9945 : Row := ⟨9945,[3,3,13,17,29],[1,3,9,13,17,29,39,51,87,117,153,221,261,377,493,663,1131,1479,1989,3393,4437,6409,19227,57681]⟩
private def row10710 : Row := ⟨10710,[2,3,3,3,3,3,7,17],[1,2,3,6,7,9,14,17,18,21,27,34,42,51,54,63,81,102,119,126,153,162,189,238,243,306,357,378,459,486,567,714,918,1071,1134,1377,1701,2142,2754,3213,3402,4131,6426,8262,9639,19278,28917,57834]⟩
private def row13260 : Row := ⟨13260,[2,2,2,3,11,13,17],[1,2,3,4,6,8,11,12,13,17,22,24,26,33,34,39,44,51,52,66,68,78,88,102,104,132,136,143,156,187,204,221,264,286,312,374,408,429,442,561,572,663,748,858,884,1122,1144,1326,1496,1716,1768,2244,2431,2652,3432,4488,4862,5304,7293,9724,14586,19448,29172,58344]⟩
private def row15470 : Row := ⟨15470,[2,7,13,17,19],[1,2,7,13,14,17,19,26,34,38,91,119,133,182,221,238,247,266,323,442,494,646,1547,1729,2261,3094,3458,4199,4522,8398,29393,58786]⟩
private def row16380 : Row := ⟨16380,[2,2,2,3,3,3,3,7,13],[1,2,3,4,6,7,8,9,12,13,14,18,21,24,26,27,28,36,39,42,52,54,56,63,72,78,81,84,91,104,108,117,126,156,162,168,182,189,216,234,252,273,312,324,351,364,378,468,504,546,567,648,702,728,756,819,936,1053,1092,1134,1404,1512,1638,2106,2184,2268,2457,2808,3276,4212,4536,4914,6552,7371,8424,9828,14742,19656,29484,58968]⟩
private def row19890 : Row := ⟨19890,[2,3,3,3,5,13,17],[1,2,3,5,6,9,10,13,15,17,18,26,27,30,34,39,45,51,54,65,78,85,90,102,117,130,135,153,170,195,221,234,255,270,306,351,390,442,459,510,585,663,702,765,918,1105,1170,1326,1530,1755,1989,2210,2295,3315,3510,3978,4590,5967,6630,9945,11934,19890,29835,59670]⟩
private def row21420 : Row := ⟨21420,[2,2,2,3,3,7,7,17],[1,2,3,4,6,7,8,9,12,14,17,18,21,24,28,34,36,42,49,51,56,63,68,72,84,98,102,119,126,136,147,153,168,196,204,238,252,294,306,357,392,408,441,476,504,588,612,714,833,882,952,1071,1176,1224,1428,1666,1764,2142,2499,2856,3332,3528,4284,4998,6664,7497,8568,9996,14994,19992,29988,59976]⟩
private def row23205 : Row := ⟨23205,[3,7,13,13,17],[1,3,7,13,17,21,39,51,91,119,169,221,273,357,507,663,1183,1547,2873,3549,4641,8619,20111,60333]⟩
private def row30940 : Row := ⟨30940,[2,2,2,5,7,13,17],[1,2,4,5,7,8,10,13,14,17,20,26,28,34,35,40,52,56,65,68,70,85,91,104,119,130,136,140,170,182,221,238,260,280,340,364,442,455,476,520,595,680,728,884,910,952,1105,1190,1547,1768,1820,2210,2380,3094,3640,4420,4760,6188,7735,8840,12376,15470,30940,61880]⟩
private def row39780 : Row := ⟨39780,[2,2,2,2,2,3,3,13,17],[1,2,3,4,6,8,9,12,13,16,17,18,24,26,32,34,36,39,48,51,52,68,72,78,96,102,104,117,136,144,153,156,204,208,221,234,272,288,306,312,408,416,442,468,544,612,624,663,816,884,936,1224,1248,1326,1632,1768,1872,1989,2448,2652,3536,3744,3978,4896,5304,7072,7956,10608,15912,21216,31824,63648]⟩
private def row46410 : Row := ⟨46410,[2,3,7,7,13,17],[1,2,3,6,7,13,14,17,21,26,34,39,42,49,51,78,91,98,102,119,147,182,221,238,273,294,357,442,546,637,663,714,833,1274,1326,1547,1666,1911,2499,3094,3822,4641,4998,9282,10829,21658,32487,64974]⟩
private def row69615 : Row := ⟨69615,[3,3,5,7,13,17],[1,3,5,7,9,13,15,17,21,35,39,45,51,63,65,85,91,105,117,119,153,195,221,255,273,315,357,455,585,595,663,765,819,1071,1105,1365,1547,1785,1989,3315,4095,4641,5355,7735,9945,13923,23205,69615]⟩
private def row92820 : Row := ⟨92820,[2,2,2,2,3,7,13,17],[1,2,3,4,6,7,8,12,13,14,16,17,21,24,26,28,34,39,42,48,51,52,56,68,78,84,91,102,104,112,119,136,156,168,182,204,208,221,238,272,273,312,336,357,364,408,442,476,546,624,663,714,728,816,884,952,1092,1326,1428,1456,1547,1768,1904,2184,2652,2856,3094,3536,4368,4641,5304,5712,6188,9282,10608,12376,18564,24752,37128,74256]⟩
private def row139230 : Row := ⟨139230,[2,3,3,3,7,13,17],[1,2,3,6,7,9,13,14,17,18,21,26,27,34,39,42,51,54,63,78,91,102,117,119,126,153,182,189,221,234,238,273,306,351,357,378,442,459,546,663,702,714,819,918,1071,1326,1547,1638,1989,2142,2457,3094,3213,3978,4641,4914,5967,6426,9282,11934,13923,27846,41769,83538]⟩
private def row278460 : Row := ⟨278460,[2,2,2,3,3,7,13,17],[1,2,3,4,6,7,8,9,12,13,14,17,18,21,24,26,28,34,36,39,42,51,52,56,63,68,72,78,84,91,102,104,117,119,126,136,153,156,168,182,204,221,234,238,252,273,306,312,357,364,408,442,468,476,504,546,612,663,714,728,819,884,936,952,1071,1092,1224,1326,1428,1547,1638,1768,1989,2142,2184,2652,2856,3094,3276,3978,4284,4641,5304,6188,6552,7956,8568,9282,12376,13923,15912,18564,27846,37128,55692,111384]⟩

private def rows : List Row := [row5,row10,row15,row20,row30,row35,row45,row60,row65,row70,row85,row90,row105,row130,row140,row170,row180,row195,row210,row255,row260,row315,row340,row390,row420,row455,row510,row585,row595,row630,row765,row780,row910,row1020,row1105,row1170,row1190,row1260,row1365,row1530,row1785,row1820,row2210,row2340,row2380,row2730,row3060,row3315,row3570,row4095,row4420,row5355,row5460,row6630,row7140,row7735,row8190,row9945,row10710,row13260,row15470,row16380,row19890,row21420,row23205,row30940,row39780,row46410,row69615,row92820,row139230,row278460]

set_option maxRecDepth 60000
set_option maxHeartbeats 10000000

private theorem valid_rows : rows.all Row.valid=true := by decide +kernel

private theorem include_scales : (products [2,2,3,3,5,7,13,17]).all (fun s =>
    decide (¬5∣s) || rows.any (fun r => decide (r.scale=s)))=true := by decide +kernel

private theorem check5 : checked row5=true := by decide +kernel
private theorem check10 : checked row10=true := by decide +kernel
private theorem check15 : checked row15=true := by decide +kernel
private theorem check20 : checked row20=true := by decide +kernel
private theorem check30 : checked row30=true := by decide +kernel
private theorem check35 : checked row35=true := by decide +kernel
private theorem check45 : checked row45=true := by decide +kernel
private theorem check60 : checked row60=true := by decide +kernel
private theorem check65 : checked row65=true := by decide +kernel
private theorem check70 : checked row70=true := by decide +kernel
private theorem check85 : checked row85=true := by decide +kernel
private theorem check90 : checked row90=true := by decide +kernel
private theorem check105 : checked row105=true := by decide +kernel
private theorem check130 : checked row130=true := by decide +kernel
private theorem check140 : checked row140=true := by decide +kernel
private theorem check170 : checked row170=true := by decide +kernel
private theorem check180 : checked row180=true := by decide +kernel
private theorem check195 : checked row195=true := by decide +kernel
private theorem check210 : checked row210=true := by decide +kernel
private theorem check255 : checked row255=true := by decide +kernel
private theorem check260 : checked row260=true := by decide +kernel
private theorem check315 : checked row315=true := by decide +kernel
private theorem check340 : checked row340=true := by decide +kernel
private theorem check390 : checked row390=true := by decide +kernel
private theorem check420 : checked row420=true := by decide +kernel
private theorem check455 : checked row455=true := by decide +kernel
private theorem check510 : checked row510=true := by decide +kernel
private theorem check585 : checked row585=true := by decide +kernel
private theorem check595 : checked row595=true := by decide +kernel
private theorem check630 : checked row630=true := by decide +kernel
private theorem check765 : checked row765=true := by decide +kernel
private theorem check780 : checked row780=true := by decide +kernel
private theorem check910 : checked row910=true := by decide +kernel
private theorem check1020 : checked row1020=true := by decide +kernel
private theorem check1105 : checked row1105=true := by decide +kernel
private theorem check1170 : checked row1170=true := by decide +kernel
private theorem check1190 : checked row1190=true := by decide +kernel
private theorem check1260 : checked row1260=true := by decide +kernel
private theorem check1365 : checked row1365=true := by decide +kernel
private theorem check1530 : checked row1530=true := by decide +kernel
private theorem check1785 : checked row1785=true := by decide +kernel
private theorem check1820 : checked row1820=true := by decide +kernel
private theorem check2210 : checked row2210=true := by decide +kernel
private theorem check2340 : checked row2340=true := by decide +kernel
private theorem check2380 : checked row2380=true := by decide +kernel
private theorem check2730 : checked row2730=true := by decide +kernel
private theorem check3060 : checked row3060=true := by decide +kernel
private theorem check3315 : checked row3315=true := by decide +kernel
private theorem check3570 : checked row3570=true := by decide +kernel
private theorem check4095 : checked row4095=true := by decide +kernel
private theorem check4420 : checked row4420=true := by decide +kernel
private theorem check5355 : checked row5355=true := by decide +kernel
private theorem check5460 : checked row5460=true := by decide +kernel
private theorem check6630 : checked row6630=true := by decide +kernel
private theorem check7140 : checked row7140=true := by decide +kernel
private theorem check7735 : checked row7735=true := by decide +kernel
private theorem check8190 : checked row8190=true := by decide +kernel
private theorem check9945 : checked row9945=true := by decide +kernel
private theorem check10710 : checked row10710=true := by decide +kernel
private theorem check13260 : checked row13260=true := by decide +kernel
private theorem check15470 : checked row15470=true := by decide +kernel
private theorem check16380 : checked row16380=true := by decide +kernel
private theorem check19890 : checked row19890=true := by decide +kernel
private theorem check21420 : checked row21420=true := by decide +kernel
private theorem check23205 : checked row23205=true := by decide +kernel
private theorem check30940 : checked row30940=true := by decide +kernel
private theorem check39780 : checked row39780=true := by decide +kernel
private theorem check46410 : checked row46410=true := by decide +kernel
private theorem check69615 : checked row69615=true := by decide +kernel
private theorem check92820 : checked row92820=true := by decide +kernel
private theorem check139230 : checked row139230=true := by decide +kernel
private theorem check278460 : checked row278460=true := by decide +kernel

private theorem checked_rows : rows.all checked=true := by
  simp only [rows,List.all_cons,List.all_nil,Bool.true_and,check5,check10,check15,check20,check30,check35,check45,check60,check65,check70,check85,check90,check105,check130,check140,check170,check180,check195,check210,check255,check260,check315,check340,check390,check420,check455,check510,check585,check595,check630,check765,check780,check910,check1020,check1105,check1170,check1190,check1260,check1365,check1530,check1785,check1820,check2210,check2340,check2380,check2730,check3060,check3315,check3570,check4095,check4420,check5355,check5460,check6630,check7140,check7735,check8190,check9945,check10710,check13260,check15470,check16380,check19890,check21420,check23205,check30940,check39780,check46410,check69615,check92820,check139230,check278460]

private theorem selected {s : ℕ} (hs : s∣278460) (h5 : 5∣s) :
    ∃ r∈rows, r.scale=s := by
  have hmem := mem_products [2,2,3,3,5,7,13,17] (by decide +kernel)
    (show s∣([2,2,3,3,5,7,13,17] : List ℕ).prod from hs)
  have yes := List.all_eq_true.mp include_scales s hmem
  simp only [Bool.or_eq_true,decide_eq_true_eq] at yes
  obtain ⟨r,hr,e⟩ := List.any_eq_true.mp (yes.resolve_left (fun no => no h5))
  exact ⟨r,hr,of_decide_eq_true e⟩

private theorem representative {r : Row} {k m a : ℕ} (ok : r.valid=true)
    (eq : r.scale*k=m+1) (ha : Endpoint r.constant k a) :
    ∃ A∈r.reps, r.scale*a≡A [MOD m] := by
  rcases ha with hd | ⟨d,hd,rfl⟩
  · exact ⟨r.scale*a,List.mem_append.mpr (Or.inr (List.mem_map.mpr
      ⟨a,ds_complete ok hd,rfl⟩)),Nat.ModEq.refl _⟩
  · exact ⟨d,List.mem_append.mpr (Or.inl (ds_complete ok hd)),
      by simpa only [Nat.mul_assoc,Nat.one_mul] using (q_class eq).mul_right d⟩

private theorem use_test {r : Row} {k m p a b : ℕ} (kk : 2≤k)
    (divide : p/278460=k) (eq : r.scale*k=m+1) (pmod : p≡r.weight [MOD m])
    (chk : smallTest r p=true) (valid : r.valid=true)
    (ha : Endpoint r.constant k a) (hb : Endpoint r.constant k b) :
    ¬(m∣a+b ∨ m∣a+p*b) := by
  obtain ⟨A,hA,ra⟩ := representative valid eq ha
  obtain ⟨B,hB,rb⟩ := representative valid eq hb
  have form : r.scale*k-1=m := by omega
  simp only [smallTest,divide,if_neg (by omega : ¬k<2),form] at chk
  have cut := List.all_eq_true.mp (List.all_eq_true.mp chk A hA) B hB
  simp only [Bool.and_eq_true,decide_eq_true_eq] at cut
  rintro (one | weighted)
  · have congr : r.scale*(a+b)≡A+B [MOD m] := by rw [Nat.mul_add]; exact ra.add rb
    exact cut.1 ((congr.dvd_iff (dvd_refl m)).mp (dvd_mul_of_dvd_right one r.scale))
  · have congr : r.scale*(a+p*b)≡A+r.weight*B [MOD m] := calc
      _ = r.scale*a+p*(r.scale*b) := by ring
      _ ≡ _ [MOD m] := ra.add (pmod.mul rb)
    exact cut.2 ((congr.dvd_iff (dvd_refl m)).mp (dvd_mul_of_dvd_right weighted r.scale))

private theorem from_row {r : Row} {k a b : ℕ} (hk : 2≤k) (rs : r.scale∣278460)
    (r5 : 5∣r.scale) (valid : r.valid=true) (tree : checked r=true)
    (found : find (278460*k+1) certificates ≠ (0,0,0,0))
    (ha : Endpoint r.constant k a) (hb : Endpoint r.constant k b) :
    let x := r.constant*k
    let p := 278460*k+1
    ¬((5*x-p)∣a+b ∨ (5*x-p)∣a+p*b) := by
  let m := r.scale*k-1
  have sp : 0<r.scale := Nat.pos_of_dvd_of_pos rs (by decide)
  have c5 : 5*r.constant=278460+r.scale := by
    rw [Nat.mul_comm]; exact Nat.div_mul_cancel (dvd_add (by decide : 5∣278460) r5)
  have cp : 0<r.constant := by omega
  have sq : r.scale*k=m+1 := by
    have positive := Nat.mul_pos sp (show 0<k by omega)
    dsimp [m]; omega
  let u := 278460/r.scale
  have coeff : r.scale*u=278460 := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel rs
  have pm : 278460*k+1 ≡ r.weight [MOD m] := calc
    278460*k+1 = (r.scale*k)*u+1 := by rw [←coeff]; ring
    _ ≡ 1*u+1 [MOD m] := ((q_class sq).mul_right u).add_right 1
    _ = r.weight := by simp [Row.weight,u,Nat.add_comm]
  have id : 5*(r.constant*k)=278460*k+r.scale*k := by rw [←Nat.mul_assoc,c5,Nat.add_mul]
  have off : 5*(r.constant*k)-(278460*k+1)=m := by omega
  change ¬((5*(r.constant*k)-(278460*k+1))∣a+b ∨
    (5*(r.constant*k)-(278460*k+1))∣a+(278460*k+1)*b)
  rw [off]
  by_cases small : 278460*k+1≤r.limit
  · exact use_test hk (by omega) sq pm (below_sound small certificates tree found) valid ha hb
  · have beyond : (r.weight+1)*r.constant+1≤k := by dsimp [Row.limit] at small; omega
    have bound := Nat.mul_le_mul_left r.scale beyond
    have sg : 5≤r.scale := Nat.le_of_dvd sp r5
    have gap : (r.weight+1)*(r.scale*r.constant)<m := by
      have bound' : (r.weight+1)*(r.scale*r.constant)+r.scale≤r.scale*k := by
        nlinarith only [bound]
      omega
    exact no_pair_at_large_representative_gap sp cp sq pm (by simp [Row.weight]) gap ha hb

def registeredMasks : List (ℕ × ℕ) := [(11,1594),(19,7558),(23,4178),(29,6588774),(31,1916651182),(37,12048781294),(41,1867241186814),(43,340798646),(47,18835637523434),(53,1235138021096878),(59,2323434605418366),(61,2273613226524528638),(67,3660145826484698782),(71,1904538357533391683582),(73,801827491959699061758),(79,90262783041439694060286),(83,1257535800131598351022014),(89,46407209737292398989844478),(97,13273208295288282532824480766),(101,2182831581441917915888233737982),(103,216860567636961622674791858174),(107,1534246092520493449164376367102),(109,131160268505048864256579317530622),(113,2086600993532990144149029168045694),(127,4624538610445492180189527913733283838)]

private theorem original_cover : (headMasks++tailMasks).all (fun z => decide (z∈registeredMasks))=true := by
  decide +kernel

/-- For every index at every size, a witness at one of the moving shifts
requires at least one divisor outside the two endpoint forms. -/
theorem masked_endpoints_impossible {k s a b : ℕ} (hk : 2≤k) (sdiv : s∣278460)
    (five : 5∣s) (hmasks : passes registeredMasks (278460*k+1)=true)
    (ha : Endpoint ((278460+s)/5) k a) (hb : Endpoint ((278460+s)/5) k b) :
    let x := ((278460+s)/5)*k
    let p := 278460*k+1
    ¬((5*x-p)∣a+b ∨ (5*x-p)∣a+p*b) := by
  by_cases huge : 3101765943≤k
  · exact (moving_endpoints_fail huge sdiv five).2.2 a b ha hb
  · have size : 278460*k+1≤bound := by dsimp [bound]; omega
    have pass : passes (headMasks++tailMasks) (278460*k+1)=true := by
      apply List.all_eq_true.mpr
      intro z hz
      exact List.all_eq_true.mp hmasks z (of_decide_eq_true (List.all_eq_true.mp original_cover z hz))
    have good_entry := checked_good size (by omega) pass
    have found : find (278460*k+1) certificates ≠ (0,0,0,0) := by
      intro bad
      have hne : 278460*k+1≠1 := by omega
      simp [good,bad,hne] at good_entry
    obtain ⟨r,hr,rfl⟩ := selected sdiv five
    exact from_row hk sdiv five (List.all_eq_true.mp valid_rows r hr)
      (List.all_eq_true.mp checked_rows r hr) found ha hb

/-- All divisors are endpoints at a prime index, so neither registered
alternative can be supplied by any of the moving shifts. -/
theorem masked_prime_moving_impossible {k s a b : ℕ} (prime : k.Prime)
    (sdiv : s∣278460) (five : 5∣s) (hmasks : passes registeredMasks (278460*k+1)=true)
    (ha : a∣((278460+s)/5)*k) (hb : b∣((278460+s)/5)*k) :
    let x := ((278460+s)/5)*k
    let p := 278460*k+1
    ¬((5*x-p)∣a+b ∨ (5*x-p)∣a+p*b) :=
  masked_endpoints_impossible prime.two_le sdiv five hmasks (divisor_split prime ha) (divisor_split prime hb)

end Sierpinski.MaskedMoving
