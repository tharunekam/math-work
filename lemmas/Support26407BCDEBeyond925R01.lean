prelude
import Support26407BranchValues
import Support26407BranchPartition

namespace Support26407BCDEBeyond925R01
open Support26407FirstCheck Support26407BranchValues Support26407BranchPartition

set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

def row : Row := {
  mask := 0
  prices := [2424, 3269, 267111, 90614, 133587, 278897, 14732, 278899, 7156, 2011, 3572, 1883]
  divisors := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 47, 53, 59, 79, 83, 89, 103, 107, 113, 137, 191, 197, 277, 937, 1087, 1153, 2143, 3929, 7333, 70393, 95401, 125029, 1132177]
  trials := [] }

open Force8191Euler Support26407SieveBox Support26407ZeroSorted Support26407FirstBatched
open Support26407PackingMass Support26407ChainGeometry

private theorem ceiling (n d w : Nat) (lo : w*d ≤ n+d-1) (hi : n+d-1 < (w+1)*d) :
    ceilUnits n d = w := Nat.div_eq_of_lt_le lo hi

private theorem rate_of (r : Row) (q k g h t w : Nat) (low : lower r q = k)
    (geo : ceilUnits (2*L) (q-1) = g) (root : ceilUnits L (q-1) = h)
    (tail : ceilUnits (2*L) (k*q-2) = t) (best : min g (h+t) = w) :
    rate r q = w := by
  unfold rate
  rw [low,geo,root,tail]
  exact best

private theorem cost_of (r : Row) (A B : List Nat) (f : Nat) (qs rs : List Nat) (pr w : Nat)
    (cat : Support26407ZeroMass.filtered Support26407ZeroFree.freeRoots f B = qs)
    (caps : qs.map (rate r) = rs) (prices : Support26407PackingDP.charges r.prices (2^A.length-1) = pr)
    (value : 1217+rs.sum+pr=w) : cost f A B r=w := by
  unfold cost
  rw [cat,caps,prices]
  exact value

private def a : List Nat := [1375555903, 2147483647, 2242911067, 2751458011, 7414796863, 14101229047, 46297267711, 225618225631, 740756237461, 1481512583167, 1804423130623, 4541118036991]
private def b : List Nat := [3, 5, 7, 13, 127, 163, 1303, 3301, 3361, 8191, 26407, 131071, 262111, 524287, 524221, 671743, 4194271, 13520383, 13676287, 13770751, 16777183, 90424351, 108163063, 440532991, 1762653631, 2147483647, 2242911067, 2258403163, 2751458011, 3524263927, 7414796863, 14101229047, 1375555903, 46297267711, 225618225631, 370378118731, 740756237461, 1481512583167, 1804423130623, 4541118036991]
private def f : Nat := 650921190870
private def rn : Nat := 805031652904445213266798114168406705755855455122176116683642009032870943357336482730780507375912082892799980829184102118262530823316931711156297587200012248377725568637135341747463450026918541969299866473093515004247742659979204372218012364317532343889835583433748331226729973547008
private def rd : Nat := 402515826452840985374324526786448754137781144781828246887802696179458658154944951724618429695714130230472704720457625399541231249602366545851647648758013222722219856054671528414721627545448619808893490241863402883919746737560819483652778378808195692341072783521642627336415993685245

private theorem ha : fastAnchors (Repeated41TailEulerOvershoot.fixed ++ [26407, 131071, 262111, 524287, 524221, 671743, 4194271, 13520383, 13676287, 13770751, 16777183, 90424351, 108163063, 440532991, 1762653631, 2147483647, 2242911067, 2258403163, 2751458011, 3524263927, 7414796863, 14101229047, 1375555903, 46297267711, 225618225631, 370378118731, 740756237461, 1481512583167, 1804423130623, 4541118036991]) = a := by decide +kernel
private theorem hb : ((Repeated41TailEulerOvershoot.fixed ++ [26407, 131071, 262111, 524287, 524221, 671743, 4194271, 13520383, 13676287, 13770751, 16777183, 90424351, 108163063, 440532991, 1762653631, 2147483647, 2242911067, 2258403163, 2751458011, 3524263927, 7414796863, 14101229047, 1375555903, 46297267711, 225618225631, 370378118731, 740756237461, 1481512583167, 1804423130623, 4541118036991]) ++ []) = b := by decide +kernel
private theorem hn : eulerNum (Repeated41TailEulerOvershoot.fixed ++ [26407, 131071, 262111, 524287, 524221, 671743, 4194271, 13520383, 13676287, 13770751, 16777183, 90424351, 108163063, 440532991, 1762653631, 2147483647, 2242911067, 2258403163, 2751458011, 3524263927, 7414796863, 14101229047, 1375555903, 46297267711, 225618225631, 370378118731, 740756237461, 1481512583167, 1804423130623, 4541118036991]) = rn := by decide +kernel
private theorem hd : (Repeated41TailEulerOvershoot.fixed ++ [26407, 131071, 262111, 524287, 524221, 671743, 4194271, 13520383, 13676287, 13770751, 16777183, 90424351, 108163063, 440532991, 1762653631, 2147483647, 2242911067, 2258403163, 2751458011, 3524263927, 7414796863, 14101229047, 1375555903, 46297267711, 225618225631, 370378118731, 740756237461, 1481512583167, 1804423130623, 4541118036991]).prod = rd := by decide +kernel
private theorem hf : minPrime (Repeated41TailEulerOvershoot.fixed ++ [26407, 131071, 262111, 524287, 524221, 671743, 4194271, 13520383, 13676287, 13770751, 16777183, 90424351, 108163063, 440532991, 1762653631, 2147483647, 2242911067, 2258403163, 2751458011, 3524263927, 7414796863, 14101229047, 1375555903, 46297267711, 225618225631, 370378118731, 740756237461, 1481512583167, 1804423130623, 4541118036991]) = f := by decide +kernel

private theorem edge : Support26407BranchCap.edges rn rd f b row true = true := by decide +kernel
private theorem exc : special a row = true := by decide +kernel
private theorem hi : (!true || a.all (fun q => decide (128≤q))) = true := by decide +kernel
private theorem floor_ok : 18128≤rn/(2*rd-rn) := by decide +kernel
private theorem filtered_ok : Support26407ZeroMass.filtered Support26407ZeroFree.freeRoots f b = ([9728213485567, 12464273528383, 38912853942271, 231034880786431, 1309527737575843, 3696558092582911, 18944860224487423, 46161896180547583, 5363825613110657023, 163212338941487218687, 274359941760640014614527] : List Nat) := by decide +kernel
private theorem low0 : lower row 9728213485567 = 2 := by decide +kernel
private theorem ceG0 : ceilUnits (2*L) (9728213485567-1) = 205588 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH0 : ceilUnits L (9728213485567-1) = 102794 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT0 : ceilUnits (2*L) (2*9728213485567-2) = 102794 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate0 : rate row 9728213485567 = 205588 :=
  rate_of row 9728213485567 2 205588 102794 102794 205588 low0 ceG0 ceH0 ceT0 (by decide +kernel)
private theorem low1 : lower row 12464273528383 = 2 := by decide +kernel
private theorem ceG1 : ceilUnits (2*L) (12464273528383-1) = 160459 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH1 : ceilUnits L (12464273528383-1) = 80230 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT1 : ceilUnits (2*L) (2*12464273528383-2) = 80230 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate1 : rate row 12464273528383 = 160459 :=
  rate_of row 12464273528383 2 160459 80230 80230 160459 low1 ceG1 ceH1 ceT1 (by decide +kernel)
private theorem low2 : lower row 38912853942271 = 2 := by decide +kernel
private theorem ceG2 : ceilUnits (2*L) (38912853942271-1) = 51397 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH2 : ceilUnits L (38912853942271-1) = 25699 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT2 : ceilUnits (2*L) (2*38912853942271-2) = 25699 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate2 : rate row 38912853942271 = 51397 :=
  rate_of row 38912853942271 2 51397 25699 25699 51397 low2 ceG2 ceH2 ceT2 (by decide +kernel)
private theorem low3 : lower row 231034880786431 = 2 := by decide +kernel
private theorem ceG3 : ceilUnits (2*L) (231034880786431-1) = 8657 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH3 : ceilUnits L (231034880786431-1) = 4329 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT3 : ceilUnits (2*L) (2*231034880786431-2) = 4329 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate3 : rate row 231034880786431 = 8657 :=
  rate_of row 231034880786431 2 8657 4329 4329 8657 low3 ceG3 ceH3 ceT3 (by decide +kernel)
private theorem low4 : lower row 1309527737575843 = 2 := by decide +kernel
private theorem ceG4 : ceilUnits (2*L) (1309527737575843-1) = 1528 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH4 : ceilUnits L (1309527737575843-1) = 764 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT4 : ceilUnits (2*L) (2*1309527737575843-2) = 764 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate4 : rate row 1309527737575843 = 1528 :=
  rate_of row 1309527737575843 2 1528 764 764 1528 low4 ceG4 ceH4 ceT4 (by decide +kernel)
private theorem low5 : lower row 3696558092582911 = 2 := by decide +kernel
private theorem ceG5 : ceilUnits (2*L) (3696558092582911-1) = 542 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH5 : ceilUnits L (3696558092582911-1) = 271 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT5 : ceilUnits (2*L) (2*3696558092582911-2) = 271 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate5 : rate row 3696558092582911 = 542 :=
  rate_of row 3696558092582911 2 542 271 271 542 low5 ceG5 ceH5 ceT5 (by decide +kernel)
private theorem low6 : lower row 18944860224487423 = 2 := by decide +kernel
private theorem ceG6 : ceilUnits (2*L) (18944860224487423-1) = 106 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH6 : ceilUnits L (18944860224487423-1) = 53 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT6 : ceilUnits (2*L) (2*18944860224487423-2) = 53 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate6 : rate row 18944860224487423 = 106 :=
  rate_of row 18944860224487423 2 106 53 53 106 low6 ceG6 ceH6 ceT6 (by decide +kernel)
private theorem low7 : lower row 46161896180547583 = 2 := by decide +kernel
private theorem ceG7 : ceilUnits (2*L) (46161896180547583-1) = 44 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH7 : ceilUnits L (46161896180547583-1) = 22 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT7 : ceilUnits (2*L) (2*46161896180547583-2) = 22 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate7 : rate row 46161896180547583 = 44 :=
  rate_of row 46161896180547583 2 44 22 22 44 low7 ceG7 ceH7 ceT7 (by decide +kernel)
private theorem low8 : lower row 5363825613110657023 = 2 := by decide +kernel
private theorem ceG8 : ceilUnits (2*L) (5363825613110657023-1) = 1 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH8 : ceilUnits L (5363825613110657023-1) = 1 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT8 : ceilUnits (2*L) (2*5363825613110657023-2) = 1 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate8 : rate row 5363825613110657023 = 1 :=
  rate_of row 5363825613110657023 2 1 1 1 1 low8 ceG8 ceH8 ceT8 (by decide +kernel)
private theorem low9 : lower row 163212338941487218687 = 2 := by decide +kernel
private theorem ceG9 : ceilUnits (2*L) (163212338941487218687-1) = 1 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH9 : ceilUnits L (163212338941487218687-1) = 1 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT9 : ceilUnits (2*L) (2*163212338941487218687-2) = 1 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate9 : rate row 163212338941487218687 = 1 :=
  rate_of row 163212338941487218687 2 1 1 1 1 low9 ceG9 ceH9 ceT9 (by decide +kernel)
private theorem low10 : lower row 274359941760640014614527 = 2 := by decide +kernel
private theorem ceG10 : ceilUnits (2*L) (274359941760640014614527-1) = 1 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH10 : ceilUnits L (274359941760640014614527-1) = 1 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT10 : ceilUnits (2*L) (2*274359941760640014614527-2) = 1 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate10 : rate row 274359941760640014614527 = 1 :=
  rate_of row 274359941760640014614527 2 1 1 1 1 low10 ceG10 ceH10 ceT10 (by decide +kernel)
private theorem rate_map : ([9728213485567, 12464273528383, 38912853942271, 231034880786431, 1309527737575843, 3696558092582911, 18944860224487423, 46161896180547583, 5363825613110657023, 163212338941487218687, 274359941760640014614527] : List Nat).map (rate row) = [205588, 160459, 51397, 8657, 1528, 542, 106, 44, 1, 1, 1] := by
  simp only [List.map_cons,List.map_nil,rate0,rate1,rate2,rate3,rate4,rate5,rate6,rate7,rate8,rate9,rate10]

private theorem charge_sum : Support26407PackingDP.charges row.prices (2^a.length-1) = 1084155 := by decide +kernel
private theorem budget : cost f a b row = 1513696 :=
  cost_of row a b f [9728213485567, 12464273528383, 38912853942271, 231034880786431, 1309527737575843, 3696558092582911, 18944860224487423, 46161896180547583, 5363825613110657023, 163212338941487218687, 274359941760640014614527] [205588, 160459, 51397, 8657, 1528, 542, 106, 44, 1, 1, 1] 1084155 1513696
    filtered_ok rate_map charge_sum (by decide +kernel)
private theorem margin : rn*((exceptionalFloor+1)*(exceptionalFloor+1))*L <
    (2*rd*(exceptionalFloor*exceptionalFloor))*(L-1513696) := by decide +kernel

private def test := tile f a b row
private theorem h0 : (List.range' 0 16).all test = true := by decide +kernel
private theorem h16 : (List.range' 16 16).all test = true := by decide +kernel
private theorem h32 : (List.range' 32 16).all test = true := by decide +kernel
private theorem h48 : (List.range' 48 16).all test = true := by decide +kernel
private theorem h64 : (List.range' 64 16).all test = true := by decide +kernel
private theorem h80 : (List.range' 80 16).all test = true := by decide +kernel
private theorem h96 : (List.range' 96 16).all test = true := by decide +kernel
private theorem h112 : (List.range' 112 16).all test = true := by decide +kernel
private theorem h128 : (List.range' 128 16).all test = true := by decide +kernel
private theorem h144 : (List.range' 144 16).all test = true := by decide +kernel
private theorem h160 : (List.range' 160 16).all test = true := by decide +kernel
private theorem h176 : (List.range' 176 16).all test = true := by decide +kernel
private theorem h192 : (List.range' 192 16).all test = true := by decide +kernel
private theorem h208 : (List.range' 208 16).all test = true := by decide +kernel
private theorem h224 : (List.range' 224 16).all test = true := by decide +kernel
private theorem h240 : (List.range' 240 16).all test = true := by decide +kernel
private theorem h256 : (List.range' 256 16).all test = true := by decide +kernel
private theorem h272 : (List.range' 272 16).all test = true := by decide +kernel
private theorem h288 : (List.range' 288 16).all test = true := by decide +kernel
private theorem h304 : (List.range' 304 16).all test = true := by decide +kernel
private theorem h320 : (List.range' 320 16).all test = true := by decide +kernel
private theorem h336 : (List.range' 336 16).all test = true := by decide +kernel
private theorem h352 : (List.range' 352 16).all test = true := by decide +kernel
private theorem h368 : (List.range' 368 16).all test = true := by decide +kernel
private theorem h384 : (List.range' 384 16).all test = true := by decide +kernel
private theorem h400 : (List.range' 400 16).all test = true := by decide +kernel
private theorem h416 : (List.range' 416 16).all test = true := by decide +kernel
private theorem h432 : (List.range' 432 16).all test = true := by decide +kernel
private theorem h448 : (List.range' 448 16).all test = true := by decide +kernel
private theorem h464 : (List.range' 464 16).all test = true := by decide +kernel
private theorem h480 : (List.range' 480 16).all test = true := by decide +kernel
private theorem h496 : (List.range' 496 16).all test = true := by decide +kernel
private theorem h512 : (List.range' 512 16).all test = true := by decide +kernel
private theorem h528 : (List.range' 528 16).all test = true := by decide +kernel
private theorem h544 : (List.range' 544 16).all test = true := by decide +kernel
private theorem h560 : (List.range' 560 16).all test = true := by decide +kernel
private theorem h576 : (List.range' 576 16).all test = true := by decide +kernel
private theorem h592 : (List.range' 592 16).all test = true := by decide +kernel
private theorem h608 : (List.range' 608 16).all test = true := by decide +kernel
private theorem h624 : (List.range' 624 16).all test = true := by decide +kernel
private theorem h640 : (List.range' 640 16).all test = true := by decide +kernel
private theorem h656 : (List.range' 656 16).all test = true := by decide +kernel
private theorem h672 : (List.range' 672 16).all test = true := by decide +kernel
private theorem h688 : (List.range' 688 16).all test = true := by decide +kernel
private theorem h704 : (List.range' 704 16).all test = true := by decide +kernel
private theorem h720 : (List.range' 720 16).all test = true := by decide +kernel
private theorem h736 : (List.range' 736 16).all test = true := by decide +kernel
private theorem h752 : (List.range' 752 16).all test = true := by decide +kernel
private theorem h768 : (List.range' 768 16).all test = true := by decide +kernel
private theorem h784 : (List.range' 784 16).all test = true := by decide +kernel
private theorem h800 : (List.range' 800 16).all test = true := by decide +kernel
private theorem h816 : (List.range' 816 16).all test = true := by decide +kernel
private theorem h832 : (List.range' 832 16).all test = true := by decide +kernel
private theorem h848 : (List.range' 848 16).all test = true := by decide +kernel
private theorem h864 : (List.range' 864 16).all test = true := by decide +kernel
private theorem h880 : (List.range' 880 16).all test = true := by decide +kernel
private theorem h896 : (List.range' 896 16).all test = true := by decide +kernel
private theorem h912 : (List.range' 912 16).all test = true := by decide +kernel
private theorem h928 : (List.range' 928 16).all test = true := by decide +kernel
private theorem h944 : (List.range' 944 16).all test = true := by decide +kernel
private theorem h960 : (List.range' 960 16).all test = true := by decide +kernel
private theorem h976 : (List.range' 976 16).all test = true := by decide +kernel
private theorem h992 : (List.range' 992 16).all test = true := by decide +kernel
private theorem h1008 : (List.range' 1008 16).all test = true := by decide +kernel
private theorem h1024 : (List.range' 1024 16).all test = true := by decide +kernel
private theorem h1040 : (List.range' 1040 16).all test = true := by decide +kernel
private theorem h1056 : (List.range' 1056 16).all test = true := by decide +kernel
private theorem h1072 : (List.range' 1072 16).all test = true := by decide +kernel
private theorem h1088 : (List.range' 1088 16).all test = true := by decide +kernel
private theorem h1104 : (List.range' 1104 16).all test = true := by decide +kernel
private theorem h1120 : (List.range' 1120 16).all test = true := by decide +kernel
private theorem h1136 : (List.range' 1136 16).all test = true := by decide +kernel
private theorem h1152 : (List.range' 1152 16).all test = true := by decide +kernel
private theorem h1168 : (List.range' 1168 16).all test = true := by decide +kernel
private theorem h1184 : (List.range' 1184 16).all test = true := by decide +kernel
private theorem h1200 : (List.range' 1200 16).all test = true := by decide +kernel
private theorem h1216 : (List.range' 1216 16).all test = true := by decide +kernel
private theorem h1232 : (List.range' 1232 16).all test = true := by decide +kernel
private theorem h1248 : (List.range' 1248 16).all test = true := by decide +kernel
private theorem h1264 : (List.range' 1264 16).all test = true := by decide +kernel
private theorem h1280 : (List.range' 1280 16).all test = true := by decide +kernel
private theorem h1296 : (List.range' 1296 16).all test = true := by decide +kernel
private theorem h1312 : (List.range' 1312 16).all test = true := by decide +kernel
private theorem h1328 : (List.range' 1328 16).all test = true := by decide +kernel
private theorem h1344 : (List.range' 1344 16).all test = true := by decide +kernel
private theorem h1360 : (List.range' 1360 16).all test = true := by decide +kernel
private theorem h1376 : (List.range' 1376 16).all test = true := by decide +kernel
private theorem h1392 : (List.range' 1392 16).all test = true := by decide +kernel
private theorem h1408 : (List.range' 1408 16).all test = true := by decide +kernel
private theorem h1424 : (List.range' 1424 16).all test = true := by decide +kernel
private theorem h1440 : (List.range' 1440 16).all test = true := by decide +kernel
private theorem h1456 : (List.range' 1456 16).all test = true := by decide +kernel
private theorem h1472 : (List.range' 1472 16).all test = true := by decide +kernel
private theorem h1488 : (List.range' 1488 16).all test = true := by decide +kernel
private theorem h1504 : (List.range' 1504 16).all test = true := by decide +kernel
private theorem h1520 : (List.range' 1520 16).all test = true := by decide +kernel
private theorem h1536 : (List.range' 1536 16).all test = true := by decide +kernel
private theorem h1552 : (List.range' 1552 16).all test = true := by decide +kernel
private theorem h1568 : (List.range' 1568 16).all test = true := by decide +kernel
private theorem h1584 : (List.range' 1584 16).all test = true := by decide +kernel
private theorem h1600 : (List.range' 1600 16).all test = true := by decide +kernel
private theorem h1616 : (List.range' 1616 16).all test = true := by decide +kernel
private theorem h1632 : (List.range' 1632 16).all test = true := by decide +kernel
private theorem h1648 : (List.range' 1648 16).all test = true := by decide +kernel
private theorem h1664 : (List.range' 1664 16).all test = true := by decide +kernel
private theorem h1680 : (List.range' 1680 16).all test = true := by decide +kernel
private theorem h1696 : (List.range' 1696 16).all test = true := by decide +kernel
private theorem h1712 : (List.range' 1712 16).all test = true := by decide +kernel
private theorem h1728 : (List.range' 1728 16).all test = true := by decide +kernel
private theorem h1744 : (List.range' 1744 16).all test = true := by decide +kernel
private theorem h1760 : (List.range' 1760 16).all test = true := by decide +kernel
private theorem h1776 : (List.range' 1776 16).all test = true := by decide +kernel
private theorem h1792 : (List.range' 1792 16).all test = true := by decide +kernel
private theorem h1808 : (List.range' 1808 16).all test = true := by decide +kernel
private theorem h1824 : (List.range' 1824 16).all test = true := by decide +kernel
private theorem h1840 : (List.range' 1840 16).all test = true := by decide +kernel
private theorem h1856 : (List.range' 1856 16).all test = true := by decide +kernel
private theorem h1872 : (List.range' 1872 16).all test = true := by decide +kernel
private theorem h1888 : (List.range' 1888 16).all test = true := by decide +kernel
private theorem h1904 : (List.range' 1904 16).all test = true := by decide +kernel
private theorem h1920 : (List.range' 1920 16).all test = true := by decide +kernel
private theorem h1936 : (List.range' 1936 16).all test = true := by decide +kernel
private theorem h1952 : (List.range' 1952 16).all test = true := by decide +kernel
private theorem h1968 : (List.range' 1968 16).all test = true := by decide +kernel
private theorem h1984 : (List.range' 1984 16).all test = true := by decide +kernel
private theorem h2000 : (List.range' 2000 16).all test = true := by decide +kernel
private theorem h2016 : (List.range' 2016 16).all test = true := by decide +kernel
private theorem h2032 : (List.range' 2032 16).all test = true := by decide +kernel
private theorem h2048 : (List.range' 2048 16).all test = true := by decide +kernel
private theorem h2064 : (List.range' 2064 16).all test = true := by decide +kernel
private theorem h2080 : (List.range' 2080 16).all test = true := by decide +kernel
private theorem h2096 : (List.range' 2096 16).all test = true := by decide +kernel
private theorem h2112 : (List.range' 2112 16).all test = true := by decide +kernel
private theorem h2128 : (List.range' 2128 16).all test = true := by decide +kernel
private theorem h2144 : (List.range' 2144 16).all test = true := by decide +kernel
private theorem h2160 : (List.range' 2160 16).all test = true := by decide +kernel
private theorem h2176 : (List.range' 2176 16).all test = true := by decide +kernel
private theorem h2192 : (List.range' 2192 16).all test = true := by decide +kernel
private theorem h2208 : (List.range' 2208 16).all test = true := by decide +kernel
private theorem h2224 : (List.range' 2224 16).all test = true := by decide +kernel
private theorem h2240 : (List.range' 2240 16).all test = true := by decide +kernel
private theorem h2256 : (List.range' 2256 16).all test = true := by decide +kernel
private theorem h2272 : (List.range' 2272 16).all test = true := by decide +kernel
private theorem h2288 : (List.range' 2288 16).all test = true := by decide +kernel
private theorem h2304 : (List.range' 2304 16).all test = true := by decide +kernel
private theorem h2320 : (List.range' 2320 16).all test = true := by decide +kernel
private theorem h2336 : (List.range' 2336 16).all test = true := by decide +kernel
private theorem h2352 : (List.range' 2352 16).all test = true := by decide +kernel
private theorem h2368 : (List.range' 2368 16).all test = true := by decide +kernel
private theorem h2384 : (List.range' 2384 16).all test = true := by decide +kernel
private theorem h2400 : (List.range' 2400 16).all test = true := by decide +kernel
private theorem h2416 : (List.range' 2416 16).all test = true := by decide +kernel
private theorem h2432 : (List.range' 2432 16).all test = true := by decide +kernel
private theorem h2448 : (List.range' 2448 16).all test = true := by decide +kernel
private theorem h2464 : (List.range' 2464 16).all test = true := by decide +kernel
private theorem h2480 : (List.range' 2480 16).all test = true := by decide +kernel
private theorem h2496 : (List.range' 2496 16).all test = true := by decide +kernel
private theorem h2512 : (List.range' 2512 16).all test = true := by decide +kernel
private theorem h2528 : (List.range' 2528 16).all test = true := by decide +kernel
private theorem h2544 : (List.range' 2544 16).all test = true := by decide +kernel
private theorem h2560 : (List.range' 2560 16).all test = true := by decide +kernel
private theorem h2576 : (List.range' 2576 16).all test = true := by decide +kernel
private theorem h2592 : (List.range' 2592 16).all test = true := by decide +kernel
private theorem h2608 : (List.range' 2608 16).all test = true := by decide +kernel
private theorem h2624 : (List.range' 2624 16).all test = true := by decide +kernel
private theorem h2640 : (List.range' 2640 16).all test = true := by decide +kernel
private theorem h2656 : (List.range' 2656 16).all test = true := by decide +kernel
private theorem h2672 : (List.range' 2672 16).all test = true := by decide +kernel
private theorem h2688 : (List.range' 2688 16).all test = true := by decide +kernel
private theorem h2704 : (List.range' 2704 16).all test = true := by decide +kernel
private theorem h2720 : (List.range' 2720 16).all test = true := by decide +kernel
private theorem h2736 : (List.range' 2736 16).all test = true := by decide +kernel
private theorem h2752 : (List.range' 2752 16).all test = true := by decide +kernel
private theorem h2768 : (List.range' 2768 16).all test = true := by decide +kernel
private theorem h2784 : (List.range' 2784 16).all test = true := by decide +kernel
private theorem h2800 : (List.range' 2800 16).all test = true := by decide +kernel
private theorem h2816 : (List.range' 2816 16).all test = true := by decide +kernel
private theorem h2832 : (List.range' 2832 16).all test = true := by decide +kernel
private theorem h2848 : (List.range' 2848 16).all test = true := by decide +kernel
private theorem h2864 : (List.range' 2864 16).all test = true := by decide +kernel
private theorem h2880 : (List.range' 2880 16).all test = true := by decide +kernel
private theorem h2896 : (List.range' 2896 16).all test = true := by decide +kernel
private theorem h2912 : (List.range' 2912 16).all test = true := by decide +kernel
private theorem h2928 : (List.range' 2928 16).all test = true := by decide +kernel
private theorem h2944 : (List.range' 2944 16).all test = true := by decide +kernel
private theorem h2960 : (List.range' 2960 16).all test = true := by decide +kernel
private theorem h2976 : (List.range' 2976 16).all test = true := by decide +kernel
private theorem h2992 : (List.range' 2992 16).all test = true := by decide +kernel
private theorem h3008 : (List.range' 3008 16).all test = true := by decide +kernel
private theorem h3024 : (List.range' 3024 16).all test = true := by decide +kernel
private theorem h3040 : (List.range' 3040 16).all test = true := by decide +kernel
private theorem h3056 : (List.range' 3056 16).all test = true := by decide +kernel
private theorem h3072 : (List.range' 3072 16).all test = true := by decide +kernel
private theorem h3088 : (List.range' 3088 16).all test = true := by decide +kernel
private theorem h3104 : (List.range' 3104 16).all test = true := by decide +kernel
private theorem h3120 : (List.range' 3120 16).all test = true := by decide +kernel
private theorem h3136 : (List.range' 3136 16).all test = true := by decide +kernel
private theorem h3152 : (List.range' 3152 16).all test = true := by decide +kernel
private theorem h3168 : (List.range' 3168 16).all test = true := by decide +kernel
private theorem h3184 : (List.range' 3184 16).all test = true := by decide +kernel
private theorem h3200 : (List.range' 3200 16).all test = true := by decide +kernel
private theorem h3216 : (List.range' 3216 16).all test = true := by decide +kernel
private theorem h3232 : (List.range' 3232 16).all test = true := by decide +kernel
private theorem h3248 : (List.range' 3248 16).all test = true := by decide +kernel
private theorem h3264 : (List.range' 3264 16).all test = true := by decide +kernel
private theorem h3280 : (List.range' 3280 16).all test = true := by decide +kernel
private theorem h3296 : (List.range' 3296 16).all test = true := by decide +kernel
private theorem h3312 : (List.range' 3312 16).all test = true := by decide +kernel
private theorem h3328 : (List.range' 3328 16).all test = true := by decide +kernel
private theorem h3344 : (List.range' 3344 16).all test = true := by decide +kernel
private theorem h3360 : (List.range' 3360 16).all test = true := by decide +kernel
private theorem h3376 : (List.range' 3376 16).all test = true := by decide +kernel
private theorem h3392 : (List.range' 3392 16).all test = true := by decide +kernel
private theorem h3408 : (List.range' 3408 16).all test = true := by decide +kernel
private theorem h3424 : (List.range' 3424 16).all test = true := by decide +kernel
private theorem h3440 : (List.range' 3440 16).all test = true := by decide +kernel
private theorem h3456 : (List.range' 3456 16).all test = true := by decide +kernel
private theorem h3472 : (List.range' 3472 16).all test = true := by decide +kernel
private theorem h3488 : (List.range' 3488 16).all test = true := by decide +kernel
private theorem h3504 : (List.range' 3504 16).all test = true := by decide +kernel
private theorem h3520 : (List.range' 3520 16).all test = true := by decide +kernel
private theorem h3536 : (List.range' 3536 16).all test = true := by decide +kernel
private theorem h3552 : (List.range' 3552 16).all test = true := by decide +kernel
private theorem h3568 : (List.range' 3568 16).all test = true := by decide +kernel
private theorem h3584 : (List.range' 3584 16).all test = true := by decide +kernel
private theorem h3600 : (List.range' 3600 16).all test = true := by decide +kernel
private theorem h3616 : (List.range' 3616 16).all test = true := by decide +kernel
private theorem h3632 : (List.range' 3632 16).all test = true := by decide +kernel
private theorem h3648 : (List.range' 3648 16).all test = true := by decide +kernel
private theorem h3664 : (List.range' 3664 16).all test = true := by decide +kernel
private theorem h3680 : (List.range' 3680 16).all test = true := by decide +kernel
private theorem h3696 : (List.range' 3696 16).all test = true := by decide +kernel
private theorem h3712 : (List.range' 3712 16).all test = true := by decide +kernel
private theorem h3728 : (List.range' 3728 16).all test = true := by decide +kernel
private theorem h3744 : (List.range' 3744 16).all test = true := by decide +kernel
private theorem h3760 : (List.range' 3760 16).all test = true := by decide +kernel
private theorem h3776 : (List.range' 3776 16).all test = true := by decide +kernel
private theorem h3792 : (List.range' 3792 16).all test = true := by decide +kernel
private theorem h3808 : (List.range' 3808 16).all test = true := by decide +kernel
private theorem h3824 : (List.range' 3824 16).all test = true := by decide +kernel
private theorem h3840 : (List.range' 3840 16).all test = true := by decide +kernel
private theorem h3856 : (List.range' 3856 16).all test = true := by decide +kernel
private theorem h3872 : (List.range' 3872 16).all test = true := by decide +kernel
private theorem h3888 : (List.range' 3888 16).all test = true := by decide +kernel
private theorem h3904 : (List.range' 3904 16).all test = true := by decide +kernel
private theorem h3920 : (List.range' 3920 16).all test = true := by decide +kernel
private theorem h3936 : (List.range' 3936 16).all test = true := by decide +kernel
private theorem h3952 : (List.range' 3952 16).all test = true := by decide +kernel
private theorem h3968 : (List.range' 3968 16).all test = true := by decide +kernel
private theorem h3984 : (List.range' 3984 16).all test = true := by decide +kernel
private theorem h4000 : (List.range' 4000 16).all test = true := by decide +kernel
private theorem h4016 : (List.range' 4016 16).all test = true := by decide +kernel
private theorem h4032 : (List.range' 4032 16).all test = true := by decide +kernel
private theorem h4048 : (List.range' 4048 16).all test = true := by decide +kernel
private theorem h4064 : (List.range' 4064 16).all test = true := by decide +kernel
private theorem h4080 : (List.range' 4080 16).all test = true := by decide +kernel
private def blocks := [List.range' 0 16,List.range' 16 16,List.range' 32 16,List.range' 48 16,List.range' 64 16,List.range' 80 16,List.range' 96 16,List.range' 112 16,List.range' 128 16,List.range' 144 16,List.range' 160 16,List.range' 176 16,List.range' 192 16,List.range' 208 16,List.range' 224 16,List.range' 240 16,List.range' 256 16,List.range' 272 16,List.range' 288 16,List.range' 304 16,List.range' 320 16,List.range' 336 16,List.range' 352 16,List.range' 368 16,List.range' 384 16,List.range' 400 16,List.range' 416 16,List.range' 432 16,List.range' 448 16,List.range' 464 16,List.range' 480 16,List.range' 496 16,List.range' 512 16,List.range' 528 16,List.range' 544 16,List.range' 560 16,List.range' 576 16,List.range' 592 16,List.range' 608 16,List.range' 624 16,List.range' 640 16,List.range' 656 16,List.range' 672 16,List.range' 688 16,List.range' 704 16,List.range' 720 16,List.range' 736 16,List.range' 752 16,List.range' 768 16,List.range' 784 16,List.range' 800 16,List.range' 816 16,List.range' 832 16,List.range' 848 16,List.range' 864 16,List.range' 880 16,List.range' 896 16,List.range' 912 16,List.range' 928 16,List.range' 944 16,List.range' 960 16,List.range' 976 16,List.range' 992 16,List.range' 1008 16,List.range' 1024 16,List.range' 1040 16,List.range' 1056 16,List.range' 1072 16,List.range' 1088 16,List.range' 1104 16,List.range' 1120 16,List.range' 1136 16,List.range' 1152 16,List.range' 1168 16,List.range' 1184 16,List.range' 1200 16,List.range' 1216 16,List.range' 1232 16,List.range' 1248 16,List.range' 1264 16,List.range' 1280 16,List.range' 1296 16,List.range' 1312 16,List.range' 1328 16,List.range' 1344 16,List.range' 1360 16,List.range' 1376 16,List.range' 1392 16,List.range' 1408 16,List.range' 1424 16,List.range' 1440 16,List.range' 1456 16,List.range' 1472 16,List.range' 1488 16,List.range' 1504 16,List.range' 1520 16,List.range' 1536 16,List.range' 1552 16,List.range' 1568 16,List.range' 1584 16,List.range' 1600 16,List.range' 1616 16,List.range' 1632 16,List.range' 1648 16,List.range' 1664 16,List.range' 1680 16,List.range' 1696 16,List.range' 1712 16,List.range' 1728 16,List.range' 1744 16,List.range' 1760 16,List.range' 1776 16,List.range' 1792 16,List.range' 1808 16,List.range' 1824 16,List.range' 1840 16,List.range' 1856 16,List.range' 1872 16,List.range' 1888 16,List.range' 1904 16,List.range' 1920 16,List.range' 1936 16,List.range' 1952 16,List.range' 1968 16,List.range' 1984 16,List.range' 2000 16,List.range' 2016 16,List.range' 2032 16,List.range' 2048 16,List.range' 2064 16,List.range' 2080 16,List.range' 2096 16,List.range' 2112 16,List.range' 2128 16,List.range' 2144 16,List.range' 2160 16,List.range' 2176 16,List.range' 2192 16,List.range' 2208 16,List.range' 2224 16,List.range' 2240 16,List.range' 2256 16,List.range' 2272 16,List.range' 2288 16,List.range' 2304 16,List.range' 2320 16,List.range' 2336 16,List.range' 2352 16,List.range' 2368 16,List.range' 2384 16,List.range' 2400 16,List.range' 2416 16,List.range' 2432 16,List.range' 2448 16,List.range' 2464 16,List.range' 2480 16,List.range' 2496 16,List.range' 2512 16,List.range' 2528 16,List.range' 2544 16,List.range' 2560 16,List.range' 2576 16,List.range' 2592 16,List.range' 2608 16,List.range' 2624 16,List.range' 2640 16,List.range' 2656 16,List.range' 2672 16,List.range' 2688 16,List.range' 2704 16,List.range' 2720 16,List.range' 2736 16,List.range' 2752 16,List.range' 2768 16,List.range' 2784 16,List.range' 2800 16,List.range' 2816 16,List.range' 2832 16,List.range' 2848 16,List.range' 2864 16,List.range' 2880 16,List.range' 2896 16,List.range' 2912 16,List.range' 2928 16,List.range' 2944 16,List.range' 2960 16,List.range' 2976 16,List.range' 2992 16,List.range' 3008 16,List.range' 3024 16,List.range' 3040 16,List.range' 3056 16,List.range' 3072 16,List.range' 3088 16,List.range' 3104 16,List.range' 3120 16,List.range' 3136 16,List.range' 3152 16,List.range' 3168 16,List.range' 3184 16,List.range' 3200 16,List.range' 3216 16,List.range' 3232 16,List.range' 3248 16,List.range' 3264 16,List.range' 3280 16,List.range' 3296 16,List.range' 3312 16,List.range' 3328 16,List.range' 3344 16,List.range' 3360 16,List.range' 3376 16,List.range' 3392 16,List.range' 3408 16,List.range' 3424 16,List.range' 3440 16,List.range' 3456 16,List.range' 3472 16,List.range' 3488 16,List.range' 3504 16,List.range' 3520 16,List.range' 3536 16,List.range' 3552 16,List.range' 3568 16,List.range' 3584 16,List.range' 3600 16,List.range' 3616 16,List.range' 3632 16,List.range' 3648 16,List.range' 3664 16,List.range' 3680 16,List.range' 3696 16,List.range' 3712 16,List.range' 3728 16,List.range' 3744 16,List.range' 3760 16,List.range' 3776 16,List.range' 3792 16,List.range' 3808 16,List.range' 3824 16,List.range' 3840 16,List.range' 3856 16,List.range' 3872 16,List.range' 3888 16,List.range' 3904 16,List.range' 3920 16,List.range' 3936 16,List.range' 3952 16,List.range' 3968 16,List.range' 3984 16,List.range' 4000 16,List.range' 4016 16,List.range' 4032 16,List.range' 4048 16,List.range' 4064 16,List.range' 4080 16]
private theorem rays : (List.range (2^a.length)).all test = true := by
  apply all_blocks test blocks (by decide +kernel)
  simp only [blocks,List.all_cons,List.all_nil,h0,h16,h32,h48,h64,h80,h96,h112,h128,h144,h160,h176,h192,h208,h224,h240,h256,h272,h288,h304,h320,h336,h352,h368,h384,h400,h416,h432,h448,h464,h480,h496,h512,h528,h544,h560,h576,h592,h608,h624,h640,h656,h672,h688,h704,h720,h736,h752,h768,h784,h800,h816,h832,h848,h864,h880,h896,h912,h928,h944,h960,h976,h992,h1008,h1024,h1040,h1056,h1072,h1088,h1104,h1120,h1136,h1152,h1168,h1184,h1200,h1216,h1232,h1248,h1264,h1280,h1296,h1312,h1328,h1344,h1360,h1376,h1392,h1408,h1424,h1440,h1456,h1472,h1488,h1504,h1520,h1536,h1552,h1568,h1584,h1600,h1616,h1632,h1648,h1664,h1680,h1696,h1712,h1728,h1744,h1760,h1776,h1792,h1808,h1824,h1840,h1856,h1872,h1888,h1904,h1920,h1936,h1952,h1968,h1984,h2000,h2016,h2032,h2048,h2064,h2080,h2096,h2112,h2128,h2144,h2160,h2176,h2192,h2208,h2224,h2240,h2256,h2272,h2288,h2304,h2320,h2336,h2352,h2368,h2384,h2400,h2416,h2432,h2448,h2464,h2480,h2496,h2512,h2528,h2544,h2560,h2576,h2592,h2608,h2624,h2640,h2656,h2672,h2688,h2704,h2720,h2736,h2752,h2768,h2784,h2800,h2816,h2832,h2848,h2864,h2880,h2896,h2912,h2928,h2944,h2960,h2976,h2992,h3008,h3024,h3040,h3056,h3072,h3088,h3104,h3120,h3136,h3152,h3168,h3184,h3200,h3216,h3232,h3248,h3264,h3280,h3296,h3312,h3328,h3344,h3360,h3376,h3392,h3408,h3424,h3440,h3456,h3472,h3488,h3504,h3520,h3536,h3552,h3568,h3584,h3600,h3616,h3632,h3648,h3664,h3680,h3696,h3712,h3728,h3744,h3760,h3776,h3792,h3808,h3824,h3840,h3856,h3872,h3888,h3904,h3920,h3936,h3952,h3968,h3984,h4000,h4016,h4032,h4048,h4064,h4080,Bool.true_and]

/-- Finite reciprocal-mass obstruction under the displayed support and absence constraints. -/
theorem checked : Checked (Repeated41TailEulerOvershoot.fixed ++ [26407, 131071, 262111, 524287, 524221, 671743, 4194271, 13520383, 13676287, 13770751, 16777183, 90424351, 108163063, 440532991, 1762653631, 2147483647, 2242911067, 2258403163, 2751458011, 3524263927, 7414796863, 14101229047, 1375555903, 46297267711, 225618225631, 370378118731, 740756237461, 1481512583167, 1804423130623, 4541118036991]) ((Repeated41TailEulerOvershoot.fixed ++ [26407, 131071, 262111, 524287, 524221, 671743, 4194271, 13520383, 13676287, 13770751, 16777183, 90424351, 108163063, 440532991, 1762653631, 2147483647, 2242911067, 2258403163, 2751458011, 3524263927, 7414796863, 14101229047, 1375555903, 46297267711, 225618225631, 370378118731, 740756237461, 1481512583167, 1804423130623, 4541118036991]) ++ []) row true := by
  constructor
  · simpa only [hn,hd,hf,hb] using edge
  · simpa only [test,ha,hf,hb] using rays
  · simpa only [ha] using exc
  · simpa only [ha] using hi
  · simpa only [Support26407SieveFloor.eulerFloor,hn,hd] using floor_ok
  · simpa only [hn,hd,ha,hf,hb,budget] using margin

#print axioms checked
end Support26407BCDEBeyond925R01
