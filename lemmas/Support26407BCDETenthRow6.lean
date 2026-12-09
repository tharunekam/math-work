prelude
import Support26407BranchValues
import Support26407BranchPartition

namespace Support26407BCDETenthRow6
open Support26407FirstCheck Support26407BranchValues Support26407BranchPartition

set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

def row : Row := {
  mask := 0
  prices := [476364, 36485, 37330, 301172, 124675, 1144331, 53257, 36047876, 11004464, 1407009]
  divisors := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 67, 83, 103, 139, 191, 197, 761, 1789, 2423, 3929, 4813, 7333, 37309, 52051, 70393, 125029, 172561]
  trials := [(28202458093,122),(92594535421,106),(740756237461,48)] }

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

private def a : List Nat := [108163063, 1375555903, 2147483647, 2242911067, 2751458011, 3524263927, 11005767103, 14101229047, 46297267711, 370378118731]
private def b : List Nat := [3, 5, 7, 13, 127, 163, 1303, 3301, 3361, 8191, 26407, 131071, 262111, 524287, 524221, 671743, 4194271, 13520383, 13676287, 13770751, 16777183, 90424351, 108163063, 440532991, 1762653631, 2147483647, 2242911067, 2258403163, 2751458011, 3524263927, 1375555903, 11005767103, 14101229047, 46297267711, 370378118731, 7414796863]
private def f : Nat := 18949471881
private def rn : Nat := 588949422369033937798416944516425375342546692824931174510454935606065338778968783097977823353516441521032173451472978379170106128762930059834063806503812193049109266503416431232166915428177187279350516926367960130731900928
private def rd : Nat := 294474711200056964579233039299790323901999496054959897018401321906304400198202340417350849128797957786590286347418331168968117539930810134747680718047566344011679853242228825027093892356153901669863695962944613352970619945

private theorem ha : fastAnchors (Repeated41TailEulerOvershoot.fixed ++ [26407, 131071, 262111, 524287, 524221, 671743, 4194271, 13520383, 13676287, 13770751, 16777183, 90424351, 108163063, 440532991, 1762653631, 2147483647, 2242911067, 2258403163, 2751458011, 3524263927, 1375555903, 11005767103, 14101229047, 46297267711, 370378118731]) = a := by decide +kernel
private theorem hb : ((Repeated41TailEulerOvershoot.fixed ++ [26407, 131071, 262111, 524287, 524221, 671743, 4194271, 13520383, 13676287, 13770751, 16777183, 90424351, 108163063, 440532991, 1762653631, 2147483647, 2242911067, 2258403163, 2751458011, 3524263927, 1375555903, 11005767103, 14101229047, 46297267711, 370378118731]) ++ [7414796863]) = b := by decide +kernel
private theorem hn : eulerNum (Repeated41TailEulerOvershoot.fixed ++ [26407, 131071, 262111, 524287, 524221, 671743, 4194271, 13520383, 13676287, 13770751, 16777183, 90424351, 108163063, 440532991, 1762653631, 2147483647, 2242911067, 2258403163, 2751458011, 3524263927, 1375555903, 11005767103, 14101229047, 46297267711, 370378118731]) = rn := by decide +kernel
private theorem hd : (Repeated41TailEulerOvershoot.fixed ++ [26407, 131071, 262111, 524287, 524221, 671743, 4194271, 13520383, 13676287, 13770751, 16777183, 90424351, 108163063, 440532991, 1762653631, 2147483647, 2242911067, 2258403163, 2751458011, 3524263927, 1375555903, 11005767103, 14101229047, 46297267711, 370378118731]).prod = rd := by decide +kernel
private theorem hf : minPrime (Repeated41TailEulerOvershoot.fixed ++ [26407, 131071, 262111, 524287, 524221, 671743, 4194271, 13520383, 13676287, 13770751, 16777183, 90424351, 108163063, 440532991, 1762653631, 2147483647, 2242911067, 2258403163, 2751458011, 3524263927, 1375555903, 11005767103, 14101229047, 46297267711, 370378118731]) = f := by decide +kernel

private theorem edge : Support26407BranchCap.edges rn rd f b row true = true := by decide +kernel
private theorem exc : special a row = true := by decide +kernel
private theorem hi : (!true || a.all (fun q => decide (128≤q))) = true := by decide +kernel
private theorem floor_ok : 18128≤rn/(2*rd-rn) := by decide +kernel
private theorem filtered_ok : Support26407ZeroMass.filtered Support26407ZeroFree.freeRoots f b = ([1481512583167, 9728213485567, 12464273528383, 38912853942271, 231034880786431, 1309527737575843, 3696558092582911, 18944860224487423, 46161896180547583, 5363825613110657023, 163212338941487218687, 274359941760640014614527] : List Nat) := by decide +kernel
private theorem low0 : lower row 1481512583167 = 2 := by decide +kernel
private theorem ceG0 : ceilUnits (2*L) (1481512583167-1) = 1349972 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH0 : ceilUnits L (1481512583167-1) = 674986 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT0 : ceilUnits (2*L) (2*1481512583167-2) = 674986 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate0 : rate row 1481512583167 = 1349972 :=
  rate_of row 1481512583167 2 1349972 674986 674986 1349972 low0 ceG0 ceH0 ceT0 (by decide +kernel)
private theorem low1 : lower row 9728213485567 = 2 := by decide +kernel
private theorem ceG1 : ceilUnits (2*L) (9728213485567-1) = 205588 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH1 : ceilUnits L (9728213485567-1) = 102794 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT1 : ceilUnits (2*L) (2*9728213485567-2) = 102794 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate1 : rate row 9728213485567 = 205588 :=
  rate_of row 9728213485567 2 205588 102794 102794 205588 low1 ceG1 ceH1 ceT1 (by decide +kernel)
private theorem low2 : lower row 12464273528383 = 2 := by decide +kernel
private theorem ceG2 : ceilUnits (2*L) (12464273528383-1) = 160459 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH2 : ceilUnits L (12464273528383-1) = 80230 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT2 : ceilUnits (2*L) (2*12464273528383-2) = 80230 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate2 : rate row 12464273528383 = 160459 :=
  rate_of row 12464273528383 2 160459 80230 80230 160459 low2 ceG2 ceH2 ceT2 (by decide +kernel)
private theorem low3 : lower row 38912853942271 = 2 := by decide +kernel
private theorem ceG3 : ceilUnits (2*L) (38912853942271-1) = 51397 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH3 : ceilUnits L (38912853942271-1) = 25699 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT3 : ceilUnits (2*L) (2*38912853942271-2) = 25699 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate3 : rate row 38912853942271 = 51397 :=
  rate_of row 38912853942271 2 51397 25699 25699 51397 low3 ceG3 ceH3 ceT3 (by decide +kernel)
private theorem low4 : lower row 231034880786431 = 2 := by decide +kernel
private theorem ceG4 : ceilUnits (2*L) (231034880786431-1) = 8657 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH4 : ceilUnits L (231034880786431-1) = 4329 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT4 : ceilUnits (2*L) (2*231034880786431-2) = 4329 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate4 : rate row 231034880786431 = 8657 :=
  rate_of row 231034880786431 2 8657 4329 4329 8657 low4 ceG4 ceH4 ceT4 (by decide +kernel)
private theorem low5 : lower row 1309527737575843 = 2 := by decide +kernel
private theorem ceG5 : ceilUnits (2*L) (1309527737575843-1) = 1528 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH5 : ceilUnits L (1309527737575843-1) = 764 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT5 : ceilUnits (2*L) (2*1309527737575843-2) = 764 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate5 : rate row 1309527737575843 = 1528 :=
  rate_of row 1309527737575843 2 1528 764 764 1528 low5 ceG5 ceH5 ceT5 (by decide +kernel)
private theorem low6 : lower row 3696558092582911 = 2 := by decide +kernel
private theorem ceG6 : ceilUnits (2*L) (3696558092582911-1) = 542 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH6 : ceilUnits L (3696558092582911-1) = 271 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT6 : ceilUnits (2*L) (2*3696558092582911-2) = 271 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate6 : rate row 3696558092582911 = 542 :=
  rate_of row 3696558092582911 2 542 271 271 542 low6 ceG6 ceH6 ceT6 (by decide +kernel)
private theorem low7 : lower row 18944860224487423 = 2 := by decide +kernel
private theorem ceG7 : ceilUnits (2*L) (18944860224487423-1) = 106 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH7 : ceilUnits L (18944860224487423-1) = 53 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT7 : ceilUnits (2*L) (2*18944860224487423-2) = 53 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate7 : rate row 18944860224487423 = 106 :=
  rate_of row 18944860224487423 2 106 53 53 106 low7 ceG7 ceH7 ceT7 (by decide +kernel)
private theorem low8 : lower row 46161896180547583 = 2 := by decide +kernel
private theorem ceG8 : ceilUnits (2*L) (46161896180547583-1) = 44 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH8 : ceilUnits L (46161896180547583-1) = 22 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT8 : ceilUnits (2*L) (2*46161896180547583-2) = 22 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate8 : rate row 46161896180547583 = 44 :=
  rate_of row 46161896180547583 2 44 22 22 44 low8 ceG8 ceH8 ceT8 (by decide +kernel)
private theorem low9 : lower row 5363825613110657023 = 2 := by decide +kernel
private theorem ceG9 : ceilUnits (2*L) (5363825613110657023-1) = 1 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH9 : ceilUnits L (5363825613110657023-1) = 1 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT9 : ceilUnits (2*L) (2*5363825613110657023-2) = 1 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate9 : rate row 5363825613110657023 = 1 :=
  rate_of row 5363825613110657023 2 1 1 1 1 low9 ceG9 ceH9 ceT9 (by decide +kernel)
private theorem low10 : lower row 163212338941487218687 = 2 := by decide +kernel
private theorem ceG10 : ceilUnits (2*L) (163212338941487218687-1) = 1 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH10 : ceilUnits L (163212338941487218687-1) = 1 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT10 : ceilUnits (2*L) (2*163212338941487218687-2) = 1 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate10 : rate row 163212338941487218687 = 1 :=
  rate_of row 163212338941487218687 2 1 1 1 1 low10 ceG10 ceH10 ceT10 (by decide +kernel)
private theorem low11 : lower row 274359941760640014614527 = 2 := by decide +kernel
private theorem ceG11 : ceilUnits (2*L) (274359941760640014614527-1) = 1 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH11 : ceilUnits L (274359941760640014614527-1) = 1 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT11 : ceilUnits (2*L) (2*274359941760640014614527-2) = 1 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate11 : rate row 274359941760640014614527 = 1 :=
  rate_of row 274359941760640014614527 2 1 1 1 1 low11 ceG11 ceH11 ceT11 (by decide +kernel)
private theorem rate_map : ([1481512583167, 9728213485567, 12464273528383, 38912853942271, 231034880786431, 1309527737575843, 3696558092582911, 18944860224487423, 46161896180547583, 5363825613110657023, 163212338941487218687, 274359941760640014614527] : List Nat).map (rate row) = [1349972, 205588, 160459, 51397, 8657, 1528, 542, 106, 44, 1, 1, 1] := by
  simp only [List.map_cons,List.map_nil,rate0,rate1,rate2,rate3,rate4,rate5,rate6,rate7,rate8,rate9,rate10,rate11]

private theorem charge_sum : Support26407PackingDP.charges row.prices (2^a.length-1) = 50632963 := by decide +kernel
private theorem budget : cost f a b row = 52412476 :=
  cost_of row a b f [1481512583167, 9728213485567, 12464273528383, 38912853942271, 231034880786431, 1309527737575843, 3696558092582911, 18944860224487423, 46161896180547583, 5363825613110657023, 163212338941487218687, 274359941760640014614527] [1349972, 205588, 160459, 51397, 8657, 1528, 542, 106, 44, 1, 1, 1] 50632963 52412476
    filtered_ok rate_map charge_sum (by decide +kernel)
private theorem margin : rn*((exceptionalFloor+1)*(exceptionalFloor+1))*L <
    (2*rd*(exceptionalFloor*exceptionalFloor))*(L-52412476) := by decide +kernel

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
private def blocks := [List.range' 0 16,List.range' 16 16,List.range' 32 16,List.range' 48 16,List.range' 64 16,List.range' 80 16,List.range' 96 16,List.range' 112 16,List.range' 128 16,List.range' 144 16,List.range' 160 16,List.range' 176 16,List.range' 192 16,List.range' 208 16,List.range' 224 16,List.range' 240 16,List.range' 256 16,List.range' 272 16,List.range' 288 16,List.range' 304 16,List.range' 320 16,List.range' 336 16,List.range' 352 16,List.range' 368 16,List.range' 384 16,List.range' 400 16,List.range' 416 16,List.range' 432 16,List.range' 448 16,List.range' 464 16,List.range' 480 16,List.range' 496 16,List.range' 512 16,List.range' 528 16,List.range' 544 16,List.range' 560 16,List.range' 576 16,List.range' 592 16,List.range' 608 16,List.range' 624 16,List.range' 640 16,List.range' 656 16,List.range' 672 16,List.range' 688 16,List.range' 704 16,List.range' 720 16,List.range' 736 16,List.range' 752 16,List.range' 768 16,List.range' 784 16,List.range' 800 16,List.range' 816 16,List.range' 832 16,List.range' 848 16,List.range' 864 16,List.range' 880 16,List.range' 896 16,List.range' 912 16,List.range' 928 16,List.range' 944 16,List.range' 960 16,List.range' 976 16,List.range' 992 16,List.range' 1008 16]
private theorem rays : (List.range (2^a.length)).all test = true := by
  apply all_blocks test blocks (by decide +kernel)
  simp only [blocks,List.all_cons,List.all_nil,h0,h16,h32,h48,h64,h80,h96,h112,h128,h144,h160,h176,h192,h208,h224,h240,h256,h272,h288,h304,h320,h336,h352,h368,h384,h400,h416,h432,h448,h464,h480,h496,h512,h528,h544,h560,h576,h592,h608,h624,h640,h656,h672,h688,h704,h720,h736,h752,h768,h784,h800,h816,h832,h848,h864,h880,h896,h912,h928,h944,h960,h976,h992,h1008,Bool.true_and]

/-- Finite reciprocal-mass obstruction under the displayed support and absence constraints. -/
theorem checked : Checked (Repeated41TailEulerOvershoot.fixed ++ [26407, 131071, 262111, 524287, 524221, 671743, 4194271, 13520383, 13676287, 13770751, 16777183, 90424351, 108163063, 440532991, 1762653631, 2147483647, 2242911067, 2258403163, 2751458011, 3524263927, 1375555903, 11005767103, 14101229047, 46297267711, 370378118731]) ((Repeated41TailEulerOvershoot.fixed ++ [26407, 131071, 262111, 524287, 524221, 671743, 4194271, 13520383, 13676287, 13770751, 16777183, 90424351, 108163063, 440532991, 1762653631, 2147483647, 2242911067, 2258403163, 2751458011, 3524263927, 1375555903, 11005767103, 14101229047, 46297267711, 370378118731]) ++ [7414796863]) row true := by
  constructor
  · simpa only [hn,hd,hf,hb] using edge
  · simpa only [test,ha,hf,hb] using rays
  · simpa only [ha] using exc
  · simpa only [ha] using hi
  · simpa only [Support26407SieveFloor.eulerFloor,hn,hd] using floor_ok
  · simpa only [hn,hd,ha,hf,hb,budget] using margin

#print axioms checked
end Support26407BCDETenthRow6
