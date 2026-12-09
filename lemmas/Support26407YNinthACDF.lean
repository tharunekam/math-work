prelude
import Support26407BranchValues
import Support26407BranchPartition

namespace Support26407YNinthACDF
open Support26407FirstCheck Support26407BranchValues Support26407BranchPartition

set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

def row : Row := {
  mask := 0
  prices := [7306451840, 823946459, 847299819, 11920880830, 818120003, 115988669, 561777508, 558671303, 1054843922]
  divisors := [3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 43, 79, 83, 101, 499, 863, 1013, 1811, 1889, 1949, 3989, 4073, 9241, 28669]
  trials := [(85983067,82),(90424351,128),(141108223,66),(177507853,6),(1073733343,16),(1375555903,14),(1420485343,12),(1762431001,6),(1762653631,6),(2147483647,128),(2242911067,8),(2258403163,8),(7414796863,128)] }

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

private def a : List Nat := [3361, 26407, 524221, 524287, 671743, 10747903, 13676287, 13770751, 33554167]
private def b : List Nat := [3, 5, 7, 13, 127, 163, 1303, 3301, 3361, 8191, 26407, 131071, 262111, 524287, 524221, 671743, 4194271, 10747903, 13676287, 13770751, 33554167, 69291967]
private def f : Nat := 27150235
private def rn : Nat := 319300378205737072560902443067117473386703710404274909164157369410708726231670433234550784
private def rd : Nat := 159650194983119195301309495875389622764200485440077930573774467037755780989088263208146905

private theorem ha : fastAnchors (Repeated41TailEulerOvershoot.fixed ++ [26407, 131071, 262111, 524287, 524221, 671743, 4194271, 10747903, 13676287, 13770751, 33554167]) = a := by decide +kernel
private theorem hb : ((Repeated41TailEulerOvershoot.fixed ++ [26407, 131071, 262111, 524287, 524221, 671743, 4194271, 10747903, 13676287, 13770751, 33554167]) ++ [69291967]) = b := by decide +kernel
private theorem hn : eulerNum (Repeated41TailEulerOvershoot.fixed ++ [26407, 131071, 262111, 524287, 524221, 671743, 4194271, 10747903, 13676287, 13770751, 33554167]) = rn := by decide +kernel
private theorem hd : (Repeated41TailEulerOvershoot.fixed ++ [26407, 131071, 262111, 524287, 524221, 671743, 4194271, 10747903, 13676287, 13770751, 33554167]).prod = rd := by decide +kernel
private theorem hf : minPrime (Repeated41TailEulerOvershoot.fixed ++ [26407, 131071, 262111, 524287, 524221, 671743, 4194271, 10747903, 13676287, 13770751, 33554167]) = f := by decide +kernel

private theorem edge : Support26407BranchCap.edges rn rd f b row true = true := by decide +kernel
private theorem exc : special a row = true := by decide +kernel
private theorem hi : (!true || a.all (fun q => decide (128≤q))) = true := by decide +kernel
private theorem floor_ok : 18128≤rn/(2*rd-rn) := by decide +kernel
private theorem filtered_ok : Support26407ZeroMass.filtered Support26407ZeroFree.freeRoots f b = ([90424351, 2147483647, 7414796863, 1481512583167, 9728213485567, 12464273528383, 38912853942271, 231034880786431, 1309527737575843, 3696558092582911, 18944860224487423, 46161896180547583, 5363825613110657023, 163212338941487218687, 274359941760640014614527] : List Nat) := by decide +kernel
private theorem low0 : lower row 90424351 = 128 := by decide +kernel
private theorem ceG0 : ceilUnits (2*L) (90424351-1) = 22117936154 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH0 : ceilUnits L (90424351-1) = 11058968077 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT0 : ceilUnits (2*L) (128*90424351-2) = 172796375 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate0 : rate row 90424351 = 11231764452 :=
  rate_of row 90424351 128 22117936154 11058968077 172796375 11231764452 low0 ceG0 ceH0 ceT0 (by decide +kernel)
private theorem low1 : lower row 2147483647 = 128 := by decide +kernel
private theorem ceG1 : ceilUnits (2*L) (2147483647-1) = 931322576 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH1 : ceilUnits L (2147483647-1) = 465661288 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT1 : ceilUnits (2*L) (128*2147483647-2) = 7275958 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate1 : rate row 2147483647 = 472937246 :=
  rate_of row 2147483647 128 931322576 465661288 7275958 472937246 low1 ceG1 ceH1 ceT1 (by decide +kernel)
private theorem low2 : lower row 7414796863 = 128 := by decide +kernel
private theorem ceG2 : ceilUnits (2*L) (7414796863-1) = 269730923 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH2 : ceilUnits L (7414796863-1) = 134865462 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT2 : ceilUnits (2*L) (128*7414796863-2) = 2107273 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate2 : rate row 7414796863 = 136972735 :=
  rate_of row 7414796863 128 269730923 134865462 2107273 136972735 low2 ceG2 ceH2 ceT2 (by decide +kernel)
private theorem low3 : lower row 1481512583167 = 2 := by decide +kernel
private theorem ceG3 : ceilUnits (2*L) (1481512583167-1) = 1349972 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH3 : ceilUnits L (1481512583167-1) = 674986 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT3 : ceilUnits (2*L) (2*1481512583167-2) = 674986 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate3 : rate row 1481512583167 = 1349972 :=
  rate_of row 1481512583167 2 1349972 674986 674986 1349972 low3 ceG3 ceH3 ceT3 (by decide +kernel)
private theorem low4 : lower row 9728213485567 = 2 := by decide +kernel
private theorem ceG4 : ceilUnits (2*L) (9728213485567-1) = 205588 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH4 : ceilUnits L (9728213485567-1) = 102794 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT4 : ceilUnits (2*L) (2*9728213485567-2) = 102794 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate4 : rate row 9728213485567 = 205588 :=
  rate_of row 9728213485567 2 205588 102794 102794 205588 low4 ceG4 ceH4 ceT4 (by decide +kernel)
private theorem low5 : lower row 12464273528383 = 2 := by decide +kernel
private theorem ceG5 : ceilUnits (2*L) (12464273528383-1) = 160459 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH5 : ceilUnits L (12464273528383-1) = 80230 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT5 : ceilUnits (2*L) (2*12464273528383-2) = 80230 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate5 : rate row 12464273528383 = 160459 :=
  rate_of row 12464273528383 2 160459 80230 80230 160459 low5 ceG5 ceH5 ceT5 (by decide +kernel)
private theorem low6 : lower row 38912853942271 = 2 := by decide +kernel
private theorem ceG6 : ceilUnits (2*L) (38912853942271-1) = 51397 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH6 : ceilUnits L (38912853942271-1) = 25699 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT6 : ceilUnits (2*L) (2*38912853942271-2) = 25699 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate6 : rate row 38912853942271 = 51397 :=
  rate_of row 38912853942271 2 51397 25699 25699 51397 low6 ceG6 ceH6 ceT6 (by decide +kernel)
private theorem low7 : lower row 231034880786431 = 2 := by decide +kernel
private theorem ceG7 : ceilUnits (2*L) (231034880786431-1) = 8657 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH7 : ceilUnits L (231034880786431-1) = 4329 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT7 : ceilUnits (2*L) (2*231034880786431-2) = 4329 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate7 : rate row 231034880786431 = 8657 :=
  rate_of row 231034880786431 2 8657 4329 4329 8657 low7 ceG7 ceH7 ceT7 (by decide +kernel)
private theorem low8 : lower row 1309527737575843 = 2 := by decide +kernel
private theorem ceG8 : ceilUnits (2*L) (1309527737575843-1) = 1528 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH8 : ceilUnits L (1309527737575843-1) = 764 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT8 : ceilUnits (2*L) (2*1309527737575843-2) = 764 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate8 : rate row 1309527737575843 = 1528 :=
  rate_of row 1309527737575843 2 1528 764 764 1528 low8 ceG8 ceH8 ceT8 (by decide +kernel)
private theorem low9 : lower row 3696558092582911 = 2 := by decide +kernel
private theorem ceG9 : ceilUnits (2*L) (3696558092582911-1) = 542 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH9 : ceilUnits L (3696558092582911-1) = 271 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT9 : ceilUnits (2*L) (2*3696558092582911-2) = 271 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate9 : rate row 3696558092582911 = 542 :=
  rate_of row 3696558092582911 2 542 271 271 542 low9 ceG9 ceH9 ceT9 (by decide +kernel)
private theorem low10 : lower row 18944860224487423 = 2 := by decide +kernel
private theorem ceG10 : ceilUnits (2*L) (18944860224487423-1) = 106 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH10 : ceilUnits L (18944860224487423-1) = 53 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT10 : ceilUnits (2*L) (2*18944860224487423-2) = 53 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate10 : rate row 18944860224487423 = 106 :=
  rate_of row 18944860224487423 2 106 53 53 106 low10 ceG10 ceH10 ceT10 (by decide +kernel)
private theorem low11 : lower row 46161896180547583 = 2 := by decide +kernel
private theorem ceG11 : ceilUnits (2*L) (46161896180547583-1) = 44 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH11 : ceilUnits L (46161896180547583-1) = 22 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT11 : ceilUnits (2*L) (2*46161896180547583-2) = 22 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate11 : rate row 46161896180547583 = 44 :=
  rate_of row 46161896180547583 2 44 22 22 44 low11 ceG11 ceH11 ceT11 (by decide +kernel)
private theorem low12 : lower row 5363825613110657023 = 2 := by decide +kernel
private theorem ceG12 : ceilUnits (2*L) (5363825613110657023-1) = 1 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH12 : ceilUnits L (5363825613110657023-1) = 1 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT12 : ceilUnits (2*L) (2*5363825613110657023-2) = 1 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate12 : rate row 5363825613110657023 = 1 :=
  rate_of row 5363825613110657023 2 1 1 1 1 low12 ceG12 ceH12 ceT12 (by decide +kernel)
private theorem low13 : lower row 163212338941487218687 = 2 := by decide +kernel
private theorem ceG13 : ceilUnits (2*L) (163212338941487218687-1) = 1 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH13 : ceilUnits L (163212338941487218687-1) = 1 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT13 : ceilUnits (2*L) (2*163212338941487218687-2) = 1 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate13 : rate row 163212338941487218687 = 1 :=
  rate_of row 163212338941487218687 2 1 1 1 1 low13 ceG13 ceH13 ceT13 (by decide +kernel)
private theorem low14 : lower row 274359941760640014614527 = 2 := by decide +kernel
private theorem ceG14 : ceilUnits (2*L) (274359941760640014614527-1) = 1 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceH14 : ceilUnits L (274359941760640014614527-1) = 1 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ceT14 : ceilUnits (2*L) (2*274359941760640014614527-2) = 1 :=
  ceiling _ _ _ (by decide +kernel) (by decide +kernel)
private theorem rate14 : rate row 274359941760640014614527 = 1 :=
  rate_of row 274359941760640014614527 2 1 1 1 1 low14 ceG14 ceH14 ceT14 (by decide +kernel)
private theorem rate_map : ([90424351, 2147483647, 7414796863, 1481512583167, 9728213485567, 12464273528383, 38912853942271, 231034880786431, 1309527737575843, 3696558092582911, 18944860224487423, 46161896180547583, 5363825613110657023, 163212338941487218687, 274359941760640014614527] : List Nat).map (rate row) = [11231764452, 472937246, 136972735, 1349972, 205588, 160459, 51397, 8657, 1528, 542, 106, 44, 1, 1, 1] := by
  simp only [List.map_cons,List.map_nil,rate0,rate1,rate2,rate3,rate4,rate5,rate6,rate7,rate8,rate9,rate10,rate11,rate12,rate13,rate14]

private theorem charge_sum : Support26407PackingDP.charges row.prices (2^a.length-1) = 24007980353 := by decide +kernel
private theorem budget : cost f a b row = 35851434299 :=
  cost_of row a b f [90424351, 2147483647, 7414796863, 1481512583167, 9728213485567, 12464273528383, 38912853942271, 231034880786431, 1309527737575843, 3696558092582911, 18944860224487423, 46161896180547583, 5363825613110657023, 163212338941487218687, 274359941760640014614527] [11231764452, 472937246, 136972735, 1349972, 205588, 160459, 51397, 8657, 1528, 542, 106, 44, 1, 1, 1] 24007980353 35851434299
    filtered_ok rate_map charge_sum (by decide +kernel)
private theorem margin : rn*((exceptionalFloor+1)*(exceptionalFloor+1))*L <
    (2*rd*(exceptionalFloor*exceptionalFloor))*(L-35851434299) := by decide +kernel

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
private def blocks := [List.range' 0 16,List.range' 16 16,List.range' 32 16,List.range' 48 16,List.range' 64 16,List.range' 80 16,List.range' 96 16,List.range' 112 16,List.range' 128 16,List.range' 144 16,List.range' 160 16,List.range' 176 16,List.range' 192 16,List.range' 208 16,List.range' 224 16,List.range' 240 16,List.range' 256 16,List.range' 272 16,List.range' 288 16,List.range' 304 16,List.range' 320 16,List.range' 336 16,List.range' 352 16,List.range' 368 16,List.range' 384 16,List.range' 400 16,List.range' 416 16,List.range' 432 16,List.range' 448 16,List.range' 464 16,List.range' 480 16,List.range' 496 16]
private theorem rays : (List.range (2^a.length)).all test = true := by
  apply all_blocks test blocks (by decide +kernel)
  simp only [blocks,List.all_cons,List.all_nil,h0,h16,h32,h48,h64,h80,h96,h112,h128,h144,h160,h176,h192,h208,h224,h240,h256,h272,h288,h304,h320,h336,h352,h368,h384,h400,h416,h432,h448,h464,h480,h496,Bool.true_and]

/-- Finite reciprocal-mass obstruction under the displayed support and absence constraints. -/
theorem checked : Checked (Repeated41TailEulerOvershoot.fixed ++ [26407, 131071, 262111, 524287, 524221, 671743, 4194271, 10747903, 13676287, 13770751, 33554167]) ((Repeated41TailEulerOvershoot.fixed ++ [26407, 131071, 262111, 524287, 524221, 671743, 4194271, 10747903, 13676287, 13770751, 33554167]) ++ [69291967]) row true := by
  constructor
  · simpa only [hn,hd,hf,hb] using edge
  · simpa only [test,ha,hf,hb] using rays
  · simpa only [ha] using exc
  · simpa only [ha] using hi
  · simpa only [Support26407SieveFloor.eulerFloor,hn,hd] using floor_ok
  · simpa only [hn,hd,ha,hf,hb,budget] using margin

#print axioms checked
end Support26407YNinthACDF
