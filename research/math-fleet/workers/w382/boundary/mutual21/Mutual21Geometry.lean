import Sparse33Logic

namespace Erdos142Interval90.Mutual21
open Erdos142Interval90.SparseMidpoint

structure Row where
  left : Nat
  rightInward : Nat
  multiplicity : Nat
  deriving DecidableEq, Repr

def site (row : Row) (i : Nat) : Bool :=
  if i < 45 then row.left.testBit i else row.rightInward.testBit (89-i)

def cross (c : Nat) : Bool :=
  let a := c/32
  let d := c%32
  decide (0 < d ∧ a+d < 45 ∧ 45 ≤ a+2*d ∧ a+3*d < 90)

def crossingCodes : List Nat := [23,24,25,26,27,28,29,54,55,56,57,58,59,60,61,86,87,88,89,90,91,92,93,117,118,119,120,121,122,123,124,149,150,151,152,153,154,155,156,180,181,182,183,184,185,186,187,188,212,213,214,215,216,217,218,219,243,244,245,246,247,248,249,250,251,275,276,277,278,279,280,281,282,283,306,307,308,309,310,311,312,313,314,338,339,340,341,342,343,344,345,346,369,370,371,372,373,374,375,376,377,378,401,402,403,404,405,406,407,408,409,432,433,434,435,436,437,438,439,440,441,464,465,466,467,468,469,470,471,472,473,495,496,497,498,499,500,501,502,503,504,527,528,529,530,531,532,533,534,535,536,558,559,560,561,562,563,564,565,566,567,568,590,591,592,593,594,595,596,597,598,599,621,622,623,624,625,626,627,628,629,630,631,653,654,655,656,657,658,659,660,661,662,663,684,685,686,687,688,689,690,691,692,693,694,716,717,718,719,720,721,722,723,724,725,726,747,748,749,750,751,752,753,754,755,756,757,779,780,781,782,783,784,785,786,787,788,810,811,812,813,814,815,816,817,818,819,842,843,844,845,846,847,848,849,850,873,874,875,876,877,878,879,880,881,905,906,907,908,909,910,911,912,936,937,938,939,940,941,942,943,968,969,970,971,972,973,974,999,1000,1001,1002,1003,1004,1005,1031,1032,1033,1034,1035,1036,1062,1063,1064,1065,1066,1067,1094,1095,1096,1097,1098,1125,1126,1127,1128,1129,1157,1158,1159,1160,1188,1189,1190,1191,1220,1221,1222,1251,1252,1253,1283,1284,1314,1315,1346,1377]

theorem physical_codes : crossingCodes = (List.range 1440).filter cross ∧ crossingCodes.Nodup ∧
    crossingCodes.length = 337 := by decide +kernel

def occupied (r : Row) (c : Nat) : Bool :=
  let a := c/32
  let d := c%32
  [a,a+d,a+2*d,a+3*d].all (site r)

def crossingProgressions (r : Row) : List Nat := crossingCodes.filter (occupied r)

def soundRow (r : Row) : Bool :=
  decide ((crossingProgressions r).length = r.multiplicity ∧ 4 ≤ r.multiplicity ∧ r.multiplicity ≤ 26)

theorem chosen_impossible {r : Row} {c : Nat} (physical : c ∈ crossingCodes)
    (selected : occupied r c = true) {s : Nat → Bool} (free : Free s 90)
    (includes : ∀ i < 90, site r i = true → s i = true) : False := by
  rw [physical_codes.1] at physical
  have good := (List.mem_filter.mp physical).2
  let a := c/32
  let d := c%32
  have range : 0 < d ∧ a+d < 45 ∧ 45 ≤ a+2*d ∧ a+3*d < 90 := of_decide_eq_true good
  have inside (i : Nat) (small : i < 90) (member : i ∈ [a,a+d,a+2*d,a+3*d]) : s i = true :=
    includes i small (List.all_eq_true.mp selected i member)
  apply free a d range.1 range.2.2.2
  · exact inside a (by omega) (by simp)
  · exact inside (a+d) (by omega) (by simp)
  · exact inside (a+2*d) (by omega) (by simp)
  · exact inside (a+3*d) range.2.2.2 (by simp)

end Erdos142Interval90.Mutual21
