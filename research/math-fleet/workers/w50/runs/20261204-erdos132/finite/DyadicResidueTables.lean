import Init

namespace Erdos132.DyadicResidueTables

/-- Site code x gives the four coordinates of F3^4 as ternary digits. -/
def digit (x j : Nat) := (x / 3^j) % 3

private def diffSquare (u v : Nat) : Nat := if u = v then 0 else 1

def norm (minus : Bool) (x y : Nat) : Nat :=
  (diffSquare (digit x 0) (digit y 0) + diffSquare (digit x 1) (digit y 1) +
   diffSquare (digit x 2) (digit y 2) +
   (if minus then 2 else 1) * diffSquare (digit x 3) (digit y 3)) % 3

/-- Both normalized anchor sites are included. -/
def available (minus : Bool) : List Nat :=
  (List.range 81).filter fun z => decide (norm minus 0 z < 2 ∧ norm minus 1 z < 2)

theorem plus_count : (available false).length = 39 := by decide
theorem minus_count : (available true).length = 33 := by decide

def plusCodes : Array Nat := #[0, 1, 2, 14, 17, 23, 26, 32, 35, 38, 39, 40, 41, 42, 43, 44, 47, 48, 49, 50, 51, 52, 53, 59, 62, 65, 66, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80]

def plusRed : Array Nat := #[
  467487479814,
  389572899845,
  233743739907,
  206430015536,
  27917713480,
  35970900040,
  275083430960,
  207777960192,
  25992134784,
  231961890816,
  416695859270,
  348043629637,
  206427426443,
  56380933158,
  48328910885,
  27921511187,
  6111625728,
  11863327766,
  19917309973,
  35975008419,
  69170503694,
  137821962253,
  275083002179,
  34648121472,
  277034175744,
  6714425856,
  9535817030,
  18594466117,
  36753641483,
  72008671398,
  140258263205,
  276807712787,
  309271292928,
  120326374166,
  180523148053,
  305220050979,
  421444721294,
  361853097613,
  246981594179]

def plusAllowed : Array Nat := #[
  549755813887,
  549755813887,
  545402059783,
  513004761403,
  272944303323,
  244531654507,
  302774648563,
  515106173395,
  272718269867,
  543040180835,
  540224470391,
  531163864439,
  513000644303,
  477741573359,
  409492777199,
  272944788279,
  240481037851,
  429423249247,
  369227639647,
  244533129399,
  128311245503,
  187904054975,
  302777994575,
  242430242515,
  303025848107,
  238680960995,
  426233415671,
  366640606199,
  243185185103,
  128394935279,
  188590544879,
  304728738999,
  315381775771,
  132194237407,
  200443033567,
  341193584439,
  490609696703,
  499670302655,
  522061250255]

def minusCodes : Array Nat := #[0, 1, 2, 14, 17, 23, 26, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 45, 46, 47, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 72, 73, 74]

def minusRed : Array Nat := #[
  7361902086,
  6134918405,
  3680951043,
  4772651952,
  4757970120,
  3833013192,
  3818331312,
  3681100920,
  1309675054,
  2500859181,
  4882179027,
  1221603670,
  2427464277,
  4838137003,
  6462603294,
  5407850525,
  3297296611,
  826032230,
  710574181,
  478609563,
  4907785080,
  29520046,
  44345517,
  75044947,
  102909654,
  88376789,
  60359467,
  1879837086,
  2819232413,
  4699071587,
  6576769510,
  5637231333,
  3759203355]

def minusAllowed : Array Nat := #[
  8589934591,
  8589934591,
  8588885767,
  5317978043,
  5362023643,
  8136894443,
  8180940019,
  8588436731,
  1339920175,
  2545637167,
  4957071359,
  1325250903,
  2516286039,
  4898356479,
  8341681695,
  8226467103,
  7996038143,
  7402845799,
  6347992423,
  4238285823,
  4909432699,
  7279378095,
  6088342959,
  3707321343,
  7367456727,
  6161739735,
  3751354367,
  2127530399,
  3182383775,
  5293139199,
  7764560359,
  7879774951,
  8111252735]

def verifyTable (minus : Bool) (codes red allowed : Array Nat) : Bool :=
  codes.toList == available minus &&
  red.size == codes.size && allowed.size == codes.size &&
  (List.range codes.size).all fun i =>
    (List.range codes.size).all fun j =>
      let q := norm minus codes[i]! codes[j]!
      (red[i]!.testBit j == (q == 1)) && (allowed[i]!.testBit j == (q != 2))

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

theorem plus_table : verifyTable false plusCodes plusRed plusAllowed = true := by decide
theorem minus_table : verifyTable true minusCodes minusRed minusAllowed = true := by decide

end Erdos132.DyadicResidueTables
#print axioms Erdos132.DyadicResidueTables.plus_count
#print axioms Erdos132.DyadicResidueTables.minus_count
#print axioms Erdos132.DyadicResidueTables.plus_table
#print axioms Erdos132.DyadicResidueTables.minus_table
