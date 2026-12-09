import ReflectedGramSoundness
import PatternRestriction

namespace Erdos132.CoreFourGenericPairs

open Erdos132.ReflectedSparse Erdos132.ReflectedPattern
open Erdos132.PatternRestriction

set_option maxHeartbeats 0
set_option maxRecDepth 150000

namespace Pair1And0Rank0

private abbrev tbl := table 8 7 0x191d68305683802200000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_2 : minor tbl 0x3216210 = [(12, -2), (18, -1), (30, 2), (44, 2), (52, -2), (66, 1), (78, 2), (110, -2), (130, 2), (195, -1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x6216310 = [(12, 2), (30, -2), (44, -2), (52, -2), (66, 1), (110, 2), (130, 2), (242, -1), (286, 2), (715, -1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x6217310 = [(30, -1), (42, 1), (110, 1), (154, -1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x6317310 = [(20, -2), (28, 2), (50, -1), (52, -2), (70, 1), (110, 2), (130, 2), (154, -2), (286, 2), (715, -1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x7215410 = [(12, 2), (18, 1), (20, -2), (28, 2), (42, -2), (68, -2), (70, -1), (98, 1), (102, -1), (170, 2)] := by decide +kernel
private theorem minor_11 : minor tbl 0x7315410 = [(12, 4), (18, -2), (30, 1), (42, 1), (44, -2), (68, -2), (154, -1), (170, -1), (374, 2)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4216410 = [(8, 2), (12, -2), (20, -2), (44, -2), (52, 3), (66, 2), (68, -2), (102, -1), (110, -1), (170, 2)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4316410 = [(8, 5), (20, -2), (44, -4), (68, -2), (110, 2), (170, -1), (242, -1), (374, 2)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4317410 = [(8, 2), (12, -2), (20, -2), (28, -2), (30, -1), (44, -2), (52, 3), (66, 2), (70, 2), (154, -1)] := by decide +kernel

private def tail_15 : List WeightedMinor := []
private theorem value_15 : sumTerms tbl tail_15 = [] := rfl
private def tail_14 : List WeightedMinor := (0x4317410, [(1, 6)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 12), (12, -12), (20, -12), (28, -12), (30, -6), (44, -12), (52, 18), (66, 12), (70, 12), (154, -6)] := by
  change add (mul [(1, 6)] (minor tbl 0x4317410)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4316410, [(1, 6)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 42), (12, -12), (20, -24), (28, -12), (30, -6), (44, -36), (52, 18), (66, 12), (68, -12), (70, 12), (110, 12), (154, -6), (170, -6), (242, -6), (374, 12)] := by
  change add (mul [(1, 6)] (minor tbl 0x4316410)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4216410, [(1, -6)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 30), (20, -12), (28, -12), (30, -6), (44, -24), (70, 12), (102, 6), (110, 18), (154, -6), (170, -18), (242, -6), (374, 12)] := by
  change add (mul [(1, -6)] (minor tbl 0x4216410)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x7315410, [(1, -6)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 30), (12, -24), (18, 12), (20, -12), (28, -12), (30, -12), (42, -6), (44, -12), (68, 12), (70, 12), (102, 6), (110, 18), (170, -12), (242, -6)] := by
  change add (mul [(1, -6)] (minor tbl 0x7315410)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x7215410, [(1, 6)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 30), (12, -12), (18, 18), (20, -24), (30, -12), (42, -18), (44, -12), (70, 6), (98, 6), (110, 18), (242, -6)] := by
  change add (mul [(1, 6)] (minor tbl 0x7215410)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x6317310, [(1, 4)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 30), (12, -12), (18, 18), (20, -32), (28, 8), (30, -12), (42, -18), (44, -12), (50, -4), (52, -8), (70, 10), (98, 6), (110, 26), (130, 8), (154, -8), (242, -6), (286, 8), (715, -4)] := by
  change add (mul [(1, 4)] (minor tbl 0x6317310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x6217310, [(1, -2)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 30), (12, -12), (18, 18), (20, -32), (28, 8), (30, -10), (42, -20), (44, -12), (50, -4), (52, -8), (70, 10), (98, 6), (110, 24), (130, 8), (154, -6), (242, -6), (286, 8), (715, -4)] := by
  change add (mul [(1, -2)] (minor tbl 0x6217310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x6216310, [(1, -4)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 30), (12, -20), (18, 18), (20, -32), (28, 8), (30, -2), (42, -20), (44, -4), (50, -4), (66, -4), (70, 10), (98, 6), (110, 16), (154, -6), (242, -2)] := by
  change add (mul [(1, -4)] (minor tbl 0x6216310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x5215310, [(1, -7)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 65), (12, -48), (18, 11), (20, -46), (28, -6), (30, 12), (42, -6), (44, -4), (50, -4), (66, -4), (70, 3), (98, 6), (110, 16), (154, -6), (242, -2)] := by
  change add (mul [(1, -7)] (minor tbl 0x5215310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4215310, [(1, -3)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 80), (12, -54), (18, 11), (20, -52), (28, -12), (30, 18), (42, -6), (44, -10), (50, -4), (52, -6), (66, -7), (78, 6), (98, 6), (110, 16), (130, 6), (195, -3), (242, -2)] := by
  change add (mul [(1, -3)] (minor tbl 0x4215310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x4314310, [(1, -1)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 82), (12, -54), (18, 11), (20, -56), (28, -12), (30, 18), (42, -6), (44, -14), (50, -2), (52, -6), (66, -7), (78, 6), (98, 6), (110, 14), (130, 6), (195, -3)] := by
  change add (mul [(1, -1)] (minor tbl 0x4314310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x4214310, [(1, 10)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 32), (12, -34), (18, 11), (20, -16), (28, -12), (30, -2), (42, -6), (44, 6), (50, 8), (52, -6), (66, 3), (78, 6), (98, 6), (110, -6), (130, 6), (195, -3)] := by
  change add (mul [(1, 10)] (minor tbl 0x4214310)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x3216210, [(1, -3)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 32), (12, -28), (18, 14), (20, -16), (28, -12), (30, -8), (42, -6), (50, 8), (98, 6)] := by
  change add (mul [(1, -3)] (minor tbl 0x3216210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x5215210, [(1, 3)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 26), (12, -16), (18, 8), (20, -16), (30, -8), (50, 8)] := by
  change add (mul [(1, 3)] (minor tbl 0x5215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 4)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 18)] := by
  change add (mul [(1, 4)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x191d68305683802200000, scale := 18,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 8 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 18) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 8 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Pair1And0Rank0

#print axioms Pair1And0Rank0.all_checked
#print axioms Pair1And0Rank0.no_realization

namespace Pair1And0Rank1

private abbrev tbl := table 8 7 0x391d68305683802200000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(8, 2), (12, 3), (18, -2), (20, -4), (30, 4), (50, 2), (66, -4), (75, -1), (99, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x3216210 = [(12, -2), (18, -1), (30, 2), (44, 2), (52, -2), (66, 1), (78, 2), (110, -2), (130, 2), (195, -1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x5216210 = [(12, 2), (18, -2), (30, -4), (42, 2), (44, -2), (45, 1), (52, 2), (66, 2), (78, 1), (154, 2), (182, -2), (231, -1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x7214310 = [(8, -2), (12, 4), (18, -2), (28, -3), (30, -4), (45, 1), (50, 2), (52, 2), (70, 4), (78, 1), (130, -2), (175, -1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x3215310 = [(8, -2), (12, 4), (18, -2), (20, -3), (30, -4), (45, 1), (50, 2), (70, 4), (175, -1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x6215310 = [(12, 3), (20, 2), (28, -2), (30, -4), (44, -3), (50, -2), (70, 2), (75, 1), (110, 2), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x5216310 = [(8, -2), (18, 2), (20, 4), (30, -4), (44, -3), (50, -2), (52, 2), (66, 4), (75, 1), (78, -2), (99, -1), (130, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4316310 = [(8, 2), (20, 3), (44, -4), (50, -2), (110, 4), (170, -4), (242, 2), (425, 1), (605, -1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4217310 = [(12, 2), (18, -2), (20, 3), (28, -3), (30, -4), (42, 2), (44, -2), (45, 1), (66, 2), (154, 2), (231, -1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4317310 = [(20, 2), (28, -2), (30, -4), (50, -2), (52, 2), (70, 2), (75, 1), (110, 2), (130, 1), (154, 2), (286, -2), (385, -1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x5317310 = [(20, 2), (28, -2), (30, 2), (42, 2), (50, -2), (52, 2), (70, 2), (78, -2), (105, -1), (130, 1), (170, -4), (425, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x6215410 = [(20, -4), (28, 2), (30, -1), (50, 2), (68, 2), (102, 1), (110, -1), (154, 1), (238, -2)] := by decide +kernel
private theorem minor_17 : minor tbl 0x7215410 = [(12, 2), (18, 1), (20, -2), (28, 2), (42, -2), (68, -2), (70, -1), (98, 1), (102, -1), (170, 2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x6315410 = [(12, 2), (20, -2), (44, -2), (50, -1), (66, 1), (68, 2), (102, -2), (110, 2), (170, 1), (242, -1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x7315410 = [(12, 4), (18, -2), (30, 1), (42, 1), (44, -2), (68, -2), (154, -1), (170, -1), (374, 2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x4216410 = [(8, 2), (12, -2), (20, -2), (44, -2), (52, 3), (66, 2), (68, -2), (102, -1), (110, -1), (170, 2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x6216410 = [(12, -2), (44, 2), (52, 2), (66, 2), (102, 2), (110, -4), (242, -2), (286, 1), (374, 2), (442, -2), (561, -1), (605, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x7216410 = [(12, -4), (18, 1), (28, 2), (30, 2), (52, 2), (66, 4), (70, -2), (78, -2), (99, -1), (110, -2), (154, -2), (182, 1), (385, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x4316410 = [(8, 5), (20, -2), (44, -4), (68, -2), (110, 2), (170, -1), (242, -1), (374, 2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x4317410 = [(8, 2), (12, -2), (20, -2), (28, -2), (30, -1), (44, -2), (52, 3), (66, 2), (70, 2), (154, -1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x7317410 = [(20, -2), (28, 2), (30, 2), (42, 2), (52, 2), (70, 2), (78, -2), (98, -2), (105, -1), (154, -4), (182, 1), (539, 1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x5417410 = [(12, 3), (52, 2), (68, -3), (78, -2), (182, 1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x6417410 = [(8, -2), (12, -1), (28, 2), (44, 2), (66, 1), (68, 2), (102, -2), (154, -2), (238, 1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x7216510 = [(12, -4), (18, -1), (28, 2), (42, 2), (52, 2), (66, 2), (98, -2), (102, 2), (154, -4), (182, 1), (374, 2), (442, -2), (539, 1), (561, -1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x5416510 = [(20, -3), (52, -2), (68, 3), (130, 2), (286, -1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5217510 = [(8, 5), (12, -2), (28, -4), (42, 2), (68, -2), (98, -1), (102, -1), (238, 2)] := by decide +kernel

private def tail_31 : List WeightedMinor := []
private theorem value_31 : sumTerms tbl tail_31 = [] := rfl
private def tail_30 : List WeightedMinor := (0x5217510, [(1, 3)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 15), (12, -6), (28, -12), (42, 6), (68, -6), (98, -3), (102, -3), (238, 6)] := by
  change add (mul [(1, 3)] (minor tbl 0x5217510)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x5416510, [(1, 7)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 15), (12, -6), (20, -21), (28, -12), (42, 6), (52, -14), (68, 15), (98, -3), (102, -3), (130, 14), (238, 6), (286, -7)] := by
  change add (mul [(1, 7)] (minor tbl 0x5416510)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x7216510, [(1, 9)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 15), (12, -42), (18, -9), (20, -21), (28, 6), (42, 24), (52, 4), (66, 18), (68, 15), (98, -21), (102, 15), (130, 14), (154, -36), (182, 9), (238, 6), (286, -7), (374, 18), (442, -18), (539, 9), (561, -9)] := by
  change add (mul [(1, 9)] (minor tbl 0x7216510)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x6417410, [(1, 8)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -1), (12, -50), (18, -9), (20, -21), (28, 22), (42, 24), (44, 16), (52, 4), (66, 26), (68, 31), (98, -21), (102, -1), (130, 14), (154, -52), (182, 9), (238, 14), (286, -7), (374, 18), (442, -18), (539, 9), (561, -9)] := by
  change add (mul [(1, 8)] (minor tbl 0x6417410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x5417410, [(1, 7)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -1), (12, -29), (18, -9), (20, -21), (28, 22), (42, 24), (44, 16), (52, 18), (66, 26), (68, 10), (78, -14), (98, -21), (102, -1), (130, 14), (154, -52), (182, 16), (238, 14), (286, -7), (374, 18), (442, -18), (539, 9), (561, -9)] := by
  change add (mul [(1, 7)] (minor tbl 0x5417410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x7317410, [(1, -9)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, -1), (12, -29), (18, -9), (20, -3), (28, 4), (30, -18), (42, 6), (44, 16), (66, 26), (68, 10), (70, -18), (78, 4), (98, -3), (102, -1), (105, 9), (130, 14), (154, -16), (182, 7), (238, 14), (286, -7), (374, 18), (442, -18), (561, -9)] := by
  change add (mul [(1, -9)] (minor tbl 0x7317410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x4317410, [(1, -1)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, -3), (12, -27), (18, -9), (20, -1), (28, 6), (30, -17), (42, 6), (44, 18), (52, -3), (66, 24), (68, 10), (70, -20), (78, 4), (98, -3), (102, -1), (105, 9), (130, 14), (154, -15), (182, 7), (238, 14), (286, -7), (374, 18), (442, -18), (561, -9)] := by
  change add (mul [(1, -1)] (minor tbl 0x4317410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x4316410, [(1, 12)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 57), (12, -27), (18, -9), (20, -25), (28, 6), (30, -17), (42, 6), (44, -30), (52, -3), (66, 24), (68, -14), (70, -20), (78, 4), (98, -3), (102, -1), (105, 9), (110, 24), (130, 14), (154, -15), (170, -12), (182, 7), (238, 14), (242, -12), (286, -7), (374, 42), (442, -18), (561, -9)] := by
  change add (mul [(1, 12)] (minor tbl 0x4316410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x7216410, [(1, -3)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 57), (12, -15), (18, -12), (20, -25), (30, -23), (42, 6), (44, -30), (52, -9), (66, 12), (68, -14), (70, -14), (78, 10), (98, -3), (99, 3), (102, -1), (105, 9), (110, 30), (130, 14), (154, -9), (170, -12), (182, 4), (238, 14), (242, -12), (286, -7), (374, 42), (385, -3), (442, -18), (561, -9)] := by
  change add (mul [(1, -3)] (minor tbl 0x7216410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x6216410, [(1, -9)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 57), (12, 3), (18, -12), (20, -25), (30, -23), (42, 6), (44, -48), (52, -27), (66, -6), (68, -14), (70, -14), (78, 10), (98, -3), (99, 3), (102, -19), (105, 9), (110, 66), (130, 14), (154, -9), (170, -12), (182, 4), (238, 14), (242, 6), (286, -16), (374, 24), (385, -3), (605, -9)] := by
  change add (mul [(1, -9)] (minor tbl 0x6216410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x4216410, [(1, 1)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 59), (12, 1), (18, -12), (20, -27), (30, -23), (42, 6), (44, -50), (52, -24), (66, -4), (68, -16), (70, -14), (78, 10), (98, -3), (99, 3), (102, -20), (105, 9), (110, 65), (130, 14), (154, -9), (170, -10), (182, 4), (238, 14), (242, 6), (286, -16), (374, 24), (385, -3), (605, -9)] := by
  change add (mul [(1, 1)] (minor tbl 0x4216410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x7315410, [(1, -12)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 59), (12, -47), (18, 12), (20, -27), (30, -35), (42, -6), (44, -26), (52, -24), (66, -4), (68, 8), (70, -14), (78, 10), (98, -3), (99, 3), (102, -20), (105, 9), (110, 65), (130, 14), (154, 3), (170, 2), (182, 4), (238, 14), (242, 6), (286, -16), (385, -3), (605, -9)] := by
  change add (mul [(1, -12)] (minor tbl 0x7315410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x6315410, [(1, -8)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 59), (12, -63), (18, 12), (20, -11), (30, -35), (42, -6), (44, -10), (50, 8), (52, -24), (66, -12), (68, -8), (70, -14), (78, 10), (98, -3), (99, 3), (102, -4), (105, 9), (110, 49), (130, 14), (154, 3), (170, -6), (182, 4), (238, 14), (242, 14), (286, -16), (385, -3), (605, -9)] := by
  change add (mul [(1, -8)] (minor tbl 0x6315410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x7215410, [(1, 3)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 59), (12, -57), (18, 15), (20, -17), (28, 6), (30, -35), (42, -12), (44, -10), (50, 8), (52, -24), (66, -12), (68, -14), (70, -17), (78, 10), (99, 3), (102, -7), (105, 9), (110, 49), (130, 14), (154, 3), (182, 4), (238, 14), (242, 14), (286, -16), (385, -3), (605, -9)] := by
  change add (mul [(1, 3)] (minor tbl 0x7215410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x6215410, [(1, 7)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 59), (12, -57), (18, 15), (20, -45), (28, 20), (30, -42), (42, -12), (44, -10), (50, 22), (52, -24), (66, -12), (70, -17), (78, 10), (99, 3), (105, 9), (110, 42), (130, 14), (154, 10), (182, 4), (242, 14), (286, -16), (385, -3), (605, -9)] := by
  change add (mul [(1, 7)] (minor tbl 0x6215410)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x5317310, [(1, 9)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 59), (12, -57), (18, 15), (20, -27), (28, 2), (30, -24), (42, 6), (44, -10), (50, 4), (52, -6), (66, -12), (70, 1), (78, -8), (99, 3), (110, 42), (130, 23), (154, 10), (170, -36), (182, 4), (242, 14), (286, -16), (385, -3), (425, 9), (605, -9)] := by
  change add (mul [(1, 9)] (minor tbl 0x5317310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4317310, [(1, -8)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 59), (12, -57), (18, 15), (20, -43), (28, 18), (30, 8), (42, 6), (44, -10), (50, 20), (52, -22), (66, -12), (70, -15), (75, -8), (78, -8), (99, 3), (110, 26), (130, 15), (154, -6), (170, -36), (182, 4), (242, 14), (385, 5), (425, 9), (605, -9)] := by
  change add (mul [(1, -8)] (minor tbl 0x4317310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4217310, [(1, -2)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 59), (12, -61), (18, 19), (20, -49), (28, 24), (30, 16), (42, 2), (44, -6), (45, -2), (50, 20), (52, -22), (66, -16), (70, -15), (75, -8), (78, -8), (99, 3), (110, 26), (130, 15), (154, -10), (170, -36), (182, 4), (231, 2), (242, 14), (385, 5), (425, 9), (605, -9)] := by
  change add (mul [(1, -2)] (minor tbl 0x4217310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4316310, [(1, -9)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 41), (12, -61), (18, 19), (20, -76), (28, 24), (30, 16), (42, 2), (44, 30), (45, -2), (50, 38), (52, -22), (66, -16), (70, -15), (75, -8), (78, -8), (99, 3), (110, -10), (130, 15), (154, -10), (182, 4), (231, 2), (242, -4), (385, 5)] := by
  change add (mul [(1, -9)] (minor tbl 0x4316310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x5216310, [(1, 1)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 39), (12, -61), (18, 21), (20, -72), (28, 24), (30, 12), (42, 2), (44, 27), (45, -2), (50, 36), (52, -20), (66, -12), (70, -15), (75, -7), (78, -10), (99, 2), (110, -10), (130, 16), (154, -10), (182, 4), (231, 2), (242, -4), (385, 5)] := by
  change add (mul [(1, 1)] (minor tbl 0x5216310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x6215310, [(1, 5)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 39), (12, -46), (18, 21), (20, -62), (28, 14), (30, -8), (42, 2), (44, 12), (45, -2), (50, 26), (52, -20), (66, -12), (70, -5), (75, -2), (78, -10), (99, 2), (130, 16), (182, 4), (231, 2), (242, -4)] := by
  change add (mul [(1, 5)] (minor tbl 0x6215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x5215310, [(1, 3)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 24), (12, -34), (18, 24), (20, -56), (28, 20), (30, -14), (42, -4), (44, 12), (45, -2), (50, 26), (52, -20), (66, -12), (70, -2), (75, -2), (78, -10), (99, 2), (130, 16), (182, 4), (231, 2), (242, -4)] := by
  change add (mul [(1, 3)] (minor tbl 0x5215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4215310, [(1, 2)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 14), (12, -30), (18, 24), (20, -52), (28, 24), (30, -18), (42, -4), (44, 16), (45, -2), (50, 26), (52, -16), (66, -10), (75, -2), (78, -14), (99, 2), (130, 12), (154, -4), (182, 4), (195, 2), (231, 2), (242, -4)] := by
  change add (mul [(1, 2)] (minor tbl 0x4215310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x3215310, [(1, -8)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 30), (12, -62), (18, 40), (20, -28), (28, 24), (30, 14), (42, -4), (44, 16), (45, -10), (50, 10), (52, -16), (66, -10), (70, -32), (75, -2), (78, -14), (99, 2), (130, 12), (154, -4), (175, 8), (182, 4), (195, 2), (231, 2), (242, -4)] := by
  change add (mul [(1, -8)] (minor tbl 0x3215310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x4314310, [(1, -2)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 34), (12, -62), (18, 40), (20, -36), (28, 24), (30, 14), (42, -4), (44, 8), (45, -10), (50, 14), (52, -16), (66, -10), (70, -32), (75, -2), (78, -14), (99, 2), (110, -4), (130, 12), (154, -4), (175, 8), (182, 4), (195, 2), (231, 2)] := by
  change add (mul [(1, -2)] (minor tbl 0x4314310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x7214310, [(1, 8)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 18), (12, -30), (18, 24), (20, -36), (30, -18), (42, -4), (44, 8), (45, -2), (50, 30), (66, -10), (75, -2), (78, -6), (99, 2), (110, -4), (130, -4), (154, -4), (182, 4), (195, 2), (231, 2)] := by
  change add (mul [(1, 8)] (minor tbl 0x7214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x4214310, [(1, -4)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 38), (12, -38), (18, 24), (20, -52), (30, -10), (42, -4), (45, -2), (50, 26), (66, -14), (75, -2), (78, -6), (99, 2), (110, 4), (130, -4), (154, -4), (182, 4), (195, 2), (231, 2)] := by
  change add (mul [(1, -4)] (minor tbl 0x4214310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x5216210, [(1, 2)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 38), (12, -34), (18, 20), (20, -52), (30, -18), (44, -4), (50, 26), (52, 4), (66, -10), (75, -2), (78, -4), (99, 2), (110, 4), (130, -4), (195, 2)] := by
  change add (mul [(1, 2)] (minor tbl 0x5216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x3216210, [(1, 2)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 38), (12, -38), (18, 18), (20, -52), (30, -14), (50, 26), (66, -8), (75, -2), (99, 2)] := by
  change add (mul [(1, 2)] (minor tbl 0x3216210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, -2)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 34), (12, -44), (18, 22), (20, -44), (30, -22), (50, 22)] := by
  change add (mul [(1, -2)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 11)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 12)] := by
  change add (mul [(1, 11)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x391d68305683802200000, scale := 12,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 8 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 12) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 8 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Pair1And0Rank1

#print axioms Pair1And0Rank1.all_checked
#print axioms Pair1And0Rank1.no_realization

namespace Pair1And0Rank2

private abbrev tbl := table 8 7 0x591d68305683802200000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(8, 2), (12, 3), (18, -2), (20, -4), (30, 4), (50, 2), (66, -4), (75, -1), (99, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x3216210 = [(12, -2), (18, -1), (30, 2), (44, 2), (52, -2), (66, 1), (78, 2), (110, -2), (130, 2), (195, -1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x5216210 = [(12, 2), (18, -2), (30, -4), (42, 2), (44, -2), (45, 1), (52, 2), (66, 2), (78, 1), (154, 2), (182, -2), (231, -1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x7214310 = [(8, -2), (12, 4), (18, -2), (28, -3), (30, -4), (45, 1), (50, 2), (52, 2), (70, 4), (78, 1), (130, -2), (175, -1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_8 : minor tbl 0x3215310 = [(8, -2), (12, 4), (18, -2), (20, -3), (30, -4), (45, 1), (50, 2), (70, 4), (175, -1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x6215310 = [(12, 3), (20, 2), (28, -2), (30, -4), (44, -3), (50, -2), (70, 2), (75, 1), (110, 2), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x5216310 = [(8, -2), (18, 2), (20, 4), (30, -4), (44, -3), (50, -2), (52, 2), (66, 4), (75, 1), (78, -2), (99, -1), (130, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4316310 = [(8, 2), (20, 3), (44, -4), (50, -2), (110, 4), (170, -4), (242, 2), (425, 1), (605, -1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4217310 = [(12, 2), (18, -2), (20, 3), (28, -3), (30, -4), (42, 2), (44, -2), (45, 1), (66, 2), (154, 2), (231, -1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x4317310 = [(20, 2), (28, -2), (30, -4), (50, -2), (52, 2), (70, 2), (75, 1), (110, 2), (130, 1), (154, 2), (286, -2), (385, -1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x5317310 = [(20, 2), (28, -2), (30, 2), (42, 2), (50, -2), (52, 2), (70, 2), (78, -2), (105, -1), (130, 1), (170, -4), (425, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x6215410 = [(20, -4), (28, 2), (30, -1), (50, 2), (68, 2), (102, 1), (110, -1), (154, 1), (238, -2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x7215410 = [(12, 2), (18, 1), (20, -2), (28, 2), (42, -2), (68, -2), (70, -1), (98, 1), (102, -1), (170, 2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x6315410 = [(12, 2), (20, -2), (44, -2), (50, -1), (66, 1), (68, 2), (102, -2), (110, 2), (170, 1), (242, -1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x7315410 = [(12, 4), (18, -2), (30, 1), (42, 1), (44, -2), (68, -2), (154, -1), (170, -1), (374, 2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x4216410 = [(8, 2), (12, -2), (20, -2), (44, -2), (52, 3), (66, 2), (68, -2), (102, -1), (110, -1), (170, 2)] := by decide +kernel
private theorem minor_22 : minor tbl 0x6216410 = [(12, -2), (44, 2), (52, 2), (66, 2), (102, 2), (110, -4), (242, -2), (286, 1), (374, 2), (442, -2), (561, -1), (605, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x7216410 = [(12, -2), (18, 2), (20, -2), (28, 2), (30, -1), (50, 2), (52, 2), (66, 4), (70, -2), (78, -2), (99, -1), (110, -2), (154, -2), (182, 1), (385, 1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x4316410 = [(8, 5), (20, -2), (44, -4), (68, -2), (110, 2), (170, -1), (242, -1), (374, 2)] := by decide +kernel
private theorem minor_25 : minor tbl 0x4317410 = [(8, 2), (12, -2), (20, -2), (28, -2), (30, -1), (44, -2), (52, 3), (66, 2), (70, 2), (154, -1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x7317410 = [(20, -2), (28, 2), (30, 2), (42, 2), (52, 2), (70, 2), (78, -2), (98, -2), (105, -1), (154, -4), (182, 1), (539, 1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x5417410 = [(12, 3), (52, 2), (68, -3), (78, -2), (182, 1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x6417410 = [(8, -2), (12, 2), (20, -3), (28, 2), (44, 2), (66, 1), (68, 2), (102, -2), (154, -2), (238, 1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x7216510 = [(12, -2), (20, -2), (28, 2), (30, -1), (52, 2), (66, 2), (70, 2), (98, -2), (102, 2), (154, -4), (182, 1), (374, 2), (442, -2), (539, 1), (561, -1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5416510 = [(20, -3), (52, -2), (68, 3), (130, 2), (286, -1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x5217510 = [(8, 5), (12, -2), (28, -4), (42, 2), (68, -2), (98, -1), (102, -1), (238, 2)] := by decide +kernel

private def tail_32 : List WeightedMinor := []
private theorem value_32 : sumTerms tbl tail_32 = [] := rfl
private def tail_31 : List WeightedMinor := (0x5217510, [(1, -6)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -30), (12, 12), (28, 24), (42, -12), (68, 12), (98, 6), (102, 6), (238, -12)] := by
  change add (mul [(1, -6)] (minor tbl 0x5217510)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5416510, [(1, -1)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, -30), (12, 12), (20, 3), (28, 24), (42, -12), (52, 2), (68, 9), (98, 6), (102, 6), (130, -2), (238, -12), (286, 1)] := by
  change add (mul [(1, -1)] (minor tbl 0x5416510)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x7216510, [(1, 9)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -30), (12, -6), (20, -15), (28, 42), (30, -9), (42, -12), (52, 20), (66, 18), (68, 9), (70, 18), (98, -12), (102, 24), (130, -2), (154, -36), (182, 9), (238, -12), (286, 1), (374, 18), (442, -18), (539, 9), (561, -9)] := by
  change add (mul [(1, 9)] (minor tbl 0x7216510)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x6417410, [(1, 8)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -46), (12, 10), (20, -39), (28, 58), (30, -9), (42, -12), (44, 16), (52, 20), (66, 26), (68, 25), (70, 18), (98, -12), (102, 8), (130, -2), (154, -52), (182, 9), (238, -4), (286, 1), (374, 18), (442, -18), (539, 9), (561, -9)] := by
  change add (mul [(1, 8)] (minor tbl 0x6417410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x5417410, [(1, -1)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -46), (12, 7), (20, -39), (28, 58), (30, -9), (42, -12), (44, 16), (52, 18), (66, 26), (68, 28), (70, 18), (78, 2), (98, -12), (102, 8), (130, -2), (154, -52), (182, 8), (238, -4), (286, 1), (374, 18), (442, -18), (539, 9), (561, -9)] := by
  change add (mul [(1, -1)] (minor tbl 0x5417410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x7317410, [(1, -9)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -46), (12, 7), (20, -21), (28, 40), (30, -27), (42, -30), (44, 16), (66, 26), (68, 28), (78, 20), (98, 6), (102, 8), (105, 9), (130, -2), (154, -16), (182, -1), (238, -4), (286, 1), (374, 18), (442, -18), (561, -9)] := by
  change add (mul [(1, -9)] (minor tbl 0x7317410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x4317410, [(1, 2)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, -42), (12, 3), (20, -25), (28, 36), (30, -29), (42, -30), (44, 12), (52, 6), (66, 30), (68, 28), (70, 4), (78, 20), (98, 6), (102, 8), (105, 9), (130, -2), (154, -18), (182, -1), (238, -4), (286, 1), (374, 18), (442, -18), (561, -9)] := by
  change add (mul [(1, 2)] (minor tbl 0x4317410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x4316410, [(1, 12)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 18), (12, 3), (20, -49), (28, 36), (30, -29), (42, -30), (44, -36), (52, 6), (66, 30), (68, 4), (70, 4), (78, 20), (98, 6), (102, 8), (105, 9), (110, 24), (130, -2), (154, -18), (170, -12), (182, -1), (238, -4), (242, -12), (286, 1), (374, 42), (442, -18), (561, -9)] := by
  change add (mul [(1, 12)] (minor tbl 0x4316410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x7216410, [(1, -3)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 18), (12, 9), (18, -6), (20, -43), (28, 30), (30, -26), (42, -30), (44, -36), (50, -6), (66, 18), (68, 4), (70, 10), (78, 26), (98, 6), (99, 3), (102, 8), (105, 9), (110, 30), (130, -2), (154, -12), (170, -12), (182, -4), (238, -4), (242, -12), (286, 1), (374, 42), (385, -3), (442, -18), (561, -9)] := by
  change add (mul [(1, -3)] (minor tbl 0x7216410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x6216410, [(1, -9)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 18), (12, 27), (18, -6), (20, -43), (28, 30), (30, -26), (42, -30), (44, -54), (50, -6), (52, -18), (68, 4), (70, 10), (78, 26), (98, 6), (99, 3), (102, -10), (105, 9), (110, 66), (130, -2), (154, -12), (170, -12), (182, -4), (238, -4), (242, 6), (286, -8), (374, 24), (385, -3), (605, -9)] := by
  change add (mul [(1, -9)] (minor tbl 0x6216410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x4216410, [(1, -2)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 14), (12, 31), (18, -6), (20, -39), (28, 30), (30, -26), (42, -30), (44, -50), (50, -6), (52, -24), (66, -4), (68, 8), (70, 10), (78, 26), (98, 6), (99, 3), (102, -8), (105, 9), (110, 68), (130, -2), (154, -12), (170, -16), (182, -4), (238, -4), (242, 6), (286, -8), (374, 24), (385, -3), (605, -9)] := by
  change add (mul [(1, -2)] (minor tbl 0x4216410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x7315410, [(1, -12)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 14), (12, -17), (18, 18), (20, -39), (28, 30), (30, -38), (42, -42), (44, -26), (50, -6), (52, -24), (66, -4), (68, 32), (70, 10), (78, 26), (98, 6), (99, 3), (102, -8), (105, 9), (110, 68), (130, -2), (170, -4), (182, -4), (238, -4), (242, 6), (286, -8), (385, -3), (605, -9)] := by
  change add (mul [(1, -12)] (minor tbl 0x7315410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x6315410, [(1, -8)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 14), (12, -33), (18, 18), (20, -23), (28, 30), (30, -38), (42, -42), (44, -10), (50, 2), (52, -24), (66, -12), (68, 16), (70, 10), (78, 26), (98, 6), (99, 3), (102, 8), (105, 9), (110, 52), (130, -2), (170, -12), (182, -4), (238, -4), (242, 14), (286, -8), (385, -3), (605, -9)] := by
  change add (mul [(1, -8)] (minor tbl 0x6315410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x7215410, [(1, 6)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 14), (12, -21), (18, 24), (20, -35), (28, 42), (30, -38), (42, -54), (44, -10), (50, 2), (52, -24), (66, -12), (68, 4), (70, 4), (78, 26), (98, 12), (99, 3), (102, 2), (105, 9), (110, 52), (130, -2), (182, -4), (238, -4), (242, 14), (286, -8), (385, -3), (605, -9)] := by
  change add (mul [(1, 6)] (minor tbl 0x7215410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x6215410, [(1, -2)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 14), (12, -21), (18, 24), (20, -27), (28, 38), (30, -36), (42, -54), (44, -10), (50, -2), (52, -24), (66, -12), (70, 4), (78, 26), (98, 12), (99, 3), (105, 9), (110, 54), (130, -2), (154, -2), (182, -4), (242, 14), (286, -8), (385, -3), (605, -9)] := by
  change add (mul [(1, -2)] (minor tbl 0x6215410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x5317310, [(1, 9)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 14), (12, -21), (18, 24), (20, -9), (28, 20), (30, -18), (42, -36), (44, -10), (50, -20), (52, -6), (66, -12), (70, 22), (78, 8), (98, 12), (99, 3), (110, 54), (130, 7), (154, -2), (170, -36), (182, -4), (242, 14), (286, -8), (385, -3), (425, 9), (605, -9)] := by
  change add (mul [(1, 9)] (minor tbl 0x5317310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x4317310, [(1, -4)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 14), (12, -21), (18, 24), (20, -17), (28, 28), (30, -2), (42, -36), (44, -10), (50, -12), (52, -14), (66, -12), (70, 14), (75, -4), (78, 8), (98, 12), (99, 3), (110, 46), (130, 3), (154, -10), (170, -36), (182, -4), (242, 14), (385, 1), (425, 9), (605, -9)] := by
  change add (mul [(1, -4)] (minor tbl 0x4317310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4217310, [(1, 2)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 14), (12, -17), (18, 20), (20, -11), (28, 22), (30, -10), (42, -32), (44, -14), (45, 2), (50, -12), (52, -14), (66, -8), (70, 14), (75, -4), (78, 8), (98, 12), (99, 3), (110, 46), (130, 3), (154, -6), (170, -36), (182, -4), (231, -2), (242, 14), (385, 1), (425, 9), (605, -9)] := by
  change add (mul [(1, 2)] (minor tbl 0x4217310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4316310, [(1, -9)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, -4), (12, -17), (18, 20), (20, -38), (28, 22), (30, -10), (42, -32), (44, 22), (45, 2), (50, 6), (52, -14), (66, -8), (70, 14), (75, -4), (78, 8), (98, 12), (99, 3), (110, 10), (130, 3), (154, -6), (182, -4), (231, -2), (242, -4), (385, 1)] := by
  change add (mul [(1, -9)] (minor tbl 0x4316310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x5216310, [(1, 5)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, -14), (12, -17), (18, 30), (20, -18), (28, 22), (30, -30), (42, -32), (44, 7), (45, 2), (50, -4), (52, -4), (66, 12), (70, 14), (75, 1), (78, -2), (98, 12), (99, -2), (110, 10), (130, 8), (154, -6), (182, -4), (231, -2), (242, -4), (385, 1)] := by
  change add (mul [(1, 5)] (minor tbl 0x5216310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x6215310, [(1, 1)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, -14), (12, -14), (18, 30), (20, -16), (28, 20), (30, -34), (42, -32), (44, 4), (45, 2), (50, -6), (52, -4), (66, 12), (70, 16), (75, 2), (78, -2), (98, 12), (99, -2), (110, 12), (130, 8), (154, -4), (182, -4), (231, -2), (242, -4)] := by
  change add (mul [(1, 1)] (minor tbl 0x6215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x5215310, [(1, -12)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 46), (12, -62), (18, 18), (20, -40), (28, -4), (30, -10), (42, -8), (44, 4), (45, 2), (50, -6), (52, -4), (66, 12), (70, 4), (75, 2), (78, -2), (98, 12), (99, -2), (110, 12), (130, 8), (154, -4), (182, -4), (231, -2), (242, -4)] := by
  change add (mul [(1, -12)] (minor tbl 0x5215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4215310, [(1, -4)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 66), (12, -70), (18, 18), (20, -48), (28, -12), (30, -2), (42, -8), (44, -4), (45, 2), (50, -6), (52, -12), (66, 8), (75, 2), (78, 6), (98, 12), (99, -2), (110, 12), (130, 16), (154, 4), (182, -4), (195, -4), (231, -2), (242, -4)] := by
  change add (mul [(1, -4)] (minor tbl 0x4215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x3215310, [(1, -4)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 74), (12, -86), (18, 26), (20, -36), (28, -12), (30, 14), (42, -8), (44, -4), (45, -2), (50, -14), (52, -12), (66, 8), (70, -16), (75, 2), (78, 6), (98, 12), (99, -2), (110, 12), (130, 16), (154, 4), (175, 4), (182, -4), (195, -4), (231, -2), (242, -4)] := by
  change add (mul [(1, -4)] (minor tbl 0x3215310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x4314310, [(1, -2)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 78), (12, -86), (18, 26), (20, -44), (28, -12), (30, 14), (42, -8), (44, -12), (45, -2), (50, -10), (52, -12), (66, 8), (70, -16), (75, 2), (78, 6), (98, 12), (99, -2), (110, 8), (130, 16), (154, 4), (175, 4), (182, -4), (195, -4), (231, -2)] := by
  change add (mul [(1, -2)] (minor tbl 0x4314310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x7214310, [(1, 4)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 70), (12, -70), (18, 18), (20, -44), (28, -24), (30, -2), (42, -8), (44, -12), (45, 2), (50, -2), (52, -4), (66, 8), (75, 2), (78, 10), (98, 12), (99, -2), (110, 8), (130, 8), (154, 4), (182, -4), (195, -4), (231, -2)] := by
  change add (mul [(1, 4)] (minor tbl 0x7214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4214310, [(1, 8)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 30), (12, -54), (18, 18), (20, -12), (28, -24), (30, -18), (42, -8), (44, 4), (45, 2), (50, 6), (52, -4), (66, 16), (75, 2), (78, 10), (98, 12), (99, -2), (110, -8), (130, 8), (154, 4), (182, -4), (195, -4), (231, -2)] := by
  change add (mul [(1, 8)] (minor tbl 0x4214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x5216210, [(1, -2)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 30), (12, -58), (18, 22), (20, -12), (28, -24), (30, -10), (42, -12), (44, 8), (50, 6), (52, -8), (66, 12), (75, 2), (78, 8), (98, 12), (99, -2), (110, -8), (130, 8), (195, -4)] := by
  change add (mul [(1, -2)] (minor tbl 0x5216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x3216210, [(1, -4)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 30), (12, -50), (18, 26), (20, -12), (28, -24), (30, -18), (42, -12), (50, 6), (66, 8), (75, 2), (98, 12), (99, -2)] := by
  change add (mul [(1, -4)] (minor tbl 0x3216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, 6)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 18), (12, -26), (18, 14), (20, -12), (30, -18), (50, 6), (66, 8), (75, 2), (99, -2)] := by
  change add (mul [(1, 6)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, 2)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 22), (12, -20), (18, 10), (20, -20), (30, -10), (50, 10)] := by
  change add (mul [(1, 2)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 5)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 12)] := by
  change add (mul [(1, 5)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x591d68305683802200000, scale := 12,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 8 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 12) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 8 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Pair1And0Rank2

#print axioms Pair1And0Rank2.all_checked
#print axioms Pair1And0Rank2.no_realization

namespace Pair1And0Rank3

private abbrev tbl := table 8 7 0x791d68305683802200000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_2 : minor tbl 0x3216210 = [(12, -2), (18, -1), (30, 2), (44, 2), (52, -2), (66, 1), (78, 2), (110, -2), (130, 2), (195, -1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x5216210 = [(12, 2), (18, -2), (30, -4), (42, 2), (44, -2), (45, 1), (52, 2), (66, 2), (78, 1), (154, 2), (182, -2), (231, -1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x6215310 = [(12, 3), (20, 2), (28, -2), (30, -4), (44, -3), (50, -2), (70, 2), (75, 1), (110, 2), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x5216310 = [(8, -2), (18, 2), (20, 4), (30, -4), (44, -3), (50, -2), (52, 2), (66, 4), (75, 1), (78, -2), (99, -1), (130, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4316310 = [(8, 2), (20, 3), (44, -4), (50, -2), (110, 4), (170, -4), (242, 2), (425, 1), (605, -1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4217310 = [(12, 2), (18, -2), (20, 3), (28, -3), (30, -4), (42, 2), (44, -2), (45, 1), (66, 2), (154, 2), (231, -1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x4317310 = [(20, 2), (28, -2), (30, -4), (50, -2), (52, 2), (70, 2), (75, 1), (110, 2), (130, 1), (154, 2), (286, -2), (385, -1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x5317310 = [(20, 2), (28, -2), (30, 2), (42, 2), (50, -2), (52, 2), (70, 2), (78, -2), (105, -1), (130, 1), (170, -4), (425, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x6215410 = [(20, -4), (28, 2), (30, -1), (50, 2), (68, 2), (102, 1), (110, -1), (154, 1), (238, -2)] := by decide +kernel
private theorem minor_14 : minor tbl 0x6315410 = [(12, 2), (20, -2), (44, -2), (50, -1), (66, 1), (68, 2), (102, -2), (110, 2), (170, 1), (242, -1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x7315410 = [(12, 4), (18, -2), (30, 1), (42, 1), (44, -2), (68, -2), (154, -1), (170, -1), (374, 2)] := by decide +kernel
private theorem minor_16 : minor tbl 0x4216410 = [(8, 2), (12, -2), (20, -2), (44, -2), (52, 3), (66, 2), (68, -2), (102, -1), (110, -1), (170, 2)] := by decide +kernel
private theorem minor_17 : minor tbl 0x6216410 = [(12, -2), (44, 2), (52, 2), (66, 2), (102, 2), (110, -4), (242, -2), (286, 1), (374, 2), (442, -2), (561, -1), (605, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x7216410 = [(12, -2), (18, 2), (42, -1), (52, 2), (66, 4), (78, -2), (99, -1), (110, -2), (154, -2), (182, 1), (385, 1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x4316410 = [(8, 5), (20, -2), (44, -4), (68, -2), (110, 2), (170, -1), (242, -1), (374, 2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x4317410 = [(8, 2), (12, -2), (20, -2), (28, -2), (30, -1), (44, -2), (52, 3), (66, 2), (70, 2), (154, -1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x7317410 = [(20, -2), (28, 2), (30, 2), (42, 2), (52, 2), (70, 2), (78, -2), (98, -2), (105, -1), (154, -4), (182, 1), (539, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5417410 = [(12, 3), (52, 2), (68, -3), (78, -2), (182, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x6417410 = [(8, -2), (12, 2), (28, -1), (44, 2), (66, 1), (68, 2), (102, -2), (154, -2), (238, 1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x7216510 = [(12, -2), (42, -1), (52, 2), (66, 2), (102, 2), (154, -4), (182, 1), (374, 2), (442, -2), (539, 1), (561, -1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5416510 = [(20, -3), (52, -2), (68, 3), (130, 2), (286, -1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x5317510 = [(8, 2), (12, -2), (20, -2), (28, -2), (42, -1), (52, 3), (68, -2), (70, 2), (102, 2), (170, -1)] := by decide +kernel

private def tail_27 : List WeightedMinor := []
private theorem value_27 : sumTerms tbl tail_27 = [] := rfl
private def tail_26 : List WeightedMinor := (0x5317510, [(1, -6)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -12), (12, 12), (20, 12), (28, 12), (42, 6), (52, -18), (68, 12), (70, -12), (102, -12), (170, 6)] := by
  change add (mul [(1, -6)] (minor tbl 0x5317510)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5416510, [(1, 1)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, -12), (12, 12), (20, 9), (28, 12), (42, 6), (52, -20), (68, 15), (70, -12), (102, -12), (130, 2), (170, 6), (286, -1)] := by
  change add (mul [(1, 1)] (minor tbl 0x5416510)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x7216510, [(1, 3)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, -12), (12, 6), (20, 9), (28, 12), (42, 3), (52, -14), (66, 6), (68, 15), (70, -12), (102, -6), (130, 2), (154, -12), (170, 6), (182, 3), (286, -1), (374, 6), (442, -6), (539, 3), (561, -3)] := by
  change add (mul [(1, 3)] (minor tbl 0x7216510)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x6417410, [(1, 4)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, -20), (12, 14), (20, 9), (28, 8), (42, 3), (44, 8), (52, -14), (66, 10), (68, 23), (70, -12), (102, -14), (130, 2), (154, -20), (170, 6), (182, 3), (238, 4), (286, -1), (374, 6), (442, -6), (539, 3), (561, -3)] := by
  change add (mul [(1, 4)] (minor tbl 0x6417410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5417410, [(1, 1)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, -20), (12, 17), (20, 9), (28, 8), (42, 3), (44, 8), (52, -12), (66, 10), (68, 20), (70, -12), (78, -2), (102, -14), (130, 2), (154, -20), (170, 6), (182, 4), (238, 4), (286, -1), (374, 6), (442, -6), (539, 3), (561, -3)] := by
  change add (mul [(1, 1)] (minor tbl 0x5417410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x7317410, [(1, -3)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, -20), (12, 17), (20, 15), (28, 2), (30, -6), (42, -3), (44, 8), (52, -18), (66, 10), (68, 20), (70, -18), (78, 4), (98, 6), (102, -14), (105, 3), (130, 2), (154, -8), (170, 6), (182, 1), (238, 4), (286, -1), (374, 6), (442, -6), (561, -3)] := by
  change add (mul [(1, -3)] (minor tbl 0x7317410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x4317410, [(1, 4)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, -12), (12, 9), (20, 7), (28, -6), (30, -10), (42, -3), (52, -6), (66, 18), (68, 20), (70, -10), (78, 4), (98, 6), (102, -14), (105, 3), (130, 2), (154, -12), (170, 6), (182, 1), (238, 4), (286, -1), (374, 6), (442, -6), (561, -3)] := by
  change add (mul [(1, 4)] (minor tbl 0x4317410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x4316410, [(1, 6)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 18), (12, 9), (20, -5), (28, -6), (30, -10), (42, -3), (44, -24), (52, -6), (66, 18), (68, 8), (70, -10), (78, 4), (98, 6), (102, -14), (105, 3), (110, 12), (130, 2), (154, -12), (182, 1), (238, 4), (242, -6), (286, -1), (374, 18), (442, -6), (561, -3)] := by
  change add (mul [(1, 6)] (minor tbl 0x4316410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x7216410, [(1, 3)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 18), (12, 3), (18, 6), (20, -5), (28, -6), (30, -10), (42, -6), (44, -24), (66, 30), (68, 8), (70, -10), (78, -2), (98, 6), (99, -3), (102, -14), (105, 3), (110, 6), (130, 2), (154, -18), (182, 4), (238, 4), (242, -6), (286, -1), (374, 18), (385, 3), (442, -6), (561, -3)] := by
  change add (mul [(1, 3)] (minor tbl 0x7216410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x6216410, [(1, -3)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 18), (12, 9), (18, 6), (20, -5), (28, -6), (30, -10), (42, -6), (44, -30), (52, -6), (66, 24), (68, 8), (70, -10), (78, -2), (98, 6), (99, -3), (102, -20), (105, 3), (110, 18), (130, 2), (154, -18), (182, 4), (238, 4), (286, -4), (374, 12), (385, 3), (605, -3)] := by
  change add (mul [(1, -3)] (minor tbl 0x6216410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x4216410, [(1, 2)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 22), (12, 5), (18, 6), (20, -9), (28, -6), (30, -10), (42, -6), (44, -34), (66, 28), (68, 4), (70, -10), (78, -2), (98, 6), (99, -3), (102, -22), (105, 3), (110, 16), (130, 2), (154, -18), (170, 4), (182, 4), (238, 4), (286, -4), (374, 12), (385, 3), (605, -3)] := by
  change add (mul [(1, 2)] (minor tbl 0x4216410)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x7315410, [(1, -6)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 22), (12, -19), (18, 18), (20, -9), (28, -6), (30, -16), (42, -12), (44, -22), (66, 28), (68, 16), (70, -10), (78, -2), (98, 6), (99, -3), (102, -22), (105, 3), (110, 16), (130, 2), (154, -12), (170, 10), (182, 4), (238, 4), (286, -4), (385, 3), (605, -3)] := by
  change add (mul [(1, -6)] (minor tbl 0x7315410)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x6315410, [(1, -10)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 22), (12, -39), (18, 18), (20, 11), (28, -6), (30, -16), (42, -12), (44, -2), (50, 10), (66, 18), (68, -4), (70, -10), (78, -2), (98, 6), (99, -3), (102, -2), (105, 3), (110, -4), (130, 2), (154, -12), (182, 4), (238, 4), (242, 10), (286, -4), (385, 3), (605, -3)] := by
  change add (mul [(1, -10)] (minor tbl 0x6315410)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x6215410, [(1, 2)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 22), (12, -39), (18, 18), (20, 3), (28, -2), (30, -18), (42, -12), (44, -2), (50, 14), (66, 18), (70, -10), (78, -2), (98, 6), (99, -3), (105, 3), (110, -6), (130, 2), (154, -10), (182, 4), (242, 10), (286, -4), (385, 3), (605, -3)] := by
  change add (mul [(1, 2)] (minor tbl 0x6215410)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x5317310, [(1, 3)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 22), (12, -39), (18, 18), (20, 9), (28, -8), (30, -12), (42, -6), (44, -2), (50, 8), (52, 6), (66, 18), (70, -4), (78, -8), (98, 6), (99, -3), (110, -6), (130, 5), (154, -10), (170, -12), (182, 4), (242, 10), (286, -4), (385, 3), (425, 3), (605, -3)] := by
  change add (mul [(1, 3)] (minor tbl 0x5317310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x4317310, [(1, -2)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 22), (12, -39), (18, 18), (20, 5), (28, -4), (30, -4), (42, -6), (44, -2), (50, 12), (52, 2), (66, 18), (70, -8), (75, -2), (78, -8), (98, 6), (99, -3), (110, -10), (130, 3), (154, -14), (170, -12), (182, 4), (242, 10), (385, 5), (425, 3), (605, -3)] := by
  change add (mul [(1, -2)] (minor tbl 0x4317310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4217310, [(1, -2)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 22), (12, -43), (18, 22), (20, -1), (28, 2), (30, 4), (42, -10), (44, 2), (45, -2), (50, 12), (52, 2), (66, 14), (70, -8), (75, -2), (78, -8), (98, 6), (99, -3), (110, -10), (130, 3), (154, -18), (170, -12), (182, 4), (231, 2), (242, 10), (385, 5), (425, 3), (605, -3)] := by
  change add (mul [(1, -2)] (minor tbl 0x4217310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4316310, [(1, -3)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 16), (12, -43), (18, 22), (20, -10), (28, 2), (30, 4), (42, -10), (44, 14), (45, -2), (50, 18), (52, 2), (66, 14), (70, -8), (75, -2), (78, -8), (98, 6), (99, -3), (110, -22), (130, 3), (154, -18), (182, 4), (231, 2), (242, 4), (385, 5)] := by
  change add (mul [(1, -3)] (minor tbl 0x4316310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x5216310, [(1, -3)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 22), (12, -43), (18, 16), (20, -22), (28, 2), (30, 16), (42, -10), (44, 23), (45, -2), (50, 24), (52, -4), (66, 2), (70, -8), (75, -5), (78, -2), (98, 6), (110, -22), (154, -18), (182, 4), (231, 2), (242, 4), (385, 5)] := by
  change add (mul [(1, -3)] (minor tbl 0x5216310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x6215310, [(1, 5)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 22), (12, -28), (18, 16), (20, -12), (28, -8), (30, -4), (42, -10), (44, 8), (45, -2), (50, 14), (52, -4), (66, 2), (70, 2), (78, -2), (98, 6), (110, -12), (154, -8), (182, 4), (231, 2), (242, 4)] := by
  change add (mul [(1, 5)] (minor tbl 0x6215310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x4215310, [(1, -2)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 32), (12, -32), (18, 16), (20, -16), (28, -12), (42, -10), (44, 4), (45, -2), (50, 14), (52, -8), (78, 2), (98, 6), (110, -12), (130, 4), (154, -4), (182, 4), (195, -2), (231, 2), (242, 4)] := by
  change add (mul [(1, -2)] (minor tbl 0x4215310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4314310, [(1, 2)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 28), (12, -32), (18, 16), (20, -8), (28, -12), (42, -10), (44, 12), (45, -2), (50, 10), (52, -8), (78, 2), (98, 6), (110, -8), (130, 4), (154, -4), (182, 4), (195, -2), (231, 2)] := by
  change add (mul [(1, 2)] (minor tbl 0x4314310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x4214310, [(1, -2)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 38), (12, -36), (18, 16), (20, -16), (28, -12), (30, 4), (42, -10), (44, 8), (45, -2), (50, 8), (52, -8), (66, -2), (78, 2), (98, 6), (110, -4), (130, 4), (154, -4), (182, 4), (195, -2), (231, 2)] := by
  change add (mul [(1, -2)] (minor tbl 0x4214310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x5216210, [(1, 2)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 38), (12, -32), (18, 12), (20, -16), (28, -12), (30, -4), (42, -6), (44, 4), (50, 8), (52, -4), (66, 2), (78, 4), (98, 6), (110, -4), (130, 4), (195, -2)] := by
  change add (mul [(1, 2)] (minor tbl 0x5216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x3216210, [(1, -2)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 38), (12, -28), (18, 14), (20, -16), (28, -12), (30, -8), (42, -6), (50, 8), (98, 6)] := by
  change add (mul [(1, -2)] (minor tbl 0x3216210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x5215210, [(1, 3)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 32), (12, -16), (18, 8), (20, -16), (30, -8), (50, 8)] := by
  change add (mul [(1, 3)] (minor tbl 0x5215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 4)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 24)] := by
  change add (mul [(1, 4)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x791d68305683802200000, scale := 24,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 8 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 24) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 8 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Pair1And0Rank3

#print axioms Pair1And0Rank3.all_checked
#print axioms Pair1And0Rank3.no_realization

namespace Pair1And0Rank4

private abbrev tbl := table 8 7 0x991d68305683802200000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(8, 2), (12, 3), (18, -2), (20, -4), (30, 4), (50, 2), (66, -4), (75, -1), (99, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x3216210 = [(12, -2), (18, -1), (30, 2), (44, 2), (52, -2), (66, 1), (78, 2), (110, -2), (130, 2), (195, -1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x5216210 = [(12, 2), (18, -2), (30, -4), (42, 2), (44, -2), (45, 1), (52, 2), (66, 2), (78, 1), (154, 2), (182, -2), (231, -1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x7214310 = [(8, -2), (12, 4), (18, -2), (28, -3), (30, -4), (45, 1), (50, 2), (52, 2), (70, 4), (78, 1), (130, -2), (175, -1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_8 : minor tbl 0x3215310 = [(8, -2), (12, 4), (18, -2), (20, -3), (30, -4), (45, 1), (50, 2), (70, 4), (175, -1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x6215310 = [(12, 3), (20, 2), (28, -2), (30, -4), (44, -3), (50, -2), (70, 2), (75, 1), (110, 2), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x5216310 = [(8, -2), (18, 2), (20, 4), (30, -4), (44, -3), (50, -2), (52, 2), (66, 4), (75, 1), (78, -2), (99, -1), (130, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4316310 = [(8, 2), (20, 3), (44, -4), (50, -2), (110, 4), (170, -4), (242, 2), (425, 1), (605, -1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4217310 = [(12, 2), (18, -2), (20, 3), (28, -3), (30, -4), (42, 2), (44, -2), (45, 1), (66, 2), (154, 2), (231, -1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4317310 = [(20, 2), (28, -2), (30, -4), (50, -2), (52, 2), (70, 2), (75, 1), (110, 2), (130, 1), (154, 2), (286, -2), (385, -1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x5317310 = [(20, 2), (28, -2), (30, 2), (42, 2), (50, -2), (52, 2), (70, 2), (78, -2), (105, -1), (130, 1), (170, -4), (425, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x6215410 = [(20, -4), (28, 2), (30, -1), (50, 2), (68, 2), (102, 1), (110, -1), (154, 1), (238, -2)] := by decide +kernel
private theorem minor_17 : minor tbl 0x7215410 = [(12, 2), (18, 1), (20, -2), (28, 2), (42, -2), (68, -2), (70, -1), (98, 1), (102, -1), (170, 2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x6315410 = [(12, 2), (20, -2), (44, -2), (50, -1), (66, 1), (68, 2), (102, -2), (110, 2), (170, 1), (242, -1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x7315410 = [(12, 4), (18, -2), (30, 1), (42, 1), (44, -2), (68, -2), (154, -1), (170, -1), (374, 2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x4216410 = [(8, 2), (12, -2), (20, -2), (44, -2), (52, 3), (66, 2), (68, -2), (102, -1), (110, -1), (170, 2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x6216410 = [(12, -2), (44, 2), (52, 2), (66, 2), (102, 2), (110, -4), (242, -2), (286, 1), (374, 2), (442, -2), (561, -1), (605, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x7216410 = [(12, -2), (18, 2), (28, 2), (44, -2), (52, 2), (66, 3), (70, -2), (78, -2), (99, -1), (154, -2), (182, 1), (385, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x4316410 = [(8, 5), (20, -2), (44, -4), (68, -2), (110, 2), (170, -1), (242, -1), (374, 2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x7316410 = [(8, 2), (12, -2), (20, -2), (28, 3), (30, 2), (44, -2), (66, 2), (110, 1), (154, -4), (165, -1), (847, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x4317410 = [(8, 2), (12, -2), (20, -2), (28, -2), (30, -1), (44, -2), (52, 3), (66, 2), (70, 2), (154, -1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x7317410 = [(20, -2), (28, 2), (30, 2), (42, 2), (52, 2), (70, 2), (78, -2), (98, -2), (105, -1), (154, -4), (182, 1), (539, 1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x5417410 = [(12, 3), (52, 2), (68, -3), (78, -2), (182, 1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x6417410 = [(8, -2), (12, 2), (28, 2), (44, -1), (66, 1), (68, 2), (102, -2), (154, -2), (238, 1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x6216510 = [(12, -2), (30, 2), (44, 2), (52, 2), (66, 2), (110, 2), (130, -2), (154, -4), (165, -1), (242, -2), (286, 1), (847, 1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x7216510 = [(12, -2), (28, 2), (44, -2), (52, 2), (66, 1), (98, -2), (102, 2), (154, -2), (182, 1), (374, 2), (442, -2), (539, 1), (561, -1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x5416510 = [(20, -3), (52, -2), (68, 3), (130, 2), (286, -1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x5217510 = [(8, 5), (12, -2), (28, -4), (42, 2), (68, -2), (98, -1), (102, -1), (238, 2)] := by decide +kernel
private theorem minor_33 : minor tbl 0x5317510 = [(8, 2), (12, -2), (20, -2), (28, -2), (42, -1), (52, 3), (68, -2), (70, 2), (102, 2), (170, -1)] := by decide +kernel

private def tail_34 : List WeightedMinor := []
private theorem value_34 : sumTerms tbl tail_34 = [] := rfl
private def tail_33 : List WeightedMinor := (0x5317510, [(1, -24)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, -48), (12, 48), (20, 48), (28, 48), (42, 24), (52, -72), (68, 48), (70, -48), (102, -48), (170, 24)] := by
  change add (mul [(1, -24)] (minor tbl 0x5317510)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x5217510, [(1, -3)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, -63), (12, 54), (20, 48), (28, 60), (42, 18), (52, -72), (68, 54), (70, -48), (98, 3), (102, -45), (170, 24), (238, -6)] := by
  change add (mul [(1, -3)] (minor tbl 0x5217510)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x5416510, [(1, 11)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -63), (12, 54), (20, 15), (28, 60), (42, 18), (52, -94), (68, 87), (70, -48), (98, 3), (102, -45), (130, 22), (170, 24), (238, -6), (286, -11)] := by
  change add (mul [(1, 11)] (minor tbl 0x5416510)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x7216510, [(1, 9)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, -63), (12, 36), (20, 15), (28, 78), (42, 18), (44, -18), (52, -76), (66, 9), (68, 87), (70, -48), (98, -15), (102, -27), (130, 22), (154, -18), (170, 24), (182, 9), (238, -6), (286, -11), (374, 18), (442, -18), (539, 9), (561, -9)] := by
  change add (mul [(1, 9)] (minor tbl 0x7216510)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x6216510, [(1, 12)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -63), (12, 12), (20, 15), (28, 78), (30, 24), (42, 18), (44, 6), (52, -52), (66, 33), (68, 87), (70, -48), (98, -15), (102, -27), (110, 24), (130, -2), (154, -66), (165, -12), (170, 24), (182, 9), (238, -6), (242, -24), (286, 1), (374, 18), (442, -18), (539, 9), (561, -9), (847, 12)] := by
  change add (mul [(1, 12)] (minor tbl 0x6216510)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x6417410, [(1, 4)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -71), (12, 20), (20, 15), (28, 86), (30, 24), (42, 18), (44, 2), (52, -52), (66, 37), (68, 95), (70, -48), (98, -15), (102, -35), (110, 24), (130, -2), (154, -74), (165, -12), (170, 24), (182, 9), (238, -2), (242, -24), (286, 1), (374, 18), (442, -18), (539, 9), (561, -9), (847, 12)] := by
  change add (mul [(1, 4)] (minor tbl 0x6417410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x5417410, [(1, 11)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -71), (12, 53), (20, 15), (28, 86), (30, 24), (42, 18), (44, 2), (52, -30), (66, 37), (68, 62), (70, -48), (78, -22), (98, -15), (102, -35), (110, 24), (130, -2), (154, -74), (165, -12), (170, 24), (182, 20), (238, -2), (242, -24), (286, 1), (374, 18), (442, -18), (539, 9), (561, -9), (847, 12)] := by
  change add (mul [(1, 11)] (minor tbl 0x5417410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x7317410, [(1, -9)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -71), (12, 53), (20, 33), (28, 68), (30, 6), (44, 2), (52, -48), (66, 37), (68, 62), (70, -66), (78, -4), (98, 3), (102, -35), (105, 9), (110, 24), (130, -2), (154, -38), (165, -12), (170, 24), (182, 11), (238, -2), (242, -24), (286, 1), (374, 18), (442, -18), (561, -9), (847, 12)] := by
  change add (mul [(1, -9)] (minor tbl 0x7317410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x4317410, [(1, 31)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, -9), (12, -9), (20, -29), (28, 6), (30, -25), (44, -60), (52, 45), (66, 99), (68, 62), (70, -4), (78, -4), (98, 3), (102, -35), (105, 9), (110, 24), (130, -2), (154, -69), (165, -12), (170, 24), (182, 11), (238, -2), (242, -24), (286, 1), (374, 18), (442, -18), (561, -9), (847, 12)] := by
  change add (mul [(1, 31)] (minor tbl 0x4317410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x7316410, [(1, -12)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, -33), (12, 15), (20, -5), (28, -30), (30, -49), (44, -36), (52, 45), (66, 75), (68, 62), (70, -4), (78, -4), (98, 3), (102, -35), (105, 9), (110, 12), (130, -2), (154, -21), (170, 24), (182, 11), (238, -2), (242, -24), (286, 1), (374, 18), (442, -18), (561, -9)] := by
  change add (mul [(1, -12)] (minor tbl 0x7316410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x4316410, [(1, 12)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 27), (12, 15), (20, -29), (28, -30), (30, -49), (44, -84), (52, 45), (66, 75), (68, 38), (70, -4), (78, -4), (98, 3), (102, -35), (105, 9), (110, 36), (130, -2), (154, -21), (170, 12), (182, 11), (238, -2), (242, -36), (286, 1), (374, 42), (442, -18), (561, -9)] := by
  change add (mul [(1, 12)] (minor tbl 0x4316410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x7216410, [(1, -3)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 27), (12, 21), (18, -6), (20, -29), (28, -36), (30, -49), (44, -78), (52, 39), (66, 66), (68, 38), (70, 2), (78, 2), (98, 3), (99, 3), (102, -35), (105, 9), (110, 36), (130, -2), (154, -15), (170, 12), (182, 8), (238, -2), (242, -36), (286, 1), (374, 42), (385, -3), (442, -18), (561, -9)] := by
  change add (mul [(1, -3)] (minor tbl 0x7216410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x6216410, [(1, -9)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 27), (12, 39), (18, -6), (20, -29), (28, -36), (30, -49), (44, -96), (52, 21), (66, 48), (68, 38), (70, 2), (78, 2), (98, 3), (99, 3), (102, -53), (105, 9), (110, 72), (130, -2), (154, -15), (170, 12), (182, 8), (238, -2), (242, -18), (286, -8), (374, 24), (385, -3), (605, -9)] := by
  change add (mul [(1, -9)] (minor tbl 0x6216410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x4216410, [(1, -7)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 13), (12, 53), (18, -6), (20, -15), (28, -36), (30, -49), (44, -82), (66, 34), (68, 52), (70, 2), (78, 2), (98, 3), (99, 3), (102, -46), (105, 9), (110, 79), (130, -2), (154, -15), (170, -2), (182, 8), (238, -2), (242, -18), (286, -8), (374, 24), (385, -3), (605, -9)] := by
  change add (mul [(1, -7)] (minor tbl 0x4216410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x7315410, [(1, -12)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 13), (12, 5), (18, 18), (20, -15), (28, -36), (30, -61), (42, -12), (44, -58), (66, 34), (68, 76), (70, 2), (78, 2), (98, 3), (99, 3), (102, -46), (105, 9), (110, 79), (130, -2), (154, -3), (170, 10), (182, 8), (238, -2), (242, -18), (286, -8), (385, -3), (605, -9)] := by
  change add (mul [(1, -12)] (minor tbl 0x7315410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x6315410, [(1, -28)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 13), (12, -51), (18, 18), (20, 41), (28, -36), (30, -61), (42, -12), (44, -2), (50, 28), (66, 6), (68, 20), (70, 2), (78, 2), (98, 3), (99, 3), (102, 10), (105, 9), (110, 23), (130, -2), (154, -3), (170, -18), (182, 8), (238, -2), (242, 10), (286, -8), (385, -3), (605, -9)] := by
  change add (mul [(1, -28)] (minor tbl 0x6315410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x7215410, [(1, 9)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 13), (12, -33), (18, 27), (20, 23), (28, -18), (30, -61), (42, -30), (44, -2), (50, 28), (66, 6), (68, 2), (70, -7), (78, 2), (98, 12), (99, 3), (102, 1), (105, 9), (110, 23), (130, -2), (154, -3), (182, 8), (238, -2), (242, 10), (286, -8), (385, -3), (605, -9)] := by
  change add (mul [(1, 9)] (minor tbl 0x7215410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x6215410, [(1, -1)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 13), (12, -33), (18, 27), (20, 27), (28, -20), (30, -60), (42, -30), (44, -2), (50, 26), (66, 6), (70, -7), (78, 2), (98, 12), (99, 3), (105, 9), (110, 24), (130, -2), (154, -4), (182, 8), (242, 10), (286, -8), (385, -3), (605, -9)] := by
  change add (mul [(1, -1)] (minor tbl 0x6215410)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x5317310, [(1, 9)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 13), (12, -33), (18, 27), (20, 45), (28, -38), (30, -42), (42, -12), (44, -2), (50, 8), (52, 18), (66, 6), (70, 11), (78, -16), (98, 12), (99, 3), (110, 24), (130, 7), (154, -4), (170, -36), (182, 8), (242, 10), (286, -8), (385, -3), (425, 9), (605, -9)] := by
  change add (mul [(1, 9)] (minor tbl 0x5317310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4317310, [(1, -4)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 13), (12, -33), (18, 27), (20, 37), (28, -30), (30, -26), (42, -12), (44, -2), (50, 16), (52, 10), (66, 6), (70, 3), (75, -4), (78, -16), (98, 12), (99, 3), (110, 16), (130, 3), (154, -12), (170, -36), (182, 8), (242, 10), (385, 1), (425, 9), (605, -9)] := by
  change add (mul [(1, -4)] (minor tbl 0x4317310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4217310, [(1, -4)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 13), (12, -41), (18, 35), (20, 25), (28, -18), (30, -10), (42, -20), (44, 6), (45, -4), (50, 16), (52, 10), (66, -2), (70, 3), (75, -4), (78, -16), (98, 12), (99, 3), (110, 16), (130, 3), (154, -20), (170, -36), (182, 8), (231, 4), (242, 10), (385, 1), (425, 9), (605, -9)] := by
  change add (mul [(1, -4)] (minor tbl 0x4217310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4316310, [(1, -9)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, -5), (12, -41), (18, 35), (20, -2), (28, -18), (30, -10), (42, -20), (44, 42), (45, -4), (50, 34), (52, 10), (66, -2), (70, 3), (75, -4), (78, -16), (98, 12), (99, 3), (110, -20), (130, 3), (154, -20), (182, 8), (231, 4), (242, -8), (385, 1)] := by
  change add (mul [(1, -9)] (minor tbl 0x4316310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x5216310, [(1, -7)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 9), (12, -41), (18, 21), (20, -30), (28, -18), (30, 18), (42, -20), (44, 63), (45, -4), (50, 48), (52, -4), (66, -30), (70, 3), (75, -11), (78, -2), (98, 12), (99, 10), (110, -20), (130, -4), (154, -20), (182, 8), (231, 4), (242, -8), (385, 1)] := by
  change add (mul [(1, -7)] (minor tbl 0x5216310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x6215310, [(1, 1)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 9), (12, -38), (18, 21), (20, -28), (28, -20), (30, 14), (42, -20), (44, 60), (45, -4), (50, 46), (52, -4), (66, -30), (70, 5), (75, -10), (78, -2), (98, 12), (99, 10), (110, -18), (130, -4), (154, -18), (182, 8), (231, 4), (242, -8)] := by
  change add (mul [(1, 1)] (minor tbl 0x6215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4215310, [(1, -5)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 34), (12, -48), (18, 21), (20, -38), (28, -30), (30, 24), (42, -20), (44, 50), (45, -4), (50, 46), (52, -14), (66, -35), (75, -10), (78, 8), (98, 12), (99, 10), (110, -18), (130, 6), (154, -8), (182, 8), (195, -5), (231, 4), (242, -8)] := by
  change add (mul [(1, -5)] (minor tbl 0x4215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x3215310, [(1, 2)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 30), (12, -40), (18, 17), (20, -44), (28, -30), (30, 16), (42, -20), (44, 50), (45, -2), (50, 50), (52, -14), (66, -35), (70, 8), (75, -10), (78, 8), (98, 12), (99, 10), (110, -18), (130, 6), (154, -8), (175, -2), (182, 8), (195, -5), (231, 4), (242, -8)] := by
  change add (mul [(1, 2)] (minor tbl 0x3215310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x4314310, [(1, -4)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 38), (12, -40), (18, 17), (20, -60), (28, -30), (30, 16), (42, -20), (44, 34), (45, -2), (50, 58), (52, -14), (66, -35), (70, 8), (75, -10), (78, 8), (98, 12), (99, 10), (110, -26), (130, 6), (154, -8), (175, -2), (182, 8), (195, -5), (231, 4)] := by
  change add (mul [(1, -4)] (minor tbl 0x4314310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x7214310, [(1, -2)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 42), (12, -48), (18, 21), (20, -60), (28, -24), (30, 24), (42, -20), (44, 34), (45, -4), (50, 54), (52, -18), (66, -35), (75, -10), (78, 6), (98, 12), (99, 10), (110, -26), (130, 10), (154, -8), (182, 8), (195, -5), (231, 4)] := by
  change add (mul [(1, -2)] (minor tbl 0x7214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4214310, [(1, -8)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 82), (12, -64), (18, 21), (20, -92), (28, -24), (30, 40), (42, -20), (44, 18), (45, -4), (50, 46), (52, -18), (66, -43), (75, -10), (78, 6), (98, 12), (99, 10), (110, -10), (130, 10), (154, -8), (182, 8), (195, -5), (231, 4)] := by
  change add (mul [(1, -8)] (minor tbl 0x4214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x5216210, [(1, 4)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 82), (12, -56), (18, 13), (20, -92), (28, -24), (30, 24), (42, -12), (44, 10), (50, 46), (52, -10), (66, -35), (75, -10), (78, 10), (98, 12), (99, 10), (110, -10), (130, 10), (195, -5)] := by
  change add (mul [(1, 4)] (minor tbl 0x5216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x3216210, [(1, -5)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 82), (12, -46), (18, 18), (20, -92), (28, -24), (30, 14), (42, -12), (50, 46), (66, -40), (75, -10), (98, 12), (99, 10)] := by
  change add (mul [(1, -5)] (minor tbl 0x3216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, 6)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 70), (12, -22), (18, 6), (20, -92), (30, 14), (50, 46), (66, -40), (75, -10), (99, 10)] := by
  change add (mul [(1, 6)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, -10)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 50), (12, -52), (18, 26), (20, -52), (30, -26), (50, 26)] := by
  change add (mul [(1, -10)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 13)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 24)] := by
  change add (mul [(1, 13)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x991d68305683802200000, scale := 24,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 8 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 24) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 8 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Pair1And0Rank4

#print axioms Pair1And0Rank4.all_checked
#print axioms Pair1And0Rank4.no_realization

namespace Pair1And0Rank5

private abbrev tbl := table 8 7 0xb91d68305683802200000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x3216210 = [(12, -2), (18, -1), (30, 2), (44, 2), (52, -2), (66, 1), (78, 2), (110, -2), (130, 2), (195, -1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x6217210 = [(12, 2), (18, -2), (42, 2), (44, 2), (52, -2), (66, 1), (78, -2), (117, 1), (154, -2), (182, 2), (273, -1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x6216310 = [(12, 2), (30, -2), (44, -2), (52, -2), (66, 1), (110, 2), (130, 2), (242, -1), (286, 2), (715, -1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x6217310 = [(8, -2), (12, 2), (20, 2), (30, -2), (42, 1), (52, 2), (78, -2), (110, 1), (130, -2), (154, -1), (195, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x7217310 = [(20, 2), (28, -2), (30, -2), (42, 2), (52, -2), (70, 1), (78, 2), (98, -1), (182, 2), (273, -1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x6317310 = [(20, 2), (28, 2), (50, -2), (52, -2), (70, 1), (110, 2), (130, -2), (154, -2), (286, 2), (325, 1), (715, -1)] := by decide +kernel

private def tail_14 : List WeightedMinor := []
private theorem value_14 : sumTerms tbl tail_14 = [] := rfl
private def tail_13 : List WeightedMinor := (0x6317310, [(1, 2)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(20, 4), (28, 4), (50, -4), (52, -4), (70, 2), (110, 4), (130, -4), (154, -4), (286, 4), (325, 2), (715, -2)] := by
  change add (mul [(1, 2)] (minor tbl 0x6317310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x7217310, [(1, -2)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(28, 8), (30, 4), (42, -4), (50, -4), (78, -4), (98, 2), (110, 4), (130, -4), (154, -4), (182, -4), (273, 2), (286, 4), (325, 2), (715, -2)] := by
  change add (mul [(1, -2)] (minor tbl 0x7217310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x6217310, [(1, -2)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 4), (12, -4), (20, -4), (28, 8), (30, 8), (42, -6), (50, -4), (52, -4), (98, 2), (110, 2), (154, -2), (182, -4), (195, -2), (273, 2), (286, 4), (325, 2), (715, -2)] := by
  change add (mul [(1, -2)] (minor tbl 0x6217310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x6216310, [(1, -2)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 4), (12, -8), (20, -4), (28, 8), (30, 12), (42, -6), (44, 4), (50, -4), (66, -2), (98, 2), (110, -2), (130, -4), (154, -2), (182, -4), (195, -2), (242, 2), (273, 2), (325, 2)] := by
  change add (mul [(1, -2)] (minor tbl 0x6216310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4315310, [(1, -2)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 8), (12, -12), (20, -12), (28, 8), (30, 10), (42, -6), (66, 2), (98, 2), (110, -4), (130, 4), (154, -2), (182, -4), (195, -2), (242, 2), (273, 2)] := by
  change add (mul [(1, -2)] (minor tbl 0x4315310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x5215310, [(1, -1)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 13), (12, -16), (18, -1), (20, -14), (28, 6), (30, 12), (42, -4), (66, 2), (70, -1), (98, 2), (110, -4), (130, 4), (154, -2), (182, -4), (195, -2), (242, 2), (273, 2)] := by
  change add (mul [(1, -1)] (minor tbl 0x5215310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x4215310, [(1, -3)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 28), (12, -22), (18, -1), (20, -20), (30, 18), (42, -4), (44, -6), (52, -6), (66, -1), (70, -4), (78, 6), (98, 2), (110, -4), (130, 10), (154, 4), (182, -4), (195, -5), (242, 2), (273, 2)] := by
  change add (mul [(1, -3)] (minor tbl 0x4215310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x4314310, [(1, 1)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 26), (12, -22), (18, -1), (20, -16), (30, 18), (42, -4), (44, -2), (50, -2), (52, -6), (66, -1), (70, -4), (78, 6), (98, 2), (110, -2), (130, 10), (154, 4), (182, -4), (195, -5), (273, 2)] := by
  change add (mul [(1, 1)] (minor tbl 0x4314310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4214310, [(1, 4)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 6), (12, -14), (18, -1), (30, 10), (42, -4), (44, 6), (50, 2), (52, -6), (66, 3), (70, -4), (78, 6), (98, 2), (110, -10), (130, 10), (154, 4), (182, -4), (195, -5), (273, 2)] := by
  change add (mul [(1, 4)] (minor tbl 0x4214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x6217210, [(1, 2)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 6), (12, -10), (18, -5), (30, 10), (44, 10), (50, 2), (52, -10), (66, 5), (70, -4), (78, 2), (98, 2), (110, -10), (117, 2), (130, 10), (195, -5)] := by
  change add (mul [(1, 2)] (minor tbl 0x6217210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x3216210, [(1, -5)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 6), (50, 2), (70, -4), (78, -8), (98, 2), (117, 2)] := by
  change add (mul [(1, -5)] (minor tbl 0x3216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, 1)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 4), (12, 4), (18, -2), (28, 4), (42, 2), (50, 2), (70, -4), (78, -8), (117, 2)] := by
  change add (mul [(1, 1)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x4215210, [(1, -2)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 8), (12, -4), (18, 2), (20, -4), (30, -2), (50, 2)] := by
  change add (mul [(1, -2)] (minor tbl 0x4215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 1)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 6)] := by
  change add (mul [(1, 1)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0xb91d68305683802200000, scale := 6,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 8 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 6) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 8 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Pair1And0Rank5

#print axioms Pair1And0Rank5.all_checked
#print axioms Pair1And0Rank5.no_realization

namespace Pair1And0Rank6

private abbrev tbl := table 8 7 0xd91d68305683802200000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(8, 2), (12, 3), (18, -2), (20, -4), (30, 4), (50, 2), (66, -4), (75, -1), (99, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x3216210 = [(12, -2), (18, -1), (30, 2), (44, 2), (52, -2), (66, 1), (78, 2), (110, -2), (130, 2), (195, -1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x5216210 = [(12, 2), (18, -2), (30, -4), (42, 2), (44, -2), (45, 1), (52, 2), (66, 2), (78, 1), (154, 2), (182, -2), (231, -1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x7214310 = [(8, -2), (12, 4), (18, -2), (28, -3), (30, -4), (45, 1), (50, 2), (52, 2), (70, 4), (78, 1), (130, -2), (175, -1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_8 : minor tbl 0x3215310 = [(8, -2), (12, 4), (18, -2), (20, -3), (30, -4), (45, 1), (50, 2), (70, 4), (175, -1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x6215310 = [(12, 3), (20, 2), (28, -2), (30, -4), (44, -3), (50, -2), (70, 2), (75, 1), (110, 2), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x5216310 = [(8, -2), (18, 2), (20, 4), (30, -4), (44, -3), (50, -2), (52, 2), (66, 4), (75, 1), (78, -2), (99, -1), (130, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4316310 = [(8, 2), (20, 3), (44, -4), (50, -2), (110, 4), (170, -4), (242, 2), (425, 1), (605, -1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4217310 = [(12, 2), (18, -2), (20, 3), (28, -3), (30, -4), (42, 2), (44, -2), (45, 1), (66, 2), (154, 2), (231, -1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x4317310 = [(20, 2), (28, -2), (30, -4), (50, -2), (52, 2), (70, 2), (75, 1), (110, 2), (130, 1), (154, 2), (286, -2), (385, -1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x5317310 = [(20, 2), (28, -2), (30, 2), (42, 2), (50, -2), (52, 2), (70, 2), (78, -2), (105, -1), (130, 1), (170, -4), (425, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x6215410 = [(20, -4), (28, 2), (30, -1), (50, 2), (68, 2), (102, 1), (110, -1), (154, 1), (238, -2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x7215410 = [(12, 2), (18, 1), (20, -2), (28, 2), (42, -2), (68, -2), (70, -1), (98, 1), (102, -1), (170, 2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x6315410 = [(12, 2), (20, -2), (44, -2), (50, -1), (66, 1), (68, 2), (102, -2), (110, 2), (170, 1), (242, -1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x4216410 = [(8, 2), (12, -2), (20, -2), (44, -2), (52, 3), (66, 2), (68, -2), (102, -1), (110, -1), (170, 2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x6216410 = [(12, -2), (44, 2), (52, 2), (66, 2), (102, 2), (110, -4), (242, -2), (286, 1), (374, 2), (442, -2), (561, -1), (605, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x7216410 = [(12, -2), (18, 2), (28, 2), (52, 2), (66, 4), (68, -2), (70, -2), (78, -2), (99, -1), (102, -1), (110, -2), (154, -2), (170, 2), (182, 1), (385, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x4316410 = [(8, 5), (20, -2), (44, -4), (68, -2), (110, 2), (170, -1), (242, -1), (374, 2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x7316410 = [(8, 2), (12, -2), (20, -2), (28, 3), (30, 2), (66, 2), (68, -2), (110, 2), (154, -4), (165, -1), (170, -1), (242, -2), (374, 2), (847, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x4317410 = [(8, 2), (12, -2), (20, -2), (28, -2), (30, -1), (44, -2), (52, 3), (66, 2), (70, 2), (154, -1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x7317410 = [(20, -2), (28, 2), (30, 2), (42, 2), (52, 2), (70, 2), (78, -2), (98, -2), (105, -1), (154, -4), (182, 1), (539, 1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x5417410 = [(12, 3), (52, 2), (68, -3), (78, -2), (182, 1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x6417410 = [(8, -2), (12, 2), (28, 2), (44, 2), (66, 1), (68, -1), (102, -2), (154, -2), (238, 1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x6216510 = [(12, -2), (30, 2), (44, 2), (52, 2), (66, 2), (110, 2), (130, -2), (154, -4), (165, -1), (242, -2), (286, 1), (847, 1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x7216510 = [(12, -2), (28, 2), (52, 2), (66, 2), (68, -2), (98, -2), (102, 1), (154, -4), (182, 1), (238, 2), (374, 2), (442, -2), (539, 1), (561, -1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x5416510 = [(20, -3), (52, -2), (68, 3), (130, 2), (286, -1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x5317510 = [(8, 2), (12, -2), (20, -2), (28, -2), (42, -1), (52, 3), (68, -2), (70, 2), (102, 2), (170, -1)] := by decide +kernel

private def tail_33 : List WeightedMinor := []
private theorem value_33 : sumTerms tbl tail_33 = [] := rfl
private def tail_32 : List WeightedMinor := (0x5317510, [(1, -36)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, -72), (12, 72), (20, 72), (28, 72), (42, 36), (52, -108), (68, 72), (70, -72), (102, -72), (170, 36)] := by
  change add (mul [(1, -36)] (minor tbl 0x5317510)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x5416510, [(1, 25)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -72), (12, 72), (20, -3), (28, 72), (42, 36), (52, -158), (68, 147), (70, -72), (102, -72), (130, 50), (170, 36), (286, -25)] := by
  change add (mul [(1, 25)] (minor tbl 0x5416510)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x7216510, [(1, 15)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, -72), (12, 42), (20, -3), (28, 102), (42, 36), (52, -128), (66, 30), (68, 117), (70, -72), (98, -30), (102, -57), (130, 50), (154, -60), (170, 36), (182, 15), (238, 30), (286, -25), (374, 30), (442, -30), (539, 15), (561, -15)] := by
  change add (mul [(1, 15)] (minor tbl 0x7216510)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x6216510, [(1, 24)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -72), (12, -6), (20, -3), (28, 102), (30, 48), (42, 36), (44, 48), (52, -80), (66, 78), (68, 117), (70, -72), (98, -30), (102, -57), (110, 48), (130, 2), (154, -156), (165, -24), (170, 36), (182, 15), (238, 30), (242, -48), (286, -1), (374, 30), (442, -30), (539, 15), (561, -15), (847, 24)] := by
  change add (mul [(1, 24)] (minor tbl 0x6216510)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x6417410, [(1, 8)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -88), (12, 10), (20, -3), (28, 118), (30, 48), (42, 36), (44, 64), (52, -80), (66, 86), (68, 109), (70, -72), (98, -30), (102, -73), (110, 48), (130, 2), (154, -172), (165, -24), (170, 36), (182, 15), (238, 38), (242, -48), (286, -1), (374, 30), (442, -30), (539, 15), (561, -15), (847, 24)] := by
  change add (mul [(1, 8)] (minor tbl 0x6417410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x5417410, [(1, 17)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -88), (12, 61), (20, -3), (28, 118), (30, 48), (42, 36), (44, 64), (52, -46), (66, 86), (68, 58), (70, -72), (78, -34), (98, -30), (102, -73), (110, 48), (130, 2), (154, -172), (165, -24), (170, 36), (182, 32), (238, 38), (242, -48), (286, -1), (374, 30), (442, -30), (539, 15), (561, -15), (847, 24)] := by
  change add (mul [(1, 17)] (minor tbl 0x5417410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x7317410, [(1, -15)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -88), (12, 61), (20, 27), (28, 88), (30, 18), (42, 6), (44, 64), (52, -76), (66, 86), (68, 58), (70, -102), (78, -4), (102, -73), (105, 15), (110, 48), (130, 2), (154, -112), (165, -24), (170, 36), (182, 17), (238, 38), (242, -48), (286, -1), (374, 30), (442, -30), (561, -15), (847, 24)] := by
  change add (mul [(1, -15)] (minor tbl 0x7317410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x4317410, [(1, 11)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, -66), (12, 39), (20, 5), (28, 66), (30, 7), (42, 6), (44, 42), (52, -43), (66, 108), (68, 58), (70, -80), (78, -4), (102, -73), (105, 15), (110, 48), (130, 2), (154, -123), (165, -24), (170, 36), (182, 17), (238, 38), (242, -48), (286, -1), (374, 30), (442, -30), (561, -15), (847, 24)] := by
  change add (mul [(1, 11)] (minor tbl 0x4317410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x7316410, [(1, -24)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, -114), (12, 87), (20, 53), (28, -6), (30, -41), (42, 6), (44, 42), (52, -43), (66, 60), (68, 106), (70, -80), (78, -4), (102, -73), (105, 15), (130, 2), (154, -27), (170, 60), (182, 17), (238, 38), (286, -1), (374, -18), (442, -30), (561, -15)] := by
  change add (mul [(1, -24)] (minor tbl 0x7316410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x4316410, [(1, 24)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 6), (12, 87), (20, 5), (28, -6), (30, -41), (42, 6), (44, -54), (52, -43), (66, 60), (68, 58), (70, -80), (78, -4), (102, -73), (105, 15), (110, 48), (130, 2), (154, -27), (170, 36), (182, 17), (238, 38), (242, -24), (286, -1), (374, 30), (442, -30), (561, -15)] := by
  change add (mul [(1, 24)] (minor tbl 0x4316410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x7216410, [(1, 3)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 6), (12, 81), (18, 6), (20, 5), (30, -41), (42, 6), (44, -54), (52, -37), (66, 72), (68, 52), (70, -86), (78, -10), (99, -3), (102, -76), (105, 15), (110, 42), (130, 2), (154, -33), (170, 42), (182, 20), (238, 38), (242, -24), (286, -1), (374, 30), (385, 3), (442, -30), (561, -15)] := by
  change add (mul [(1, 3)] (minor tbl 0x7216410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x6216410, [(1, -15)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 6), (12, 111), (18, 6), (20, 5), (30, -41), (42, 6), (44, -84), (52, -67), (66, 42), (68, 52), (70, -86), (78, -10), (99, -3), (102, -106), (105, 15), (110, 102), (130, 2), (154, -33), (170, 42), (182, 20), (238, 38), (242, 6), (286, -16), (385, 3), (605, -15)] := by
  change add (mul [(1, -15)] (minor tbl 0x6216410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x4216410, [(1, 25)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 56), (12, 61), (18, 6), (20, -45), (30, -41), (42, 6), (44, -134), (52, 8), (66, 92), (68, 2), (70, -86), (78, -10), (99, -3), (102, -131), (105, 15), (110, 77), (130, 2), (154, -33), (170, 92), (182, 20), (238, 38), (242, 6), (286, -16), (385, 3), (605, -15)] := by
  change add (mul [(1, 25)] (minor tbl 0x4216410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x6315410, [(1, -44)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 56), (12, -27), (18, 6), (20, 43), (30, -41), (42, 6), (44, -46), (50, 44), (52, 8), (66, 48), (68, -86), (70, -86), (78, -10), (99, -3), (102, -43), (105, 15), (110, -11), (130, 2), (154, -33), (170, 48), (182, 20), (238, 38), (242, 50), (286, -16), (385, 3), (605, -15)] := by
  change add (mul [(1, -44)] (minor tbl 0x6315410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x7215410, [(1, -24)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 56), (12, -75), (18, -18), (20, 91), (28, -48), (30, -41), (42, 54), (44, -46), (50, 44), (52, 8), (66, 48), (68, -38), (70, -62), (78, -10), (98, -24), (99, -3), (102, -19), (105, 15), (110, -11), (130, 2), (154, -33), (182, 20), (238, 38), (242, 50), (286, -16), (385, 3), (605, -15)] := by
  change add (mul [(1, -24)] (minor tbl 0x7215410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x6215410, [(1, 19)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 56), (12, -75), (18, -18), (20, 15), (28, -10), (30, -60), (42, 54), (44, -46), (50, 82), (52, 8), (66, 48), (70, -62), (78, -10), (98, -24), (99, -3), (105, 15), (110, -30), (130, 2), (154, -14), (182, 20), (242, 50), (286, -16), (385, 3), (605, -15)] := by
  change add (mul [(1, 19)] (minor tbl 0x6215410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x5317310, [(1, 15)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 56), (12, -75), (18, -18), (20, 45), (28, -40), (30, -30), (42, 84), (44, -46), (50, 52), (52, 38), (66, 48), (70, -32), (78, -40), (98, -24), (99, -3), (110, -30), (130, 17), (154, -14), (170, -60), (182, 20), (242, 50), (286, -16), (385, 3), (425, 15), (605, -15)] := by
  change add (mul [(1, 15)] (minor tbl 0x5317310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x4317310, [(1, -8)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 56), (12, -75), (18, -18), (20, 29), (28, -24), (30, 2), (42, 84), (44, -46), (50, 68), (52, 22), (66, 48), (70, -48), (75, -8), (78, -40), (98, -24), (99, -3), (110, -46), (130, 9), (154, -30), (170, -60), (182, 20), (242, 50), (385, 11), (425, 15), (605, -15)] := by
  change add (mul [(1, -8)] (minor tbl 0x4317310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4217310, [(1, -10)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 56), (12, -95), (18, 2), (20, -1), (28, 6), (30, 42), (42, 64), (44, -26), (45, -10), (50, 68), (52, 22), (66, 28), (70, -48), (75, -8), (78, -40), (98, -24), (99, -3), (110, -46), (130, 9), (154, -50), (170, -60), (182, 20), (231, 10), (242, 50), (385, 11), (425, 15), (605, -15)] := by
  change add (mul [(1, -10)] (minor tbl 0x4217310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4316310, [(1, -15)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 26), (12, -95), (18, 2), (20, -46), (28, 6), (30, 42), (42, 64), (44, 34), (45, -10), (50, 98), (52, 22), (66, 28), (70, -48), (75, -8), (78, -40), (98, -24), (99, -3), (110, -106), (130, 9), (154, -50), (182, 20), (231, 10), (242, 20), (385, 11)] := by
  change add (mul [(1, -15)] (minor tbl 0x4316310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x5216310, [(1, -17)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 60), (12, -95), (18, -32), (20, -114), (28, 6), (30, 110), (42, 64), (44, 85), (45, -10), (50, 132), (52, -12), (66, -40), (70, -48), (75, -25), (78, -6), (98, -24), (99, 14), (110, -106), (130, -8), (154, -50), (182, 20), (231, 10), (242, 20), (385, 11)] := by
  change add (mul [(1, -17)] (minor tbl 0x5216310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x6215310, [(1, 11)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 60), (12, -62), (18, -32), (20, -92), (28, -16), (30, 66), (42, 64), (44, 52), (45, -10), (50, 110), (52, -12), (66, -40), (70, -26), (75, -14), (78, -6), (98, -24), (99, 14), (110, -84), (130, -8), (154, -28), (182, 20), (231, 10), (242, 20)] := by
  change add (mul [(1, 11)] (minor tbl 0x6215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x5215310, [(1, 30)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, -90), (12, 58), (18, -2), (20, -32), (28, 44), (30, 6), (42, 4), (44, 52), (45, -10), (50, 110), (52, -12), (66, -40), (70, 4), (75, -14), (78, -6), (98, -24), (99, 14), (110, -84), (130, -8), (154, -28), (182, 20), (231, 10), (242, 20)] := by
  change add (mul [(1, 30)] (minor tbl 0x5215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4215310, [(1, -4)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, -70), (12, 50), (18, -2), (20, -40), (28, 36), (30, 14), (42, 4), (44, 44), (45, -10), (50, 110), (52, -20), (66, -44), (75, -14), (78, 2), (98, -24), (99, 14), (110, -84), (154, -20), (182, 20), (195, -4), (231, 10), (242, 20)] := by
  change add (mul [(1, -4)] (minor tbl 0x4215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x3215310, [(1, 4)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, -78), (12, 66), (18, -10), (20, -52), (28, 36), (30, -2), (42, 4), (44, 44), (45, -6), (50, 118), (52, -20), (66, -44), (70, 16), (75, -14), (78, 2), (98, -24), (99, 14), (110, -84), (154, -20), (175, -4), (182, 20), (195, -4), (231, 10), (242, 20)] := by
  change add (mul [(1, 4)] (minor tbl 0x3215310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x4314310, [(1, 10)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, -98), (12, 66), (18, -10), (20, -12), (28, 36), (30, -2), (42, 4), (44, 84), (45, -6), (50, 98), (52, -20), (66, -44), (70, 16), (75, -14), (78, 2), (98, -24), (99, 14), (110, -64), (154, -20), (175, -4), (182, 20), (195, -4), (231, 10)] := by
  change add (mul [(1, 10)] (minor tbl 0x4314310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x7214310, [(1, -4)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, -90), (12, 50), (18, -2), (20, -12), (28, 48), (30, 14), (42, 4), (44, 84), (45, -10), (50, 90), (52, -28), (66, -44), (75, -14), (78, -2), (98, -24), (99, 14), (110, -64), (130, 8), (154, -20), (182, 20), (195, -4), (231, 10)] := by
  change add (mul [(1, -4)] (minor tbl 0x7214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4214310, [(1, -28)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 50), (12, -6), (18, -2), (20, -124), (28, 48), (30, 70), (42, 4), (44, 28), (45, -10), (50, 62), (52, -28), (66, -72), (75, -14), (78, -2), (98, -24), (99, 14), (110, -8), (130, 8), (154, -20), (182, 20), (195, -4), (231, 10)] := by
  change add (mul [(1, -28)] (minor tbl 0x4214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x5216210, [(1, 10)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 50), (12, 14), (18, -22), (20, -124), (28, 48), (30, 30), (42, 24), (44, 8), (50, 62), (52, -8), (66, -52), (75, -14), (78, 8), (98, -24), (99, 14), (110, -8), (130, 8), (195, -4)] := by
  change add (mul [(1, 10)] (minor tbl 0x5216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x3216210, [(1, -4)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 50), (12, 22), (18, -18), (20, -124), (28, 48), (30, 22), (42, 24), (50, 62), (66, -56), (75, -14), (98, -24), (99, 14)] := by
  change add (mul [(1, -4)] (minor tbl 0x3216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, -12)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 74), (12, -26), (18, 6), (20, -124), (30, 22), (50, 62), (66, -56), (75, -14), (99, 14)] := by
  change add (mul [(1, -12)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, -14)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 46), (12, -68), (18, 34), (20, -68), (30, -34), (50, 34)] := by
  change add (mul [(1, -14)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 17)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 12)] := by
  change add (mul [(1, 17)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0xd91d68305683802200000, scale := 12,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 8 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 12) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 8 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Pair1And0Rank6

#print axioms Pair1And0Rank6.all_checked
#print axioms Pair1And0Rank6.no_realization

namespace Pair2And0Rank4

private abbrev tbl := table 8 7 0x9b116a306683402208000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(8, 2), (12, 3), (18, -2), (20, -4), (30, 4), (50, 2), (66, -4), (75, -1), (99, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x3216210 = [(12, 1), (20, 2), (27, -1), (30, -2), (45, 2), (50, -2), (68, -2), (102, 2), (170, 2), (255, -1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x4216210 = [(12, -3), (18, 1), (20, -2), (27, -1), (30, 3), (45, 1), (50, 2), (68, 2), (75, -1), (102, 1), (170, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x3214310 = [(8, -2), (12, 2), (20, -3), (30, -2), (44, 2), (50, 6), (66, -2), (110, -2), (125, -1), (165, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x6214310 = [(8, 1), (12, -2), (18, 1), (20, -3), (30, 1), (45, -1), (50, 3), (75, 1), (125, -1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x7214310 = [(8, -2), (12, 4), (18, -2), (28, -3), (30, -4), (45, 1), (50, 2), (52, 2), (70, 4), (78, 1), (130, -2), (175, -1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_11 : minor tbl 0x3215310 = [(8, -2), (12, 4), (18, -2), (20, -3), (30, -4), (45, 1), (50, 2), (70, 4), (175, -1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x3216310 = [(20, -1), (30, -2), (45, -1), (50, -2), (75, 2), (170, 4), (425, -1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x4216310 = [(8, 1), (12, -3), (20, -4), (30, 3), (45, -1), (66, 1), (68, 2), (99, 1), (110, 2), (165, -1), (170, 1), (374, -2)] := by decide +kernel
private theorem minor_17 : minor tbl 0x5216310 = [(8, -1), (12, -1), (18, 1), (20, -2), (27, 1), (30, 4), (45, -2), (68, 4), (102, -4), (170, -1), (255, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x6216310 = [(8, 1), (12, -3), (18, 3), (20, -3), (27, -1), (30, 2), (45, -1), (50, 2), (170, 1), (255, 1), (425, -1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x4316310 = [(20, -3), (30, 1), (50, 3), (75, -1), (110, 1), (165, 1), (275, -1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x4217310 = [(12, 2), (18, -2), (20, 3), (28, -3), (30, -4), (42, 2), (44, -2), (45, 1), (66, 2), (154, 2), (231, -1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x5217310 = [(12, -2), (18, 2), (20, 3), (28, -3), (30, -2), (42, 4), (63, -1), (68, 2), (102, -2), (170, -2), (255, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x6217310 = [(20, -1), (28, -1), (30, 2), (44, 2), (45, -1), (50, 1), (63, 1), (66, -2), (70, 1), (105, -1), (110, -2), (165, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x4317310 = [(20, 2), (28, -2), (30, -4), (50, -2), (52, 2), (70, 2), (75, 1), (110, 2), (130, 1), (154, 2), (286, -2), (385, -1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5317310 = [(20, 2), (28, -2), (30, 2), (42, 2), (50, -2), (52, 2), (70, 2), (78, -2), (105, -1), (130, 1), (170, -4), (425, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x6317310 = [(50, 3), (70, 1), (75, -1), (105, 1), (110, -4), (130, 1), (175, -1), (195, 1), (275, 1), (325, -1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_27 : minor tbl 0x6215410 = [(8, 2), (12, 1), (20, -1), (28, -1), (30, -1), (42, 1), (50, -1), (68, -2), (70, 1), (102, -1), (170, 2)] := by decide +kernel
private theorem minor_28 : minor tbl 0x7215410 = [(12, 2), (18, 1), (20, -2), (28, 2), (42, -2), (68, -2), (70, -1), (98, 1), (102, -1), (170, 2)] := by decide +kernel
private theorem minor_29 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x6315410 = [(8, 2), (12, -1), (18, 1), (20, 1), (30, 1), (44, -1), (66, -1), (68, -2), (110, -1), (170, -1), (374, 2)] := by decide +kernel
private theorem minor_32 : minor tbl 0x7315410 = [(12, 4), (18, -2), (30, 1), (42, 1), (44, -2), (68, -2), (154, -1), (170, -1), (374, 2)] := by decide +kernel
private theorem minor_33 : minor tbl 0x4216410 = [(8, -1), (12, -1), (18, -1), (20, -1), (30, 1), (50, -1), (68, 3)] := by decide +kernel
private theorem minor_34 : minor tbl 0x7316410 = [(20, 1), (28, 1), (42, 1), (44, -2), (45, 1), (50, 2), (70, -1), (75, -1), (110, -3), (154, -1), (231, -1), (242, 2), (385, 1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x6217410 = [(8, -1), (12, 2), (18, -1), (20, 3), (28, 2), (44, -2), (50, -2), (63, 1), (66, -1), (70, -3), (105, -1), (110, 2), (175, 1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x5417410 = [(12, 3), (52, 2), (68, -3), (78, -2), (182, 1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x6417410 = [(8, 1), (12, -2), (18, 1), (20, 2), (28, 2), (30, 1), (42, 1), (44, -3), (70, -2)] := by decide +kernel

private def tail_38 : List WeightedMinor := []
private theorem value_38 : sumTerms tbl tail_38 = [] := rfl
private def tail_37 : List WeightedMinor := (0x6417410, [(1, -38)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, -38), (12, 76), (18, -38), (20, -76), (28, -76), (30, -38), (42, -38), (44, 114), (70, 76)] := by
  change add (mul [(1, -38)] (minor tbl 0x6417410)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x5417410, [(1, -16)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, -38), (12, 28), (18, -38), (20, -76), (28, -76), (30, -38), (42, -38), (44, 114), (52, -32), (68, 48), (70, 76), (78, 32), (182, -16)] := by
  change add (mul [(1, -16)] (minor tbl 0x5417410)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x6217410, [(1, 30)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, -68), (12, 88), (18, -68), (20, 14), (28, -16), (30, -38), (42, -38), (44, 54), (50, -60), (52, -32), (63, 30), (66, -30), (68, 48), (70, -14), (78, 32), (105, -30), (110, 60), (175, 30), (182, -16)] := by
  change add (mul [(1, 30)] (minor tbl 0x6217410)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x7316410, [(1, -12)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, -68), (12, 88), (18, -68), (20, 2), (28, -28), (30, -38), (42, -50), (44, 78), (45, -12), (50, -84), (52, -32), (63, 30), (66, -30), (68, 48), (70, -2), (75, 12), (78, 32), (105, -30), (110, 96), (154, 12), (175, 30), (182, -16), (231, 12), (242, -24), (385, -12)] := by
  change add (mul [(1, -12)] (minor tbl 0x7316410)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x4216410, [(1, -16)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, -52), (12, 104), (18, -52), (20, 18), (28, -28), (30, -54), (42, -50), (44, 78), (45, -12), (50, -68), (52, -32), (63, 30), (66, -30), (70, -2), (75, 12), (78, 32), (105, -30), (110, 96), (154, 12), (175, 30), (182, -16), (231, 12), (242, -24), (385, -12)] := by
  change add (mul [(1, -16)] (minor tbl 0x4216410)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x7315410, [(1, -18)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, -52), (12, 32), (18, -16), (20, 18), (28, -28), (30, -72), (42, -68), (44, 114), (45, -12), (50, -68), (52, -32), (63, 30), (66, -30), (68, 36), (70, -2), (75, 12), (78, 32), (105, -30), (110, 96), (154, 30), (170, 18), (175, 30), (182, -16), (231, 12), (242, -24), (374, -36), (385, -12)] := by
  change add (mul [(1, -18)] (minor tbl 0x7315410)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x6315410, [(1, 14)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -24), (12, 18), (18, -2), (20, 32), (28, -28), (30, -58), (42, -68), (44, 100), (45, -12), (50, -68), (52, -32), (63, 30), (66, -44), (68, 8), (70, -2), (75, 12), (78, 32), (105, -30), (110, 82), (154, 30), (170, 4), (175, 30), (182, -16), (231, 12), (242, -24), (374, -8), (385, -12)] := by
  change add (mul [(1, 14)] (minor tbl 0x6315410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5315410, [(1, 40)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, -24), (12, 138), (18, -2), (20, 32), (28, -28), (30, -58), (42, -68), (44, -20), (45, -12), (50, -68), (52, 48), (63, 30), (66, -44), (68, 8), (70, -2), (75, 12), (78, -48), (105, -30), (110, 82), (130, 40), (154, 30), (170, 4), (175, 30), (182, -16), (231, 12), (242, -24), (374, -8), (385, -12)] := by
  change add (mul [(1, 40)] (minor tbl 0x5315410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x4315410, [(1, -12)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -24), (12, 102), (18, -2), (20, 32), (28, -28), (30, -58), (42, -68), (44, 16), (45, -12), (50, -68), (52, 72), (63, 30), (66, -44), (68, 8), (70, -2), (75, 12), (78, -48), (105, -30), (110, 82), (130, 52), (154, 30), (170, 4), (175, 30), (182, -16), (231, 12), (242, -24), (286, -24), (374, -8), (385, -12)] := by
  change add (mul [(1, -12)] (minor tbl 0x4315410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x7215410, [(1, 24)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -24), (12, 150), (18, 22), (20, -16), (28, 20), (30, -58), (42, -116), (44, 16), (45, -12), (50, -68), (52, 72), (63, 30), (66, -44), (68, -40), (70, -26), (75, 12), (78, -48), (98, 24), (102, -24), (105, -30), (110, 82), (130, 52), (154, 30), (170, 52), (175, 30), (182, -16), (231, 12), (242, -24), (286, -24), (374, -8), (385, -12)] := by
  change add (mul [(1, 24)] (minor tbl 0x7215410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x6215410, [(1, -14)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -52), (12, 136), (18, 22), (20, -2), (28, 34), (30, -44), (42, -130), (44, 16), (45, -12), (50, -54), (52, 72), (63, 30), (66, -44), (68, -12), (70, -40), (75, 12), (78, -48), (98, 24), (102, -10), (105, -30), (110, 82), (130, 52), (154, 30), (170, 24), (175, 30), (182, -16), (231, 12), (242, -24), (286, -24), (374, -8), (385, -12)] := by
  change add (mul [(1, -14)] (minor tbl 0x6215410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x5215410, [(1, -8)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -52), (12, 136), (18, 22), (20, 22), (28, 10), (30, -44), (42, -130), (44, 16), (45, -12), (50, -54), (52, 56), (63, 30), (66, -44), (68, -12), (70, -40), (75, 12), (78, -56), (98, 24), (102, -10), (105, -30), (110, 82), (130, 52), (154, 30), (170, 24), (175, 30), (231, 12), (242, -24), (286, -24), (374, -8), (385, -12)] := by
  change add (mul [(1, -8)] (minor tbl 0x5215410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x6317310, [(1, 30)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, -52), (12, 136), (18, 22), (20, 22), (28, 10), (30, -44), (42, -130), (44, 16), (45, -12), (50, 36), (52, 56), (63, 30), (66, -44), (68, -12), (70, -10), (75, -18), (78, -56), (98, 24), (102, -10), (110, -38), (130, 82), (154, 30), (170, 24), (195, 30), (231, 12), (242, -24), (275, 30), (286, -24), (325, -30), (374, -8), (385, -12)] := by
  change add (mul [(1, 30)] (minor tbl 0x6317310)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5317310, [(1, 6)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, -52), (12, 136), (18, 22), (20, 34), (28, -2), (30, -32), (42, -118), (44, 16), (45, -12), (50, 24), (52, 68), (63, 30), (66, -44), (68, -12), (70, 2), (75, -18), (78, -68), (98, 24), (102, -10), (105, -6), (110, -38), (130, 88), (154, 30), (195, 30), (231, 12), (242, -24), (275, 30), (286, -24), (325, -30), (374, -8), (385, -12), (425, 6)] := by
  change add (mul [(1, 6)] (minor tbl 0x5317310)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x4317310, [(1, -12)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, -52), (12, 136), (18, 22), (20, 10), (28, 22), (30, 16), (42, -118), (44, 16), (45, -12), (50, 48), (52, 44), (63, 30), (66, -44), (68, -12), (70, -22), (75, -30), (78, -68), (98, 24), (102, -10), (105, -6), (110, -62), (130, 76), (154, 6), (195, 30), (231, 12), (242, -24), (275, 30), (325, -30), (374, -8), (425, 6)] := by
  change add (mul [(1, -12)] (minor tbl 0x4317310)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x6217310, [(1, -6)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, -52), (12, 136), (18, 22), (20, 16), (28, 28), (30, 4), (42, -118), (44, 4), (45, -6), (50, 42), (52, 44), (63, 24), (66, -32), (68, -12), (70, -28), (75, -30), (78, -68), (98, 24), (102, -10), (110, -50), (130, 76), (154, 6), (165, -6), (195, 30), (231, 12), (242, -24), (275, 30), (325, -30), (374, -8), (425, 6)] := by
  change add (mul [(1, -6)] (minor tbl 0x6217310)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x5217310, [(1, 24)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, -52), (12, 88), (18, 70), (20, 88), (28, -44), (30, -44), (42, -22), (44, 4), (45, -6), (50, 42), (52, 44), (66, -32), (68, 36), (70, -28), (75, -30), (78, -68), (98, 24), (102, -58), (110, -50), (130, 76), (154, 6), (165, -6), (170, -48), (195, 30), (231, 12), (242, -24), (255, 24), (275, 30), (325, -30), (374, -8), (425, 6)] := by
  change add (mul [(1, 24)] (minor tbl 0x5217310)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x4217310, [(1, 12)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, -52), (12, 112), (18, 46), (20, 124), (28, -80), (30, -92), (42, 2), (44, -20), (45, 6), (50, 42), (52, 44), (66, -8), (68, 36), (70, -28), (75, -30), (78, -68), (98, 24), (102, -58), (110, -50), (130, 76), (154, 30), (165, -6), (170, -48), (195, 30), (242, -24), (255, 24), (275, 30), (325, -30), (374, -8), (425, 6)] := by
  change add (mul [(1, 12)] (minor tbl 0x4217310)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x4316310, [(1, 30)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, -52), (12, 112), (18, 46), (20, 34), (28, -80), (30, -62), (42, 2), (44, -20), (45, 6), (50, 132), (52, 44), (66, -8), (68, 36), (70, -28), (75, -60), (78, -68), (98, 24), (102, -58), (110, -20), (130, 76), (154, 30), (165, 24), (170, -48), (195, 30), (242, -24), (255, 24), (325, -30), (374, -8), (425, 6)] := by
  change add (mul [(1, 30)] (minor tbl 0x4316310)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x6216310, [(1, -17)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, -69), (12, 163), (18, -5), (20, 85), (27, 17), (28, -80), (30, -96), (42, 2), (44, -20), (45, 23), (50, 98), (52, 44), (66, -8), (68, 36), (70, -28), (75, -60), (78, -68), (98, 24), (102, -58), (110, -20), (130, 76), (154, 30), (165, 24), (170, -65), (195, 30), (242, -24), (255, 7), (325, -30), (374, -8), (425, 23)] := by
  change add (mul [(1, -17)] (minor tbl 0x6216310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x5216310, [(1, -17)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, -52), (12, 180), (18, -22), (20, 119), (28, -80), (30, -164), (42, 2), (44, -20), (45, 57), (50, 98), (52, 44), (66, -8), (68, -32), (70, -28), (75, -60), (78, -68), (98, 24), (102, 10), (110, -20), (130, 76), (154, 30), (165, 24), (170, -48), (195, 30), (242, -24), (255, -10), (325, -30), (374, -8), (425, 23)] := by
  change add (mul [(1, -17)] (minor tbl 0x5216310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x4216310, [(1, -4)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, -56), (12, 192), (18, -22), (20, 135), (28, -80), (30, -176), (42, 2), (44, -20), (45, 61), (50, 98), (52, 44), (66, -12), (68, -40), (70, -28), (75, -60), (78, -68), (98, 24), (99, -4), (102, 10), (110, -28), (130, 76), (154, 30), (165, 28), (170, -52), (195, 30), (242, -24), (255, -10), (325, -30), (425, 23)] := by
  change add (mul [(1, -4)] (minor tbl 0x4216310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x3216310, [(1, 23)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, -56), (12, 192), (18, -22), (20, 112), (28, -80), (30, -222), (42, 2), (44, -20), (45, 38), (50, 52), (52, 44), (66, -12), (68, -40), (70, -28), (75, -14), (78, -68), (98, 24), (99, -4), (102, 10), (110, -28), (130, 76), (154, 30), (165, 28), (170, 40), (195, 30), (242, -24), (255, -10), (325, -30)] := by
  change add (mul [(1, 23)] (minor tbl 0x3216310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4315310, [(1, 30)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -116), (12, 252), (18, -22), (20, 232), (28, -80), (30, -192), (42, 2), (44, 40), (45, 38), (50, -8), (52, 44), (66, -72), (68, -40), (70, -28), (75, -14), (78, -68), (98, 24), (99, -4), (102, 10), (110, 2), (130, -44), (154, 30), (165, 28), (170, 40), (195, 30), (242, -24), (255, -10)] := by
  change add (mul [(1, 30)] (minor tbl 0x4315310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x5215310, [(1, 13)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, -181), (12, 304), (18, -9), (20, 258), (28, -54), (30, -218), (42, -24), (44, 40), (45, 38), (50, -8), (52, 44), (66, -72), (68, -40), (70, -15), (75, -14), (78, -68), (98, 24), (99, -4), (102, 10), (110, 2), (130, -44), (154, 30), (165, 28), (170, 40), (195, 30), (242, -24), (255, -10)] := by
  change add (mul [(1, 13)] (minor tbl 0x5215310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4215310, [(1, 15)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, -256), (12, 334), (18, -9), (20, 288), (28, -24), (30, -248), (42, -24), (44, 70), (45, 38), (50, -8), (52, 74), (66, -57), (68, -40), (75, -14), (78, -98), (98, 24), (99, -4), (102, 10), (110, 2), (130, -74), (165, 28), (170, 40), (195, 45), (242, -24), (255, -10)] := by
  change add (mul [(1, 15)] (minor tbl 0x4215310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x3215310, [(1, -8)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, -240), (12, 302), (18, 7), (20, 312), (28, -24), (30, -216), (42, -24), (44, 70), (45, 30), (50, -24), (52, 74), (66, -57), (68, -40), (70, -32), (75, -14), (78, -98), (98, 24), (99, -4), (102, 10), (110, 2), (130, -74), (165, 28), (170, 40), (175, 8), (195, 45), (242, -24), (255, -10)] := by
  change add (mul [(1, -8)] (minor tbl 0x3215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4314310, [(1, -12)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, -216), (12, 302), (18, 7), (20, 264), (28, -24), (30, -216), (42, -24), (44, 22), (45, 30), (52, 74), (66, -57), (68, -40), (70, -32), (75, -14), (78, -98), (98, 24), (99, -4), (102, 10), (110, -22), (130, -74), (165, 28), (170, 40), (175, 8), (195, 45), (255, -10)] := by
  change add (mul [(1, -12)] (minor tbl 0x4314310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x7214310, [(1, 8)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, -232), (12, 334), (18, -9), (20, 264), (28, -48), (30, -248), (42, -24), (44, 22), (45, 38), (50, 16), (52, 90), (66, -57), (68, -40), (75, -14), (78, -90), (98, 24), (99, -4), (102, 10), (110, -22), (130, -90), (165, 28), (170, 40), (195, 45), (255, -10)] := by
  change add (mul [(1, 8)] (minor tbl 0x7214310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x6214310, [(1, 28)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, -204), (12, 278), (18, 19), (20, 180), (28, -48), (30, -220), (42, -24), (44, 22), (45, 10), (50, 100), (52, 90), (66, -57), (68, -40), (75, 14), (78, -90), (98, 24), (99, -4), (102, 10), (110, -22), (125, -28), (130, -90), (165, 28), (170, 40), (195, 45), (255, -10)] := by
  change add (mul [(1, 28)] (minor tbl 0x6214310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x5214310, [(1, -45)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 21), (12, 98), (18, -26), (28, -48), (30, -40), (42, -24), (44, 22), (45, 10), (50, 55), (66, -57), (68, -40), (75, 14), (98, 24), (99, -4), (102, 10), (110, -22), (125, -28), (165, 28), (170, 40), (255, -10)] := by
  change add (mul [(1, -45)] (minor tbl 0x5214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x4214310, [(1, 17)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, -64), (12, 132), (18, -26), (20, 68), (28, -48), (30, -74), (42, -24), (44, 56), (45, 10), (50, 72), (66, -40), (68, -40), (75, 14), (98, 24), (99, -4), (102, 10), (110, -56), (125, -28), (165, 28), (170, 40), (255, -10)] := by
  change add (mul [(1, 17)] (minor tbl 0x4214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x3214310, [(1, -28)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -8), (12, 76), (18, -26), (20, 152), (28, -48), (30, -18), (42, -24), (45, 10), (50, -96), (66, 16), (68, -40), (75, 14), (98, 24), (99, -4), (102, 10), (170, 40), (255, -10)] := by
  change add (mul [(1, -28)] (minor tbl 0x3214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x4216210, [(1, 10)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -8), (12, 46), (18, -16), (20, 132), (27, -10), (28, -48), (30, 12), (42, -24), (45, 20), (50, -76), (66, 16), (68, -20), (75, 4), (98, 24), (99, -4), (102, 20), (170, 20), (255, -10)] := by
  change add (mul [(1, 10)] (minor tbl 0x4216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x3216210, [(1, -10)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, -8), (12, 36), (18, -16), (20, 112), (28, -48), (30, 32), (42, -24), (50, -56), (66, 16), (75, 4), (98, 24), (99, -4)] := by
  change add (mul [(1, -10)] (minor tbl 0x3216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, 12)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -32), (12, 84), (18, -40), (20, 112), (30, 32), (50, -56), (66, 16), (75, 4), (99, -4)] := by
  change add (mul [(1, 12)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, 4)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, -24), (12, 96), (18, -48), (20, 96), (30, 48), (50, -48)] := by
  change add (mul [(1, 4)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -24)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 24)] := by
  change add (mul [(1, -24)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x9b116a306683402208000, scale := 24,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 8 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 24) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 8 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Pair2And0Rank4

#print axioms Pair2And0Rank4.all_checked
#print axioms Pair2And0Rank4.no_realization

namespace Pair2And1Rank3

private abbrev tbl := table 8 7 0x6b614232e684402208000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(8, 2), (12, 3), (18, -2), (20, -4), (30, 4), (50, 2), (66, -4), (75, -1), (99, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x3215210 = [(8, 2), (12, 3), (18, -6), (20, -2), (27, 1), (28, -2), (30, 2), (42, 2), (70, 2), (105, -1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x3216210 = [(12, 1), (20, 2), (27, -1), (30, -2), (45, 2), (50, -2), (68, -2), (102, 2), (170, 2), (255, -1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4216210 = [(12, -3), (18, 1), (20, -2), (27, -1), (30, 3), (45, 1), (50, 2), (68, 2), (75, -1), (102, 1), (170, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x6216210 = [(12, -2), (18, 4), (27, -4), (30, 2), (45, 2), (50, -2), (102, 2), (153, 2), (170, 4), (255, -2), (578, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x3217210 = [(12, -2), (18, -1), (30, 2), (44, 2), (52, -2), (66, 1), (78, 2), (110, -2), (130, 2), (195, -1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4217210 = [(12, 2), (18, -2), (30, 2), (44, -2), (52, 2), (66, 2), (78, 1), (102, -4), (110, 2), (130, -2), (153, 1), (165, -1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x3214310 = [(8, -2), (12, 2), (20, -3), (30, -2), (44, 2), (50, 6), (66, -2), (110, -2), (125, -1), (165, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_11 : minor tbl 0x6214310 = [(8, 1), (12, -2), (18, 1), (20, -3), (30, 1), (45, -1), (50, 3), (75, 1), (125, -1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x7214310 = [(12, 3), (20, -2), (30, -2), (44, -3), (50, 2), (68, 2), (102, -2), (110, 4), (170, -2), (255, 1), (275, -1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_14 : minor tbl 0x3215310 = [(8, -2), (12, 4), (18, -2), (20, -3), (30, -4), (45, 1), (50, 2), (70, 4), (175, -1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x3216310 = [(20, -1), (30, -2), (45, -1), (50, -2), (75, 2), (170, 4), (425, -1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x4216310 = [(8, 1), (12, -3), (20, -4), (30, 3), (45, -1), (66, 1), (68, 2), (99, 1), (110, 2), (165, -1), (170, 1), (374, -2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x5216310 = [(8, -1), (12, -1), (18, 1), (20, -2), (27, 1), (30, 4), (45, -2), (68, 4), (102, -4), (170, -1), (255, 1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x6216310 = [(8, 1), (12, -3), (18, 3), (20, -3), (27, -1), (30, 2), (45, -1), (50, 2), (170, 1), (255, 1), (425, -1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x4316310 = [(20, -3), (30, 1), (50, 3), (75, -1), (110, 1), (165, 1), (275, -1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x4217310 = [(8, -2), (20, 2), (30, -2), (44, -3), (52, 2), (66, 4), (68, 2), (102, -2), (130, 1), (170, -2), (242, 2), (255, 1), (286, -2), (363, -1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5217310 = [(8, -2), (18, 2), (20, 4), (30, -4), (44, -3), (50, -2), (52, 2), (66, 4), (75, 1), (78, -2), (99, -1), (130, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x6217310 = [(20, -2), (28, 2), (30, 1), (42, -2), (44, -1), (45, -1), (50, 2), (70, -2), (99, 1), (105, 1), (110, 1), (130, 1), (165, -1), (195, 1), (325, -1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x4317310 = [(8, 2), (20, 3), (44, -4), (50, -2), (110, 4), (170, -4), (242, 2), (425, 1), (605, -1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x6317310 = [(20, 1), (30, 1), (50, 2), (70, -4), (75, -1), (110, 1), (165, 1), (175, 1), (275, -1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_29 : minor tbl 0x6215410 = [(8, 2), (12, 1), (20, -1), (28, -1), (30, -1), (42, 1), (50, -1), (68, -2), (70, 1), (102, -1), (170, 2)] := by decide +kernel
private theorem minor_30 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_31 : minor tbl 0x6315410 = [(8, 2), (12, -1), (18, 1), (20, 1), (30, 1), (44, -1), (66, -1), (68, -2), (110, -1), (170, -1), (374, 2)] := by decide +kernel
private theorem minor_32 : minor tbl 0x7315410 = [(12, 2), (20, -2), (44, -2), (50, -1), (66, 1), (68, 2), (102, -2), (110, 2), (170, 1), (242, -1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x4216410 = [(8, -1), (12, -1), (18, -1), (20, -1), (30, 1), (50, -1), (68, 3)] := by decide +kernel
private theorem minor_34 : minor tbl 0x5216410 = [(8, 1), (18, -1), (20, -3), (30, 1), (50, -1), (68, 1), (78, 1), (102, -1), (117, 1), (130, 2), (170, 2), (195, -1), (442, -2)] := by decide +kernel
private theorem minor_35 : minor tbl 0x7216410 = [(12, -1), (18, -1), (28, -2), (30, 2), (42, -1), (44, 1), (50, -2), (66, 1), (68, 2), (70, 2), (102, 1), (110, -3), (153, 1), (165, -1), (170, 2), (255, -1), (275, 1), (374, 1), (578, -2)] := by decide +kernel
private theorem minor_36 : minor tbl 0x7316410 = [(20, 1), (28, -2), (30, -1), (44, 1), (50, 2), (66, 1), (70, -1), (110, -3), (154, 2), (170, 1), (242, -1), (255, 1), (363, -1), (425, -1), (605, 1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x5416410 = [(8, 3), (52, -1), (68, -3), (78, 1), (130, 1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x4217410 = [(8, 2), (12, -2), (20, -2), (44, -2), (52, 3), (66, 2), (68, -2), (102, -1), (110, -1), (170, 2)] := by decide +kernel
private theorem minor_39 : minor tbl 0x5417410 = [(20, -3), (52, 2), (68, 3), (286, 1), (442, -2)] := by decide +kernel

private def tail_40 : List WeightedMinor := []
private theorem value_40 : sumTerms tbl tail_40 = [] := rfl
private def tail_39 : List WeightedMinor := (0x5417410, [(1, 18)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(20, -54), (52, 36), (68, 54), (286, 18), (442, -36)] := by
  change add (mul [(1, 18)] (minor tbl 0x5417410)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x4217410, [(1, -6)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, -12), (12, 12), (20, -42), (44, 12), (52, 18), (66, -12), (68, 66), (102, 6), (110, 6), (170, -12), (286, 18), (442, -36)] := by
  change add (mul [(1, -6)] (minor tbl 0x4217410)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x5416410, [(1, 30)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, 78), (12, 12), (20, -42), (44, 12), (52, -12), (66, -12), (68, -24), (78, 30), (102, 6), (110, 6), (130, 30), (170, -12), (286, 18), (442, -36)] := by
  change add (mul [(1, 30)] (minor tbl 0x5416410)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x7316410, [(1, -54)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, 78), (12, 12), (20, -96), (28, 108), (30, 54), (44, -42), (50, -108), (52, -12), (66, -66), (68, -24), (70, 54), (78, 30), (102, 6), (110, 168), (130, 30), (154, -108), (170, -66), (242, 54), (255, -54), (286, 18), (363, 54), (425, 54), (442, -36), (605, -54)] := by
  change add (mul [(1, -54)] (minor tbl 0x7316410)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x7216410, [(1, -12)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, 78), (12, 24), (18, 12), (20, -96), (28, 132), (30, 30), (42, 12), (44, -54), (50, -84), (52, -12), (66, -78), (68, -48), (70, 30), (78, 30), (102, -6), (110, 204), (130, 30), (153, -12), (154, -108), (165, 12), (170, -90), (242, 54), (255, -42), (275, -12), (286, 18), (363, 54), (374, -12), (425, 54), (442, -36), (578, 24), (605, -54)] := by
  change add (mul [(1, -12)] (minor tbl 0x7216410)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x5216410, [(1, -18)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 60), (12, 24), (18, 30), (20, -42), (28, 132), (30, 12), (42, 12), (44, -54), (50, -66), (52, -12), (66, -78), (68, -66), (70, 30), (78, 12), (102, 12), (110, 204), (117, -18), (130, -6), (153, -12), (154, -108), (165, 12), (170, -126), (195, 18), (242, 54), (255, -42), (275, -12), (286, 18), (363, 54), (374, -12), (425, 54), (578, 24), (605, -54)] := by
  change add (mul [(1, -18)] (minor tbl 0x5216410)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x4216410, [(1, 14)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 46), (12, 10), (18, 16), (20, -56), (28, 132), (30, 26), (42, 12), (44, -54), (50, -80), (52, -12), (66, -78), (68, -24), (70, 30), (78, 12), (102, 12), (110, 204), (117, -18), (130, -6), (153, -12), (154, -108), (165, 12), (170, -126), (195, 18), (242, 54), (255, -42), (275, -12), (286, 18), (363, 54), (374, -12), (425, 54), (578, 24), (605, -54)] := by
  change add (mul [(1, 14)] (minor tbl 0x4216410)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x7315410, [(1, -36)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 46), (12, -62), (18, 16), (20, 16), (28, 132), (30, 26), (42, 12), (44, 18), (50, -44), (52, -12), (66, -114), (68, -96), (70, 30), (78, 12), (102, 84), (110, 132), (117, -18), (130, -6), (153, -12), (154, -108), (165, 12), (170, -162), (195, 18), (242, 90), (255, -42), (275, -12), (286, 18), (363, 54), (374, -12), (425, 54), (578, 24), (605, -54)] := by
  change add (mul [(1, -36)] (minor tbl 0x7315410)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x6315410, [(1, 18)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, 82), (12, -80), (18, 34), (20, 34), (28, 132), (30, 44), (42, 12), (50, -44), (52, -12), (66, -132), (68, -132), (70, 30), (78, 12), (102, 84), (110, 114), (117, -18), (130, -6), (153, -12), (154, -108), (165, 12), (170, -180), (195, 18), (242, 90), (255, -42), (275, -12), (286, 18), (363, 54), (374, 24), (425, 54), (578, 24), (605, -54)] := by
  change add (mul [(1, 18)] (minor tbl 0x6315410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x4315410, [(1, 45)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 82), (12, 55), (18, 34), (20, 34), (28, 132), (30, 44), (42, 12), (44, -135), (50, -44), (52, -102), (66, -132), (68, -132), (70, 30), (78, 12), (102, 84), (110, 114), (117, -18), (130, -51), (153, -12), (154, -108), (165, 12), (170, -180), (195, 18), (242, 90), (255, -42), (275, -12), (286, 108), (363, 54), (374, 24), (425, 54), (578, 24), (605, -54)] := by
  change add (mul [(1, 45)] (minor tbl 0x4315410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x6215410, [(1, 30)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 142), (12, 85), (18, 34), (20, 4), (28, 102), (30, 14), (42, 42), (44, -135), (50, -74), (52, -102), (66, -132), (68, -192), (70, 60), (78, 12), (102, 54), (110, 114), (117, -18), (130, -51), (153, -12), (154, -108), (165, 12), (170, -120), (195, 18), (242, 90), (255, -42), (275, -12), (286, 108), (363, 54), (374, 24), (425, 54), (578, 24), (605, -54)] := by
  change add (mul [(1, 30)] (minor tbl 0x6215410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x4215410, [(1, -30)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 142), (12, 85), (18, 34), (20, 94), (28, 12), (30, 14), (42, 42), (44, -135), (50, -74), (52, -42), (66, -132), (68, -192), (70, 60), (78, 42), (102, 54), (110, 114), (117, -18), (130, -111), (153, -12), (154, -108), (165, 12), (170, -120), (195, 18), (242, 90), (255, -42), (275, -12), (286, 108), (363, 54), (374, 24), (425, 54), (578, 24), (605, -54)] := by
  change add (mul [(1, -30)] (minor tbl 0x4215410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x6317310, [(1, -120)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 142), (12, 85), (18, 34), (20, -26), (28, 12), (30, -106), (42, 42), (44, -135), (50, -314), (52, -42), (66, -132), (68, -192), (70, 540), (75, 120), (78, 42), (102, 54), (110, -6), (117, -18), (130, -111), (153, -12), (154, -108), (165, -108), (170, -120), (175, -120), (195, 18), (242, 90), (255, -42), (275, 108), (286, 108), (363, 54), (374, 24), (425, 54), (578, 24), (605, -54)] := by
  change add (mul [(1, -120)] (minor tbl 0x6317310)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x4317310, [(1, -54)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 34), (12, 85), (18, 34), (20, -188), (28, 12), (30, -106), (42, 42), (44, 81), (50, -206), (52, -42), (66, -132), (68, -192), (70, 540), (75, 120), (78, 42), (102, 54), (110, -222), (117, -18), (130, -111), (153, -12), (154, -108), (165, -108), (170, 96), (175, -120), (195, 18), (242, -18), (255, -42), (275, 108), (286, 108), (363, 54), (374, 24), (578, 24)] := by
  change add (mul [(1, -54)] (minor tbl 0x4317310)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x6217310, [(1, 96)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 34), (12, 85), (18, 34), (20, -380), (28, 204), (30, -10), (42, -150), (44, -15), (45, -96), (50, -14), (52, -42), (66, -132), (68, -192), (70, 348), (75, 120), (78, 42), (99, 96), (102, 54), (105, 96), (110, -126), (117, -18), (130, -15), (153, -12), (154, -108), (165, -204), (170, 96), (175, -120), (195, 114), (242, -18), (255, -42), (275, 108), (286, 108), (325, -96), (363, 54), (374, 24), (578, 24)] := by
  change add (mul [(1, 96)] (minor tbl 0x6217310)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5217310, [(1, 93)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, -152), (12, 85), (18, 220), (20, -8), (28, 204), (30, -382), (42, -150), (44, -294), (45, -96), (50, -200), (52, 144), (66, 240), (68, -192), (70, 348), (75, 213), (78, -144), (99, 3), (102, 54), (105, 96), (110, -126), (117, -18), (130, 78), (153, -12), (154, -108), (165, -204), (170, 96), (175, -120), (195, 114), (242, -18), (255, -42), (275, 108), (286, 108), (325, -96), (363, 54), (374, 24), (578, 24)] := by
  change add (mul [(1, 93)] (minor tbl 0x5217310)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x4217310, [(1, 54)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, -260), (12, 85), (18, 220), (20, 100), (28, 204), (30, -490), (42, -150), (44, -456), (45, -96), (50, -200), (52, 252), (66, 456), (68, -84), (70, 348), (75, 213), (78, -144), (99, 3), (102, -54), (105, 96), (110, -126), (117, -18), (130, 132), (153, -12), (154, -108), (165, -204), (170, -12), (175, -120), (195, 114), (242, 90), (255, 12), (275, 108), (325, -96), (374, 24), (578, 24)] := by
  change add (mul [(1, 54)] (minor tbl 0x4217310)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x4316310, [(1, 72)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, -260), (12, 85), (18, 220), (20, -116), (28, 204), (30, -418), (42, -150), (44, -456), (45, -96), (50, 16), (52, 252), (66, 456), (68, -84), (70, 348), (75, 141), (78, -144), (99, 3), (102, -54), (105, 96), (110, -54), (117, -18), (130, 132), (153, -12), (154, -108), (165, -132), (170, -12), (175, -120), (195, 114), (242, 90), (255, 12), (275, 36), (325, -96), (374, 24), (578, 24)] := by
  change add (mul [(1, 72)] (minor tbl 0x4316310)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x6216310, [(1, 5)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, -255), (12, 70), (18, 235), (20, -131), (27, -5), (28, 204), (30, -408), (42, -150), (44, -456), (45, -101), (50, 26), (52, 252), (66, 456), (68, -84), (70, 348), (75, 141), (78, -144), (99, 3), (102, -54), (105, 96), (110, -54), (117, -18), (130, 132), (153, -12), (154, -108), (165, -132), (170, -7), (175, -120), (195, 114), (242, 90), (255, 17), (275, 36), (325, -96), (374, 24), (425, -5), (578, 24)] := by
  change add (mul [(1, 5)] (minor tbl 0x6216310)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x5216310, [(1, 9)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, -264), (12, 61), (18, 244), (20, -149), (27, 4), (28, 204), (30, -372), (42, -150), (44, -456), (45, -119), (50, 26), (52, 252), (66, 456), (68, -48), (70, 348), (75, 141), (78, -144), (99, 3), (102, -90), (105, 96), (110, -54), (117, -18), (130, 132), (153, -12), (154, -108), (165, -132), (170, -16), (175, -120), (195, 114), (242, 90), (255, 26), (275, 36), (325, -96), (374, 24), (425, -5), (578, 24)] := by
  change add (mul [(1, 9)] (minor tbl 0x5216310)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x4216310, [(1, 12)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, -252), (12, 25), (18, 244), (20, -197), (27, 4), (28, 204), (30, -336), (42, -150), (44, -456), (45, -131), (50, 26), (52, 252), (66, 468), (68, -24), (70, 348), (75, 141), (78, -144), (99, 15), (102, -90), (105, 96), (110, -30), (117, -18), (130, 132), (153, -12), (154, -108), (165, -144), (170, -4), (175, -120), (195, 114), (242, 90), (255, 26), (275, 36), (325, -96), (425, -5), (578, 24)] := by
  change add (mul [(1, 12)] (minor tbl 0x4216310)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x3216310, [(1, -5)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, -252), (12, 25), (18, 244), (20, -192), (27, 4), (28, 204), (30, -326), (42, -150), (44, -456), (45, -126), (50, 36), (52, 252), (66, 468), (68, -24), (70, 348), (75, 131), (78, -144), (99, 15), (102, -90), (105, 96), (110, -30), (117, -18), (130, 132), (153, -12), (154, -108), (165, -144), (170, -24), (175, -120), (195, 114), (242, 90), (255, 26), (275, 36), (325, -96), (578, 24)] := by
  change add (mul [(1, -5)] (minor tbl 0x3216310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x4315310, [(1, 96)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, -444), (12, 217), (18, 244), (20, 192), (27, 4), (28, 204), (30, -230), (42, -150), (44, -264), (45, -126), (50, -156), (52, 252), (66, 276), (68, -24), (70, 348), (75, 131), (78, -144), (99, 15), (102, -90), (105, 96), (110, 66), (117, -18), (130, -252), (153, -12), (154, -108), (165, -144), (170, -24), (175, -120), (195, 114), (242, 90), (255, 26), (275, 36), (578, 24)] := by
  change add (mul [(1, 96)] (minor tbl 0x4315310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x5215310, [(1, 30)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, -594), (12, 337), (18, 274), (20, 252), (27, 4), (28, 264), (30, -290), (42, -210), (44, -264), (45, -126), (50, -156), (52, 252), (66, 276), (68, -24), (70, 378), (75, 131), (78, -144), (99, 15), (102, -90), (105, 96), (110, 66), (117, -18), (130, -252), (153, -12), (154, -108), (165, -144), (170, -24), (175, -120), (195, 114), (242, 90), (255, 26), (275, 36), (578, 24)] := by
  change add (mul [(1, 30)] (minor tbl 0x5215310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x4215310, [(1, -54)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, -324), (12, 229), (18, 274), (20, 144), (27, 4), (28, 156), (30, -182), (42, -210), (44, -372), (45, -126), (50, -156), (52, 144), (66, 222), (68, -24), (70, 324), (75, 131), (78, -36), (99, 15), (102, -90), (105, 96), (110, 66), (117, -18), (130, -144), (153, -12), (165, -144), (170, -24), (175, -120), (195, 60), (242, 90), (255, 26), (275, 36), (578, 24)] := by
  change add (mul [(1, -54)] (minor tbl 0x4215310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x3215310, [(1, -120)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -84), (12, -251), (18, 514), (20, 504), (27, 4), (28, 156), (30, 298), (42, -210), (44, -372), (45, -246), (50, -396), (52, 144), (66, 222), (68, -24), (70, -156), (75, 131), (78, -36), (99, 15), (102, -90), (105, 96), (110, 66), (117, -18), (130, -144), (153, -12), (165, -144), (170, -24), (195, 60), (242, 90), (255, 26), (275, 36), (578, 24)] := by
  change add (mul [(1, -120)] (minor tbl 0x3215310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4314310, [(1, 45)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, -174), (12, -251), (18, 514), (20, 684), (27, 4), (28, 156), (30, 298), (42, -210), (44, -192), (45, -246), (50, -486), (52, 144), (66, 222), (68, -24), (70, -156), (75, 131), (78, -36), (99, 15), (102, -90), (105, 96), (110, 156), (117, -18), (130, -144), (153, -12), (165, -144), (170, -24), (195, 60), (255, 26), (275, 36), (578, 24)] := by
  change add (mul [(1, 45)] (minor tbl 0x4314310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x7214310, [(1, 36)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, -174), (12, -143), (18, 514), (20, 612), (27, 4), (28, 156), (30, 226), (42, -210), (44, -300), (45, -246), (50, -414), (52, 144), (66, 222), (68, 48), (70, -156), (75, 131), (78, -36), (99, 15), (102, -162), (105, 96), (110, 300), (117, -18), (130, -144), (153, -12), (165, -144), (170, -96), (195, 60), (255, 62), (578, 24)] := by
  change add (mul [(1, 36)] (minor tbl 0x7214310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x6214310, [(1, -132)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, -306), (12, 121), (18, 382), (20, 1008), (27, 4), (28, 156), (30, 94), (42, -210), (44, -300), (45, -114), (50, -810), (52, 144), (66, 222), (68, 48), (70, -156), (75, -1), (78, -36), (99, 15), (102, -162), (105, 96), (110, 300), (117, -18), (125, 132), (130, -144), (153, -12), (165, -144), (170, -96), (195, 60), (255, 62), (578, 24)] := by
  change add (mul [(1, -132)] (minor tbl 0x6214310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4214310, [(1, -54)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, -36), (12, 13), (18, 382), (20, 792), (27, 4), (28, 156), (30, 202), (42, -210), (44, -408), (45, -114), (50, -864), (52, 144), (66, 168), (68, 48), (70, -156), (75, -1), (78, -36), (99, 15), (102, -162), (105, 96), (110, 408), (117, -18), (125, 132), (130, -144), (153, -12), (165, -144), (170, -96), (195, 60), (255, 62), (578, 24)] := by
  change add (mul [(1, -54)] (minor tbl 0x4214310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x3214310, [(1, 132)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, -300), (12, 277), (18, 382), (20, 396), (27, 4), (28, 156), (30, -62), (42, -210), (44, -144), (45, -114), (50, -72), (52, 144), (66, -96), (68, 48), (70, -156), (75, -1), (78, -36), (99, 15), (102, -162), (105, 96), (110, 144), (117, -18), (130, -144), (153, -12), (165, -12), (170, -96), (195, 60), (255, 62), (578, 24)] := by
  change add (mul [(1, 132)] (minor tbl 0x3214310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4217210, [(1, -12)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, -300), (12, 253), (18, 406), (20, 396), (27, 4), (28, 156), (30, -86), (42, -210), (44, -120), (45, -114), (50, -72), (52, 120), (66, -120), (68, 48), (70, -156), (75, -1), (78, -48), (99, 15), (102, -114), (105, 96), (110, 120), (117, -18), (130, -120), (153, -24), (170, -96), (195, 60), (255, 62), (578, 24)] := by
  change add (mul [(1, -12)] (minor tbl 0x4217210)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x3217210, [(1, 60)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, -300), (12, 133), (18, 346), (20, 396), (27, 4), (28, 156), (30, 34), (42, -210), (45, -114), (50, -72), (66, -60), (68, 48), (70, -156), (75, -1), (78, 72), (99, 15), (102, -114), (105, 96), (117, -18), (153, -24), (170, -96), (255, 62), (578, 24)] := by
  change add (mul [(1, 60)] (minor tbl 0x3217210)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x6216210, [(1, 12)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, -300), (12, 109), (18, 394), (20, 396), (27, -44), (28, 156), (30, 58), (42, -210), (45, -90), (50, -96), (66, -60), (68, 48), (70, -156), (75, -1), (78, 72), (99, 15), (102, -90), (105, 96), (117, -18), (170, -48), (255, 38)] := by
  change add (mul [(1, 12)] (minor tbl 0x6216210)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4216210, [(1, 14)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -300), (12, 67), (18, 408), (20, 368), (27, -58), (28, 156), (30, 100), (42, -210), (45, -76), (50, -68), (66, -60), (68, 76), (70, -156), (75, -15), (78, 72), (99, 15), (102, -76), (105, 96), (117, -18), (170, -76), (255, 38)] := by
  change add (mul [(1, 14)] (minor tbl 0x4216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x3216210, [(1, 38)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -300), (12, 105), (18, 408), (20, 444), (27, -96), (28, 156), (30, 24), (42, -210), (50, -144), (66, -60), (70, -156), (75, -15), (78, 72), (99, 15), (105, 96), (117, -18)] := by
  change add (mul [(1, 38)] (minor tbl 0x3216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x4215210, [(1, 18)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, -336), (12, 177), (18, 372), (20, 480), (27, -96), (28, 192), (30, 42), (42, -192), (50, -144), (66, -60), (70, -192), (75, -15), (99, 15), (105, 96)] := by
  change add (mul [(1, 18)] (minor tbl 0x4215210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x3215210, [(1, 96)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -144), (12, 465), (18, -204), (20, 288), (30, 234), (50, -144), (66, -60), (75, -15), (99, 15)] := by
  change add (mul [(1, 96)] (minor tbl 0x3215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, -15)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, -174), (12, 420), (18, -174), (20, 348), (30, 174), (50, -174)] := by
  change add (mul [(1, -15)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -87)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(12, 72)] := by
  change add (mul [(1, -87)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x6b614232e684402208000, scale := 72,
    factors := [(0, 0), (0, 0), (1, 0)], terms := tail_0 }

theorem all_checked : checked 8 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 72) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 8 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Pair2And1Rank3

#print axioms Pair2And1Rank3.all_checked
#print axioms Pair2And1Rank3.no_realization

namespace Pair3And0Rank4

private abbrev tbl := table 8 7 0x981d6e301683202210000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(8, 2), (12, 3), (18, -2), (20, -4), (30, 4), (50, 2), (66, -4), (75, -1), (99, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x3215210 = [(8, 2), (12, 3), (18, -6), (20, -2), (27, 1), (28, -2), (30, 2), (42, 2), (70, 2), (105, -1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x3216210 = [(12, 1), (18, 2), (30, 2), (45, -2), (75, 1), (102, -4), (153, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x5216210 = [(12, -3), (18, 3), (30, 1), (42, 1), (45, -1), (63, -1), (105, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x6216210 = [(12, -2), (18, 4), (27, -2), (30, 4), (45, 2), (75, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x6217210 = [(12, 1), (18, 2), (30, 1), (42, 1), (45, -1), (63, -1), (66, -4), (99, 1), (105, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x3214310 = [(8, -2), (12, 2), (20, -3), (30, -2), (44, 2), (50, 6), (66, -2), (110, -2), (125, -1), (165, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_10 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x6214310 = [(8, -1), (12, -2), (20, -1), (30, 4), (50, 1), (68, 4), (75, -2), (102, -1), (125, 1), (170, -4), (255, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x7214310 = [(8, -2), (12, 4), (18, -2), (28, -3), (30, -4), (45, 1), (50, 2), (52, 2), (70, 4), (78, 1), (130, -2), (175, -1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_14 : minor tbl 0x3215310 = [(8, -2), (12, 4), (18, -2), (20, -3), (30, -4), (45, 1), (50, 2), (70, 4), (175, -1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x6215310 = [(8, 1), (12, -4), (20, -3), (30, 3), (42, 2), (68, 2), (70, 1), (75, -1), (102, 1), (105, -1), (175, 1), (238, -2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x3216310 = [(12, -2), (18, 2), (20, -1), (30, 2), (68, 2), (75, -2), (102, -2), (125, 1), (170, -2), (255, 1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x6216310 = [(8, 1), (12, -3), (18, 2), (20, -3), (30, 2), (50, 3), (75, -1), (102, 1), (125, -1), (153, -1), (255, 1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x7216310 = [(12, -2), (18, 2), (28, -1), (30, 1), (42, 1), (44, 2), (66, -2), (75, -1), (78, 1), (105, -1), (110, -2), (117, -1), (165, 1), (175, 1), (195, 1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x4316310 = [(12, -2), (20, 1), (30, 2), (66, 2), (68, 2), (110, 1), (125, -1), (165, -1), (170, -3), (275, 1), (374, -2), (425, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5316310 = [(12, -2), (18, 2), (20, -3), (30, 3), (45, -1), (50, 1), (68, 2), (75, 1), (102, -2), (125, -1), (170, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x6316310 = [(18, -2), (20, -2), (30, 2), (50, 4), (75, 2), (102, 4), (125, -4), (170, 2), (255, -2), (425, 2), (578, -2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x4217310 = [(12, 2), (18, -2), (20, 3), (28, -3), (30, -4), (42, 2), (44, -2), (45, 1), (66, 2), (154, 2), (231, -1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5217310 = [(12, -2), (18, 2), (20, 3), (28, -3), (30, -2), (42, 4), (63, -1), (68, 2), (102, -2), (170, -2), (255, 1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x4317310 = [(20, 2), (28, -2), (30, -4), (50, -2), (52, 2), (70, 2), (75, 1), (110, 2), (130, 1), (154, 2), (286, -2), (385, -1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x5317310 = [(20, 2), (28, -2), (30, 2), (42, 2), (50, -2), (52, 2), (70, 2), (78, -2), (105, -1), (130, 1), (170, -4), (425, 1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x6215410 = [(8, -2), (12, -1), (20, 1), (28, 1), (30, -1), (42, 1), (50, -1), (68, 2), (70, 1), (102, 1), (238, -2)] := by decide +kernel
private theorem minor_29 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x6315410 = [(8, -2), (12, 1), (18, 1), (20, -1), (30, 1), (44, 1), (66, -1), (68, 2), (102, -2), (110, -1), (170, 1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x7315410 = [(12, 4), (18, -2), (30, 1), (42, 1), (44, -2), (68, -2), (154, -1), (170, -1), (374, 2)] := by decide +kernel
private theorem minor_33 : minor tbl 0x7216410 = [(12, 1), (18, 3), (27, -1), (28, 1), (30, -3), (42, -1), (44, -2), (45, 1), (66, -1), (105, 1), (110, 2), (175, -1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x4316410 = [(8, 1), (12, -2), (30, 2), (44, -1), (50, -1), (66, -1), (68, 1), (110, -1), (170, -1), (374, 2)] := by decide +kernel
private theorem minor_35 : minor tbl 0x6316410 = [(8, -1), (12, 1), (18, -2), (20, 1), (30, 2), (44, 1), (50, -1), (66, -2), (68, 1), (75, 1), (99, 1), (102, 3), (110, -2), (125, -1), (165, -2), (170, 2), (255, -1), (275, 1), (425, 1), (578, -2)] := by decide +kernel
private theorem minor_36 : minor tbl 0x7316410 = [(18, 2), (20, -1), (28, 1), (30, 3), (42, -2), (44, -2), (45, -1), (50, -1), (66, -2), (68, 2), (70, 1), (75, 1), (102, -2), (110, -1), (154, -1), (231, 1), (238, 1), (242, 2), (385, -1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x5316510 = [(8, -1), (12, -1), (18, -1), (20, -1), (30, 1), (50, -1), (68, 3)] := by decide +kernel

private def tail_38 : List WeightedMinor := []
private theorem value_38 : sumTerms tbl tail_38 = [] := rfl
private def tail_37 : List WeightedMinor := (0x5316510, [(1, -4)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, 4), (12, 4), (18, 4), (20, 4), (30, -4), (50, 4), (68, -12)] := by
  change add (mul [(1, -4)] (minor tbl 0x5316510)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x7316410, [(1, 4)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, 4), (12, 4), (18, 12), (28, 4), (30, 8), (42, -8), (44, -8), (45, -4), (66, -8), (68, -4), (70, 4), (75, 4), (102, -8), (110, -4), (154, -4), (231, 4), (238, 4), (242, 8), (385, -4)] := by
  change add (mul [(1, 4)] (minor tbl 0x7316410)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x6316410, [(1, -1)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, 5), (12, 3), (18, 14), (20, -1), (28, 4), (30, 6), (42, -8), (44, -9), (45, -4), (50, 1), (66, -6), (68, -5), (70, 4), (75, 3), (99, -1), (102, -11), (110, -2), (125, 1), (154, -4), (165, 2), (170, -2), (231, 4), (238, 4), (242, 8), (255, 1), (275, -1), (385, -4), (425, -1), (578, 2)] := by
  change add (mul [(1, -1)] (minor tbl 0x6316410)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x4316410, [(1, 3)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 8), (12, -3), (18, 14), (20, -1), (28, 4), (30, 12), (42, -8), (44, -12), (45, -4), (50, -2), (66, -9), (68, -2), (70, 4), (75, 3), (99, -1), (102, -11), (110, -5), (125, 1), (154, -4), (165, 2), (170, -5), (231, 4), (238, 4), (242, 8), (255, 1), (275, -1), (374, 6), (385, -4), (425, -1), (578, 2)] := by
  change add (mul [(1, 3)] (minor tbl 0x4316410)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x7216410, [(1, 6)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 8), (12, 3), (18, 32), (20, -1), (27, -6), (28, 10), (30, -6), (42, -14), (44, -24), (45, 2), (50, -2), (66, -15), (68, -2), (70, 4), (75, 3), (99, -1), (102, -11), (105, 6), (110, 7), (125, 1), (154, -4), (165, 2), (170, -5), (175, -6), (231, 4), (238, 4), (242, 8), (255, 1), (275, -1), (374, 6), (385, -4), (425, -1), (578, 2)] := by
  change add (mul [(1, 6)] (minor tbl 0x7216410)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x7315410, [(1, -2)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 8), (12, -5), (18, 36), (20, -1), (27, -6), (28, 10), (30, -8), (42, -16), (44, -20), (45, 2), (50, -2), (66, -15), (68, 2), (70, 4), (75, 3), (99, -1), (102, -11), (105, 6), (110, 7), (125, 1), (154, -2), (165, 2), (170, -3), (175, -6), (231, 4), (238, 4), (242, 8), (255, 1), (275, -1), (374, 2), (385, -4), (425, -1), (578, 2)] := by
  change add (mul [(1, -2)] (minor tbl 0x7315410)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x6315410, [(1, -2)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, 12), (12, -7), (18, 34), (20, 1), (27, -6), (28, 10), (30, -10), (42, -16), (44, -22), (45, 2), (50, -2), (66, -13), (68, -2), (70, 4), (75, 3), (99, -1), (102, -7), (105, 6), (110, 9), (125, 1), (154, -2), (165, 2), (170, -5), (175, -6), (231, 4), (238, 4), (242, 8), (255, 1), (275, -1), (374, 2), (385, -4), (425, -1), (578, 2)] := by
  change add (mul [(1, -2)] (minor tbl 0x6315410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5315410, [(1, 2)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 12), (12, -1), (18, 34), (20, 1), (27, -6), (28, 10), (30, -10), (42, -16), (44, -28), (45, 2), (50, -2), (52, 4), (66, -13), (68, -2), (70, 4), (75, 3), (78, -4), (99, -1), (102, -7), (105, 6), (110, 9), (125, 1), (130, 2), (154, -2), (165, 2), (170, -5), (175, -6), (231, 4), (238, 4), (242, 8), (255, 1), (275, -1), (374, 2), (385, -4), (425, -1), (578, 2)] := by
  change add (mul [(1, 2)] (minor tbl 0x5315410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x4315410, [(1, -4)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 12), (12, -13), (18, 34), (20, 1), (27, -6), (28, 10), (30, -10), (42, -16), (44, -16), (45, 2), (50, -2), (52, 12), (66, -13), (68, -2), (70, 4), (75, 3), (78, -4), (99, -1), (102, -7), (105, 6), (110, 9), (125, 1), (130, 6), (154, -2), (165, 2), (170, -5), (175, -6), (231, 4), (238, 4), (242, 8), (255, 1), (275, -1), (286, -8), (374, 2), (385, -4), (425, -1), (578, 2)] := by
  change add (mul [(1, -4)] (minor tbl 0x4315410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x6215410, [(1, -10)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 32), (12, -3), (18, 34), (20, -9), (27, -6), (42, -26), (44, -16), (45, 2), (50, 8), (52, 12), (66, -13), (68, -22), (70, -6), (75, 3), (78, -4), (99, -1), (102, -17), (105, 6), (110, 9), (125, 1), (130, 6), (154, -2), (165, 2), (170, -5), (175, -6), (231, 4), (238, 24), (242, 8), (255, 1), (275, -1), (286, -8), (374, 2), (385, -4), (425, -1), (578, 2)] := by
  change add (mul [(1, -10)] (minor tbl 0x6215410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x5317310, [(1, -2)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 32), (12, -3), (18, 34), (20, -13), (27, -6), (28, 4), (30, -4), (42, -30), (44, -16), (45, 2), (50, 12), (52, 8), (66, -13), (68, -22), (70, -10), (75, 3), (99, -1), (102, -17), (105, 8), (110, 9), (125, 1), (130, 4), (154, -2), (165, 2), (170, 3), (175, -6), (231, 4), (238, 24), (242, 8), (255, 1), (275, -1), (286, -8), (374, 2), (385, -4), (425, -3), (578, 2)] := by
  change add (mul [(1, -2)] (minor tbl 0x5317310)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x4317310, [(1, -4)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 32), (12, -3), (18, 34), (20, -21), (27, -6), (28, 12), (30, 12), (42, -30), (44, -16), (45, 2), (50, 20), (66, -13), (68, -22), (70, -18), (75, -1), (99, -1), (102, -17), (105, 8), (110, 1), (125, 1), (154, -10), (165, 2), (170, 3), (175, -6), (231, 4), (238, 24), (242, 8), (255, 1), (275, -1), (374, 2), (425, -3), (578, 2)] := by
  change add (mul [(1, -4)] (minor tbl 0x4317310)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5217310, [(1, 4)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 32), (12, -11), (18, 42), (20, -9), (27, -6), (30, 4), (42, -14), (44, -16), (45, 2), (50, 20), (63, -4), (66, -13), (68, -14), (70, -18), (75, -1), (99, -1), (102, -25), (105, 8), (110, 1), (125, 1), (154, -10), (165, 2), (170, -5), (175, -6), (231, 4), (238, 24), (242, 8), (255, 5), (275, -1), (374, 2), (425, -3), (578, 2)] := by
  change add (mul [(1, 4)] (minor tbl 0x5217310)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x4217310, [(1, 4)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 32), (12, -3), (18, 34), (20, 3), (27, -6), (28, -12), (30, -12), (42, -6), (44, -24), (45, 6), (50, 20), (63, -4), (66, -5), (68, -14), (70, -18), (75, -1), (99, -1), (102, -25), (105, 8), (110, 1), (125, 1), (154, -2), (165, 2), (170, -5), (175, -6), (238, 24), (242, 8), (255, 5), (275, -1), (374, 2), (425, -3), (578, 2)] := by
  change add (mul [(1, 4)] (minor tbl 0x4217310)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x6316310, [(1, 1)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 32), (12, -3), (18, 32), (20, 1), (27, -6), (28, -12), (30, -10), (42, -6), (44, -24), (45, 6), (50, 24), (63, -4), (66, -5), (68, -14), (70, -18), (75, 1), (99, -1), (102, -21), (105, 8), (110, 1), (125, -3), (154, -2), (165, 2), (170, -3), (175, -6), (238, 24), (242, 8), (255, 3), (275, -1), (374, 2), (425, -1)] := by
  change add (mul [(1, 1)] (minor tbl 0x6316310)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5316310, [(1, -2)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 32), (12, 1), (18, 28), (20, 7), (27, -6), (28, -12), (30, -16), (42, -6), (44, -24), (45, 8), (50, 22), (63, -4), (66, -5), (68, -18), (70, -18), (75, -1), (99, -1), (102, -17), (105, 8), (110, 1), (125, -1), (154, -2), (165, 2), (170, -5), (175, -6), (238, 24), (242, 8), (255, 3), (275, -1), (374, 2), (425, -1)] := by
  change add (mul [(1, -2)] (minor tbl 0x5316310)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x4316310, [(1, 1)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 32), (12, -1), (18, 28), (20, 8), (27, -6), (28, -12), (30, -14), (42, -6), (44, -24), (45, 8), (50, 22), (63, -4), (66, -3), (68, -16), (70, -18), (75, -1), (99, -1), (102, -17), (105, 8), (110, 2), (125, -2), (154, -2), (165, 1), (170, -8), (175, -6), (238, 24), (242, 8), (255, 3)] := by
  change add (mul [(1, 1)] (minor tbl 0x4316310)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x7216310, [(1, 8)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 32), (12, -17), (18, 44), (20, 8), (27, -6), (28, -20), (30, -6), (42, 2), (44, -8), (45, 8), (50, 22), (63, -4), (66, -19), (68, -16), (70, -18), (75, -9), (78, 8), (99, -1), (102, -17), (110, -14), (117, -8), (125, -2), (154, -2), (165, 9), (170, -8), (175, 2), (195, 8), (238, 24), (242, 8), (255, 3)] := by
  change add (mul [(1, 8)] (minor tbl 0x7216310)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x6216310, [(1, 2)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 34), (12, -23), (18, 48), (20, 2), (27, -6), (28, -20), (30, -2), (42, 2), (44, -8), (45, 8), (50, 28), (63, -4), (66, -19), (68, -16), (70, -18), (75, -11), (78, 8), (99, -1), (102, -15), (110, -14), (117, -8), (125, -4), (153, -2), (154, -2), (165, 9), (170, -8), (175, 2), (195, 8), (238, 24), (242, 8), (255, 5)] := by
  change add (mul [(1, 2)] (minor tbl 0x6216310)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x3216310, [(1, -6)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 34), (12, -11), (18, 36), (20, 8), (27, -6), (28, -20), (30, -14), (42, 2), (44, -8), (45, 8), (50, 28), (63, -4), (66, -19), (68, -28), (70, -18), (75, 1), (78, 8), (99, -1), (102, -3), (110, -14), (117, -8), (125, -10), (153, -2), (154, -2), (165, 9), (170, 4), (175, 2), (195, 8), (238, 24), (242, 8), (255, -1)] := by
  change add (mul [(1, -6)] (minor tbl 0x3216310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x6215310, [(1, 12)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 46), (12, -59), (18, 36), (20, -28), (27, -6), (28, -20), (30, 22), (42, 26), (44, -8), (45, 8), (50, 28), (63, -4), (66, -19), (68, -4), (70, -6), (75, -11), (78, 8), (99, -1), (102, 9), (105, -12), (110, -14), (117, -8), (125, -10), (153, -2), (154, -2), (165, 9), (170, 4), (175, 14), (195, 8), (242, 8), (255, -1)] := by
  change add (mul [(1, 12)] (minor tbl 0x6215310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x5215310, [(1, -1)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 51), (12, -63), (18, 35), (20, -30), (27, -6), (28, -22), (30, 24), (42, 28), (44, -8), (45, 8), (50, 28), (63, -4), (66, -19), (68, -4), (70, -7), (75, -11), (78, 8), (99, -1), (102, 9), (105, -12), (110, -14), (117, -8), (125, -10), (153, -2), (154, -2), (165, 9), (170, 4), (175, 14), (195, 8), (242, 8), (255, -1)] := by
  change add (mul [(1, -1)] (minor tbl 0x5215310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x4215310, [(1, -1)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 56), (12, -65), (18, 35), (20, -32), (27, -6), (28, -24), (30, 26), (42, 28), (44, -10), (45, 8), (50, 28), (52, -2), (63, -4), (66, -20), (68, -4), (70, -8), (75, -11), (78, 10), (99, -1), (102, 9), (105, -12), (110, -14), (117, -8), (125, -10), (130, 2), (153, -2), (165, 9), (170, 4), (175, 14), (195, 7), (242, 8), (255, -1)] := by
  change add (mul [(1, -1)] (minor tbl 0x4215310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x3215310, [(1, 6)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 44), (12, -41), (18, 23), (20, -50), (27, -6), (28, -24), (30, 2), (42, 28), (44, -10), (45, 14), (50, 40), (52, -2), (63, -4), (66, -20), (68, -4), (70, 16), (75, -11), (78, 10), (99, -1), (102, 9), (105, -12), (110, -14), (117, -8), (125, -10), (130, 2), (153, -2), (165, 9), (170, 4), (175, 8), (195, 7), (242, 8), (255, -1)] := by
  change add (mul [(1, 6)] (minor tbl 0x3215310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4314310, [(1, 4)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 36), (12, -41), (18, 23), (20, -34), (27, -6), (28, -24), (30, 2), (42, 28), (44, 6), (45, 14), (50, 32), (52, -2), (63, -4), (66, -20), (68, -4), (70, 16), (75, -11), (78, 10), (99, -1), (102, 9), (105, -12), (110, -6), (117, -8), (125, -10), (130, 2), (153, -2), (165, 9), (170, 4), (175, 8), (195, 7), (255, -1)] := by
  change add (mul [(1, 4)] (minor tbl 0x4314310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x7214310, [(1, 8)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 20), (12, -9), (18, 7), (20, -34), (27, -6), (28, -48), (30, -30), (42, 28), (44, 6), (45, 22), (50, 48), (52, 14), (63, -4), (66, -20), (68, -4), (70, 48), (75, -11), (78, 18), (99, -1), (102, 9), (105, -12), (110, -6), (117, -8), (125, -10), (130, -14), (153, -2), (165, 9), (170, 4), (195, 7), (255, -1)] := by
  change add (mul [(1, 8)] (minor tbl 0x7214310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x6214310, [(1, 1)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 19), (12, -11), (18, 7), (20, -35), (27, -6), (28, -48), (30, -26), (42, 28), (44, 6), (45, 22), (50, 49), (52, 14), (63, -4), (66, -20), (70, 48), (75, -13), (78, 18), (99, -1), (102, 8), (105, -12), (110, -6), (117, -8), (125, -9), (130, -14), (153, -2), (165, 9), (195, 7)] := by
  change add (mul [(1, 1)] (minor tbl 0x6214310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x5214310, [(1, -7)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 54), (12, -39), (20, -63), (27, -6), (28, -48), (30, 2), (42, 28), (44, 6), (45, 22), (50, 42), (63, -4), (66, -20), (70, 48), (75, -13), (78, 32), (99, -1), (102, 8), (105, -12), (110, -6), (117, -8), (125, -9), (153, -2), (165, 9)] := by
  change add (mul [(1, -7)] (minor tbl 0x5214310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4214310, [(1, 6)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 24), (12, -27), (20, -39), (27, -6), (28, -48), (30, -10), (42, 28), (44, 18), (45, 22), (50, 48), (63, -4), (66, -14), (70, 48), (75, -13), (78, 32), (99, -1), (102, 8), (105, -12), (110, -18), (117, -8), (125, -9), (153, -2), (165, 9)] := by
  change add (mul [(1, 6)] (minor tbl 0x4214310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x3214310, [(1, -9)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 42), (12, -45), (20, -12), (27, -6), (28, -48), (30, 8), (42, 28), (45, 22), (50, -6), (63, -4), (66, 4), (70, 48), (75, -13), (78, 32), (99, -1), (102, 8), (105, -12), (117, -8), (153, -2)] := by
  change add (mul [(1, -9)] (minor tbl 0x3214310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x6217210, [(1, -10)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 42), (12, -55), (18, -20), (20, -12), (27, -6), (28, -48), (30, -2), (42, 18), (45, 32), (50, -6), (63, 6), (66, 44), (70, 48), (75, -13), (78, 32), (99, -11), (102, 8), (105, -22), (117, -8), (153, -2)] := by
  change add (mul [(1, -10)] (minor tbl 0x6217210)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x6216210, [(1, -11)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 42), (12, -33), (18, -64), (20, -12), (27, 16), (28, -48), (30, -46), (42, 18), (45, 10), (50, -6), (63, 6), (66, 44), (70, 48), (75, 9), (78, 32), (99, -11), (102, 8), (105, -22), (117, -8), (153, -2)] := by
  change add (mul [(1, -11)] (minor tbl 0x6216210)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x5216210, [(1, 6)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 42), (12, -51), (18, -46), (20, -12), (27, 16), (28, -48), (30, -40), (42, 24), (45, 4), (50, -6), (66, 44), (70, 48), (75, 9), (78, 32), (99, -11), (102, 8), (105, -16), (117, -8), (153, -2)] := by
  change add (mul [(1, 6)] (minor tbl 0x5216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x3216210, [(1, 2)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 42), (12, -49), (18, -42), (20, -12), (27, 16), (28, -48), (30, -36), (42, 24), (50, -6), (66, 44), (70, 48), (75, 11), (78, 32), (99, -11), (105, -16), (117, -8)] := by
  change add (mul [(1, 2)] (minor tbl 0x3216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x4215210, [(1, 8)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 26), (12, -17), (18, -58), (20, 4), (27, 16), (28, -32), (30, -28), (42, 32), (50, -6), (66, 44), (70, 32), (75, 11), (99, -11), (105, -16)] := by
  change add (mul [(1, 8)] (minor tbl 0x4215210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x3215210, [(1, -16)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -6), (12, -65), (18, 38), (20, 36), (30, -60), (50, -6), (66, 44), (75, 11), (99, -11)] := by
  change add (mul [(1, -16)] (minor tbl 0x3215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, 11)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 16), (12, -32), (18, 16), (20, -8), (30, -16), (50, 16)] := by
  change add (mul [(1, 11)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 8)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(20, 24)] := by
  change add (mul [(1, 8)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x981d6e301683202210000, scale := 24,
    factors := [(0, 0), (0, 0), (2, 0)], terms := tail_0 }

theorem all_checked : checked 8 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 24) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 8 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Pair3And0Rank4

#print axioms Pair3And0Rank4.all_checked
#print axioms Pair3And0Rank4.no_realization

namespace Pair3And1Rank3

private abbrev tbl := table 8 7 0x686d46329684202210000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(8, 2), (12, 3), (18, -2), (20, -4), (30, 4), (50, 2), (66, -4), (75, -1), (99, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x3215210 = [(8, 2), (12, 3), (18, -6), (20, -2), (27, 1), (28, -2), (30, 2), (42, 2), (70, 2), (105, -1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x3216210 = [(12, 1), (18, 2), (30, 2), (45, -2), (75, 1), (102, -4), (153, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x5216210 = [(12, -3), (18, 3), (30, 1), (42, 1), (45, -1), (63, -1), (105, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x6216210 = [(12, -2), (18, 4), (27, -2), (30, 4), (45, 2), (75, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x3217210 = [(12, -2), (18, -1), (30, 2), (44, 2), (52, -2), (66, 1), (78, 2), (110, -2), (130, 2), (195, -1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4217210 = [(12, 2), (18, -2), (30, 2), (44, -2), (52, 2), (66, 2), (78, 1), (102, -4), (110, 2), (130, -2), (153, 1), (165, -1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x6217210 = [(18, 3), (42, -4), (45, -1), (63, 1), (66, 1), (78, 1), (99, -1), (117, -1), (165, 1), (195, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x3214310 = [(8, -2), (12, 2), (20, -3), (30, -2), (44, 2), (50, 6), (66, -2), (110, -2), (125, -1), (165, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_12 : minor tbl 0x6214310 = [(8, -1), (12, -2), (20, -1), (30, 4), (50, 1), (68, 4), (75, -2), (102, -1), (125, 1), (170, -4), (255, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x7214310 = [(12, 3), (20, -2), (30, -2), (44, -3), (50, 2), (68, 2), (102, -2), (110, 4), (170, -2), (255, 1), (275, -1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_15 : minor tbl 0x3215310 = [(8, -2), (12, 4), (18, -2), (20, -3), (30, -4), (45, 1), (50, 2), (70, 4), (175, -1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x6215310 = [(8, 1), (12, -4), (20, -3), (30, 3), (42, 2), (68, 2), (70, 1), (75, -1), (102, 1), (105, -1), (175, 1), (238, -2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x3216310 = [(12, -2), (18, 2), (20, -1), (30, 2), (68, 2), (75, -2), (102, -2), (125, 1), (170, -2), (255, 1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x6216310 = [(8, 1), (12, -3), (18, 2), (20, -3), (30, 2), (50, 3), (75, -1), (102, 1), (125, -1), (153, -1), (255, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x7216310 = [(12, -1), (18, 1), (28, 2), (30, 2), (42, -2), (44, -1), (66, 1), (70, -2), (75, -1), (105, 1), (165, -1), (275, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x4316310 = [(12, -2), (20, 1), (30, 2), (66, 2), (68, 2), (110, 1), (125, -1), (165, -1), (170, -3), (275, 1), (374, -2), (425, 1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5316310 = [(12, -2), (18, 2), (20, -3), (30, 3), (45, -1), (50, 1), (68, 2), (75, 1), (102, -2), (125, -1), (170, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x6316310 = [(18, -2), (20, -2), (30, 2), (50, 4), (75, 2), (102, 4), (125, -4), (170, 2), (255, -2), (425, 2), (578, -2)] := by decide +kernel
private theorem minor_26 : minor tbl 0x4217310 = [(8, -2), (20, 2), (30, -2), (44, -3), (52, 2), (66, 4), (68, 2), (102, -2), (130, 1), (170, -2), (242, 2), (255, 1), (286, -2), (363, -1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x5217310 = [(8, -2), (18, 2), (20, 4), (30, -4), (44, -3), (50, -2), (52, 2), (66, 4), (75, 1), (78, -2), (99, -1), (130, 1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x6217310 = [(12, -2), (28, 2), (30, 1), (42, -2), (44, -1), (70, -2), (75, -1), (78, 2), (102, 2), (105, 1), (110, -1), (130, 1), (165, 1), (195, -1), (325, 1), (374, 2), (442, -2), (561, -1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x4317310 = [(8, 2), (20, 3), (44, -4), (50, -2), (110, 4), (170, -4), (242, 2), (425, 1), (605, -1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_31 : minor tbl 0x6215410 = [(8, -2), (12, -1), (20, 1), (28, 1), (30, -1), (42, 1), (50, -1), (68, 2), (70, 1), (102, 1), (238, -2)] := by decide +kernel
private theorem minor_32 : minor tbl 0x7215410 = [(20, -4), (28, 2), (30, -1), (50, 2), (68, 2), (102, 1), (110, -1), (154, 1), (238, -2)] := by decide +kernel
private theorem minor_33 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_34 : minor tbl 0x6315410 = [(8, -2), (12, 1), (18, 1), (20, -1), (30, 1), (44, 1), (66, -1), (68, 2), (102, -2), (110, -1), (170, 1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x7315410 = [(12, 2), (20, -2), (44, -2), (50, -1), (66, 1), (68, 2), (102, -2), (110, 2), (170, 1), (242, -1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x7216410 = [(12, 1), (18, 2), (28, -2), (30, -3), (42, -1), (44, 1), (66, -1), (70, 2), (102, 1), (153, -1), (165, 1), (255, 1), (275, -1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x4316410 = [(8, 1), (12, -2), (30, 2), (44, -1), (50, -1), (66, -1), (68, 1), (110, -1), (170, -1), (374, 2)] := by decide +kernel
private theorem minor_38 : minor tbl 0x5316410 = [(8, -1), (12, -2), (20, -1), (30, 2), (44, 1), (50, -1), (66, -1), (68, 3), (78, 2), (110, -1), (130, 1), (195, -1), (325, 1), (442, -2)] := by decide +kernel
private theorem minor_39 : minor tbl 0x6316410 = [(8, -1), (12, 1), (18, -2), (20, 1), (30, 2), (44, 1), (50, -1), (66, -2), (68, 1), (75, 1), (99, 1), (102, 3), (110, -2), (125, -1), (165, -2), (170, 2), (255, -1), (275, 1), (425, 1), (578, -2)] := by decide +kernel
private theorem minor_40 : minor tbl 0x7316410 = [(20, -1), (28, -2), (30, 2), (44, 1), (50, -1), (66, -4), (68, 2), (70, -1), (102, 2), (110, 1), (154, 2), (170, 1), (242, -1), (255, -1), (363, 1), (374, 1), (425, 1), (578, -2), (605, -1)] := by decide +kernel
private theorem minor_41 : minor tbl 0x5416410 = [(8, -3), (52, 1), (68, 3), (78, 1), (130, 1), (442, -2)] := by decide +kernel
private theorem minor_42 : minor tbl 0x7217410 = [(12, -2), (44, 2), (52, 2), (66, 2), (102, 2), (110, -4), (242, -2), (286, 1), (374, 2), (442, -2), (561, -1), (605, 1)] := by decide +kernel
private theorem minor_43 : minor tbl 0x4317410 = [(8, 5), (20, -2), (44, -4), (68, -2), (110, 2), (170, -1), (242, -1), (374, 2)] := by decide +kernel

private def tail_44 : List WeightedMinor := []
private theorem value_44 : sumTerms tbl tail_44 = [] := rfl
private def tail_43 : List WeightedMinor := (0x4317410, [(1, 180)]) :: tail_44
private theorem value_43 : sumTerms tbl tail_43 = [(8, 900), (20, -360), (44, -720), (68, -360), (110, 360), (170, -180), (242, -180), (374, 360)] := by
  change add (mul [(1, 180)] (minor tbl 0x4317410)) (sumTerms tbl tail_44) = _
  rw [minor_43, value_44] <;> decide +kernel
private def tail_42 : List WeightedMinor := (0x7217410, [(1, -264)]) :: tail_43
private theorem value_42 : sumTerms tbl tail_42 = [(8, 900), (12, 528), (20, -360), (44, -1248), (52, -528), (66, -528), (68, -360), (102, -528), (110, 1416), (170, -180), (242, 348), (286, -264), (374, -168), (442, 528), (561, 264), (605, -264)] := by
  change add (mul [(1, -264)] (minor tbl 0x7217410)) (sumTerms tbl tail_43) = _
  rw [minor_42, value_43] <;> decide +kernel
private def tail_41 : List WeightedMinor := (0x5416410, [(1, 352)]) :: tail_42
private theorem value_41 : sumTerms tbl tail_41 = [(8, -156), (12, 528), (20, -360), (44, -1248), (52, -176), (66, -528), (68, 696), (78, 352), (102, -528), (110, 1416), (130, 352), (170, -180), (242, 348), (286, -264), (374, -168), (442, -176), (561, 264), (605, -264)] := by
  change add (mul [(1, 352)] (minor tbl 0x5416410)) (sumTerms tbl tail_42) = _
  rw [minor_41, value_42] <;> decide +kernel
private def tail_40 : List WeightedMinor := (0x7316410, [(1, -504)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(8, -156), (12, 528), (20, 144), (28, 1008), (30, -1008), (44, -1752), (50, 504), (52, -176), (66, 1488), (68, -312), (70, 504), (78, 352), (102, -1536), (110, 912), (130, 352), (154, -1008), (170, -684), (242, 852), (255, 504), (286, -264), (363, -504), (374, -672), (425, -504), (442, -176), (561, 264), (578, 1008), (605, 240)] := by
  change add (mul [(1, -504)] (minor tbl 0x7316410)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x6316410, [(1, -378)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(8, 222), (12, 150), (18, 756), (20, -234), (28, 1008), (30, -1764), (44, -2130), (50, 882), (52, -176), (66, 2244), (68, -690), (70, 504), (75, -378), (78, 352), (99, -378), (102, -2670), (110, 1668), (125, 378), (130, 352), (154, -1008), (165, 756), (170, -1440), (242, 852), (255, 882), (275, -378), (286, -264), (363, -504), (374, -672), (425, -882), (442, -176), (561, 264), (578, 1764), (605, 240)] := by
  change add (mul [(1, -378)] (minor tbl 0x6316410)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x5316410, [(1, -352)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, 574), (12, 854), (18, 756), (20, 118), (28, 1008), (30, -2468), (44, -2482), (50, 1234), (52, -176), (66, 2596), (68, -1746), (70, 504), (75, -378), (78, -352), (99, -378), (102, -2670), (110, 2020), (125, 378), (154, -1008), (165, 756), (170, -1440), (195, 352), (242, 852), (255, 882), (275, -378), (286, -264), (325, -352), (363, -504), (374, -672), (425, -882), (442, 528), (561, 264), (578, 1764), (605, 240)] := by
  change add (mul [(1, -352)] (minor tbl 0x5316410)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x4316410, [(1, -1050)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, -476), (12, 2954), (18, 756), (20, 118), (28, 1008), (30, -4568), (44, -1432), (50, 2284), (52, -176), (66, 3646), (68, -2796), (70, 504), (75, -378), (78, -352), (99, -378), (102, -2670), (110, 3070), (125, 378), (154, -1008), (165, 756), (170, -390), (195, 352), (242, 852), (255, 882), (275, -378), (286, -264), (325, -352), (363, -504), (374, -2772), (425, -882), (442, 528), (561, 264), (578, 1764), (605, 240)] := by
  change add (mul [(1, -1050)] (minor tbl 0x4316410)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x7216410, [(1, 1080)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, -476), (12, 4034), (18, 2916), (20, 118), (28, -1152), (30, -7808), (42, -1080), (44, -352), (50, 2284), (52, -176), (66, 2566), (68, -2796), (70, 2664), (75, -378), (78, -352), (99, -378), (102, -1590), (110, 3070), (125, 378), (153, -1080), (154, -1008), (165, 1836), (170, -390), (195, 352), (242, 852), (255, 1962), (275, -1458), (286, -264), (325, -352), (363, -504), (374, -2772), (425, -882), (442, 528), (561, 264), (578, 1764), (605, 240)] := by
  change add (mul [(1, 1080)] (minor tbl 0x7216410)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x7315410, [(1, 228)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, -476), (12, 4490), (18, 2916), (20, -338), (28, -1152), (30, -7808), (42, -1080), (44, -808), (50, 2056), (52, -176), (66, 2794), (68, -2340), (70, 2664), (75, -378), (78, -352), (99, -378), (102, -2046), (110, 3526), (125, 378), (153, -1080), (154, -1008), (165, 1836), (170, -162), (195, 352), (242, 624), (255, 1962), (275, -1458), (286, -264), (325, -352), (363, -504), (374, -2772), (425, -882), (442, 528), (561, 264), (578, 1764), (605, 240)] := by
  change add (mul [(1, 228)] (minor tbl 0x7315410)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x6315410, [(1, 1660)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, -3796), (12, 6150), (18, 4576), (20, -1998), (28, -1152), (30, -6148), (42, -1080), (44, 852), (50, 2056), (52, -176), (66, 1134), (68, 980), (70, 2664), (75, -378), (78, -352), (99, -378), (102, -5366), (110, 1866), (125, 378), (153, -1080), (154, -1008), (165, 1836), (170, 1498), (195, 352), (242, 624), (255, 1962), (275, -1458), (286, -264), (325, -352), (363, -504), (374, -2772), (425, -882), (442, 528), (561, 264), (578, 1764), (605, 240)] := by
  change add (mul [(1, 1660)] (minor tbl 0x6315410)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x4315410, [(1, -372)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, -3796), (12, 5034), (18, 4576), (20, -1998), (28, -1152), (30, -6148), (42, -1080), (44, 1968), (50, 2056), (52, 568), (66, 1134), (68, 980), (70, 2664), (75, -378), (78, -352), (99, -378), (102, -5366), (110, 1866), (125, 378), (130, 372), (153, -1080), (154, -1008), (165, 1836), (170, 1498), (195, 352), (242, 624), (255, 1962), (275, -1458), (286, -1008), (325, -352), (363, -504), (374, -2772), (425, -882), (442, 528), (561, 264), (578, 1764), (605, 240)] := by
  change add (mul [(1, -372)] (minor tbl 0x4315410)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x7215410, [(1, 642)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, -3796), (12, 5034), (18, 4576), (20, -4566), (28, 132), (30, -6790), (42, -1080), (44, 1968), (50, 3340), (52, 568), (66, 1134), (68, 2264), (70, 2664), (75, -378), (78, -352), (99, -378), (102, -4724), (110, 1224), (125, 378), (130, 372), (153, -1080), (154, -366), (165, 1836), (170, 1498), (195, 352), (238, -1284), (242, 624), (255, 1962), (275, -1458), (286, -1008), (325, -352), (363, -504), (374, -2772), (425, -882), (442, 528), (561, 264), (578, 1764), (605, 240)] := by
  change add (mul [(1, 642)] (minor tbl 0x7215410)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x6215410, [(1, 10)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -3816), (12, 5024), (18, 4576), (20, -4556), (28, 142), (30, -6800), (42, -1070), (44, 1968), (50, 3330), (52, 568), (66, 1134), (68, 2284), (70, 2674), (75, -378), (78, -352), (99, -378), (102, -4714), (110, 1224), (125, 378), (130, 372), (153, -1080), (154, -366), (165, 1836), (170, 1498), (195, 352), (238, -1304), (242, 624), (255, 1962), (275, -1458), (286, -1008), (325, -352), (363, -504), (374, -2772), (425, -882), (442, 528), (561, 264), (578, 1764), (605, 240)] := by
  change add (mul [(1, 10)] (minor tbl 0x6215410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x4215410, [(1, 866)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, -3816), (12, 5024), (18, 4576), (20, -7154), (28, 2740), (30, -6800), (42, -1070), (44, 1968), (50, 3330), (52, -1164), (66, 1134), (68, 2284), (70, 2674), (75, -378), (78, -1218), (99, -378), (102, -4714), (110, 1224), (125, 378), (130, 2104), (153, -1080), (154, -366), (165, 1836), (170, 1498), (195, 352), (238, -1304), (242, 624), (255, 1962), (275, -1458), (286, -1008), (325, -352), (363, -504), (374, -2772), (425, -882), (442, 528), (561, 264), (578, 1764), (605, 240)] := by
  change add (mul [(1, 866)] (minor tbl 0x4215410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x4317310, [(1, 240)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -3336), (12, 5024), (18, 4576), (20, -6434), (28, 2740), (30, -6800), (42, -1070), (44, 1008), (50, 2850), (52, -1164), (66, 1134), (68, 2284), (70, 2674), (75, -378), (78, -1218), (99, -378), (102, -4714), (110, 2184), (125, 378), (130, 2104), (153, -1080), (154, -366), (165, 1836), (170, 538), (195, 352), (238, -1304), (242, 1104), (255, 1962), (275, -1458), (286, -1008), (325, -352), (363, -504), (374, -2772), (425, -642), (442, 528), (561, 264), (578, 1764)] := by
  change add (mul [(1, 240)] (minor tbl 0x4317310)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x6217310, [(1, 264)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -3336), (12, 4496), (18, 4576), (20, -6434), (28, 3268), (30, -6536), (42, -1598), (44, 744), (50, 2850), (52, -1164), (66, 1134), (68, 2284), (70, 2146), (75, -642), (78, -690), (99, -378), (102, -4186), (105, 264), (110, 1920), (125, 378), (130, 2368), (153, -1080), (154, -366), (165, 2100), (170, 538), (195, 88), (238, -1304), (242, 1104), (255, 1962), (275, -1458), (286, -1008), (325, -88), (363, -504), (374, -2244), (425, -642), (578, 1764)] := by
  change add (mul [(1, 264)] (minor tbl 0x6217310)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x5217310, [(1, 220)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -3776), (12, 4496), (18, 5016), (20, -5554), (28, 3268), (30, -7416), (42, -1598), (44, 84), (50, 2410), (52, -724), (66, 2014), (68, 2284), (70, 2146), (75, -422), (78, -1130), (99, -598), (102, -4186), (105, 264), (110, 1920), (125, 378), (130, 2588), (153, -1080), (154, -366), (165, 2100), (170, 538), (195, 88), (238, -1304), (242, 1104), (255, 1962), (275, -1458), (286, -1008), (325, -88), (363, -504), (374, -2244), (425, -642), (578, 1764)] := by
  change add (mul [(1, 220)] (minor tbl 0x5217310)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x4217310, [(1, -504)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -2768), (12, 4496), (18, 5016), (20, -6562), (28, 3268), (30, -6408), (42, -1598), (44, 1596), (50, 2410), (52, -1732), (66, -2), (68, 1276), (70, 2146), (75, -422), (78, -1130), (99, -598), (102, -3178), (105, 264), (110, 1920), (125, 378), (130, 2084), (153, -1080), (154, -366), (165, 2100), (170, 1546), (195, 88), (238, -1304), (242, 96), (255, 1458), (275, -1458), (325, -88), (374, -2244), (425, -642), (578, 1764)] := by
  change add (mul [(1, -504)] (minor tbl 0x4217310)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x6316310, [(1, 882)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, -2768), (12, 4496), (18, 3252), (20, -8326), (28, 3268), (30, -4644), (42, -1598), (44, 1596), (50, 5938), (52, -1732), (66, -2), (68, 1276), (70, 2146), (75, 1342), (78, -1130), (99, -598), (102, 350), (105, 264), (110, 1920), (125, -3150), (130, 2084), (153, -1080), (154, -366), (165, 2100), (170, 3310), (195, 88), (238, -1304), (242, 96), (255, -306), (275, -1458), (325, -88), (374, -2244), (425, 1122)] := by
  change add (mul [(1, 882)] (minor tbl 0x6316310)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5316310, [(1, -1468)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, -2768), (12, 7432), (18, 316), (20, -3922), (28, 3268), (30, -9048), (42, -1598), (44, 1596), (45, 1468), (50, 4470), (52, -1732), (66, -2), (68, -1660), (70, 2146), (75, -126), (78, -1130), (99, -598), (102, 3286), (105, 264), (110, 1920), (125, -1682), (130, 2084), (153, -1080), (154, -366), (165, 2100), (170, 1842), (195, 88), (238, -1304), (242, 96), (255, -306), (275, -1458), (325, -88), (374, -2244), (425, 1122)] := by
  change add (mul [(1, -1468)] (minor tbl 0x5316310)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x4316310, [(1, -1122)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, -2768), (12, 9676), (18, 316), (20, -5044), (28, 3268), (30, -11292), (42, -1598), (44, 1596), (45, 1468), (50, 4470), (52, -1732), (66, -2246), (68, -3904), (70, 2146), (75, -126), (78, -1130), (99, -598), (102, 3286), (105, 264), (110, 798), (125, -560), (130, 2084), (153, -1080), (154, -366), (165, 3222), (170, 5208), (195, 88), (238, -1304), (242, 96), (255, -306), (275, -2580), (325, -88)] := by
  change add (mul [(1, -1122)] (minor tbl 0x4316310)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x7216310, [(1, 1626)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, -2768), (12, 8050), (18, 1942), (20, -5044), (28, 6520), (30, -8040), (42, -4850), (44, -30), (45, 1468), (50, 4470), (52, -1732), (66, -620), (68, -3904), (70, -1106), (75, -1752), (78, -1130), (99, -598), (102, 3286), (105, 1890), (110, 798), (125, -560), (130, 2084), (153, -1080), (154, -366), (165, 1596), (170, 5208), (195, 88), (238, -1304), (242, 96), (255, -306), (275, -954), (325, -88)] := by
  change add (mul [(1, 1626)] (minor tbl 0x7216310)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x6216310, [(1, 671)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, -2097), (12, 6037), (18, 3284), (20, -7057), (28, 6520), (30, -6698), (42, -4850), (44, -30), (45, 1468), (50, 6483), (52, -1732), (66, -620), (68, -3904), (70, -1106), (75, -2423), (78, -1130), (99, -598), (102, 3957), (105, 1890), (110, 798), (125, -1231), (130, 2084), (153, -1751), (154, -366), (165, 1596), (170, 5208), (195, 88), (238, -1304), (242, 96), (255, 365), (275, -954), (325, -88)] := by
  change add (mul [(1, 671)] (minor tbl 0x6216310)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x3216310, [(1, -2380)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, -2097), (12, 10797), (18, -1476), (20, -4677), (28, 6520), (30, -11458), (42, -4850), (44, -30), (45, 1468), (50, 6483), (52, -1732), (66, -620), (68, -8664), (70, -1106), (75, 2337), (78, -1130), (99, -598), (102, 8717), (105, 1890), (110, 798), (125, -3611), (130, 2084), (153, -1751), (154, -366), (165, 1596), (170, 9968), (195, 88), (238, -1304), (242, 96), (255, -2015), (275, -954), (325, -88)] := by
  change add (mul [(1, -2380)] (minor tbl 0x3216310)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x4315310, [(1, 88)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, -2273), (12, 10973), (18, -1476), (20, -4325), (28, 6520), (30, -11370), (42, -4850), (44, 146), (45, 1468), (50, 6307), (52, -1732), (66, -796), (68, -8664), (70, -1106), (75, 2337), (78, -1130), (99, -598), (102, 8717), (105, 1890), (110, 886), (125, -3611), (130, 1732), (153, -1751), (154, -366), (165, 1596), (170, 9968), (195, 88), (238, -1304), (242, 96), (255, -2015), (275, -954)] := by
  change add (mul [(1, 88)] (minor tbl 0x4315310)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x6215310, [(1, -652)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, -2925), (12, 13581), (18, -1476), (20, -2369), (28, 6520), (30, -13326), (42, -6154), (44, 146), (45, 1468), (50, 6307), (52, -1732), (66, -796), (68, -9968), (70, -1758), (75, 2989), (78, -1130), (99, -598), (102, 8065), (105, 2542), (110, 886), (125, -3611), (130, 1732), (153, -1751), (154, -366), (165, 1596), (170, 9968), (175, -652), (195, 88), (242, 96), (255, -2015), (275, -954)] := by
  change add (mul [(1, -652)] (minor tbl 0x6215310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x5215310, [(1, -535)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, -250), (12, 11441), (18, -2011), (20, -3439), (28, 5450), (30, -12256), (42, -5084), (44, 146), (45, 1468), (50, 6307), (52, -1732), (66, -796), (68, -9968), (70, -2293), (75, 2989), (78, -1130), (99, -598), (102, 8065), (105, 2542), (110, 886), (125, -3611), (130, 1732), (153, -1751), (154, -366), (165, 1596), (170, 9968), (175, -652), (195, 88), (242, 96), (255, -2015), (275, -954)] := by
  change add (mul [(1, -535)] (minor tbl 0x5215310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x4215310, [(1, -183)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 665), (12, 11075), (18, -2011), (20, -3805), (28, 5084), (30, -11890), (42, -5084), (44, -220), (45, 1468), (50, 6307), (52, -2098), (66, -979), (68, -9968), (70, -2476), (75, 2989), (78, -764), (99, -598), (102, 8065), (105, 2542), (110, 886), (125, -3611), (130, 2098), (153, -1751), (165, 1596), (170, 9968), (175, -652), (195, -95), (242, 96), (255, -2015), (275, -954)] := by
  change add (mul [(1, -183)] (minor tbl 0x4215310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x3215310, [(1, -652)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 1969), (12, 8467), (18, -707), (20, -1849), (28, 5084), (30, -9282), (42, -5084), (44, -220), (45, 816), (50, 5003), (52, -2098), (66, -979), (68, -9968), (70, -5084), (75, 2989), (78, -764), (99, -598), (102, 8065), (105, 2542), (110, 886), (125, -3611), (130, 2098), (153, -1751), (165, 1596), (170, 9968), (195, -95), (242, 96), (255, -2015), (275, -954)] := by
  change add (mul [(1, -652)] (minor tbl 0x3215310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4314310, [(1, 48)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 1873), (12, 8467), (18, -707), (20, -1657), (28, 5084), (30, -9282), (42, -5084), (44, -28), (45, 816), (50, 4907), (52, -2098), (66, -979), (68, -9968), (70, -5084), (75, 2989), (78, -764), (99, -598), (102, 8065), (105, 2542), (110, 982), (125, -3611), (130, 2098), (153, -1751), (165, 1596), (170, 9968), (195, -95), (255, -2015), (275, -954)] := by
  change add (mul [(1, 48)] (minor tbl 0x4314310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x7214310, [(1, -954)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 1873), (12, 5605), (18, -707), (20, 251), (28, 5084), (30, -7374), (42, -5084), (44, 2834), (45, 816), (50, 2999), (52, -2098), (66, -979), (68, -11876), (70, -5084), (75, 2989), (78, -764), (99, -598), (102, 9973), (105, 2542), (110, -2834), (125, -3611), (130, 2098), (153, -1751), (165, 1596), (170, 11876), (195, -95), (255, -2969)] := by
  change add (mul [(1, -954)] (minor tbl 0x7214310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x6214310, [(1, 2969)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, -1096), (12, -333), (18, -707), (20, -2718), (28, 5084), (30, 4502), (42, -5084), (44, 2834), (45, 816), (50, 5968), (52, -2098), (66, -979), (70, -5084), (75, -2949), (78, -764), (99, -598), (102, 7004), (105, 2542), (110, -2834), (125, -642), (130, 2098), (153, -1751), (165, 1596), (195, -95)] := by
  change add (mul [(1, 2969)] (minor tbl 0x6214310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x4214310, [(1, 274)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, -2466), (12, 215), (18, -707), (20, -1622), (28, 5084), (30, 3954), (42, -5084), (44, 3382), (45, 816), (50, 6242), (52, -2098), (66, -705), (70, -5084), (75, -2949), (78, -764), (99, -598), (102, 7004), (105, 2542), (110, -3382), (125, -642), (130, 2098), (153, -1751), (165, 1596), (195, -95)] := by
  change add (mul [(1, 274)] (minor tbl 0x4214310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x3214310, [(1, -642)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, -1182), (12, -1069), (18, -707), (20, 304), (28, 5084), (30, 5238), (42, -5084), (44, 2098), (45, 816), (50, 2390), (52, -2098), (66, 579), (70, -5084), (75, -2949), (78, -764), (99, -598), (102, 7004), (105, 2542), (110, -2098), (130, 2098), (153, -1751), (165, 954), (195, -95)] := by
  change add (mul [(1, -642)] (minor tbl 0x3214310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x6217210, [(1, -1764)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, -1182), (12, -1069), (18, -5999), (20, 304), (28, 5084), (30, 5238), (42, 1972), (44, 2098), (45, 2580), (50, 2390), (52, -2098), (63, -1764), (66, -1185), (70, -5084), (75, -2949), (78, -2528), (99, 1166), (102, 7004), (105, 2542), (110, -2098), (117, 1764), (130, 2098), (153, -1751), (165, -810), (195, -1859)] := by
  change add (mul [(1, -1764)] (minor tbl 0x6217210)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4217210, [(1, -810)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, -1182), (12, -2689), (18, -4379), (20, 304), (28, 5084), (30, 3618), (42, 1972), (44, 3718), (45, 2580), (50, 2390), (52, -3718), (63, -1764), (66, -2805), (70, -5084), (75, -2949), (78, -3338), (99, 1166), (102, 10244), (105, 2542), (110, -3718), (117, 1764), (130, 3718), (153, -2561), (195, -1859)] := by
  change add (mul [(1, -810)] (minor tbl 0x4217210)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x3217210, [(1, -1859)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, -1182), (12, 1029), (18, -2520), (20, 304), (28, 5084), (30, -100), (42, 1972), (45, 2580), (50, 2390), (63, -1764), (66, -4664), (70, -5084), (75, -2949), (78, -7056), (99, 1166), (102, 10244), (105, 2542), (117, 1764), (153, -2561)] := by
  change add (mul [(1, -1859)] (minor tbl 0x3217210)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x6216210, [(1, 389)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, -1182), (12, 251), (18, -964), (20, 304), (27, -778), (28, 5084), (30, 1456), (42, 1972), (45, 3358), (50, 2390), (63, -1764), (66, -4664), (70, -5084), (75, -3727), (78, -7056), (99, 1166), (102, 10244), (105, 2542), (117, 1764), (153, -2561)] := by
  change add (mul [(1, 389)] (minor tbl 0x6216210)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x5216210, [(1, -1764)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -1182), (12, 5543), (18, -6256), (20, 304), (27, -778), (28, 5084), (30, -308), (42, 208), (45, 5122), (50, 2390), (66, -4664), (70, -5084), (75, -3727), (78, -7056), (99, 1166), (102, 10244), (105, 778), (117, 1764), (153, -2561)] := by
  change add (mul [(1, -1764)] (minor tbl 0x5216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x3216210, [(1, 2561)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -1182), (12, 8104), (18, -1134), (20, 304), (27, -778), (28, 5084), (30, 4814), (42, 208), (50, 2390), (66, -4664), (70, -5084), (75, -1166), (78, -7056), (99, 1166), (105, 778), (117, 1764)] := by
  change add (mul [(1, 2561)] (minor tbl 0x3216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x4215210, [(1, -1764)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 2346), (12, 1048), (18, 2394), (20, -3224), (27, -778), (28, 1556), (30, 3050), (42, -1556), (50, 2390), (66, -4664), (70, -1556), (75, -1166), (99, 1166), (105, 778)] := by
  change add (mul [(1, -1764)] (minor tbl 0x4215210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x3215210, [(1, 778)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 3902), (12, 3382), (18, -2274), (20, -4780), (30, 4606), (50, 2390), (66, -4664), (75, -1166), (99, 1166)] := by
  change add (mul [(1, 778)] (minor tbl 0x3215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, -1166)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 1570), (12, -116), (18, 58), (20, -116), (30, -58), (50, 58)] := by
  change add (mul [(1, -1166)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 29)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 1512)] := by
  change add (mul [(1, 29)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x686d46329684202210000, scale := 1512,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 8 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 1512) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 8 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Pair3And1Rank3

#print axioms Pair3And1Rank3.all_checked
#print axioms Pair3And1Rank3.no_realization

namespace Pair4And1Rank0

private abbrev tbl := table 8 7 0xb6140329684202218000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(8, 2), (12, 3), (18, -2), (20, -4), (30, 4), (50, 2), (66, -4), (75, -1), (99, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x3215210 = [(8, 2), (12, 3), (18, -6), (20, -2), (27, 1), (28, -2), (30, 2), (42, 2), (70, 2), (105, -1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x3216210 = [(12, -3), (18, 3), (30, 1), (42, 1), (45, -1), (63, -1), (105, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x5216210 = [(12, 1), (18, 2), (42, 2), (63, -2), (102, -4), (147, 1), (153, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x6216210 = [(12, -2), (18, 4), (27, -2), (42, 4), (63, 2), (147, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x3217210 = [(12, -2), (18, -1), (30, 2), (44, 2), (52, -2), (66, 1), (78, 2), (110, -2), (130, 2), (195, -1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4217210 = [(12, 2), (18, -2), (30, 2), (44, -2), (52, 2), (66, 2), (78, 1), (102, -4), (110, 2), (130, -2), (153, 1), (165, -1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x5217210 = [(12, 2), (18, -2), (30, -4), (42, 2), (44, -2), (45, 1), (52, 2), (66, 2), (78, 1), (154, 2), (182, -2), (231, -1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x6217210 = [(12, -4), (18, 4), (63, -1), (66, 1), (78, 1), (99, -1), (117, -1), (231, 1), (273, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_12 : minor tbl 0x6214310 = [(8, 3), (12, -3), (20, -4), (28, -1), (30, 4), (42, 1), (50, 1), (75, -1), (105, -1), (175, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_14 : minor tbl 0x3215310 = [(8, -2), (12, 4), (18, -2), (20, -3), (30, -4), (45, 1), (50, 2), (70, 4), (175, -1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x6215310 = [(8, 1), (12, -1), (28, -3), (30, 1), (42, 3), (68, 2), (70, 1), (102, -2), (105, -2), (170, -2), (245, 1), (255, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x7215310 = [(12, 3), (20, 2), (28, -2), (30, -4), (44, -3), (50, -2), (70, 2), (75, 1), (110, 2), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x3216310 = [(8, 2), (12, -4), (18, 2), (20, -3), (30, 3), (50, 1), (70, -1), (75, -1), (105, -1), (175, 1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x4216310 = [(8, 1), (12, -3), (18, 2), (20, -1), (28, -1), (30, 1), (66, 1), (70, 1), (99, -1), (105, -1), (231, 1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x5216310 = [(8, -1), (12, -1), (18, 3), (20, 1), (27, -1), (28, -1), (63, 1), (68, 2), (70, 1), (102, -2), (105, -1), (170, -2), (255, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x7216310 = [(8, 2), (12, -3), (18, 1), (20, -2), (30, 2), (42, 1), (44, -1), (66, 1), (105, -1), (110, 1), (154, -1), (165, -1), (385, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x4316310 = [(8, 2), (12, -2), (20, -2), (30, 2), (44, -2), (66, 2), (70, 1), (110, 1), (165, -1), (175, -1), (385, 1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5217310 = [(8, -2), (18, 2), (20, 4), (30, -4), (44, -3), (50, -2), (52, 2), (66, 4), (75, 1), (78, -2), (99, -1), (130, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x6317310 = [(8, -2), (12, 2), (20, -1), (30, 1), (44, 2), (66, -2), (70, 1), (175, -1), (385, 1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_27 : minor tbl 0x6215410 = [(8, 2), (12, 1), (20, -1), (28, -1), (30, -1), (42, 1), (68, -2), (70, -1), (98, 1), (102, -1), (170, 2)] := by decide +kernel
private theorem minor_28 : minor tbl 0x7215410 = [(20, -4), (28, 2), (30, -1), (50, 2), (68, 2), (102, 1), (110, -1), (154, 1), (238, -2)] := by decide +kernel
private theorem minor_29 : minor tbl 0x6315410 = [(8, 2), (12, -1), (18, 1), (20, 1), (42, 1), (44, -1), (66, -1), (68, -2), (154, -1), (170, -1), (374, 2)] := by decide +kernel
private theorem minor_30 : minor tbl 0x7315410 = [(12, 2), (20, -2), (44, -2), (50, -1), (66, 1), (68, 2), (102, -2), (110, 2), (170, 1), (242, -1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x5216410 = [(8, 1), (18, 2), (20, -1), (28, 1), (30, -1), (42, -1), (68, -2), (70, -1), (78, 1), (102, -1), (117, -1), (170, 2), (273, 1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x4316410 = [(8, 2), (12, -2), (20, -2), (28, 1), (30, 2), (44, 1), (66, -1), (70, -1), (154, -1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x6316410 = [(8, -2), (12, 4), (18, -2), (28, 3), (42, 1), (44, 1), (66, -2), (70, 1), (98, -1), (99, 1), (105, 1), (154, -2), (231, -2), (245, -1), (539, 1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x5416410 = [(8, 3), (52, -1), (68, -3), (78, 1), (182, 1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x4217410 = [(8, 2), (12, -2), (20, -2), (44, -2), (52, 3), (66, 2), (68, -2), (102, -1), (110, -1), (170, 2)] := by decide +kernel
private theorem minor_36 : minor tbl 0x6217410 = [(8, -2), (12, 2), (20, 2), (30, -2), (42, -1), (44, 2), (52, -1), (66, -2), (78, 1), (110, -1), (165, 1), (182, 1), (231, 1), (385, -1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x4317410 = [(8, 5), (20, -2), (44, -4), (68, -2), (110, 2), (170, -1), (242, -1), (374, 2)] := by decide +kernel
private theorem minor_38 : minor tbl 0x6417410 = [(8, -2), (12, 2), (28, -1), (44, 2), (66, -2), (68, -1), (102, 1), (154, 1), (238, 1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x5216510 = [(8, 1), (18, 2), (42, -2), (68, -2), (98, -1), (102, -1), (238, 2)] := by decide +kernel
private theorem minor_40 : minor tbl 0x7216510 = [(8, -2), (18, 2), (28, 2), (30, 1), (42, -3), (44, 1), (45, -1), (66, -1), (105, 1), (231, 1), (539, -1)] := by decide +kernel

private def tail_41 : List WeightedMinor := []
private theorem value_41 : sumTerms tbl tail_41 = [] := rfl
private def tail_40 : List WeightedMinor := (0x7216510, [(1, 114)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(8, -228), (18, 228), (28, 228), (30, 114), (42, -342), (44, 114), (45, -114), (66, -114), (105, 114), (231, 114), (539, -114)] := by
  change add (mul [(1, 114)] (minor tbl 0x7216510)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x5216510, [(1, 666)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(8, 438), (18, 1560), (28, 228), (30, 114), (42, -1674), (44, 114), (45, -114), (66, -114), (68, -1332), (98, -666), (102, -666), (105, 114), (231, 114), (238, 1332), (539, -114)] := by
  change add (mul [(1, 666)] (minor tbl 0x5216510)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x6417410, [(1, -504)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, 1446), (12, -1008), (18, 1560), (28, 732), (30, 114), (42, -1674), (44, -894), (45, -114), (66, 894), (68, -828), (98, -666), (102, -1170), (105, 114), (154, -504), (231, 114), (238, 828), (539, -114)] := by
  change add (mul [(1, -504)] (minor tbl 0x6417410)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x4317410, [(1, -672)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, -1914), (12, -1008), (18, 1560), (20, 1344), (28, 732), (30, 114), (42, -1674), (44, 1794), (45, -114), (66, 894), (68, 516), (98, -666), (102, -1170), (105, 114), (110, -1344), (154, -504), (170, 672), (231, 114), (238, 828), (242, 672), (374, -1344), (539, -114)] := by
  change add (mul [(1, -672)] (minor tbl 0x4317410)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x6217410, [(1, 798)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, -3510), (12, 588), (18, 1560), (20, 2940), (28, 732), (30, -1482), (42, -2472), (44, 3390), (45, -114), (52, -798), (66, -702), (68, 516), (78, 798), (98, -666), (102, -1170), (105, 114), (110, -2142), (154, -504), (165, 798), (170, 672), (182, 798), (231, 912), (238, 828), (242, 672), (374, -1344), (385, -798), (539, -114)] := by
  change add (mul [(1, 798)] (minor tbl 0x6217410)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x4217410, [(1, -294)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, -4098), (12, 1176), (18, 1560), (20, 3528), (28, 732), (30, -1482), (42, -2472), (44, 3978), (45, -114), (52, -1680), (66, -1290), (68, 1104), (78, 798), (98, -666), (102, -876), (105, 114), (110, -1848), (154, -504), (165, 798), (170, 84), (182, 798), (231, 912), (238, 828), (242, 672), (374, -1344), (385, -798), (539, -114)] := by
  change add (mul [(1, -294)] (minor tbl 0x4217410)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x5416410, [(1, -504)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, -5610), (12, 1176), (18, 1560), (20, 3528), (28, 732), (30, -1482), (42, -2472), (44, 3978), (45, -114), (52, -1176), (66, -1290), (68, 2616), (78, 294), (98, -666), (102, -876), (105, 114), (110, -1848), (154, -504), (165, 798), (170, 84), (182, 294), (231, 912), (238, 828), (242, 672), (374, -1344), (385, -798), (539, -114)] := by
  change add (mul [(1, -504)] (minor tbl 0x5416410)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x6316410, [(1, 114)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, -5838), (12, 1632), (18, 1332), (20, 3528), (28, 1074), (30, -1482), (42, -2358), (44, 4092), (45, -114), (52, -1176), (66, -1518), (68, 2616), (70, 114), (78, 294), (98, -780), (99, 114), (102, -876), (105, 228), (110, -1848), (154, -732), (165, 798), (170, 84), (182, 294), (231, 684), (238, 828), (242, 672), (245, -114), (374, -1344), (385, -798)] := by
  change add (mul [(1, 114)] (minor tbl 0x6316410)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x4316410, [(1, 1378)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, -3082), (12, -1124), (18, 1332), (20, 772), (28, 2452), (30, 1274), (42, -2358), (44, 5470), (45, -114), (52, -1176), (66, -2896), (68, 2616), (70, -1264), (78, 294), (98, -780), (99, 114), (102, -876), (105, 228), (110, -1848), (154, -2110), (165, 798), (170, 84), (182, 294), (231, 684), (238, 828), (242, 672), (245, -114), (374, -1344), (385, -798)] := by
  change add (mul [(1, 1378)] (minor tbl 0x4316410)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x5216410, [(1, -264)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -3346), (12, -1124), (18, 804), (20, 1036), (28, 2188), (30, 1538), (42, -2094), (44, 5470), (45, -114), (52, -1176), (66, -2896), (68, 3144), (70, -1000), (78, 30), (98, -780), (99, 114), (102, -612), (105, 228), (110, -1848), (117, 264), (154, -2110), (165, 798), (170, -444), (182, 294), (231, 684), (238, 828), (242, 672), (245, -114), (273, -264), (374, -1344), (385, -798)] := by
  change add (mul [(1, -264)] (minor tbl 0x5216410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x7315410, [(1, -504)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, -3346), (12, -2132), (18, 804), (20, 2044), (28, 2188), (30, 1538), (42, -2094), (44, 6478), (45, -114), (50, 504), (52, -1176), (66, -3400), (68, 2136), (70, -1000), (78, 30), (98, -780), (99, 114), (102, 396), (105, 228), (110, -2856), (117, 264), (154, -2110), (165, 798), (170, -948), (182, 294), (231, 684), (238, 828), (242, 1176), (245, -114), (273, -264), (374, -1344), (385, -798)] := by
  change add (mul [(1, -504)] (minor tbl 0x7315410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x6315410, [(1, 672)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -2002), (12, -2804), (18, 1476), (20, 2716), (28, 2188), (30, 1538), (42, -1422), (44, 5806), (45, -114), (50, 504), (52, -1176), (66, -4072), (68, 792), (70, -1000), (78, 30), (98, -780), (99, 114), (102, 396), (105, 228), (110, -2856), (117, 264), (154, -2782), (165, 798), (170, -1620), (182, 294), (231, 684), (238, 828), (242, 1176), (245, -114), (273, -264), (385, -798)] := by
  change add (mul [(1, 672)] (minor tbl 0x6315410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x7215410, [(1, 414)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -2002), (12, -2804), (18, 1476), (20, 1060), (28, 3016), (30, 1124), (42, -1422), (44, 5806), (45, -114), (50, 1332), (52, -1176), (66, -4072), (68, 1620), (70, -1000), (78, 30), (98, -780), (99, 114), (102, 810), (105, 228), (110, -3270), (117, 264), (154, -2368), (165, 798), (170, -1620), (182, 294), (231, 684), (242, 1176), (245, -114), (273, -264), (385, -798)] := by
  change add (mul [(1, 414)] (minor tbl 0x7215410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x6215410, [(1, 810)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -382), (12, -1994), (18, 1476), (20, 250), (28, 2206), (30, 314), (42, -612), (44, 5806), (45, -114), (50, 1332), (52, -1176), (66, -4072), (70, -1810), (78, 30), (98, 30), (99, 114), (105, 228), (110, -3270), (117, 264), (154, -2368), (165, 798), (182, 294), (231, 684), (242, 1176), (245, -114), (273, -264), (385, -798)] := by
  change add (mul [(1, 810)] (minor tbl 0x6215410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x4215410, [(1, -615)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -382), (12, -1994), (18, 1476), (20, 2095), (28, 361), (30, 314), (42, -612), (44, 5806), (45, -114), (50, 1332), (52, 54), (66, -4072), (70, -1810), (78, 645), (98, 30), (99, 114), (105, 228), (110, -3270), (117, 264), (130, -1230), (154, -2368), (165, 798), (182, 294), (231, 684), (242, 1176), (245, -114), (273, -264), (385, -798)] := by
  change add (mul [(1, -615)] (minor tbl 0x4215410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x6317310, [(1, -672)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 962), (12, -3338), (18, 1476), (20, 2767), (28, 361), (30, -358), (42, -612), (44, 4462), (45, -114), (50, 1332), (52, 54), (66, -2728), (70, -2482), (78, 645), (98, 30), (99, 114), (105, 228), (110, -3270), (117, 264), (130, -1230), (154, -2368), (165, 798), (175, 672), (182, 294), (231, 684), (242, 1176), (245, -114), (273, -264), (385, -1470)] := by
  change add (mul [(1, -672)] (minor tbl 0x6317310)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5217310, [(1, 294)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 374), (12, -3338), (18, 2064), (20, 3943), (28, 361), (30, -1534), (42, -612), (44, 3580), (45, -114), (50, 744), (52, 642), (66, -1552), (70, -2482), (75, 294), (78, 57), (98, 30), (99, -180), (105, 228), (110, -3270), (117, 264), (130, -936), (154, -2368), (165, 798), (175, 672), (182, 294), (231, 684), (242, 1176), (245, -114), (273, -264), (385, -1470)] := by
  change add (mul [(1, 294)] (minor tbl 0x5217310)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x4316310, [(1, 1998)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 4370), (12, -7334), (18, 2064), (20, -53), (28, 361), (30, 2462), (42, -612), (44, -416), (45, -114), (50, 744), (52, 642), (66, 2444), (70, -484), (75, 294), (78, 57), (98, 30), (99, -180), (105, 228), (110, -1272), (117, 264), (130, -936), (154, -2368), (165, -1200), (175, -1326), (182, 294), (231, 684), (242, 1176), (245, -114), (273, -264), (385, 528)] := by
  change add (mul [(1, 1998)] (minor tbl 0x4316310)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x7216310, [(1, -732)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 2906), (12, -5138), (18, 1332), (20, 1411), (28, 361), (30, 998), (42, -1344), (44, 316), (45, -114), (50, 744), (52, 642), (66, 1712), (70, -484), (75, 294), (78, 57), (98, 30), (99, -180), (105, 960), (110, -2004), (117, 264), (130, -936), (154, -1636), (165, -468), (175, -1326), (182, 294), (231, 684), (242, 1176), (245, -114), (273, -264), (385, -204)] := by
  change add (mul [(1, -732)] (minor tbl 0x7216310)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x5216310, [(1, -114)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 3020), (12, -5024), (18, 990), (20, 1297), (27, 114), (28, 475), (30, 998), (42, -1344), (44, 316), (45, -114), (50, 744), (52, 642), (63, -114), (66, 1712), (68, -228), (70, -598), (75, 294), (78, 57), (98, 30), (99, -180), (102, 228), (105, 1074), (110, -2004), (117, 264), (130, -936), (154, -1636), (165, -468), (170, 228), (175, -1326), (182, 294), (231, 684), (242, 1176), (245, -114), (255, -114), (273, -264), (385, -204)] := by
  change add (mul [(1, -114)] (minor tbl 0x5216310)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x4216310, [(1, -801)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 2219), (12, -2621), (18, -612), (20, 2098), (27, 114), (28, 1276), (30, 197), (42, -1344), (44, 316), (45, -114), (50, 744), (52, 642), (63, -114), (66, 911), (68, -228), (70, -1399), (75, 294), (78, 57), (98, 30), (99, 621), (102, 228), (105, 1875), (110, -2004), (117, 264), (130, -936), (154, -1636), (165, -468), (170, 228), (175, -1326), (182, 294), (231, -117), (242, 1176), (245, -114), (255, -114), (273, -264), (385, -204)] := by
  change add (mul [(1, -801)] (minor tbl 0x4216310)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x3216310, [(1, -3083)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, -3947), (12, 9711), (18, -6778), (20, 11347), (27, 114), (28, 1276), (30, -9052), (42, -1344), (44, 316), (45, -114), (50, -2339), (52, 642), (63, -114), (66, 911), (68, -228), (70, 1684), (75, 3377), (78, 57), (98, 30), (99, 621), (102, 228), (105, 4958), (110, -2004), (117, 264), (130, -936), (154, -1636), (165, -468), (170, 228), (175, -4409), (182, 294), (231, -117), (242, 1176), (245, -114), (255, -114), (273, -264), (385, -204)] := by
  change add (mul [(1, -3083)] (minor tbl 0x3216310)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x7215310, [(1, -204)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, -3947), (12, 9099), (18, -6778), (20, 10939), (27, 114), (28, 1684), (30, -8236), (42, -1344), (44, 928), (45, -114), (50, -1931), (52, 642), (63, -114), (66, 911), (68, -228), (70, 1276), (75, 3173), (78, 57), (98, 30), (99, 621), (102, 228), (105, 4958), (110, -2412), (117, 264), (130, -936), (154, -2044), (165, -468), (170, 228), (175, -4409), (182, 294), (231, -117), (242, 1176), (245, -114), (255, -114), (273, -264)] := by
  change add (mul [(1, -204)] (minor tbl 0x7215310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x6215310, [(1, 114)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, -3833), (12, 8985), (18, -6778), (20, 10939), (27, 114), (28, 1342), (30, -8122), (42, -1002), (44, 928), (45, -114), (50, -1931), (52, 642), (63, -114), (66, 911), (70, 1390), (75, 3173), (78, 57), (98, 30), (99, 621), (105, 4730), (110, -2412), (117, 264), (130, -936), (154, -2044), (165, -468), (175, -4409), (182, 294), (231, -117), (242, 1176), (273, -264)] := by
  change add (mul [(1, 114)] (minor tbl 0x6215310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x5215310, [(1, 2293)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, -15298), (12, 18157), (18, -4485), (20, 15525), (27, 114), (28, 5928), (30, -12708), (42, -5588), (44, 928), (45, -114), (50, -1931), (52, 642), (63, -114), (66, 911), (70, 3683), (75, 3173), (78, 57), (98, 30), (99, 621), (105, 4730), (110, -2412), (117, 264), (130, -936), (154, -2044), (165, -468), (175, -4409), (182, 294), (231, -117), (242, 1176), (273, -264)] := by
  change add (mul [(1, 2293)] (minor tbl 0x5215310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x4215310, [(1, -875)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, -10923), (12, 16407), (18, -4485), (20, 13775), (27, 114), (28, 4178), (30, -10958), (42, -5588), (44, -822), (45, -114), (50, -1931), (52, -1108), (63, -114), (66, 36), (70, 2808), (75, 3173), (78, 1807), (98, 30), (99, 621), (105, 4730), (110, -2412), (117, 264), (130, 814), (154, -294), (165, -468), (175, -4409), (182, 294), (195, -875), (231, -117), (242, 1176), (273, -264)] := by
  change add (mul [(1, -875)] (minor tbl 0x4215310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x3215310, [(1, -879)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -9165), (12, 12891), (18, -2727), (20, 16412), (27, 114), (28, 4178), (30, -7442), (42, -5588), (44, -822), (45, -993), (50, -3689), (52, -1108), (63, -114), (66, 36), (70, -708), (75, 3173), (78, 1807), (98, 30), (99, 621), (105, 4730), (110, -2412), (117, 264), (130, 814), (154, -294), (165, -468), (175, -3530), (182, 294), (195, -875), (231, -117), (242, 1176), (273, -264)] := by
  change add (mul [(1, -879)] (minor tbl 0x3215310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4314310, [(1, 588)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, -10341), (12, 12891), (18, -2727), (20, 18764), (27, 114), (28, 4178), (30, -7442), (42, -5588), (44, 1530), (45, -993), (50, -4865), (52, -1108), (63, -114), (66, 36), (70, -708), (75, 3173), (78, 1807), (98, 30), (99, 621), (105, 4730), (110, -1236), (117, 264), (130, 814), (154, -294), (165, -468), (175, -3530), (182, 294), (195, -875), (231, -117), (273, -264)] := by
  change add (mul [(1, 588)] (minor tbl 0x4314310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x6214310, [(1, 3530)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 249), (12, 2301), (18, -2727), (20, 4644), (27, 114), (28, 648), (30, 6678), (42, -2058), (44, 1530), (45, -993), (50, -1335), (52, -1108), (63, -114), (66, 36), (70, -708), (75, -357), (78, 1807), (98, 30), (99, 621), (105, 1200), (110, -1236), (117, 264), (130, 814), (154, -294), (165, -468), (182, 294), (195, -875), (231, -117), (273, -264)] := by
  change add (mul [(1, 3530)] (minor tbl 0x6214310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x4214310, [(1, -211)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 1304), (12, 1879), (18, -2727), (20, 3800), (27, 114), (28, 648), (30, 7100), (42, -2058), (44, 1108), (45, -993), (50, -1546), (52, -1108), (63, -114), (66, -175), (70, -708), (75, -357), (78, 1807), (98, 30), (99, 621), (105, 1200), (110, -814), (117, 264), (130, 814), (154, -294), (165, -468), (182, 294), (195, -875), (231, -117), (273, -264)] := by
  change add (mul [(1, -211)] (minor tbl 0x4214310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x6217210, [(1, 264)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 1304), (12, 823), (18, -1671), (20, 3800), (27, 114), (28, 648), (30, 7100), (42, -2058), (44, 1108), (45, -993), (50, -1546), (52, -1108), (63, -378), (66, 89), (70, -708), (75, -357), (78, 2071), (98, 30), (99, 357), (105, 1200), (110, -814), (130, 814), (154, -294), (165, -468), (182, 294), (195, -875), (231, 147)] := by
  change add (mul [(1, 264)] (minor tbl 0x6217210)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x5217210, [(1, 147)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 1304), (12, 1117), (18, -1965), (20, 3800), (27, 114), (28, 648), (30, 6512), (42, -1764), (44, 814), (45, -846), (50, -1546), (52, -814), (63, -378), (66, 383), (70, -708), (75, -357), (78, 2218), (98, 30), (99, 357), (105, 1200), (110, -814), (130, 814), (165, -468), (195, -875)] := by
  change add (mul [(1, 147)] (minor tbl 0x5217210)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4217210, [(1, -468)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 1304), (12, 181), (18, -1029), (20, 3800), (27, 114), (28, 648), (30, 5576), (42, -1764), (44, 1750), (45, -846), (50, -1546), (52, -1750), (63, -378), (66, -553), (70, -708), (75, -357), (78, 1750), (98, 30), (99, 357), (102, 1872), (105, 1200), (110, -1750), (130, 1750), (153, -468), (195, -875)] := by
  change add (mul [(1, -468)] (minor tbl 0x4217210)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x3217210, [(1, -875)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 1304), (12, 1931), (18, -154), (20, 3800), (27, 114), (28, 648), (30, 3826), (42, -1764), (45, -846), (50, -1546), (63, -378), (66, -1428), (70, -708), (75, -357), (98, 30), (99, 357), (102, 1872), (105, 1200), (153, -468)] := by
  change add (mul [(1, -875)] (minor tbl 0x3217210)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x6216210, [(1, 234)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 1304), (12, 1463), (18, 782), (20, 3800), (27, -354), (28, 648), (30, 3826), (42, -828), (45, -846), (50, -1546), (63, 90), (66, -1428), (70, -708), (75, -357), (98, 30), (99, 357), (102, 1872), (105, 1200), (147, -468), (153, -468)] := by
  change add (mul [(1, 234)] (minor tbl 0x6216210)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x5216210, [(1, 468)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 1304), (12, 1931), (18, 1718), (20, 3800), (27, -354), (28, 648), (30, 3826), (42, 108), (45, -846), (50, -1546), (63, -846), (66, -1428), (70, -708), (75, -357), (98, 30), (99, 357), (105, 1200)] := by
  change add (mul [(1, 468)] (minor tbl 0x5216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x3216210, [(1, -846)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 1304), (12, 4469), (18, -820), (20, 3800), (27, -354), (28, 648), (30, 2980), (42, -738), (50, -1546), (66, -1428), (70, -708), (75, -357), (98, 30), (99, 357), (105, 354)] := by
  change add (mul [(1, -846)] (minor tbl 0x3216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x5215210, [(1, 15)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 1274), (12, 4529), (18, -850), (20, 3800), (27, -354), (28, 708), (30, 2980), (42, -708), (50, -1546), (66, -1428), (70, -708), (75, -357), (99, 357), (105, 354)] := by
  change add (mul [(1, 15)] (minor tbl 0x5215210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x3215210, [(1, 354)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 1982), (12, 5591), (18, -2974), (20, 3092), (30, 3688), (50, -1546), (66, -1428), (75, -357), (99, 357)] := by
  change add (mul [(1, 354)] (minor tbl 0x3215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, -357)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 1268), (12, 4520), (18, -2260), (20, 4520), (30, 2260), (50, -2260)] := by
  change add (mul [(1, -357)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -1130)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 3528)] := by
  change add (mul [(1, -1130)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0xb6140329684202218000, scale := 3528,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 8 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 3528) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 8 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Pair4And1Rank0

#print axioms Pair4And1Rank0.all_checked
#print axioms Pair4And1Rank0.no_realization

namespace Pair4And1Rank1

private abbrev tbl := table 8 7 0x2b6140329684202218000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(8, 2), (12, 3), (18, -2), (20, -4), (30, 4), (50, 2), (66, -4), (75, -1), (99, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x3215210 = [(8, 2), (12, 3), (18, -6), (20, -2), (27, 1), (28, -2), (30, 2), (42, 2), (70, 2), (105, -1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x3216210 = [(12, -3), (18, 3), (30, 1), (42, 1), (45, -1), (63, -1), (105, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x5216210 = [(12, 1), (18, 2), (42, 2), (63, -2), (102, -4), (147, 1), (153, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x6216210 = [(12, -2), (18, 4), (27, -2), (42, 4), (63, 2), (147, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x3217210 = [(12, -2), (18, -1), (30, 2), (44, 2), (52, -2), (66, 1), (78, 2), (110, -2), (130, 2), (195, -1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x4217210 = [(12, 2), (18, -2), (30, 2), (44, -2), (52, 2), (66, 2), (78, 1), (102, -4), (110, 2), (130, -2), (153, 1), (165, -1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x5217210 = [(12, 2), (18, -2), (30, -4), (42, 2), (44, -2), (45, 1), (52, 2), (66, 2), (78, 1), (154, 2), (182, -2), (231, -1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x6217210 = [(18, -1), (27, 1), (63, -1), (66, 1), (78, 1), (99, -1), (117, -1), (231, 1), (273, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_11 : minor tbl 0x6214310 = [(8, 3), (12, -3), (20, -4), (28, -1), (30, 4), (42, 1), (50, 1), (75, -1), (105, -1), (175, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_13 : minor tbl 0x3215310 = [(8, -2), (12, 4), (18, -2), (20, -3), (30, -4), (45, 1), (50, 2), (70, 4), (175, -1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x7215310 = [(12, 3), (20, 2), (28, -2), (30, -4), (44, -3), (50, -2), (70, 2), (75, 1), (110, 2), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x3216310 = [(8, 2), (12, -4), (18, 2), (20, -3), (30, 3), (50, 1), (70, -1), (75, -1), (105, -1), (175, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x4216310 = [(8, 1), (12, -3), (18, 2), (20, -1), (28, -1), (30, 1), (66, 1), (70, 1), (99, -1), (105, -1), (231, 1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x7216310 = [(12, 1), (18, -1), (30, -1), (42, 1), (44, -1), (45, 1), (66, 1), (105, -1), (110, 1), (154, -1), (165, -1), (385, 1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x4316310 = [(8, 2), (12, -2), (20, -2), (30, 2), (44, -2), (66, 2), (70, 1), (110, 1), (165, -1), (175, -1), (385, 1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x5217310 = [(8, -2), (18, 2), (20, 4), (30, -4), (44, -3), (50, -2), (52, 2), (66, 4), (75, 1), (78, -2), (99, -1), (130, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x6317310 = [(8, -2), (12, 2), (20, 3), (30, -3), (44, 2), (50, -1), (66, -2), (70, 1), (75, 1), (175, -1), (385, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x6215410 = [(8, 2), (12, 1), (20, -1), (28, -1), (30, -1), (42, 1), (68, -2), (70, -1), (98, 1), (102, -1), (170, 2)] := by decide +kernel
private theorem minor_25 : minor tbl 0x7215410 = [(20, -4), (28, 2), (30, -1), (50, 2), (68, 2), (102, 1), (110, -1), (154, 1), (238, -2)] := by decide +kernel
private theorem minor_26 : minor tbl 0x6315410 = [(8, 2), (12, -1), (18, 1), (20, 1), (42, 1), (44, -1), (66, -1), (68, -2), (154, -1), (170, -1), (374, 2)] := by decide +kernel
private theorem minor_27 : minor tbl 0x7315410 = [(12, 2), (20, -2), (44, -2), (50, -1), (66, 1), (68, 2), (102, -2), (110, 2), (170, 1), (242, -1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x5216410 = [(8, 1), (18, 2), (20, -1), (28, 1), (30, -1), (42, -1), (68, -2), (70, -1), (78, 1), (102, -1), (117, -1), (170, 2), (273, 1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x4316410 = [(8, 2), (12, -2), (20, -2), (28, 1), (30, 2), (44, 1), (66, -1), (70, -1), (154, -1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5416410 = [(8, 3), (52, -1), (68, -3), (78, 1), (182, 1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x4217410 = [(8, 2), (12, -2), (20, -2), (44, -2), (52, 3), (66, 2), (68, -2), (102, -1), (110, -1), (170, 2)] := by decide +kernel
private theorem minor_32 : minor tbl 0x6217410 = [(12, 1), (18, -1), (42, -1), (44, 2), (52, -1), (66, -2), (78, 1), (110, -1), (165, 1), (182, 1), (231, 1), (385, -1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x4317410 = [(8, 5), (20, -2), (44, -4), (68, -2), (110, 2), (170, -1), (242, -1), (374, 2)] := by decide +kernel
private theorem minor_34 : minor tbl 0x6417410 = [(8, 1), (12, -1), (28, -1), (44, 2), (66, -2), (68, -1), (102, 1), (154, 1), (238, 1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x5216510 = [(8, 1), (18, 2), (42, -2), (68, -2), (98, -1), (102, -1), (238, 2)] := by decide +kernel

private def tail_36 : List WeightedMinor := []
private theorem value_36 : sumTerms tbl tail_36 = [] := rfl
private def tail_35 : List WeightedMinor := (0x5216510, [(1, 81)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, 81), (18, 162), (42, -162), (68, -162), (98, -81), (102, -81), (238, 162)] := by
  change add (mul [(1, 81)] (minor tbl 0x5216510)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x6417410, [(1, -54)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 27), (12, 54), (18, 162), (28, 54), (42, -162), (44, -108), (66, 108), (68, -108), (98, -81), (102, -135), (154, -54), (238, 108)] := by
  change add (mul [(1, -54)] (minor tbl 0x6417410)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x4317410, [(1, -84)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, -393), (12, 54), (18, 162), (20, 168), (28, 54), (42, -162), (44, 228), (66, 108), (68, 60), (98, -81), (102, -135), (110, -168), (154, -54), (170, 84), (238, 108), (242, 84), (374, -168)] := by
  change add (mul [(1, -84)] (minor tbl 0x4317410)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x6217410, [(1, 102)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, -393), (12, 156), (18, 60), (20, 168), (28, 54), (42, -264), (44, 432), (52, -102), (66, -96), (68, 60), (78, 102), (98, -81), (102, -135), (110, -270), (154, -54), (165, 102), (170, 84), (182, 102), (231, 102), (238, 108), (242, 84), (374, -168), (385, -102)] := by
  change add (mul [(1, 102)] (minor tbl 0x6217410)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x4217410, [(1, -48)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -489), (12, 252), (18, 60), (20, 264), (28, 54), (42, -264), (44, 528), (52, -246), (66, -192), (68, 156), (78, 102), (98, -81), (102, -87), (110, -222), (154, -54), (165, 102), (170, -12), (182, 102), (231, 102), (238, 108), (242, 84), (374, -168), (385, -102)] := by
  change add (mul [(1, -48)] (minor tbl 0x4217410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5416410, [(1, -54)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, -651), (12, 252), (18, 60), (20, 264), (28, 54), (42, -264), (44, 528), (52, -192), (66, -192), (68, 318), (78, 48), (98, -81), (102, -87), (110, -222), (154, -54), (165, 102), (170, -12), (182, 48), (231, 102), (238, 108), (242, 84), (374, -168), (385, -102)] := by
  change add (mul [(1, -54)] (minor tbl 0x5416410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x4316410, [(1, 86)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -479), (12, 80), (18, 60), (20, 92), (28, 140), (30, 172), (42, -264), (44, 614), (52, -192), (66, -278), (68, 318), (70, -86), (78, 48), (98, -81), (102, -87), (110, -222), (154, -140), (165, 102), (170, -12), (182, 48), (231, 102), (238, 108), (242, 84), (374, -168), (385, -102)] := by
  change add (mul [(1, 86)] (minor tbl 0x4316410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x5216410, [(1, -6)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -485), (12, 80), (18, 48), (20, 98), (28, 134), (30, 178), (42, -258), (44, 614), (52, -192), (66, -278), (68, 330), (70, -80), (78, 42), (98, -81), (102, -81), (110, -222), (117, 6), (154, -140), (165, 102), (170, -24), (182, 48), (231, 102), (238, 108), (242, 84), (273, -6), (374, -168), (385, -102)] := by
  change add (mul [(1, -6)] (minor tbl 0x5216410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x7315410, [(1, -54)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -485), (12, -28), (18, 48), (20, 206), (28, 134), (30, 178), (42, -258), (44, 722), (50, 54), (52, -192), (66, -332), (68, 222), (70, -80), (78, 42), (98, -81), (102, 27), (110, -330), (117, 6), (154, -140), (165, 102), (170, -78), (182, 48), (231, 102), (238, 108), (242, 138), (273, -6), (374, -168), (385, -102)] := by
  change add (mul [(1, -54)] (minor tbl 0x7315410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x6315410, [(1, 84)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -317), (12, -112), (18, 132), (20, 290), (28, 134), (30, 178), (42, -174), (44, 638), (50, 54), (52, -192), (66, -416), (68, 54), (70, -80), (78, 42), (98, -81), (102, 27), (110, -330), (117, 6), (154, -224), (165, 102), (170, -162), (182, 48), (231, 102), (238, 108), (242, 138), (273, -6), (385, -102)] := by
  change add (mul [(1, 84)] (minor tbl 0x6315410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x7215410, [(1, 54)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, -317), (12, -112), (18, 132), (20, 74), (28, 242), (30, 124), (42, -174), (44, 638), (50, 162), (52, -192), (66, -416), (68, 162), (70, -80), (78, 42), (98, -81), (102, 81), (110, -384), (117, 6), (154, -170), (165, 102), (170, -162), (182, 48), (231, 102), (242, 138), (273, -6), (385, -102)] := by
  change add (mul [(1, 54)] (minor tbl 0x7215410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x6215410, [(1, 81)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, -155), (12, -31), (18, 132), (20, -7), (28, 161), (30, 43), (42, -93), (44, 638), (50, 162), (52, -192), (66, -416), (70, -161), (78, 42), (110, -384), (117, 6), (154, -170), (165, 102), (182, 48), (231, 102), (242, 138), (273, -6), (385, -102)] := by
  change add (mul [(1, 81)] (minor tbl 0x6215410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x4215410, [(1, -78)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, -155), (12, -31), (18, 132), (20, 227), (28, -73), (30, 43), (42, -93), (44, 638), (50, 162), (52, -36), (66, -416), (70, -161), (78, 120), (110, -384), (117, 6), (130, -156), (154, -170), (165, 102), (182, 48), (231, 102), (242, 138), (273, -6), (385, -102)] := by
  change add (mul [(1, -78)] (minor tbl 0x4215410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x6317310, [(1, -84)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 13), (12, -199), (18, 132), (20, -25), (28, -73), (30, 295), (42, -93), (44, 470), (50, 246), (52, -36), (66, -248), (70, -245), (75, -84), (78, 120), (110, -384), (117, 6), (130, -156), (154, -170), (165, 102), (175, 84), (182, 48), (231, 102), (242, 138), (273, -6), (385, -186)] := by
  change add (mul [(1, -84)] (minor tbl 0x6317310)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x5217310, [(1, 48)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, -83), (12, -199), (18, 228), (20, 167), (28, -73), (30, 103), (42, -93), (44, 326), (50, 150), (52, 60), (66, -56), (70, -245), (75, -36), (78, 24), (99, -48), (110, -384), (117, 6), (130, -108), (154, -170), (165, 102), (175, 84), (182, 48), (231, 102), (242, 138), (273, -6), (385, -186)] := by
  change add (mul [(1, 48)] (minor tbl 0x5217310)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x4316310, [(1, 144)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 205), (12, -487), (18, 228), (20, -121), (28, -73), (30, 391), (42, -93), (44, 38), (50, 150), (52, 60), (66, 232), (70, -101), (75, -36), (78, 24), (99, -48), (110, -240), (117, 6), (130, -108), (154, -170), (165, -42), (175, -60), (182, 48), (231, 102), (242, 138), (273, -6), (385, -42)] := by
  change add (mul [(1, 144)] (minor tbl 0x4316310)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x7216310, [(1, 12)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 205), (12, -475), (18, 216), (20, -121), (28, -73), (30, 379), (42, -81), (44, 26), (45, 12), (50, 150), (52, 60), (66, 244), (70, -101), (75, -36), (78, 24), (99, -48), (105, -12), (110, -228), (117, 6), (130, -108), (154, -182), (165, -54), (175, -60), (182, 48), (231, 102), (242, 138), (273, -6), (385, -30)] := by
  change add (mul [(1, 12)] (minor tbl 0x7216310)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x4216310, [(1, -84)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 121), (12, -223), (18, 48), (20, -37), (28, 11), (30, 295), (42, -81), (44, 26), (45, 12), (50, 150), (52, 60), (66, 160), (70, -185), (75, -36), (78, 24), (99, 36), (105, 72), (110, -228), (117, 6), (130, -108), (154, -182), (165, -54), (175, -60), (182, 48), (231, 18), (242, 138), (273, -6), (385, -30)] := by
  change add (mul [(1, -84)] (minor tbl 0x4216310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x3216310, [(1, -359)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, -597), (12, 1213), (18, -670), (20, 1040), (28, 11), (30, -782), (42, -81), (44, 26), (45, 12), (50, -209), (52, 60), (66, 160), (70, 174), (75, 323), (78, 24), (99, 36), (105, 431), (110, -228), (117, 6), (130, -108), (154, -182), (165, -54), (175, -419), (182, 48), (231, 18), (242, 138), (273, -6), (385, -30)] := by
  change add (mul [(1, -359)] (minor tbl 0x3216310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x7215310, [(1, -30)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, -597), (12, 1123), (18, -670), (20, 980), (28, 71), (30, -662), (42, -81), (44, 116), (45, 12), (50, -149), (52, 60), (66, 160), (70, 114), (75, 293), (78, 24), (99, 36), (105, 431), (110, -288), (117, 6), (130, -108), (154, -242), (165, -54), (175, -419), (182, 48), (231, 18), (242, 138), (273, -6)] := by
  change add (mul [(1, -30)] (minor tbl 0x7215310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x5215310, [(1, 271)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, -1952), (12, 2207), (18, -399), (20, 1522), (28, 613), (30, -1204), (42, -623), (44, 116), (45, 12), (50, -149), (52, 60), (66, 160), (70, 385), (75, 293), (78, 24), (99, 36), (105, 431), (110, -288), (117, 6), (130, -108), (154, -242), (165, -54), (175, -419), (182, 48), (231, 18), (242, 138), (273, -6)] := by
  change add (mul [(1, 271)] (minor tbl 0x5215310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4215310, [(1, -97)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -1467), (12, 2013), (18, -399), (20, 1328), (28, 419), (30, -1010), (42, -623), (44, -78), (45, 12), (50, -149), (52, -134), (66, 63), (70, 288), (75, 293), (78, 218), (99, 36), (105, 431), (110, -288), (117, 6), (130, 86), (154, -48), (165, -54), (175, -419), (182, 48), (195, -97), (231, 18), (242, 138), (273, -6)] := by
  change add (mul [(1, -97)] (minor tbl 0x4215310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x3215310, [(1, -96)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, -1275), (12, 1629), (18, -207), (20, 1616), (28, 419), (30, -626), (42, -623), (44, -78), (45, -84), (50, -341), (52, -134), (66, 63), (70, -96), (75, 293), (78, 218), (99, 36), (105, 431), (110, -288), (117, 6), (130, 86), (154, -48), (165, -54), (175, -323), (182, 48), (195, -97), (231, 18), (242, 138), (273, -6)] := by
  change add (mul [(1, -96)] (minor tbl 0x3215310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4314310, [(1, 69)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, -1413), (12, 1629), (18, -207), (20, 1892), (28, 419), (30, -626), (42, -623), (44, 198), (45, -84), (50, -479), (52, -134), (66, 63), (70, -96), (75, 293), (78, 218), (99, 36), (105, 431), (110, -150), (117, 6), (130, 86), (154, -48), (165, -54), (175, -323), (182, 48), (195, -97), (231, 18), (273, -6)] := by
  change add (mul [(1, 69)] (minor tbl 0x4314310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x6214310, [(1, 323)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, -444), (12, 660), (18, -207), (20, 600), (28, 96), (30, 666), (42, -300), (44, 198), (45, -84), (50, -156), (52, -134), (66, 63), (70, -96), (75, -30), (78, 218), (99, 36), (105, 108), (110, -150), (117, 6), (130, 86), (154, -48), (165, -54), (182, 48), (195, -97), (231, 18), (273, -6)] := by
  change add (mul [(1, 323)] (minor tbl 0x6214310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4214310, [(1, -32)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, -284), (12, 596), (18, -207), (20, 472), (28, 96), (30, 730), (42, -300), (44, 134), (45, -84), (50, -188), (52, -134), (66, 31), (70, -96), (75, -30), (78, 218), (99, 36), (105, 108), (110, -86), (117, 6), (130, 86), (154, -48), (165, -54), (182, 48), (195, -97), (231, 18), (273, -6)] := by
  change add (mul [(1, -32)] (minor tbl 0x4214310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x6217210, [(1, 6)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, -284), (12, 596), (18, -213), (20, 472), (27, 6), (28, 96), (30, 730), (42, -300), (44, 134), (45, -84), (50, -188), (52, -134), (63, -6), (66, 37), (70, -96), (75, -30), (78, 224), (99, 30), (105, 108), (110, -86), (130, 86), (154, -48), (165, -54), (182, 48), (195, -97), (231, 24)] := by
  change add (mul [(1, 6)] (minor tbl 0x6217210)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x5217210, [(1, 24)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, -284), (12, 644), (18, -261), (20, 472), (27, 6), (28, 96), (30, 634), (42, -252), (44, 86), (45, -60), (50, -188), (52, -86), (63, -6), (66, 85), (70, -96), (75, -30), (78, 248), (99, 30), (105, 108), (110, -86), (130, 86), (165, -54), (195, -97)] := by
  change add (mul [(1, 24)] (minor tbl 0x5217210)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x4217210, [(1, -54)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, -284), (12, 536), (18, -153), (20, 472), (27, 6), (28, 96), (30, 526), (42, -252), (44, 194), (45, -60), (50, -188), (52, -194), (63, -6), (66, -23), (70, -96), (75, -30), (78, 194), (99, 30), (102, 216), (105, 108), (110, -194), (130, 194), (153, -54), (195, -97)] := by
  change add (mul [(1, -54)] (minor tbl 0x4217210)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x3217210, [(1, -97)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, -284), (12, 730), (18, -56), (20, 472), (27, 6), (28, 96), (30, 332), (42, -252), (45, -60), (50, -188), (63, -6), (66, -120), (70, -96), (75, -30), (99, 30), (102, 216), (105, 108), (153, -54)] := by
  change add (mul [(1, -97)] (minor tbl 0x3217210)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x6216210, [(1, 27)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -284), (12, 676), (18, 52), (20, 472), (27, -48), (28, 96), (30, 332), (42, -144), (45, -60), (50, -188), (63, 48), (66, -120), (70, -96), (75, -30), (99, 30), (102, 216), (105, 108), (147, -54), (153, -54)] := by
  change add (mul [(1, 27)] (minor tbl 0x6216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x5216210, [(1, 54)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -284), (12, 730), (18, 160), (20, 472), (27, -48), (28, 96), (30, 332), (42, -36), (45, -60), (50, -188), (63, -60), (66, -120), (70, -96), (75, -30), (99, 30), (105, 108)] := by
  change add (mul [(1, 54)] (minor tbl 0x5216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x3216210, [(1, -60)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, -284), (12, 910), (18, -20), (20, 472), (27, -48), (28, 96), (30, 272), (42, -96), (50, -188), (66, -120), (70, -96), (75, -30), (99, 30), (105, 48)] := by
  change add (mul [(1, -60)] (minor tbl 0x3216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x3215210, [(1, 48)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -188), (12, 1054), (18, -308), (20, 376), (30, 368), (50, -188), (66, -120), (75, -30), (99, 30)] := by
  change add (mul [(1, 48)] (minor tbl 0x3215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, -30)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, -248), (12, 964), (18, -248), (20, 496), (30, 248), (50, -248)] := by
  change add (mul [(1, -30)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -124)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(12, 468)] := by
  change add (mul [(1, -124)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x2b6140329684202218000, scale := 468,
    factors := [(0, 0), (0, 0), (1, 0)], terms := tail_0 }

theorem all_checked : checked 8 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 468) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 8 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Pair4And1Rank1

#print axioms Pair4And1Rank1.all_checked
#print axioms Pair4And1Rank1.no_realization

namespace Pair4And1Rank2

private abbrev tbl := table 8 7 0x4b6140329684202218000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(8, 2), (12, 3), (18, -2), (20, -4), (30, 4), (50, 2), (66, -4), (75, -1), (99, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x3215210 = [(8, 2), (12, 3), (18, -6), (20, -2), (27, 1), (28, -2), (30, 2), (42, 2), (70, 2), (105, -1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x3216210 = [(12, -3), (18, 3), (30, 1), (42, 1), (45, -1), (63, -1), (105, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x5216210 = [(12, 1), (18, 2), (42, 2), (63, -2), (102, -4), (147, 1), (153, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x6216210 = [(12, -2), (18, 4), (27, -2), (42, 4), (63, 2), (147, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x3217210 = [(12, -2), (18, -1), (30, 2), (44, 2), (52, -2), (66, 1), (78, 2), (110, -2), (130, 2), (195, -1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4217210 = [(12, 2), (18, -2), (30, 2), (44, -2), (52, 2), (66, 2), (78, 1), (102, -4), (110, 2), (130, -2), (153, 1), (165, -1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x5217210 = [(12, 2), (18, -2), (30, -4), (42, 2), (44, -2), (45, 1), (52, 2), (66, 2), (78, 1), (154, 2), (182, -2), (231, -1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x6217210 = [(18, 3), (30, -4), (45, 1), (63, -1), (66, 1), (78, 1), (99, -1), (117, -1), (231, 1), (273, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x3214310 = [(8, -2), (12, 2), (20, -3), (30, -2), (44, 2), (50, 6), (66, -2), (110, -2), (125, -1), (165, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_13 : minor tbl 0x6214310 = [(8, 3), (12, -3), (20, -4), (28, -1), (30, 4), (42, 1), (50, 1), (75, -1), (105, -1), (175, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_15 : minor tbl 0x3215310 = [(8, -2), (12, 4), (18, -2), (20, -3), (30, -4), (45, 1), (50, 2), (70, 4), (175, -1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x6215310 = [(8, 1), (12, -1), (28, -3), (30, 1), (42, 3), (68, 2), (70, 1), (102, -2), (105, -2), (170, -2), (245, 1), (255, 1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x7215310 = [(12, 3), (20, 2), (28, -2), (30, -4), (44, -3), (50, -2), (70, 2), (75, 1), (110, 2), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x3216310 = [(8, 2), (12, -4), (18, 2), (20, -3), (30, 3), (50, 1), (70, -1), (75, -1), (105, -1), (175, 1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x4216310 = [(8, 1), (12, -3), (18, 2), (20, -1), (28, -1), (30, 1), (66, 1), (70, 1), (99, -1), (105, -1), (231, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5216310 = [(8, -1), (12, -1), (18, 3), (20, 1), (27, -1), (28, -1), (63, 1), (68, 2), (70, 1), (102, -2), (105, -1), (170, -2), (255, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x7216310 = [(12, -1), (18, 1), (20, 2), (30, -1), (42, 1), (44, -1), (50, -2), (66, 1), (75, 1), (105, -1), (110, 1), (154, -1), (165, -1), (385, 1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x4316310 = [(8, 2), (12, -2), (20, -2), (30, 2), (44, -2), (66, 2), (70, 1), (110, 1), (165, -1), (175, -1), (385, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5217310 = [(8, -2), (18, 2), (20, 4), (30, -4), (44, -3), (50, -2), (52, 2), (66, 4), (75, 1), (78, -2), (99, -1), (130, 1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x6317310 = [(8, -2), (12, 2), (20, 3), (30, 1), (44, 2), (50, -5), (66, -2), (70, 1), (125, 1), (175, -1), (385, 1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_28 : minor tbl 0x6215410 = [(8, 2), (12, 1), (20, -1), (28, -1), (30, -1), (42, 1), (68, -2), (70, -1), (98, 1), (102, -1), (170, 2)] := by decide +kernel
private theorem minor_29 : minor tbl 0x7215410 = [(20, -4), (28, 2), (30, -1), (50, 2), (68, 2), (102, 1), (110, -1), (154, 1), (238, -2)] := by decide +kernel
private theorem minor_30 : minor tbl 0x6315410 = [(8, 2), (12, -1), (18, 1), (20, 1), (42, 1), (44, -1), (66, -1), (68, -2), (154, -1), (170, -1), (374, 2)] := by decide +kernel
private theorem minor_31 : minor tbl 0x7315410 = [(12, 2), (20, -2), (44, -2), (50, -1), (66, 1), (68, 2), (102, -2), (110, 2), (170, 1), (242, -1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x5216410 = [(8, 1), (18, 2), (20, -1), (28, 1), (30, -1), (42, -1), (68, -2), (70, -1), (78, 1), (102, -1), (117, -1), (170, 2), (273, 1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x4316410 = [(8, 2), (12, -2), (20, -2), (28, 1), (30, 2), (44, 1), (66, -1), (70, -1), (154, -1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x6316410 = [(8, -2), (12, 4), (18, -2), (28, 3), (42, 1), (44, 1), (66, -2), (70, 1), (98, -1), (99, 1), (105, 1), (154, -2), (231, -2), (245, -1), (539, 1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x5416410 = [(8, 3), (52, -1), (68, -3), (78, 1), (182, 1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x4217410 = [(8, 2), (12, -2), (20, -2), (44, -2), (52, 3), (66, 2), (68, -2), (102, -1), (110, -1), (170, 2)] := by decide +kernel
private theorem minor_37 : minor tbl 0x6217410 = [(12, 3), (20, -2), (30, -3), (42, -1), (44, 2), (50, 2), (52, -1), (66, -2), (78, 1), (110, -1), (165, 1), (182, 1), (231, 1), (385, -1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x4317410 = [(8, 5), (20, -2), (44, -4), (68, -2), (110, 2), (170, -1), (242, -1), (374, 2)] := by decide +kernel
private theorem minor_39 : minor tbl 0x6417410 = [(8, 1), (12, 2), (20, -3), (28, -1), (44, 2), (66, -2), (68, -1), (102, 1), (154, 1), (238, 1)] := by decide +kernel
private theorem minor_40 : minor tbl 0x5216510 = [(8, 1), (18, 2), (42, -2), (68, -2), (98, -1), (102, -1), (238, 2)] := by decide +kernel
private theorem minor_41 : minor tbl 0x7216510 = [(12, 1), (18, 2), (20, -2), (42, -3), (44, 1), (45, -1), (66, -1), (70, 2), (105, 1), (231, 1), (539, -1)] := by decide +kernel

private def tail_42 : List WeightedMinor := []
private theorem value_42 : sumTerms tbl tail_42 = [] := rfl
private def tail_41 : List WeightedMinor := (0x7216510, [(1, 1338)]) :: tail_42
private theorem value_41 : sumTerms tbl tail_41 = [(12, 1338), (18, 2676), (20, -2676), (42, -4014), (44, 1338), (45, -1338), (66, -1338), (70, 2676), (105, 1338), (231, 1338), (539, -1338)] := by
  change add (mul [(1, 1338)] (minor tbl 0x7216510)) (sumTerms tbl tail_42) = _
  rw [minor_41, value_42] <;> decide +kernel
private def tail_40 : List WeightedMinor := (0x5216510, [(1, 354)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(8, 354), (12, 1338), (18, 3384), (20, -2676), (42, -4722), (44, 1338), (45, -1338), (66, -1338), (68, -708), (70, 2676), (98, -354), (102, -354), (105, 1338), (231, 1338), (238, 708), (539, -1338)] := by
  change add (mul [(1, 354)] (minor tbl 0x5216510)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x6417410, [(1, -4416)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(8, -4062), (12, -7494), (18, 3384), (20, 10572), (28, 4416), (42, -4722), (44, -7494), (45, -1338), (66, 7494), (68, 3708), (70, 2676), (98, -354), (102, -4770), (105, 1338), (154, -4416), (231, 1338), (238, -3708), (539, -1338)] := by
  change add (mul [(1, -4416)] (minor tbl 0x6417410)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x4317410, [(1, -3312)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, -20622), (12, -7494), (18, 3384), (20, 17196), (28, 4416), (42, -4722), (44, 5754), (45, -1338), (66, 7494), (68, 10332), (70, 2676), (98, -354), (102, -4770), (105, 1338), (110, -6624), (154, -4416), (170, 3312), (231, 1338), (238, -3708), (242, 3312), (374, -6624), (539, -1338)] := by
  change add (mul [(1, -3312)] (minor tbl 0x4317410)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x6217410, [(1, -1038)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, -20622), (12, -10608), (18, 3384), (20, 19272), (28, 4416), (30, 3114), (42, -3684), (44, 3678), (45, -1338), (50, -2076), (52, 1038), (66, 9570), (68, 10332), (70, 2676), (78, -1038), (98, -354), (102, -4770), (105, 1338), (110, -5586), (154, -4416), (165, -1038), (170, 3312), (182, -1038), (231, 300), (238, -3708), (242, 3312), (374, -6624), (385, 1038), (539, -1338)] := by
  change add (mul [(1, -1038)] (minor tbl 0x6217410)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x4217410, [(1, 5454)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, -9714), (12, -21516), (18, 3384), (20, 8364), (28, 4416), (30, 3114), (42, -3684), (44, -7230), (45, -1338), (50, -2076), (52, 17400), (66, 20478), (68, -576), (70, 2676), (78, -1038), (98, -354), (102, -10224), (105, 1338), (110, -11040), (154, -4416), (165, -1038), (170, 14220), (182, -1038), (231, 300), (238, -3708), (242, 3312), (374, -6624), (385, 1038), (539, -1338)] := by
  change add (mul [(1, 5454)] (minor tbl 0x4217410)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x5416410, [(1, -4416)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, -22962), (12, -21516), (18, 3384), (20, 8364), (28, 4416), (30, 3114), (42, -3684), (44, -7230), (45, -1338), (50, -2076), (52, 21816), (66, 20478), (68, 12672), (70, 2676), (78, -5454), (98, -354), (102, -10224), (105, 1338), (110, -11040), (154, -4416), (165, -1038), (170, 14220), (182, -5454), (231, 300), (238, -3708), (242, 3312), (374, -6624), (385, 1038), (539, -1338)] := by
  change add (mul [(1, -4416)] (minor tbl 0x5416410)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x6316410, [(1, 1338)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, -25638), (12, -16164), (18, 708), (20, 8364), (28, 8430), (30, 3114), (42, -2346), (44, -5892), (45, -1338), (50, -2076), (52, 21816), (66, 17802), (68, 12672), (70, 4014), (78, -5454), (98, -1692), (99, 1338), (102, -10224), (105, 2676), (110, -11040), (154, -7092), (165, -1038), (170, 14220), (182, -5454), (231, -2376), (238, -3708), (242, 3312), (245, -1338), (374, -6624), (385, 1038)] := by
  change add (mul [(1, 1338)] (minor tbl 0x6316410)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x4316410, [(1, 17742)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 9846), (12, -51648), (18, 708), (20, -27120), (28, 26172), (30, 38598), (42, -2346), (44, 11850), (45, -1338), (50, -2076), (52, 21816), (66, 60), (68, 12672), (70, -13728), (78, -5454), (98, -1692), (99, 1338), (102, -10224), (105, 2676), (110, -11040), (154, -24834), (165, -1038), (170, 14220), (182, -5454), (231, -2376), (238, -3708), (242, 3312), (245, -1338), (374, -6624), (385, 1038)] := by
  change add (mul [(1, 17742)] (minor tbl 0x4316410)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x5216410, [(1, -7920)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 1926), (12, -51648), (18, -15132), (20, -19200), (28, 18252), (30, 46518), (42, 5574), (44, 11850), (45, -1338), (50, -2076), (52, 21816), (66, 60), (68, 28512), (70, -5808), (78, -13374), (98, -1692), (99, 1338), (102, -2304), (105, 2676), (110, -11040), (117, 7920), (154, -24834), (165, -1038), (170, -1620), (182, -5454), (231, -2376), (238, -3708), (242, 3312), (245, -1338), (273, -7920), (374, -6624), (385, 1038)] := by
  change add (mul [(1, -7920)] (minor tbl 0x5216410)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x7315410, [(1, -4416)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, 1926), (12, -60480), (18, -15132), (20, -10368), (28, 18252), (30, 46518), (42, 5574), (44, 20682), (45, -1338), (50, 2340), (52, 21816), (66, -4356), (68, 19680), (70, -5808), (78, -13374), (98, -1692), (99, 1338), (102, 6528), (105, 2676), (110, -19872), (117, 7920), (154, -24834), (165, -1038), (170, -6036), (182, -5454), (231, -2376), (238, -3708), (242, 7728), (245, -1338), (273, -7920), (374, -6624), (385, 1038)] := by
  change add (mul [(1, -4416)] (minor tbl 0x7315410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x6315410, [(1, 3312)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 8550), (12, -63792), (18, -11820), (20, -7056), (28, 18252), (30, 46518), (42, 8886), (44, 17370), (45, -1338), (50, 2340), (52, 21816), (66, -7668), (68, 13056), (70, -5808), (78, -13374), (98, -1692), (99, 1338), (102, 6528), (105, 2676), (110, -19872), (117, 7920), (154, -28146), (165, -1038), (170, -9348), (182, -5454), (231, -2376), (238, -3708), (242, 7728), (245, -1338), (273, -7920), (385, 1038)] := by
  change add (mul [(1, 3312)] (minor tbl 0x6315410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x7215410, [(1, -1854)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 8550), (12, -63792), (18, -11820), (20, 360), (28, 14544), (30, 48372), (42, 8886), (44, 17370), (45, -1338), (50, -1368), (52, 21816), (66, -7668), (68, 9348), (70, -5808), (78, -13374), (98, -1692), (99, 1338), (102, 4674), (105, 2676), (110, -18018), (117, 7920), (154, -30000), (165, -1038), (170, -9348), (182, -5454), (231, -2376), (242, 7728), (245, -1338), (273, -7920), (385, 1038)] := by
  change add (mul [(1, -1854)] (minor tbl 0x7215410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x6215410, [(1, 4674)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 17898), (12, -59118), (18, -11820), (20, -4314), (28, 9870), (30, 43698), (42, 13560), (44, 17370), (45, -1338), (50, -1368), (52, 21816), (66, -7668), (70, -10482), (78, -13374), (98, 2982), (99, 1338), (105, 2676), (110, -18018), (117, 7920), (154, -30000), (165, -1038), (182, -5454), (231, -2376), (242, 7728), (245, -1338), (273, -7920), (385, 1038)] := by
  change add (mul [(1, 4674)] (minor tbl 0x6215410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x4215410, [(1, -8505)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 17898), (12, -59118), (18, -11820), (20, 21201), (28, -15645), (30, 43698), (42, 13560), (44, 17370), (45, -1338), (50, -1368), (52, 38826), (66, -7668), (70, -10482), (78, -4869), (98, 2982), (99, 1338), (105, 2676), (110, -18018), (117, 7920), (130, -17010), (154, -30000), (165, -1038), (182, -5454), (231, -2376), (242, 7728), (245, -1338), (273, -7920), (385, 1038)] := by
  change add (mul [(1, -8505)] (minor tbl 0x4215410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x6317310, [(1, -3312)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 24522), (12, -65742), (18, -11820), (20, 11265), (28, -15645), (30, 40386), (42, 13560), (44, 10746), (45, -1338), (50, 15192), (52, 38826), (66, -1044), (70, -13794), (78, -4869), (98, 2982), (99, 1338), (105, 2676), (110, -18018), (117, 7920), (125, -3312), (130, -17010), (154, -30000), (165, -1038), (175, 3312), (182, -5454), (231, -2376), (242, 7728), (245, -1338), (273, -7920), (385, -2274)] := by
  change add (mul [(1, -3312)] (minor tbl 0x6317310)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5217310, [(1, -5454)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 35430), (12, -65742), (18, -22728), (20, -10551), (28, -15645), (30, 62202), (42, 13560), (44, 27108), (45, -1338), (50, 26100), (52, 27918), (66, -22860), (70, -13794), (75, -5454), (78, 6039), (98, 2982), (99, 6792), (105, 2676), (110, -18018), (117, 7920), (125, -3312), (130, -22464), (154, -30000), (165, -1038), (175, 3312), (182, -5454), (231, -2376), (242, 7728), (245, -1338), (273, -7920), (385, -2274)] := by
  change add (mul [(1, -5454)] (minor tbl 0x5217310)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x4316310, [(1, 20418)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 76266), (12, -106578), (18, -22728), (20, -51387), (28, -15645), (30, 103038), (42, 13560), (44, -13728), (45, -1338), (50, 26100), (52, 27918), (66, 17976), (70, 6624), (75, -5454), (78, 6039), (98, 2982), (99, 6792), (105, 2676), (110, 2400), (117, 7920), (125, -3312), (130, -22464), (154, -30000), (165, -21456), (175, -17106), (182, -5454), (231, -2376), (242, 7728), (245, -1338), (273, -7920), (385, 18144)] := by
  change add (mul [(1, 20418)] (minor tbl 0x4316310)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x7216310, [(1, -13536)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 76266), (12, -93042), (18, -36264), (20, -78459), (28, -15645), (30, 116574), (42, 24), (44, -192), (45, -1338), (50, 53172), (52, 27918), (66, 4440), (70, 6624), (75, -18990), (78, 6039), (98, 2982), (99, 6792), (105, 16212), (110, -11136), (117, 7920), (125, -3312), (130, -22464), (154, -16464), (165, -7920), (175, -17106), (182, -5454), (231, -2376), (242, 7728), (245, -1338), (273, -7920), (385, 4608)] := by
  change add (mul [(1, -13536)] (minor tbl 0x7216310)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5216310, [(1, -1338)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 77604), (12, -91704), (18, -40278), (20, -79797), (27, 1338), (28, -14307), (30, 116574), (42, 24), (44, -192), (45, -1338), (50, 53172), (52, 27918), (63, -1338), (66, 4440), (68, -2676), (70, 5286), (75, -18990), (78, 6039), (98, 2982), (99, 6792), (102, 2676), (105, 17550), (110, -11136), (117, 7920), (125, -3312), (130, -22464), (154, -16464), (165, -7920), (170, 2676), (175, -17106), (182, -5454), (231, -2376), (242, 7728), (245, -1338), (255, -1338), (273, -7920), (385, 4608)] := by
  change add (mul [(1, -1338)] (minor tbl 0x5216310)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x4216310, [(1, -8271)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 69333), (12, -66891), (18, -56820), (20, -71526), (27, 1338), (28, -6036), (30, 108303), (42, 24), (44, -192), (45, -1338), (50, 53172), (52, 27918), (63, -1338), (66, -3831), (68, -2676), (70, -2985), (75, -18990), (78, 6039), (98, 2982), (99, 15063), (102, 2676), (105, 25821), (110, -11136), (117, 7920), (125, -3312), (130, -22464), (154, -16464), (165, -7920), (170, 2676), (175, -17106), (182, -5454), (231, -10647), (242, 7728), (245, -1338), (255, -1338), (273, -7920), (385, 4608)] := by
  change add (mul [(1, -8271)] (minor tbl 0x4216310)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x3216310, [(1, -38065)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, -6797), (12, 85369), (18, -132950), (20, 42669), (27, 1338), (28, -6036), (30, -5892), (42, 24), (44, -192), (45, -1338), (50, 15107), (52, 27918), (63, -1338), (66, -3831), (68, -2676), (70, 35080), (75, 19075), (78, 6039), (98, 2982), (99, 15063), (102, 2676), (105, 63886), (110, -11136), (117, 7920), (125, -3312), (130, -22464), (154, -16464), (165, -7920), (170, 2676), (175, -55171), (182, -5454), (231, -10647), (242, 7728), (245, -1338), (255, -1338), (273, -7920), (385, 4608)] := by
  change add (mul [(1, -38065)] (minor tbl 0x3216310)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x7215310, [(1, 4608)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, -6797), (12, 99193), (18, -132950), (20, 51885), (27, 1338), (28, -15252), (30, -24324), (42, 24), (44, -14016), (45, -1338), (50, 5891), (52, 27918), (63, -1338), (66, -3831), (68, -2676), (70, 44296), (75, 23683), (78, 6039), (98, 2982), (99, 15063), (102, 2676), (105, 63886), (110, -1920), (117, 7920), (125, -3312), (130, -22464), (154, -7248), (165, -7920), (170, 2676), (175, -55171), (182, -5454), (231, -10647), (242, 7728), (245, -1338), (255, -1338), (273, -7920)] := by
  change add (mul [(1, 4608)] (minor tbl 0x7215310)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x6215310, [(1, 1338)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, -5459), (12, 97855), (18, -132950), (20, 51885), (27, 1338), (28, -19266), (30, -22986), (42, 4038), (44, -14016), (45, -1338), (50, 5891), (52, 27918), (63, -1338), (66, -3831), (70, 45634), (75, 23683), (78, 6039), (98, 2982), (99, 15063), (105, 61210), (110, -1920), (117, 7920), (125, -3312), (130, -22464), (154, -7248), (165, -7920), (175, -55171), (182, -5454), (231, -10647), (242, 7728), (273, -7920)] := by
  change add (mul [(1, 1338)] (minor tbl 0x6215310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x5215310, [(1, 38309)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, -197004), (12, 251091), (18, -94641), (20, 128503), (27, 1338), (28, 57352), (30, -99604), (42, -72580), (44, -14016), (45, -1338), (50, 5891), (52, 27918), (63, -1338), (66, -3831), (70, 83943), (75, 23683), (78, 6039), (98, 2982), (99, 15063), (105, 61210), (110, -1920), (117, 7920), (125, -3312), (130, -22464), (154, -7248), (165, -7920), (175, -55171), (182, -5454), (231, -10647), (242, 7728), (273, -7920)] := by
  change add (mul [(1, 38309)] (minor tbl 0x5215310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x4215310, [(1, -6351)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, -165249), (12, 238389), (18, -94641), (20, 115801), (27, 1338), (28, 44650), (30, -86902), (42, -72580), (44, -26718), (45, -1338), (50, 5891), (52, 15216), (63, -1338), (66, -10182), (70, 77592), (75, 23683), (78, 18741), (98, 2982), (99, 15063), (105, 61210), (110, -1920), (117, 7920), (125, -3312), (130, -9762), (154, 5454), (165, -7920), (175, -55171), (182, -5454), (195, -6351), (231, -10647), (242, 7728), (273, -7920)] := by
  change add (mul [(1, -6351)] (minor tbl 0x4215310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x3215310, [(1, -24345)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, -116559), (12, 141009), (18, -45951), (20, 188836), (27, 1338), (28, 44650), (30, 10478), (42, -72580), (44, -26718), (45, -25683), (50, -42799), (52, 15216), (63, -1338), (66, -10182), (70, -19788), (75, 23683), (78, 18741), (98, 2982), (99, 15063), (105, 61210), (110, -1920), (117, 7920), (125, -3312), (130, -9762), (154, 5454), (165, -7920), (175, -30826), (182, -5454), (195, -6351), (231, -10647), (242, 7728), (273, -7920)] := by
  change add (mul [(1, -24345)] (minor tbl 0x3215310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4314310, [(1, 3864)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -124287), (12, 141009), (18, -45951), (20, 204292), (27, 1338), (28, 44650), (30, 10478), (42, -72580), (44, -11262), (45, -25683), (50, -50527), (52, 15216), (63, -1338), (66, -10182), (70, -19788), (75, 23683), (78, 18741), (98, 2982), (99, 15063), (105, 61210), (110, 5808), (117, 7920), (125, -3312), (130, -9762), (154, 5454), (165, -7920), (175, -30826), (182, -5454), (195, -6351), (231, -10647), (273, -7920)] := by
  change add (mul [(1, 3864)] (minor tbl 0x4314310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x6214310, [(1, 30826)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, -31809), (12, 48531), (18, -45951), (20, 80988), (27, 1338), (28, 13824), (30, 133782), (42, -41754), (44, -11262), (45, -25683), (50, -19701), (52, 15216), (63, -1338), (66, -10182), (70, -19788), (75, -7143), (78, 18741), (98, 2982), (99, 15063), (105, 30384), (110, 5808), (117, 7920), (125, -3312), (130, -9762), (154, 5454), (165, -7920), (182, -5454), (195, -6351), (231, -10647), (273, -7920)] := by
  change add (mul [(1, 30826)] (minor tbl 0x6214310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4214310, [(1, 1335)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, -38484), (12, 51201), (18, -45951), (20, 86328), (27, 1338), (28, 13824), (30, 131112), (42, -41754), (44, -8592), (45, -25683), (50, -18366), (52, 15216), (63, -1338), (66, -8847), (70, -19788), (75, -7143), (78, 18741), (98, 2982), (99, 15063), (105, 30384), (110, 3138), (117, 7920), (125, -3312), (130, -9762), (154, 5454), (165, -7920), (182, -5454), (195, -6351), (231, -10647), (273, -7920)] := by
  change add (mul [(1, 1335)] (minor tbl 0x4214310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x3214310, [(1, -3312)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, -31860), (12, 44577), (18, -45951), (20, 96264), (27, 1338), (28, 13824), (30, 137736), (42, -41754), (44, -15216), (45, -25683), (50, -38238), (52, 15216), (63, -1338), (66, -2223), (70, -19788), (75, -7143), (78, 18741), (98, 2982), (99, 15063), (105, 30384), (110, 9762), (117, 7920), (130, -9762), (154, 5454), (165, -11232), (182, -5454), (195, -6351), (231, -10647), (273, -7920)] := by
  change add (mul [(1, -3312)] (minor tbl 0x3214310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x6217210, [(1, 7920)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, -31860), (12, 44577), (18, -22191), (20, 96264), (27, 1338), (28, 13824), (30, 106056), (42, -41754), (44, -15216), (45, -17763), (50, -38238), (52, 15216), (63, -9258), (66, 5697), (70, -19788), (75, -7143), (78, 26661), (98, 2982), (99, 7143), (105, 30384), (110, 9762), (130, -9762), (154, 5454), (165, -11232), (182, -5454), (195, -6351), (231, -2727)] := by
  change add (mul [(1, 7920)] (minor tbl 0x6217210)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x5217210, [(1, -2727)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, -31860), (12, 39123), (18, -16737), (20, 96264), (27, 1338), (28, 13824), (30, 116964), (42, -47208), (44, -9762), (45, -20490), (50, -38238), (52, 9762), (63, -9258), (66, 243), (70, -19788), (75, -7143), (78, 23934), (98, 2982), (99, 7143), (105, 30384), (110, 9762), (130, -9762), (165, -11232), (195, -6351)] := by
  change add (mul [(1, -2727)] (minor tbl 0x5217210)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4217210, [(1, -11232)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, -31860), (12, 16659), (18, 5727), (20, 96264), (27, 1338), (28, 13824), (30, 94500), (42, -47208), (44, 12702), (45, -20490), (50, -38238), (52, -12702), (63, -9258), (66, -22221), (70, -19788), (75, -7143), (78, 12702), (98, 2982), (99, 7143), (102, 44928), (105, 30384), (110, -12702), (130, 12702), (153, -11232), (195, -6351)] := by
  change add (mul [(1, -11232)] (minor tbl 0x4217210)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x3217210, [(1, -6351)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, -31860), (12, 29361), (18, 12078), (20, 96264), (27, 1338), (28, 13824), (30, 81798), (42, -47208), (45, -20490), (50, -38238), (63, -9258), (66, -28572), (70, -19788), (75, -7143), (98, 2982), (99, 7143), (102, 44928), (105, 30384), (153, -11232)] := by
  change add (mul [(1, -6351)] (minor tbl 0x3217210)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x6216210, [(1, 5616)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, -31860), (12, 18129), (18, 34542), (20, 96264), (27, -9894), (28, 13824), (30, 81798), (42, -24744), (45, -20490), (50, -38238), (63, 1974), (66, -28572), (70, -19788), (75, -7143), (98, 2982), (99, 7143), (102, 44928), (105, 30384), (147, -11232), (153, -11232)] := by
  change add (mul [(1, 5616)] (minor tbl 0x6216210)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x5216210, [(1, 11232)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -31860), (12, 29361), (18, 57006), (20, 96264), (27, -9894), (28, 13824), (30, 81798), (42, -2280), (45, -20490), (50, -38238), (63, -20490), (66, -28572), (70, -19788), (75, -7143), (98, 2982), (99, 7143), (105, 30384)] := by
  change add (mul [(1, 11232)] (minor tbl 0x5216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x3216210, [(1, -20490)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -31860), (12, 90831), (18, -4464), (20, 96264), (27, -9894), (28, 13824), (30, 61308), (42, -22770), (50, -38238), (66, -28572), (70, -19788), (75, -7143), (98, 2982), (99, 7143), (105, 9894)] := by
  change add (mul [(1, -20490)] (minor tbl 0x3216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x5215210, [(1, 1491)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, -34842), (12, 96795), (18, -7446), (20, 96264), (27, -9894), (28, 19788), (30, 61308), (42, -19788), (50, -38238), (66, -28572), (70, -19788), (75, -7143), (99, 7143), (105, 9894)] := by
  change add (mul [(1, 1491)] (minor tbl 0x5215210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x3215210, [(1, 9894)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -15054), (12, 126477), (18, -66810), (20, 76476), (30, 81096), (50, -38238), (66, -28572), (75, -7143), (99, 7143)] := by
  change add (mul [(1, 9894)] (minor tbl 0x3215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, -7143)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, -29340), (12, 105048), (18, -52524), (20, 105048), (30, 52524), (50, -52524)] := by
  change add (mul [(1, -7143)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -26262)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 23184)] := by
  change add (mul [(1, -26262)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x4b6140329684202218000, scale := 23184,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 8 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 23184) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 8 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Pair4And1Rank2

#print axioms Pair4And1Rank2.all_checked
#print axioms Pair4And1Rank2.no_realization

namespace Pair4And1Rank3

private abbrev tbl := table 8 7 0x6b6140329684202218000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(8, 2), (12, 3), (18, -2), (20, -4), (30, 4), (50, 2), (66, -4), (75, -1), (99, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x3215210 = [(8, 2), (12, 3), (18, -6), (20, -2), (27, 1), (28, -2), (30, 2), (42, 2), (70, 2), (105, -1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x3216210 = [(12, -3), (18, 3), (30, 1), (42, 1), (45, -1), (63, -1), (105, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x5216210 = [(12, 1), (18, 2), (42, 2), (63, -2), (102, -4), (147, 1), (153, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x6216210 = [(12, -2), (18, 4), (27, -2), (42, 4), (63, 2), (147, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x3217210 = [(12, -2), (18, -1), (30, 2), (44, 2), (52, -2), (66, 1), (78, 2), (110, -2), (130, 2), (195, -1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4217210 = [(12, 2), (18, -2), (30, 2), (44, -2), (52, 2), (66, 2), (78, 1), (102, -4), (110, 2), (130, -2), (153, 1), (165, -1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x5217210 = [(12, 2), (18, -2), (30, -4), (42, 2), (44, -2), (45, 1), (52, 2), (66, 2), (78, 1), (154, 2), (182, -2), (231, -1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x6217210 = [(18, 3), (42, -4), (66, 1), (78, 1), (99, -1), (117, -1), (231, 1), (273, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_12 : minor tbl 0x6214310 = [(8, 3), (12, -3), (20, -4), (28, -1), (30, 4), (42, 1), (50, 1), (75, -1), (105, -1), (175, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_14 : minor tbl 0x3215310 = [(8, -2), (12, 4), (18, -2), (20, -3), (30, -4), (45, 1), (50, 2), (70, 4), (175, -1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x6215310 = [(8, 1), (12, -1), (28, -3), (30, 1), (42, 3), (68, 2), (70, 1), (102, -2), (105, -2), (170, -2), (245, 1), (255, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x7215310 = [(12, 3), (20, 2), (28, -2), (30, -4), (44, -3), (50, -2), (70, 2), (75, 1), (110, 2), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x3216310 = [(8, 2), (12, -4), (18, 2), (20, -3), (30, 3), (50, 1), (70, -1), (75, -1), (105, -1), (175, 1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x4216310 = [(8, 1), (12, -3), (18, 2), (20, -1), (28, -1), (30, 1), (66, 1), (70, 1), (99, -1), (105, -1), (231, 1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x5216310 = [(8, -1), (12, -1), (18, 3), (20, 1), (27, -1), (28, -1), (63, 1), (68, 2), (70, 1), (102, -2), (105, -1), (170, -2), (255, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x7216310 = [(12, -1), (18, 1), (28, 2), (30, 1), (42, -1), (44, -1), (66, 1), (70, -2), (110, 1), (154, -1), (165, -1), (385, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x4316310 = [(8, 2), (12, -2), (20, -2), (30, 2), (44, -2), (66, 2), (70, 1), (110, 1), (165, -1), (175, -1), (385, 1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5217310 = [(8, -2), (18, 2), (20, 4), (30, -4), (44, -3), (50, -2), (52, 2), (66, 4), (75, 1), (78, -2), (99, -1), (130, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x6317310 = [(8, -2), (12, 2), (20, 3), (30, 1), (44, 2), (50, -1), (66, -2), (70, -3), (385, 1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_27 : minor tbl 0x6215410 = [(8, 2), (12, 1), (20, -1), (28, -1), (30, -1), (42, 1), (68, -2), (70, -1), (98, 1), (102, -1), (170, 2)] := by decide +kernel
private theorem minor_28 : minor tbl 0x7215410 = [(20, -4), (28, 2), (30, -1), (50, 2), (68, 2), (102, 1), (110, -1), (154, 1), (238, -2)] := by decide +kernel
private theorem minor_29 : minor tbl 0x6315410 = [(8, 2), (12, -1), (18, 1), (20, 1), (42, 1), (44, -1), (66, -1), (68, -2), (154, -1), (170, -1), (374, 2)] := by decide +kernel
private theorem minor_30 : minor tbl 0x7315410 = [(12, 2), (20, -2), (44, -2), (50, -1), (66, 1), (68, 2), (102, -2), (110, 2), (170, 1), (242, -1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x5216410 = [(8, 1), (18, 2), (20, -1), (28, 1), (30, -1), (42, -1), (68, -2), (70, -1), (78, 1), (102, -1), (117, -1), (170, 2), (273, 1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x4316410 = [(8, 2), (12, -2), (20, -2), (28, 1), (30, 2), (44, 1), (66, -1), (70, -1), (154, -1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x6316410 = [(8, -2), (12, 4), (18, -2), (28, 3), (42, 1), (44, 1), (66, -2), (70, 1), (98, -1), (99, 1), (105, 1), (154, -2), (231, -2), (245, -1), (539, 1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x5416410 = [(8, 3), (52, -1), (68, -3), (78, 1), (182, 1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x4217410 = [(8, 2), (12, -2), (20, -2), (44, -2), (52, 3), (66, 2), (68, -2), (102, -1), (110, -1), (170, 2)] := by decide +kernel
private theorem minor_36 : minor tbl 0x6217410 = [(12, 3), (28, -2), (30, -2), (42, -2), (44, 2), (52, -1), (66, -2), (70, 2), (78, 1), (110, -1), (165, 1), (182, 1), (231, 1), (385, -1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x4317410 = [(8, 5), (20, -2), (44, -4), (68, -2), (110, 2), (170, -1), (242, -1), (374, 2)] := by decide +kernel
private theorem minor_38 : minor tbl 0x6417410 = [(8, 1), (12, 2), (28, -4), (44, 2), (66, -2), (68, -1), (102, 1), (154, 1), (238, 1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x5216510 = [(8, 1), (18, 2), (42, -2), (68, -2), (98, -1), (102, -1), (238, 2)] := by decide +kernel
private theorem minor_40 : minor tbl 0x7216510 = [(12, 1), (18, 2), (28, -2), (30, 1), (42, -4), (44, 1), (45, -1), (66, -1), (98, 2), (105, 1), (231, 1), (539, -1)] := by decide +kernel

private def tail_41 : List WeightedMinor := []
private theorem value_41 : sumTerms tbl tail_41 = [] := rfl
private def tail_40 : List WeightedMinor := (0x7216510, [(1, 84)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(12, 84), (18, 168), (28, -168), (30, 84), (42, -336), (44, 84), (45, -84), (66, -84), (98, 168), (105, 84), (231, 84), (539, -84)] := by
  change add (mul [(1, 84)] (minor tbl 0x7216510)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x5216510, [(1, -84)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(8, -84), (12, 84), (28, -168), (30, 84), (42, -168), (44, 84), (45, -84), (66, -84), (68, 168), (98, 252), (102, 84), (105, 84), (231, 84), (238, -168), (539, -84)] := by
  change add (mul [(1, -84)] (minor tbl 0x5216510)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x6417410, [(1, -48)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, -132), (12, -12), (28, 24), (30, 84), (42, -168), (44, -12), (45, -84), (66, 12), (68, 216), (98, 252), (102, 36), (105, 84), (154, -48), (231, 84), (238, -216), (539, -84)] := by
  change add (mul [(1, -48)] (minor tbl 0x6417410)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x4317410, [(1, -36)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, -312), (12, -12), (20, 72), (28, 24), (30, 84), (42, -168), (44, 132), (45, -84), (66, 12), (68, 288), (98, 252), (102, 36), (105, 84), (110, -72), (154, -48), (170, 36), (231, 84), (238, -216), (242, 36), (374, -72), (539, -84)] := by
  change add (mul [(1, -36)] (minor tbl 0x4317410)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x6217410, [(1, -204)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, -312), (12, -624), (20, 72), (28, 432), (30, 492), (42, 240), (44, -276), (45, -84), (52, 204), (66, 420), (68, 288), (70, -408), (78, -204), (98, 252), (102, 36), (105, 84), (110, 132), (154, -48), (165, -204), (170, 36), (182, -204), (231, -120), (238, -216), (242, 36), (374, -72), (385, 204), (539, -84)] := by
  change add (mul [(1, -204)] (minor tbl 0x6217410)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x4217410, [(1, 252)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, 192), (12, -1128), (20, -432), (28, 432), (30, 492), (42, 240), (44, -780), (45, -84), (52, 960), (66, 924), (68, -216), (70, -408), (78, -204), (98, 252), (102, -216), (105, 84), (110, -120), (154, -48), (165, -204), (170, 540), (182, -204), (231, -120), (238, -216), (242, 36), (374, -72), (385, 204), (539, -84)] := by
  change add (mul [(1, 252)] (minor tbl 0x4217410)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x5416410, [(1, -48)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 48), (12, -1128), (20, -432), (28, 432), (30, 492), (42, 240), (44, -780), (45, -84), (52, 1008), (66, 924), (68, -72), (70, -408), (78, -252), (98, 252), (102, -216), (105, 84), (110, -120), (154, -48), (165, -204), (170, 540), (182, -252), (231, -120), (238, -216), (242, 36), (374, -72), (385, 204), (539, -84)] := by
  change add (mul [(1, -48)] (minor tbl 0x5416410)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x6316410, [(1, 84)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, -120), (12, -792), (18, -168), (20, -432), (28, 684), (30, 492), (42, 324), (44, -696), (45, -84), (52, 1008), (66, 756), (68, -72), (70, -324), (78, -252), (98, 168), (99, 84), (102, -216), (105, 168), (110, -120), (154, -216), (165, -204), (170, 540), (182, -252), (231, -288), (238, -216), (242, 36), (245, -84), (374, -72), (385, 204)] := by
  change add (mul [(1, 84)] (minor tbl 0x6316410)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x4316410, [(1, -84)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, -288), (12, -624), (18, -168), (20, -264), (28, 600), (30, 324), (42, 324), (44, -780), (45, -84), (52, 1008), (66, 840), (68, -72), (70, -240), (78, -252), (98, 168), (99, 84), (102, -216), (105, 168), (110, -120), (154, -132), (165, -204), (170, 540), (182, -252), (231, -288), (238, -216), (242, 36), (245, -84), (374, -72), (385, 204)] := by
  change add (mul [(1, -84)] (minor tbl 0x4316410)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x5216410, [(1, -450)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -738), (12, -624), (18, -1068), (20, 186), (28, 150), (30, 774), (42, 774), (44, -780), (45, -84), (52, 1008), (66, 840), (68, 828), (70, 210), (78, -702), (98, 168), (99, 84), (102, 234), (105, 168), (110, -120), (117, 450), (154, -132), (165, -204), (170, -360), (182, -252), (231, -288), (238, -216), (242, 36), (245, -84), (273, -450), (374, -72), (385, 204)] := by
  change add (mul [(1, -450)] (minor tbl 0x5216410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x7315410, [(1, -48)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, -738), (12, -720), (18, -1068), (20, 282), (28, 150), (30, 774), (42, 774), (44, -684), (45, -84), (50, 48), (52, 1008), (66, 792), (68, 732), (70, 210), (78, -702), (98, 168), (99, 84), (102, 330), (105, 168), (110, -216), (117, 450), (154, -132), (165, -204), (170, -408), (182, -252), (231, -288), (238, -216), (242, 84), (245, -84), (273, -450), (374, -72), (385, 204)] := by
  change add (mul [(1, -48)] (minor tbl 0x7315410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x6315410, [(1, 36)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -666), (12, -756), (18, -1032), (20, 318), (28, 150), (30, 774), (42, 810), (44, -720), (45, -84), (50, 48), (52, 1008), (66, 756), (68, 660), (70, 210), (78, -702), (98, 168), (99, 84), (102, 330), (105, 168), (110, -216), (117, 450), (154, -168), (165, -204), (170, -444), (182, -252), (231, -288), (238, -216), (242, 84), (245, -84), (273, -450), (385, 204)] := by
  change add (mul [(1, 36)] (minor tbl 0x6315410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x7215410, [(1, -108)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -666), (12, -756), (18, -1032), (20, 750), (28, -66), (30, 882), (42, 810), (44, -720), (45, -84), (50, -168), (52, 1008), (66, 756), (68, 444), (70, 210), (78, -702), (98, 168), (99, 84), (102, 222), (105, 168), (110, -108), (117, 450), (154, -276), (165, -204), (170, -444), (182, -252), (231, -288), (242, 84), (245, -84), (273, -450), (385, 204)] := by
  change add (mul [(1, -108)] (minor tbl 0x7215410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x6215410, [(1, 222)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -222), (12, -534), (18, -1032), (20, 528), (28, -288), (30, 660), (42, 1032), (44, -720), (45, -84), (50, -168), (52, 1008), (66, 756), (70, -12), (78, -702), (98, 390), (99, 84), (105, 168), (110, -108), (117, 450), (154, -276), (165, -204), (182, -252), (231, -288), (242, 84), (245, -84), (273, -450), (385, 204)] := by
  change add (mul [(1, 222)] (minor tbl 0x6215410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x4215410, [(1, -36)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -222), (12, -534), (18, -1032), (20, 636), (28, -396), (30, 660), (42, 1032), (44, -720), (45, -84), (50, -168), (52, 1080), (66, 756), (70, -12), (78, -666), (98, 390), (99, 84), (105, 168), (110, -108), (117, 450), (130, -72), (154, -276), (165, -204), (182, -252), (231, -288), (242, 84), (245, -84), (273, -450), (385, 204)] := by
  change add (mul [(1, -36)] (minor tbl 0x4215410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x6317310, [(1, -36)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, -150), (12, -606), (18, -1032), (20, 528), (28, -396), (30, 624), (42, 1032), (44, -792), (45, -84), (50, -132), (52, 1080), (66, 828), (70, 96), (78, -666), (98, 390), (99, 84), (105, 168), (110, -108), (117, 450), (130, -72), (154, -276), (165, -204), (182, -252), (231, -288), (242, 84), (245, -84), (273, -450), (385, 168)] := by
  change add (mul [(1, -36)] (minor tbl 0x6317310)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5217310, [(1, -252)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 354), (12, -606), (18, -1536), (20, -480), (28, -396), (30, 1632), (42, 1032), (44, -36), (45, -84), (50, 372), (52, 576), (66, -180), (70, 96), (75, -252), (78, -162), (98, 390), (99, 336), (105, 168), (110, -108), (117, 450), (130, -324), (154, -276), (165, -204), (182, -252), (231, -288), (242, 84), (245, -84), (273, -450), (385, 168)] := by
  change add (mul [(1, -252)] (minor tbl 0x5217310)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x4316310, [(1, 84)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 522), (12, -774), (18, -1536), (20, -648), (28, -396), (30, 1800), (42, 1032), (44, -204), (45, -84), (50, 372), (52, 576), (66, -12), (70, 180), (75, -252), (78, -162), (98, 390), (99, 336), (105, 168), (110, -24), (117, 450), (130, -324), (154, -276), (165, -288), (175, -84), (182, -252), (231, -288), (242, 84), (245, -84), (273, -450), (385, 252)] := by
  change add (mul [(1, 84)] (minor tbl 0x4316310)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x7216310, [(1, -126)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 522), (12, -648), (18, -1662), (20, -648), (28, -648), (30, 1674), (42, 1158), (44, -78), (45, -84), (50, 372), (52, 576), (66, -138), (70, 432), (75, -252), (78, -162), (98, 390), (99, 336), (105, 168), (110, -150), (117, 450), (130, -324), (154, -150), (165, -162), (175, -84), (182, -252), (231, -288), (242, 84), (245, -84), (273, -450), (385, 126)] := by
  change add (mul [(1, -126)] (minor tbl 0x7216310)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x5216310, [(1, -84)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 606), (12, -564), (18, -1914), (20, -732), (27, 84), (28, -564), (30, 1674), (42, 1158), (44, -78), (45, -84), (50, 372), (52, 576), (63, -84), (66, -138), (68, -168), (70, 348), (75, -252), (78, -162), (98, 390), (99, 336), (102, 168), (105, 252), (110, -150), (117, 450), (130, -324), (154, -150), (165, -162), (170, 168), (175, -84), (182, -252), (231, -288), (242, 84), (245, -84), (255, -84), (273, -450), (385, 126)] := by
  change add (mul [(1, -84)] (minor tbl 0x5216310)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x4216310, [(1, -288)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 318), (12, 300), (18, -2490), (20, -444), (27, 84), (28, -276), (30, 1386), (42, 1158), (44, -78), (45, -84), (50, 372), (52, 576), (63, -84), (66, -426), (68, -168), (70, 60), (75, -252), (78, -162), (98, 390), (99, 624), (102, 168), (105, 540), (110, -150), (117, 450), (130, -324), (154, -150), (165, -162), (170, 168), (175, -84), (182, -252), (231, -576), (242, 84), (245, -84), (255, -84), (273, -450), (385, 126)] := by
  change add (mul [(1, -288)] (minor tbl 0x4216310)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x3216310, [(1, 340)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 998), (12, -1060), (18, -1810), (20, -1464), (27, 84), (28, -276), (30, 2406), (42, 1158), (44, -78), (45, -84), (50, 712), (52, 576), (63, -84), (66, -426), (68, -168), (70, -280), (75, -592), (78, -162), (98, 390), (99, 624), (102, 168), (105, 200), (110, -150), (117, 450), (130, -324), (154, -150), (165, -162), (170, 168), (175, 256), (182, -252), (231, -576), (242, 84), (245, -84), (255, -84), (273, -450), (385, 126)] := by
  change add (mul [(1, 340)] (minor tbl 0x3216310)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x7215310, [(1, 126)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 998), (12, -682), (18, -1810), (20, -1212), (27, 84), (28, -528), (30, 1902), (42, 1158), (44, -456), (45, -84), (50, 460), (52, 576), (63, -84), (66, -426), (68, -168), (70, -28), (75, -466), (78, -162), (98, 390), (99, 624), (102, 168), (105, 200), (110, 102), (117, 450), (130, -324), (154, 102), (165, -162), (170, 168), (175, 256), (182, -252), (231, -576), (242, 84), (245, -84), (255, -84), (273, -450)] := by
  change add (mul [(1, 126)] (minor tbl 0x7215310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x6215310, [(1, 84)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 1082), (12, -766), (18, -1810), (20, -1212), (27, 84), (28, -780), (30, 1986), (42, 1410), (44, -456), (45, -84), (50, 460), (52, 576), (63, -84), (66, -426), (70, 56), (75, -466), (78, -162), (98, 390), (99, 624), (105, 32), (110, 102), (117, 450), (130, -324), (154, 102), (165, -162), (175, 256), (182, -252), (231, -576), (242, 84), (273, -450)] := by
  change add (mul [(1, 84)] (minor tbl 0x6215310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x5215310, [(1, 7)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 1047), (12, -738), (18, -1803), (20, -1198), (27, 84), (28, -766), (30, 1972), (42, 1396), (44, -456), (45, -84), (50, 460), (52, 576), (63, -84), (66, -426), (70, 63), (75, -466), (78, -162), (98, 390), (99, 624), (105, 32), (110, 102), (117, 450), (130, -324), (154, 102), (165, -162), (175, 256), (182, -252), (231, -576), (242, 84), (273, -450)] := by
  change add (mul [(1, 7)] (minor tbl 0x5215310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x4215310, [(1, -75)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 1422), (12, -888), (18, -1803), (20, -1348), (27, 84), (28, -916), (30, 2122), (42, 1396), (44, -606), (45, -84), (50, 460), (52, 426), (63, -84), (66, -501), (70, -12), (75, -466), (78, -12), (98, 390), (99, 624), (105, 32), (110, 102), (117, 450), (130, -174), (154, 252), (165, -162), (175, 256), (182, -252), (195, -75), (231, -576), (242, 84), (273, -450)] := by
  change add (mul [(1, -75)] (minor tbl 0x4215310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x3215310, [(1, -36)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 1494), (12, -1032), (18, -1731), (20, -1240), (27, 84), (28, -916), (30, 2266), (42, 1396), (44, -606), (45, -120), (50, 388), (52, 426), (63, -84), (66, -501), (70, -156), (75, -466), (78, -12), (98, 390), (99, 624), (105, 32), (110, 102), (117, 450), (130, -174), (154, 252), (165, -162), (175, 292), (182, -252), (195, -75), (231, -576), (242, 84), (273, -450)] := by
  change add (mul [(1, -36)] (minor tbl 0x3215310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4314310, [(1, 42)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 1410), (12, -1032), (18, -1731), (20, -1072), (27, 84), (28, -916), (30, 2266), (42, 1396), (44, -438), (45, -120), (50, 304), (52, 426), (63, -84), (66, -501), (70, -156), (75, -466), (78, -12), (98, 390), (99, 624), (105, 32), (110, 186), (117, 450), (130, -174), (154, 252), (165, -162), (175, 292), (182, -252), (195, -75), (231, -576), (273, -450)] := by
  change add (mul [(1, 42)] (minor tbl 0x4314310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x6214310, [(1, -292)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 534), (12, -156), (18, -1731), (20, 96), (27, 84), (28, -624), (30, 1098), (42, 1104), (44, -438), (45, -120), (50, 12), (52, 426), (63, -84), (66, -501), (70, -156), (75, -174), (78, -12), (98, 390), (99, 624), (105, 324), (110, 186), (117, 450), (130, -174), (154, 252), (165, -162), (182, -252), (195, -75), (231, -576), (273, -450)] := by
  change add (mul [(1, -292)] (minor tbl 0x6214310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x4214310, [(1, 6)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 504), (12, -144), (18, -1731), (20, 120), (27, 84), (28, -624), (30, 1086), (42, 1104), (44, -426), (45, -120), (50, 18), (52, 426), (63, -84), (66, -495), (70, -156), (75, -174), (78, -12), (98, 390), (99, 624), (105, 324), (110, 174), (117, 450), (130, -174), (154, 252), (165, -162), (182, -252), (195, -75), (231, -576), (273, -450)] := by
  change add (mul [(1, 6)] (minor tbl 0x4214310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x6217210, [(1, 450)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 504), (12, -144), (18, -381), (20, 120), (27, 84), (28, -624), (30, 1086), (42, -696), (44, -426), (45, -120), (50, 18), (52, 426), (63, -84), (66, -45), (70, -156), (75, -174), (78, 438), (98, 390), (99, 174), (105, 324), (110, 174), (130, -174), (154, 252), (165, -162), (182, -252), (195, -75), (231, -126)] := by
  change add (mul [(1, 450)] (minor tbl 0x6217210)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x5217210, [(1, -126)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 504), (12, -396), (18, -129), (20, 120), (27, 84), (28, -624), (30, 1590), (42, -948), (44, -174), (45, -246), (50, 18), (52, 174), (63, -84), (66, -297), (70, -156), (75, -174), (78, 312), (98, 390), (99, 174), (105, 324), (110, 174), (130, -174), (165, -162), (195, -75)] := by
  change add (mul [(1, -126)] (minor tbl 0x5217210)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4217210, [(1, -162)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 504), (12, -720), (18, 195), (20, 120), (27, 84), (28, -624), (30, 1266), (42, -948), (44, 150), (45, -246), (50, 18), (52, -150), (63, -84), (66, -621), (70, -156), (75, -174), (78, 150), (98, 390), (99, 174), (102, 648), (105, 324), (110, -150), (130, 150), (153, -162), (195, -75)] := by
  change add (mul [(1, -162)] (minor tbl 0x4217210)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x3217210, [(1, -75)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 504), (12, -570), (18, 270), (20, 120), (27, 84), (28, -624), (30, 1116), (42, -948), (45, -246), (50, 18), (63, -84), (66, -696), (70, -156), (75, -174), (98, 390), (99, 174), (102, 648), (105, 324), (153, -162)] := by
  change add (mul [(1, -75)] (minor tbl 0x3217210)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x6216210, [(1, 81)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 504), (12, -732), (18, 594), (20, 120), (27, -78), (28, -624), (30, 1116), (42, -624), (45, -246), (50, 18), (63, 78), (66, -696), (70, -156), (75, -174), (98, 390), (99, 174), (102, 648), (105, 324), (147, -162), (153, -162)] := by
  change add (mul [(1, 81)] (minor tbl 0x6216210)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x5216210, [(1, 162)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 504), (12, -570), (18, 918), (20, 120), (27, -78), (28, -624), (30, 1116), (42, -300), (45, -246), (50, 18), (63, -246), (66, -696), (70, -156), (75, -174), (98, 390), (99, 174), (105, 324)] := by
  change add (mul [(1, 162)] (minor tbl 0x5216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x3216210, [(1, -246)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 504), (12, 168), (18, 180), (20, 120), (27, -78), (28, -624), (30, 870), (42, -546), (50, 18), (66, -696), (70, -156), (75, -174), (98, 390), (99, 174), (105, 78)] := by
  change add (mul [(1, -246)] (minor tbl 0x3216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x5215210, [(1, 195)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 114), (12, 948), (18, -210), (20, 120), (27, -78), (28, 156), (30, 870), (42, -156), (50, 18), (66, -696), (70, -156), (75, -174), (99, 174), (105, 78)] := by
  change add (mul [(1, 195)] (minor tbl 0x5215210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x3215210, [(1, 78)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 270), (12, 1182), (18, -678), (20, -36), (30, 1026), (50, 18), (66, -696), (75, -174), (99, 174)] := by
  change add (mul [(1, 78)] (minor tbl 0x3215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, -174)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, -78), (12, 660), (18, -330), (20, 660), (30, 330), (50, -330)] := by
  change add (mul [(1, -174)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -165)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 252)] := by
  change add (mul [(1, -165)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x6b6140329684202218000, scale := 252,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 8 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 252) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 8 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Pair4And1Rank3

#print axioms Pair4And1Rank3.all_checked
#print axioms Pair4And1Rank3.no_realization

namespace Pair4And1Rank4

private abbrev tbl := table 8 7 0x8b6140329684202218000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(8, 2), (12, 3), (18, -2), (20, -4), (30, 4), (50, 2), (66, -4), (75, -1), (99, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x3215210 = [(8, 2), (12, 3), (18, -6), (20, -2), (27, 1), (28, -2), (30, 2), (42, 2), (70, 2), (105, -1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x3216210 = [(12, -3), (18, 3), (30, 1), (42, 1), (45, -1), (63, -1), (105, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x5216210 = [(12, 1), (18, 2), (42, 2), (63, -2), (102, -4), (147, 1), (153, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x6216210 = [(12, -2), (18, 4), (27, -2), (42, 4), (63, 2), (147, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x3217210 = [(12, -2), (18, -1), (30, 2), (44, 2), (52, -2), (66, 1), (78, 2), (110, -2), (130, 2), (195, -1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x4217210 = [(12, 2), (18, -2), (30, 2), (44, -2), (52, 2), (66, 2), (78, 1), (102, -4), (110, 2), (130, -2), (153, 1), (165, -1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x5217210 = [(12, 2), (18, -2), (30, -4), (42, 2), (44, -2), (45, 1), (52, 2), (66, 2), (78, 1), (154, 2), (182, -2), (231, -1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x6217210 = [(18, 3), (63, -1), (66, -3), (78, 1), (117, -1), (231, 1), (273, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_11 : minor tbl 0x6214310 = [(8, 3), (12, -3), (20, -4), (28, -1), (30, 4), (42, 1), (50, 1), (75, -1), (105, -1), (175, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x7214310 = [(12, 3), (20, -2), (30, -2), (44, -3), (50, 2), (68, 2), (102, -2), (110, 4), (170, -2), (255, 1), (275, -1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x3215310 = [(8, -2), (12, 4), (18, -2), (20, -3), (30, -4), (45, 1), (50, 2), (70, 4), (175, -1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x7215310 = [(12, 3), (20, 2), (28, -2), (30, -4), (44, -3), (50, -2), (70, 2), (75, 1), (110, 2), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x3216310 = [(8, 2), (12, -4), (18, 2), (20, -3), (30, 3), (50, 1), (70, -1), (75, -1), (105, -1), (175, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x4216310 = [(8, 1), (12, -3), (18, 2), (20, -1), (28, -1), (30, 1), (66, 1), (70, 1), (99, -1), (105, -1), (231, 1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x5216310 = [(8, -1), (12, -1), (18, 3), (20, 1), (27, -1), (28, -1), (63, 1), (68, 2), (70, 1), (102, -2), (105, -1), (170, -2), (255, 1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x7216310 = [(12, -1), (18, 1), (30, 1), (42, 1), (44, 1), (66, -1), (105, -1), (110, -1), (154, -1), (385, 1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x4316310 = [(8, 2), (12, -2), (20, -2), (30, 2), (44, -2), (66, 2), (70, 1), (110, 1), (165, -1), (175, -1), (385, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5217310 = [(8, -2), (18, 2), (20, 4), (30, -4), (44, -3), (50, -2), (52, 2), (66, 4), (75, 1), (78, -2), (99, -1), (130, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x6317310 = [(8, -2), (12, 2), (20, 3), (30, 1), (44, 2), (50, -1), (66, -2), (70, 1), (110, -4), (175, -1), (275, 1), (385, 1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_25 : minor tbl 0x6215410 = [(8, 2), (12, 1), (20, -1), (28, -1), (30, -1), (42, 1), (68, -2), (70, -1), (98, 1), (102, -1), (170, 2)] := by decide +kernel
private theorem minor_26 : minor tbl 0x7215410 = [(20, -4), (28, 2), (30, -1), (50, 2), (68, 2), (102, 1), (110, -1), (154, 1), (238, -2)] := by decide +kernel
private theorem minor_27 : minor tbl 0x6315410 = [(8, 2), (12, -1), (18, 1), (20, 1), (42, 1), (44, -1), (66, -1), (68, -2), (154, -1), (170, -1), (374, 2)] := by decide +kernel
private theorem minor_28 : minor tbl 0x7315410 = [(12, 2), (20, -2), (44, -2), (50, -1), (66, 1), (68, 2), (102, -2), (110, 2), (170, 1), (242, -1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x5216410 = [(8, 1), (18, 2), (20, -1), (28, 1), (30, -1), (42, -1), (68, -2), (70, -1), (78, 1), (102, -1), (117, -1), (170, 2), (273, 1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x4316410 = [(8, 2), (12, -2), (20, -2), (28, 1), (30, 2), (44, 1), (66, -1), (70, -1), (154, -1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x5416410 = [(8, 3), (52, -1), (68, -3), (78, 1), (182, 1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x4217410 = [(8, 2), (12, -2), (20, -2), (44, -2), (52, 3), (66, 2), (68, -2), (102, -1), (110, -1), (170, 2)] := by decide +kernel
private theorem minor_33 : minor tbl 0x6217410 = [(12, 3), (30, -2), (42, -1), (52, -1), (66, -3), (78, 1), (110, 1), (165, 1), (182, 1), (231, 1), (385, -1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x4317410 = [(8, 5), (20, -2), (44, -4), (68, -2), (110, 2), (170, -1), (242, -1), (374, 2)] := by decide +kernel
private theorem minor_35 : minor tbl 0x6417410 = [(8, 1), (12, 2), (28, -1), (44, -1), (66, -2), (68, -1), (102, 1), (154, 1), (238, 1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x5216510 = [(8, 1), (18, 2), (42, -2), (68, -2), (98, -1), (102, -1), (238, 2)] := by decide +kernel

private def tail_37 : List WeightedMinor := []
private theorem value_37 : sumTerms tbl tail_37 = [] := rfl
private def tail_36 : List WeightedMinor := (0x5216510, [(1, -36)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, -36), (18, -72), (42, 72), (68, 72), (98, 36), (102, 36), (238, -72)] := by
  change add (mul [(1, -36)] (minor tbl 0x5216510)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x6417410, [(1, 24)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, -12), (12, 48), (18, -72), (28, -24), (42, 72), (44, -24), (66, -48), (68, 48), (98, 36), (102, 60), (154, 24), (238, -48)] := by
  change add (mul [(1, 24)] (minor tbl 0x6417410)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x4317410, [(1, -24)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, -132), (12, 48), (18, -72), (20, 48), (28, -24), (42, 72), (44, 72), (66, -48), (68, 96), (98, 36), (102, 60), (110, -48), (154, 24), (170, 24), (238, -48), (242, 24), (374, -48)] := by
  change add (mul [(1, -24)] (minor tbl 0x4317410)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x6217410, [(1, -36)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, -132), (12, -60), (18, -72), (20, 48), (28, -24), (30, 72), (42, 108), (44, 72), (52, 36), (66, 60), (68, 96), (78, -36), (98, 36), (102, 60), (110, -84), (154, 24), (165, -36), (170, 24), (182, -36), (231, -36), (238, -48), (242, 24), (374, -48), (385, 36)] := by
  change add (mul [(1, -36)] (minor tbl 0x6217410)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x4217410, [(1, 12)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, -108), (12, -84), (18, -72), (20, 24), (28, -24), (30, 72), (42, 108), (44, 48), (52, 72), (66, 84), (68, 72), (78, -36), (98, 36), (102, 48), (110, -96), (154, 24), (165, -36), (170, 48), (182, -36), (231, -36), (238, -48), (242, 24), (374, -48), (385, 36)] := by
  change add (mul [(1, 12)] (minor tbl 0x4217410)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x5416410, [(1, 24)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -36), (12, -84), (18, -72), (20, 24), (28, -24), (30, 72), (42, 108), (44, 48), (52, 48), (66, 84), (78, -12), (98, 36), (102, 48), (110, -96), (154, 24), (165, -36), (170, 48), (182, -12), (231, -36), (238, -48), (242, 24), (374, -48), (385, 36)] := by
  change add (mul [(1, 24)] (minor tbl 0x5416410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x4316410, [(1, 28)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 20), (12, -140), (18, -72), (20, -32), (28, 4), (30, 128), (42, 108), (44, 76), (52, 48), (66, 56), (70, -28), (78, -12), (98, 36), (102, 48), (110, -96), (154, -4), (165, -36), (170, 48), (182, -12), (231, -36), (238, -48), (242, 24), (374, -48), (385, 36)] := by
  change add (mul [(1, 28)] (minor tbl 0x4316410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x5216410, [(1, 12)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 32), (12, -140), (18, -48), (20, -44), (28, 16), (30, 116), (42, 96), (44, 76), (52, 48), (66, 56), (68, -24), (70, -40), (98, 36), (102, 36), (110, -96), (117, -12), (154, -4), (165, -36), (170, 72), (182, -12), (231, -36), (238, -48), (242, 24), (273, 12), (374, -48), (385, 36)] := by
  change add (mul [(1, 12)] (minor tbl 0x5216410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x7315410, [(1, 24)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 32), (12, -92), (18, -48), (20, -92), (28, 16), (30, 116), (42, 96), (44, 28), (50, -24), (52, 48), (66, 80), (68, 24), (70, -40), (98, 36), (102, -12), (110, -48), (117, -12), (154, -4), (165, -36), (170, 96), (182, -12), (231, -36), (238, -48), (273, 12), (374, -48), (385, 36)] := by
  change add (mul [(1, 24)] (minor tbl 0x7315410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x6315410, [(1, 24)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 80), (12, -116), (18, -24), (20, -68), (28, 16), (30, 116), (42, 120), (44, 4), (50, -24), (52, 48), (66, 56), (68, -24), (70, -40), (98, 36), (102, -12), (110, -48), (117, -12), (154, -28), (165, -36), (170, 72), (182, -12), (231, -36), (238, -48), (273, 12), (385, 36)] := by
  change add (mul [(1, 24)] (minor tbl 0x6315410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x7215410, [(1, -24)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 80), (12, -116), (18, -24), (20, 28), (28, -32), (30, 140), (42, 120), (44, 4), (50, -72), (52, 48), (66, 56), (68, -72), (70, -40), (98, 36), (102, -36), (110, -24), (117, -12), (154, -52), (165, -36), (170, 72), (182, -12), (231, -36), (273, 12), (385, 36)] := by
  change add (mul [(1, -24)] (minor tbl 0x7215410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x6215410, [(1, -36)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 8), (12, -152), (18, -24), (20, 64), (28, 4), (30, 176), (42, 84), (44, 4), (50, -72), (52, 48), (66, 56), (70, -4), (110, -24), (117, -12), (154, -52), (165, -36), (182, -12), (231, -36), (273, 12), (385, 36)] := by
  change add (mul [(1, -36)] (minor tbl 0x6215410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x4215410, [(1, -114)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 8), (12, -152), (18, -24), (20, 406), (28, -338), (30, 176), (42, 84), (44, 4), (50, -72), (52, 276), (66, 56), (70, -4), (78, 114), (110, -24), (117, -12), (130, -228), (154, -52), (165, -36), (182, -12), (231, -36), (273, 12), (385, 36)] := by
  change add (mul [(1, -114)] (minor tbl 0x4215410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x6317310, [(1, 78)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, -148), (12, 4), (18, -24), (20, 640), (28, -338), (30, 254), (42, 84), (44, 160), (50, -150), (52, 276), (66, -100), (70, 74), (78, 114), (110, -336), (117, -12), (130, -228), (154, -52), (165, -36), (175, -78), (182, -12), (231, -36), (273, 12), (275, 78), (385, 114)] := by
  change add (mul [(1, 78)] (minor tbl 0x6317310)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5217310, [(1, -12)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, -124), (12, 4), (18, -48), (20, 592), (28, -338), (30, 302), (42, 84), (44, 196), (50, -126), (52, 252), (66, -148), (70, 74), (75, -12), (78, 138), (99, 12), (110, -336), (117, -12), (130, -240), (154, -52), (165, -36), (175, -78), (182, -12), (231, -36), (273, 12), (275, 78), (385, 114)] := by
  change add (mul [(1, -12)] (minor tbl 0x5217310)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x4316310, [(1, 84)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 44), (12, -164), (18, -48), (20, 424), (28, -338), (30, 470), (42, 84), (44, 28), (50, -126), (52, 252), (66, 20), (70, 158), (75, -12), (78, 138), (99, 12), (110, -252), (117, -12), (130, -240), (154, -52), (165, -120), (175, -162), (182, -12), (231, -36), (273, 12), (275, 78), (385, 198)] := by
  change add (mul [(1, 84)] (minor tbl 0x4316310)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x7216310, [(1, -174)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 44), (12, 10), (18, -222), (20, 424), (28, -338), (30, 296), (42, -90), (44, -146), (50, -126), (52, 252), (66, 194), (70, 158), (75, -12), (78, 138), (99, 12), (105, 174), (110, -78), (117, -12), (130, -240), (154, 122), (165, -120), (175, -162), (182, -12), (231, -36), (273, 12), (275, 78), (385, 24)] := by
  change add (mul [(1, -174)] (minor tbl 0x7216310)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x5216310, [(1, -78)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 122), (12, 88), (18, -456), (20, 346), (27, 78), (28, -260), (30, 296), (42, -90), (44, -146), (50, -126), (52, 252), (63, -78), (66, 194), (68, -156), (70, 80), (75, -12), (78, 138), (99, 12), (102, 156), (105, 252), (110, -78), (117, -12), (130, -240), (154, 122), (165, -120), (170, 156), (175, -162), (182, -12), (231, -36), (255, -78), (273, 12), (275, 78), (385, 24)] := by
  change add (mul [(1, -78)] (minor tbl 0x5216310)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x4216310, [(1, 42)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 164), (12, -38), (18, -372), (20, 304), (27, 78), (28, -302), (30, 338), (42, -90), (44, -146), (50, -126), (52, 252), (63, -78), (66, 236), (68, -156), (70, 122), (75, -12), (78, 138), (99, -30), (102, 156), (105, 210), (110, -78), (117, -12), (130, -240), (154, 122), (165, -120), (170, 156), (175, -162), (182, -12), (231, 6), (255, -78), (273, 12), (275, 78), (385, 24)] := by
  change add (mul [(1, 42)] (minor tbl 0x4216310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x3216310, [(1, -172)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, -180), (12, 650), (18, -716), (20, 820), (27, 78), (28, -302), (30, -178), (42, -90), (44, -146), (50, -298), (52, 252), (63, -78), (66, 236), (68, -156), (70, 294), (75, 160), (78, 138), (99, -30), (102, 156), (105, 382), (110, -78), (117, -12), (130, -240), (154, 122), (165, -120), (170, 156), (175, -334), (182, -12), (231, 6), (255, -78), (273, 12), (275, 78), (385, 24)] := by
  change add (mul [(1, -172)] (minor tbl 0x3216310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x7215310, [(1, 24)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, -180), (12, 722), (18, -716), (20, 868), (27, 78), (28, -350), (30, -274), (42, -90), (44, -218), (50, -346), (52, 252), (63, -78), (66, 236), (68, -156), (70, 342), (75, 184), (78, 138), (99, -30), (102, 156), (105, 382), (110, -30), (117, -12), (130, -240), (154, 170), (165, -120), (170, 156), (175, -334), (182, -12), (231, 6), (255, -78), (273, 12), (275, 78)] := by
  change add (mul [(1, 24)] (minor tbl 0x7215310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x5215310, [(1, 215)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, -1255), (12, 1582), (18, -501), (20, 1298), (27, 78), (28, 80), (30, -704), (42, -520), (44, -218), (50, -346), (52, 252), (63, -78), (66, 236), (68, -156), (70, 557), (75, 184), (78, 138), (99, -30), (102, 156), (105, 382), (110, -30), (117, -12), (130, -240), (154, 170), (165, -120), (170, 156), (175, -334), (182, -12), (231, 6), (255, -78), (273, 12), (275, 78)] := by
  change add (mul [(1, 215)] (minor tbl 0x5215310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4215310, [(1, 79)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -1650), (12, 1740), (18, -501), (20, 1456), (27, 78), (28, 238), (30, -862), (42, -520), (44, -60), (50, -346), (52, 410), (63, -78), (66, 315), (68, -156), (70, 636), (75, 184), (78, -20), (99, -30), (102, 156), (105, 382), (110, -30), (117, -12), (130, -398), (154, 12), (165, -120), (170, 156), (175, -334), (182, -12), (195, 79), (231, 6), (255, -78), (273, 12), (275, 78)] := by
  change add (mul [(1, 79)] (minor tbl 0x4215310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x3215310, [(1, -180)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, -1290), (12, 1020), (18, -141), (20, 1996), (27, 78), (28, 238), (30, -142), (42, -520), (44, -60), (45, -180), (50, -706), (52, 410), (63, -78), (66, 315), (68, -156), (70, -84), (75, 184), (78, -20), (99, -30), (102, 156), (105, 382), (110, -30), (117, -12), (130, -398), (154, 12), (165, -120), (170, 156), (175, -154), (182, -12), (195, 79), (231, 6), (255, -78), (273, 12), (275, 78)] := by
  change add (mul [(1, -180)] (minor tbl 0x3215310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x7214310, [(1, 78)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, -1290), (12, 1254), (18, -141), (20, 1840), (27, 78), (28, 238), (30, -298), (42, -520), (44, -294), (45, -180), (50, -550), (52, 410), (63, -78), (66, 315), (70, -84), (75, 184), (78, -20), (99, -30), (105, 382), (110, 282), (117, -12), (130, -398), (154, 12), (165, -120), (175, -154), (182, -12), (195, 79), (231, 6), (273, 12)] := by
  change add (mul [(1, 78)] (minor tbl 0x7214310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x6214310, [(1, 154)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, -828), (12, 792), (18, -141), (20, 1224), (27, 78), (28, 84), (30, 318), (42, -366), (44, -294), (45, -180), (50, -396), (52, 410), (63, -78), (66, 315), (70, -84), (75, 30), (78, -20), (99, -30), (105, 228), (110, 282), (117, -12), (130, -398), (154, 12), (165, -120), (182, -12), (195, 79), (231, 6), (273, 12)] := by
  change add (mul [(1, 154)] (minor tbl 0x6214310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4214310, [(1, -58)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, -538), (12, 676), (18, -141), (20, 992), (27, 78), (28, 84), (30, 434), (42, -366), (44, -410), (45, -180), (50, -454), (52, 410), (63, -78), (66, 257), (70, -84), (75, 30), (78, -20), (99, -30), (105, 228), (110, 398), (117, -12), (130, -398), (154, 12), (165, -120), (182, -12), (195, 79), (231, 6), (273, 12)] := by
  change add (mul [(1, -58)] (minor tbl 0x4214310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x6217210, [(1, -12)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, -538), (12, 676), (18, -177), (20, 992), (27, 78), (28, 84), (30, 434), (42, -366), (44, -410), (45, -180), (50, -454), (52, 410), (63, -66), (66, 293), (70, -84), (75, 30), (78, -32), (99, -30), (105, 228), (110, 398), (130, -398), (154, 12), (165, -120), (182, -12), (195, 79), (231, -6)] := by
  change add (mul [(1, -12)] (minor tbl 0x6217210)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x5217210, [(1, -6)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, -538), (12, 664), (18, -165), (20, 992), (27, 78), (28, 84), (30, 458), (42, -378), (44, -398), (45, -186), (50, -454), (52, 398), (63, -66), (66, 281), (70, -84), (75, 30), (78, -38), (99, -30), (105, 228), (110, 398), (130, -398), (165, -120), (195, 79)] := by
  change add (mul [(1, -6)] (minor tbl 0x5217210)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x4217210, [(1, -120)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, -538), (12, 424), (18, 75), (20, 992), (27, 78), (28, 84), (30, 218), (42, -378), (44, -158), (45, -186), (50, -454), (52, 158), (63, -66), (66, 41), (70, -84), (75, 30), (78, -158), (99, -30), (102, 480), (105, 228), (110, 158), (130, -158), (153, -120), (195, 79)] := by
  change add (mul [(1, -120)] (minor tbl 0x4217210)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x3217210, [(1, 79)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, -538), (12, 266), (18, -4), (20, 992), (27, 78), (28, 84), (30, 376), (42, -378), (45, -186), (50, -454), (63, -66), (66, 120), (70, -84), (75, 30), (99, -30), (102, 480), (105, 228), (153, -120)] := by
  change add (mul [(1, 79)] (minor tbl 0x3217210)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x6216210, [(1, 60)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -538), (12, 146), (18, 236), (20, 992), (27, -42), (28, 84), (30, 376), (42, -138), (45, -186), (50, -454), (63, 54), (66, 120), (70, -84), (75, 30), (99, -30), (102, 480), (105, 228), (147, -120), (153, -120)] := by
  change add (mul [(1, 60)] (minor tbl 0x6216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x5216210, [(1, 120)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -538), (12, 266), (18, 476), (20, 992), (27, -42), (28, 84), (30, 376), (42, 102), (45, -186), (50, -454), (63, -186), (66, 120), (70, -84), (75, 30), (99, -30), (105, 228)] := by
  change add (mul [(1, 120)] (minor tbl 0x5216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x3216210, [(1, -186)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, -538), (12, 824), (18, -82), (20, 992), (27, -42), (28, 84), (30, 190), (42, -84), (50, -454), (66, 120), (70, -84), (75, 30), (99, -30), (105, 42)] := by
  change add (mul [(1, -186)] (minor tbl 0x3216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x3215210, [(1, 42)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -454), (12, 950), (18, -334), (20, 908), (30, 274), (50, -454), (66, 120), (75, 30), (99, -30)] := by
  change add (mul [(1, 42)] (minor tbl 0x3215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, 30)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, -394), (12, 1040), (18, -394), (20, 788), (30, 394), (50, -394)] := by
  change add (mul [(1, 30)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -197)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(12, 252)] := by
  change add (mul [(1, -197)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x8b6140329684202218000, scale := 252,
    factors := [(0, 0), (0, 0), (1, 0)], terms := tail_0 }

theorem all_checked : checked 8 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 252) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 8 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Pair4And1Rank4

#print axioms Pair4And1Rank4.all_checked
#print axioms Pair4And1Rank4.no_realization

namespace Pair4And1Rank5

private abbrev tbl := table 8 7 0xab6140329684202218000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(8, 2), (12, 3), (18, -2), (20, -4), (30, 4), (50, 2), (66, -4), (75, -1), (99, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x3215210 = [(8, 2), (12, 3), (18, -6), (20, -2), (27, 1), (28, -2), (30, 2), (42, 2), (70, 2), (105, -1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x3216210 = [(12, -3), (18, 3), (30, 1), (42, 1), (45, -1), (63, -1), (105, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x5216210 = [(12, 1), (18, 2), (42, 2), (63, -2), (102, -4), (147, 1), (153, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x6216210 = [(12, -2), (18, 4), (27, -2), (42, 4), (63, 2), (147, -2)] := by decide +kernel
private theorem minor_8 : minor tbl 0x3217210 = [(12, -2), (18, -1), (30, 2), (44, 2), (52, -2), (66, 1), (78, 2), (110, -2), (130, 2), (195, -1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4217210 = [(12, 2), (18, -2), (30, 2), (44, -2), (52, 2), (66, 2), (78, 1), (102, -4), (110, 2), (130, -2), (153, 1), (165, -1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x5217210 = [(12, 2), (18, -2), (30, -4), (42, 2), (44, -2), (45, 1), (52, 2), (66, 2), (78, 1), (154, 2), (182, -2), (231, -1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x6217210 = [(18, 3), (63, -1), (66, 1), (78, -3), (99, -1), (231, 1), (273, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_13 : minor tbl 0x6214310 = [(8, 3), (12, -3), (20, -4), (28, -1), (30, 4), (42, 1), (50, 1), (75, -1), (105, -1), (175, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x3215310 = [(8, -2), (12, 4), (18, -2), (20, -3), (30, -4), (45, 1), (50, 2), (70, 4), (175, -1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x7215310 = [(12, 3), (20, 2), (28, -2), (30, -4), (44, -3), (50, -2), (70, 2), (75, 1), (110, 2), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x3216310 = [(8, 2), (12, -4), (18, 2), (20, -3), (30, 3), (50, 1), (70, -1), (75, -1), (105, -1), (175, 1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x4216310 = [(8, 1), (12, -3), (18, 2), (20, -1), (28, -1), (30, 1), (66, 1), (70, 1), (99, -1), (105, -1), (231, 1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x7216310 = [(12, -1), (18, 1), (30, 1), (42, 1), (44, -1), (52, 2), (66, 1), (78, -2), (105, -1), (110, 1), (130, -2), (154, -1), (165, -1), (195, 1), (385, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x4316310 = [(8, 2), (12, -2), (20, -2), (30, 2), (44, -2), (66, 2), (70, 1), (110, 1), (165, -1), (175, -1), (385, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x5217310 = [(8, -2), (18, 2), (20, 4), (30, -4), (44, -3), (50, -2), (52, 2), (66, 4), (75, 1), (78, -2), (99, -1), (130, 1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x6317310 = [(8, -2), (12, 2), (20, 3), (30, 1), (44, 2), (50, -1), (66, -2), (70, 1), (130, -4), (175, -1), (325, 1), (385, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_26 : minor tbl 0x6215410 = [(8, 2), (12, 1), (20, -1), (28, -1), (30, -1), (42, 1), (68, -2), (70, -1), (98, 1), (102, -1), (170, 2)] := by decide +kernel
private theorem minor_27 : minor tbl 0x7215410 = [(20, -4), (28, 2), (30, -1), (50, 2), (68, 2), (102, 1), (110, -1), (154, 1), (238, -2)] := by decide +kernel
private theorem minor_28 : minor tbl 0x6315410 = [(8, 2), (12, -1), (18, 1), (20, 1), (42, 1), (44, -1), (66, -1), (68, -2), (154, -1), (170, -1), (374, 2)] := by decide +kernel
private theorem minor_29 : minor tbl 0x7315410 = [(12, 2), (20, -2), (44, -2), (50, -1), (66, 1), (68, 2), (102, -2), (110, 2), (170, 1), (242, -1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5216410 = [(8, 1), (18, 2), (20, -1), (28, 1), (30, -1), (42, -1), (68, -2), (70, -1), (78, 1), (102, -1), (117, -1), (170, 2), (273, 1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x4316410 = [(8, 2), (12, -2), (20, -2), (28, 1), (30, 2), (44, 1), (66, -1), (70, -1), (154, -1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x5416410 = [(8, 3), (52, -1), (68, -3), (78, 1), (182, 1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x4217410 = [(8, 2), (12, -2), (20, -2), (44, -2), (52, 3), (66, 2), (68, -2), (102, -1), (110, -1), (170, 2)] := by decide +kernel
private theorem minor_34 : minor tbl 0x6217410 = [(12, 3), (30, -2), (42, -1), (44, 2), (52, -3), (66, -2), (110, -1), (130, 2), (165, 1), (182, 1), (231, 1), (385, -1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x4317410 = [(8, 5), (20, -2), (44, -4), (68, -2), (110, 2), (170, -1), (242, -1), (374, 2)] := by decide +kernel
private theorem minor_36 : minor tbl 0x6417410 = [(8, 1), (12, 2), (28, -1), (44, 2), (52, -3), (66, -2), (68, -1), (102, 1), (154, 1), (238, 1)] := by decide +kernel

private def tail_37 : List WeightedMinor := []
private theorem value_37 : sumTerms tbl tail_37 = [] := rfl
private def tail_36 : List WeightedMinor := (0x6417410, [(1, -12)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, -12), (12, -24), (28, 12), (44, -24), (52, 36), (66, 24), (68, 12), (102, -12), (154, -12), (238, -12)] := by
  change add (mul [(1, -12)] (minor tbl 0x6417410)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x4317410, [(1, 12)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, 48), (12, -24), (20, -24), (28, 12), (44, -72), (52, 36), (66, 24), (68, -12), (102, -12), (110, 24), (154, -12), (170, -12), (238, -12), (242, -12), (374, 24)] := by
  change add (mul [(1, 12)] (minor tbl 0x4317410)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x6217410, [(1, -54)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 48), (12, -186), (20, -24), (28, 12), (30, 108), (42, 54), (44, -180), (52, 198), (66, 132), (68, -12), (102, -12), (110, 78), (130, -108), (154, -12), (165, -54), (170, -12), (182, -54), (231, -54), (238, -12), (242, -12), (374, 24), (385, 54)] := by
  change add (mul [(1, -54)] (minor tbl 0x6217410)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x4217410, [(1, 54)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 156), (12, -294), (20, -132), (28, 12), (30, 108), (42, 54), (44, -288), (52, 360), (66, 240), (68, -120), (102, -66), (110, 24), (130, -108), (154, -12), (165, -54), (170, 96), (182, -54), (231, -54), (238, -12), (242, -12), (374, 24), (385, 54)] := by
  change add (mul [(1, 54)] (minor tbl 0x4217410)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x5416410, [(1, -12)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 120), (12, -294), (20, -132), (28, 12), (30, 108), (42, 54), (44, -288), (52, 372), (66, 240), (68, -84), (78, -12), (102, -66), (110, 24), (130, -108), (154, -12), (165, -54), (170, 96), (182, -66), (231, -54), (238, -12), (242, -12), (374, 24), (385, 54)] := by
  change add (mul [(1, -12)] (minor tbl 0x5416410)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x4316410, [(1, 82)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, 284), (12, -458), (20, -296), (28, 94), (30, 272), (42, 54), (44, -206), (52, 372), (66, 158), (68, -84), (70, -82), (78, -12), (102, -66), (110, 24), (130, -108), (154, -94), (165, -54), (170, 96), (182, -66), (231, -54), (238, -12), (242, -12), (374, 24), (385, 54)] := by
  change add (mul [(1, 82)] (minor tbl 0x4316410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5216410, [(1, -60)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 224), (12, -458), (18, -120), (20, -236), (28, 34), (30, 332), (42, 114), (44, -206), (52, 372), (66, 158), (68, 36), (70, -22), (78, -72), (102, -6), (110, 24), (117, 60), (130, -108), (154, -94), (165, -54), (170, -24), (182, -66), (231, -54), (238, -12), (242, -12), (273, -60), (374, 24), (385, 54)] := by
  change add (mul [(1, -60)] (minor tbl 0x5216410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x7315410, [(1, -12)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 224), (12, -482), (18, -120), (20, -212), (28, 34), (30, 332), (42, 114), (44, -182), (50, 12), (52, 372), (66, 146), (68, 12), (70, -22), (78, -72), (102, 18), (117, 60), (130, -108), (154, -94), (165, -54), (170, -36), (182, -66), (231, -54), (238, -12), (273, -60), (374, 24), (385, 54)] := by
  change add (mul [(1, -12)] (minor tbl 0x7315410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x6315410, [(1, -12)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 200), (12, -470), (18, -132), (20, -224), (28, 34), (30, 332), (42, 102), (44, -170), (50, 12), (52, 372), (66, 158), (68, 36), (70, -22), (78, -72), (102, 18), (117, 60), (130, -108), (154, -82), (165, -54), (170, -24), (182, -66), (231, -54), (238, -12), (273, -60), (385, 54)] := by
  change add (mul [(1, -12)] (minor tbl 0x6315410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x7215410, [(1, -6)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 200), (12, -470), (18, -132), (20, -200), (28, 22), (30, 338), (42, 102), (44, -170), (52, 372), (66, 158), (68, 24), (70, -22), (78, -72), (102, 12), (110, 6), (117, 60), (130, -108), (154, -88), (165, -54), (170, -24), (182, -66), (231, -54), (273, -60), (385, 54)] := by
  change add (mul [(1, -6)] (minor tbl 0x7215410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x6215410, [(1, 12)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 224), (12, -458), (18, -132), (20, -212), (28, 10), (30, 326), (42, 114), (44, -170), (52, 372), (66, 158), (70, -34), (78, -72), (98, 12), (110, 6), (117, 60), (130, -108), (154, -88), (165, -54), (182, -66), (231, -54), (273, -60), (385, 54)] := by
  change add (mul [(1, 12)] (minor tbl 0x6215410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x4215410, [(1, 9)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 224), (12, -458), (18, -132), (20, -239), (28, 37), (30, 326), (42, 114), (44, -170), (52, 354), (66, 158), (70, -34), (78, -81), (98, 12), (110, 6), (117, 60), (130, -90), (154, -88), (165, -54), (182, -66), (231, -54), (273, -60), (385, 54)] := by
  change add (mul [(1, 9)] (minor tbl 0x4215410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x6317310, [(1, -96)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 416), (12, -650), (18, -132), (20, -527), (28, 37), (30, 230), (42, 114), (44, -362), (50, 96), (52, 354), (66, 350), (70, -130), (78, -81), (98, 12), (110, 6), (117, 60), (130, 294), (154, -88), (165, -54), (175, 96), (182, -66), (231, -54), (273, -60), (325, -96), (385, -42)] := by
  change add (mul [(1, -96)] (minor tbl 0x6317310)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x5217310, [(1, -66)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 548), (12, -650), (18, -264), (20, -791), (28, 37), (30, 494), (42, 114), (44, -164), (50, 228), (52, 222), (66, 86), (70, -130), (75, -66), (78, 51), (98, 12), (99, 66), (110, 6), (117, 60), (130, 228), (154, -88), (165, -54), (175, 96), (182, -66), (231, -54), (273, -60), (325, -96), (385, -42)] := by
  change add (mul [(1, -66)] (minor tbl 0x5217310)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x4316310, [(1, 162)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 872), (12, -974), (18, -264), (20, -1115), (28, 37), (30, 818), (42, 114), (44, -488), (50, 228), (52, 222), (66, 410), (70, 32), (75, -66), (78, 51), (98, 12), (99, 66), (110, 168), (117, 60), (130, 228), (154, -88), (165, -216), (175, -66), (182, -66), (231, -54), (273, -60), (325, -96), (385, 120)] := by
  change add (mul [(1, 162)] (minor tbl 0x4316310)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x7216310, [(1, -138)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 872), (12, -836), (18, -402), (20, -1115), (28, 37), (30, 680), (42, -24), (44, -350), (50, 228), (52, -54), (66, 272), (70, 32), (75, -66), (78, 327), (98, 12), (99, 66), (105, 138), (110, 30), (117, 60), (130, 504), (154, 50), (165, -78), (175, -66), (182, -66), (195, -138), (231, -54), (273, -60), (325, -96), (385, -18)] := by
  change add (mul [(1, -138)] (minor tbl 0x7216310)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x4216310, [(1, -39)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 833), (12, -719), (18, -480), (20, -1076), (28, 76), (30, 641), (42, -24), (44, -350), (50, 228), (52, -54), (66, 233), (70, -7), (75, -66), (78, 327), (98, 12), (99, 105), (105, 177), (110, 30), (117, 60), (130, 504), (154, 50), (165, -78), (175, -66), (182, -66), (195, -138), (231, -93), (273, -60), (325, -96), (385, -18)] := by
  change add (mul [(1, -39)] (minor tbl 0x4216310)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x3216310, [(1, -91)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 651), (12, -355), (18, -662), (20, -803), (28, 76), (30, 368), (42, -24), (44, -350), (50, 137), (52, -54), (66, 233), (70, 84), (75, 25), (78, 327), (98, 12), (99, 105), (105, 268), (110, 30), (117, 60), (130, 504), (154, 50), (165, -78), (175, -157), (182, -66), (195, -138), (231, -93), (273, -60), (325, -96), (385, -18)] := by
  change add (mul [(1, -91)] (minor tbl 0x3216310)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x4315310, [(1, 96)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 459), (12, -163), (18, -662), (20, -419), (28, 76), (30, 464), (42, -24), (44, -158), (50, -55), (52, -54), (66, 41), (70, 84), (75, 25), (78, 327), (98, 12), (99, 105), (105, 268), (110, 126), (117, 60), (130, 120), (154, 50), (165, -78), (175, -157), (182, -66), (195, -138), (231, -93), (273, -60), (385, -18)] := by
  change add (mul [(1, 96)] (minor tbl 0x4315310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x7215310, [(1, -18)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 459), (12, -217), (18, -662), (20, -455), (28, 112), (30, 536), (42, -24), (44, -104), (50, -19), (52, -54), (66, 41), (70, 48), (75, 7), (78, 327), (98, 12), (99, 105), (105, 268), (110, 90), (117, 60), (130, 120), (154, 14), (165, -78), (175, -157), (182, -66), (195, -138), (231, -93), (273, -60)] := by
  change add (mul [(1, -18)] (minor tbl 0x7215310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x5215310, [(1, 122)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, -151), (12, 271), (18, -540), (20, -211), (28, 356), (30, 292), (42, -268), (44, -104), (50, -19), (52, -54), (66, 41), (70, 170), (75, 7), (78, 327), (98, 12), (99, 105), (105, 268), (110, 90), (117, 60), (130, 120), (154, 14), (165, -78), (175, -157), (182, -66), (195, -138), (231, -93), (273, -60)] := by
  change add (mul [(1, 122)] (minor tbl 0x5215310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x4215310, [(1, -26)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, -21), (12, 219), (18, -540), (20, -263), (28, 304), (30, 344), (42, -268), (44, -156), (50, -19), (52, -106), (66, 15), (70, 144), (75, 7), (78, 379), (98, 12), (99, 105), (105, 268), (110, 90), (117, 60), (130, 172), (154, 66), (165, -78), (175, -157), (182, -66), (195, -164), (231, -93), (273, -60)] := by
  change add (mul [(1, -26)] (minor tbl 0x4215310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x3215310, [(1, -105)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 189), (12, -201), (18, -330), (20, 52), (28, 304), (30, 764), (42, -268), (44, -156), (45, -105), (50, -229), (52, -106), (66, 15), (70, -276), (75, 7), (78, 379), (98, 12), (99, 105), (105, 268), (110, 90), (117, 60), (130, 172), (154, 66), (165, -78), (175, -52), (182, -66), (195, -164), (231, -93), (273, -60)] := by
  change add (mul [(1, -105)] (minor tbl 0x3215310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x6214310, [(1, 52)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 345), (12, -357), (18, -330), (20, -156), (28, 252), (30, 972), (42, -216), (44, -156), (45, -105), (50, -177), (52, -106), (66, 15), (70, -276), (75, -45), (78, 379), (98, 12), (99, 105), (105, 216), (110, 90), (117, 60), (130, 172), (154, 66), (165, -78), (182, -66), (195, -164), (231, -93), (273, -60)] := by
  change add (mul [(1, 52)] (minor tbl 0x6214310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4214310, [(1, 131)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, -310), (12, -95), (18, -330), (20, 368), (28, 252), (30, 710), (42, -216), (44, 106), (45, -105), (50, -46), (52, -106), (66, 146), (70, -276), (75, -45), (78, 379), (98, 12), (99, 105), (105, 216), (110, -172), (117, 60), (130, 172), (154, 66), (165, -78), (182, -66), (195, -164), (231, -93), (273, -60)] := by
  change add (mul [(1, 131)] (minor tbl 0x4214310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x6217210, [(1, 60)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, -310), (12, -95), (18, -150), (20, 368), (28, 252), (30, 710), (42, -216), (44, 106), (45, -105), (50, -46), (52, -106), (63, -60), (66, 206), (70, -276), (75, -45), (78, 199), (98, 12), (99, 45), (105, 216), (110, -172), (117, 60), (130, 172), (154, 66), (165, -78), (182, -66), (195, -164), (231, -33)] := by
  change add (mul [(1, 60)] (minor tbl 0x6217210)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x5217210, [(1, -33)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, -310), (12, -161), (18, -84), (20, 368), (28, 252), (30, 842), (42, -282), (44, 172), (45, -138), (50, -46), (52, -172), (63, -60), (66, 140), (70, -276), (75, -45), (78, 166), (98, 12), (99, 45), (105, 216), (110, -172), (117, 60), (130, 172), (165, -78), (195, -164)] := by
  change add (mul [(1, -33)] (minor tbl 0x5217210)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4217210, [(1, -78)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, -310), (12, -317), (18, 72), (20, 368), (28, 252), (30, 686), (42, -282), (44, 328), (45, -138), (50, -46), (52, -328), (63, -60), (66, -16), (70, -276), (75, -45), (78, 88), (98, 12), (99, 45), (102, 312), (105, 216), (110, -328), (117, 60), (130, 328), (153, -78), (195, -164)] := by
  change add (mul [(1, -78)] (minor tbl 0x4217210)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x3217210, [(1, -164)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, -310), (12, 11), (18, 236), (20, 368), (28, 252), (30, 358), (42, -282), (45, -138), (50, -46), (63, -60), (66, -180), (70, -276), (75, -45), (78, -240), (98, 12), (99, 45), (102, 312), (105, 216), (117, 60), (153, -78)] := by
  change add (mul [(1, -164)] (minor tbl 0x3217210)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x6216210, [(1, 39)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, -310), (12, -67), (18, 392), (20, 368), (27, -78), (28, 252), (30, 358), (42, -126), (45, -138), (50, -46), (63, 18), (66, -180), (70, -276), (75, -45), (78, -240), (98, 12), (99, 45), (102, 312), (105, 216), (117, 60), (147, -78), (153, -78)] := by
  change add (mul [(1, 39)] (minor tbl 0x6216210)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x5216210, [(1, 78)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, -310), (12, 11), (18, 548), (20, 368), (27, -78), (28, 252), (30, 358), (42, 30), (45, -138), (50, -46), (63, -138), (66, -180), (70, -276), (75, -45), (78, -240), (98, 12), (99, 45), (105, 216), (117, 60)] := by
  change add (mul [(1, 78)] (minor tbl 0x5216210)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x3216210, [(1, -138)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -310), (12, 425), (18, 134), (20, 368), (27, -78), (28, 252), (30, 220), (42, -108), (50, -46), (66, -180), (70, -276), (75, -45), (78, -240), (98, 12), (99, 45), (105, 78), (117, 60)] := by
  change add (mul [(1, -138)] (minor tbl 0x3216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x5215210, [(1, 6)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -322), (12, 449), (18, 122), (20, 368), (27, -78), (28, 276), (30, 220), (42, -96), (50, -46), (66, -180), (70, -276), (75, -45), (78, -240), (99, 45), (105, 78), (117, 60)] := by
  change add (mul [(1, 6)] (minor tbl 0x5215210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x4215210, [(1, -60)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, -202), (12, 209), (18, 242), (20, 248), (27, -78), (28, 156), (30, 160), (42, -156), (50, -46), (66, -180), (70, -156), (75, -45), (99, 45), (105, 78)] := by
  change add (mul [(1, -60)] (minor tbl 0x4215210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x3215210, [(1, 78)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -46), (12, 443), (18, -226), (20, 92), (30, 316), (50, -46), (66, -180), (75, -45), (99, 45)] := by
  change add (mul [(1, 78)] (minor tbl 0x3215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, -45)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, -136), (12, 308), (18, -136), (20, 272), (30, 136), (50, -136)] := by
  change add (mul [(1, -45)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -68)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(12, 36)] := by
  change add (mul [(1, -68)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0xab6140329684202218000, scale := 36,
    factors := [(0, 0), (0, 0), (1, 0)], terms := tail_0 }

theorem all_checked : checked 8 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 36) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 8 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Pair4And1Rank5

#print axioms Pair4And1Rank5.all_checked
#print axioms Pair4And1Rank5.no_realization

namespace Pair4And1Rank6

private abbrev tbl := table 8 7 0xcb6140329684202218000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(8, 2), (12, 3), (18, -2), (20, -4), (30, 4), (50, 2), (66, -4), (75, -1), (99, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x3215210 = [(8, 2), (12, 3), (18, -6), (20, -2), (27, 1), (28, -2), (30, 2), (42, 2), (70, 2), (105, -1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x3216210 = [(12, -3), (18, 3), (30, 1), (42, 1), (45, -1), (63, -1), (105, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x5216210 = [(12, 1), (18, 2), (42, 2), (63, -2), (102, -4), (147, 1), (153, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x6216210 = [(12, -2), (18, 4), (27, -2), (42, 4), (63, 2), (147, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x3217210 = [(12, -2), (18, -1), (30, 2), (44, 2), (52, -2), (66, 1), (78, 2), (110, -2), (130, 2), (195, -1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4217210 = [(12, 2), (18, -2), (30, 2), (44, -2), (52, 2), (66, 2), (78, 1), (102, -4), (110, 2), (130, -2), (153, 1), (165, -1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x5217210 = [(12, 2), (18, -2), (30, -4), (42, 2), (44, -2), (45, 1), (52, 2), (66, 2), (78, 1), (154, 2), (182, -2), (231, -1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x6217210 = [(18, 3), (63, -1), (66, 1), (78, 1), (99, -1), (102, -4), (117, -1), (153, 1), (231, 1), (273, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_12 : minor tbl 0x6214310 = [(8, 3), (12, -3), (20, -4), (28, -1), (30, 4), (42, 1), (50, 1), (75, -1), (105, -1), (175, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_14 : minor tbl 0x3215310 = [(8, -2), (12, 4), (18, -2), (20, -3), (30, -4), (45, 1), (50, 2), (70, 4), (175, -1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x6215310 = [(8, 1), (12, -1), (28, -3), (30, 1), (42, 3), (68, 2), (70, 1), (102, -2), (105, -2), (170, -2), (245, 1), (255, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x7215310 = [(12, 3), (20, 2), (28, -2), (30, -4), (44, -3), (50, -2), (70, 2), (75, 1), (110, 2), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x3216310 = [(8, 2), (12, -4), (18, 2), (20, -3), (30, 3), (50, 1), (70, -1), (75, -1), (105, -1), (175, 1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x4216310 = [(8, 1), (12, -3), (18, 2), (20, -1), (28, -1), (30, 1), (66, 1), (70, 1), (99, -1), (105, -1), (231, 1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x5216310 = [(8, -1), (12, -1), (18, 3), (20, 1), (27, -1), (28, -1), (63, 1), (68, 2), (70, 1), (102, -2), (105, -1), (170, -2), (255, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x7216310 = [(12, -1), (18, 1), (30, 1), (42, 1), (44, -1), (66, 1), (68, 2), (102, -2), (105, -1), (110, 1), (154, -1), (165, -1), (170, -2), (255, 1), (385, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x4316310 = [(8, 2), (12, -2), (20, -2), (30, 2), (44, -2), (66, 2), (70, 1), (110, 1), (165, -1), (175, -1), (385, 1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5316310 = [(8, 2), (12, -4), (18, 2), (20, 2), (30, 3), (45, -1), (50, -1), (70, 1), (105, 1), (170, -4), (175, -1), (425, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5217310 = [(8, -2), (18, 2), (20, 4), (30, -4), (44, -3), (50, -2), (52, 2), (66, 4), (75, 1), (78, -2), (99, -1), (130, 1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x6317310 = [(8, -2), (12, 2), (20, 3), (30, 1), (44, 2), (50, -1), (66, -2), (70, 1), (170, -4), (175, -1), (385, 1), (425, 1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_28 : minor tbl 0x6215410 = [(8, 2), (12, 1), (20, -1), (28, -1), (30, -1), (42, 1), (68, -2), (70, -1), (98, 1), (102, -1), (170, 2)] := by decide +kernel
private theorem minor_29 : minor tbl 0x7215410 = [(20, -4), (28, 2), (30, -1), (50, 2), (68, 2), (102, 1), (110, -1), (154, 1), (238, -2)] := by decide +kernel
private theorem minor_30 : minor tbl 0x6315410 = [(8, 2), (12, -1), (18, 1), (20, 1), (42, 1), (44, -1), (66, -1), (68, -2), (154, -1), (170, -1), (374, 2)] := by decide +kernel
private theorem minor_31 : minor tbl 0x7315410 = [(12, 2), (20, -2), (44, -2), (50, -1), (66, 1), (68, 2), (102, -2), (110, 2), (170, 1), (242, -1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x5216410 = [(8, 1), (18, 2), (20, -1), (28, 1), (30, -1), (42, -1), (68, -2), (70, -1), (78, 1), (102, -1), (117, -1), (170, 2), (273, 1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x4316410 = [(8, 2), (12, -2), (20, -2), (28, 1), (30, 2), (44, 1), (66, -1), (70, -1), (154, -1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x6316410 = [(8, -2), (12, 4), (18, -2), (28, 3), (42, 1), (44, 1), (66, -2), (70, 1), (98, -1), (99, 1), (105, 1), (154, -2), (231, -2), (245, -1), (539, 1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x4217410 = [(8, 2), (12, -2), (20, -2), (44, -2), (52, 3), (66, 2), (68, -2), (102, -1), (110, -1), (170, 2)] := by decide +kernel
private theorem minor_36 : minor tbl 0x6217410 = [(12, 3), (30, -2), (42, -1), (44, 2), (52, -1), (66, -2), (68, -2), (78, 1), (102, -1), (110, -1), (165, 1), (170, 2), (182, 1), (231, 1), (385, -1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x4317410 = [(8, 5), (20, -2), (44, -4), (68, -2), (110, 2), (170, -1), (242, -1), (374, 2)] := by decide +kernel
private theorem minor_38 : minor tbl 0x6417410 = [(8, 1), (12, 2), (28, -1), (44, 2), (66, -2), (68, -4), (102, 1), (154, 1), (238, 1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x5216510 = [(8, 1), (18, 2), (42, -2), (68, -2), (98, -1), (102, -1), (238, 2)] := by decide +kernel
private theorem minor_40 : minor tbl 0x7216510 = [(12, 1), (18, 2), (30, 1), (42, -3), (44, 1), (45, -1), (66, -1), (68, -2), (102, -1), (105, 1), (231, 1), (238, 2), (539, -1)] := by decide +kernel

private def tail_41 : List WeightedMinor := []
private theorem value_41 : sumTerms tbl tail_41 = [] := rfl
private def tail_40 : List WeightedMinor := (0x7216510, [(1, -348)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(12, -348), (18, -696), (30, -348), (42, 1044), (44, -348), (45, 348), (66, 348), (68, 696), (102, 348), (105, -348), (231, -348), (238, -696), (539, 348)] := by
  change add (mul [(1, -348)] (minor tbl 0x7216510)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x5216510, [(1, 348)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(8, 348), (12, -348), (30, -348), (42, 348), (44, -348), (45, 348), (66, 348), (98, -348), (105, -348), (231, -348), (539, 348)] := by
  change add (mul [(1, 348)] (minor tbl 0x5216510)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x6417410, [(1, -288)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, 60), (12, -924), (28, 288), (30, -348), (42, 348), (44, -924), (45, 348), (66, 924), (68, 1152), (98, -348), (102, -288), (105, -348), (154, -288), (231, -348), (238, -288), (539, 348)] := by
  change add (mul [(1, -288)] (minor tbl 0x6417410)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x4317410, [(1, -48)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, -180), (12, -924), (20, 96), (28, 288), (30, -348), (42, 348), (44, -732), (45, 348), (66, 924), (68, 1248), (98, -348), (102, -288), (105, -348), (110, -96), (154, -288), (170, 48), (231, -348), (238, -288), (242, 48), (374, -96), (539, 348)] := by
  change add (mul [(1, -48)] (minor tbl 0x4317410)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x6217410, [(1, 84)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, -180), (12, -672), (20, 96), (28, 288), (30, -516), (42, 264), (44, -564), (45, 348), (52, -84), (66, 756), (68, 1080), (78, 84), (98, -348), (102, -372), (105, -348), (110, -180), (154, -288), (165, 84), (170, 216), (182, 84), (231, -264), (238, -288), (242, 48), (374, -96), (385, -84), (539, 348)] := by
  change add (mul [(1, 84)] (minor tbl 0x6217410)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x4217410, [(1, -84)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, -348), (12, -504), (20, 264), (28, 288), (30, -516), (42, 264), (44, -396), (45, 348), (52, -336), (66, 588), (68, 1248), (78, 84), (98, -348), (102, -288), (105, -348), (110, -96), (154, -288), (165, 84), (170, 48), (182, 84), (231, -264), (238, -288), (242, 48), (374, -96), (385, -84), (539, 348)] := by
  change add (mul [(1, -84)] (minor tbl 0x4217410)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x6316410, [(1, -348)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 348), (12, -1896), (18, 696), (20, 264), (28, -756), (30, -516), (42, -84), (44, -744), (45, 348), (52, -336), (66, 1284), (68, 1248), (70, -348), (78, 84), (99, -348), (102, -288), (105, -696), (110, -96), (154, 408), (165, 84), (170, 48), (182, 84), (231, 432), (238, -288), (242, 48), (245, 348), (374, -96), (385, -84)] := by
  change add (mul [(1, -348)] (minor tbl 0x6316410)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x4316410, [(1, 1262)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 2872), (12, -4420), (18, 696), (20, -2260), (28, 506), (30, 2008), (42, -84), (44, 518), (45, 348), (52, -336), (66, 22), (68, 1248), (70, -1610), (78, 84), (99, -348), (102, -288), (105, -696), (110, -96), (154, -854), (165, 84), (170, 48), (182, 84), (231, 432), (238, -288), (242, 48), (245, 348), (374, -96), (385, -84)] := by
  change add (mul [(1, 1262)] (minor tbl 0x4316410)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x5216410, [(1, -546)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 2326), (12, -4420), (18, -396), (20, -1714), (28, -40), (30, 2554), (42, 462), (44, 518), (45, 348), (52, -336), (66, 22), (68, 2340), (70, -1064), (78, -462), (99, -348), (102, 258), (105, -696), (110, -96), (117, 546), (154, -854), (165, 84), (170, -1044), (182, 84), (231, 432), (238, -288), (242, 48), (245, 348), (273, -546), (374, -96), (385, -84)] := by
  change add (mul [(1, -546)] (minor tbl 0x5216410)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x7315410, [(1, -288)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, 2326), (12, -4996), (18, -396), (20, -1138), (28, -40), (30, 2554), (42, 462), (44, 1094), (45, 348), (50, 288), (52, -336), (66, -266), (68, 1764), (70, -1064), (78, -462), (99, -348), (102, 834), (105, -696), (110, -672), (117, 546), (154, -854), (165, 84), (170, -1332), (182, 84), (231, 432), (238, -288), (242, 336), (245, 348), (273, -546), (374, -96), (385, -84)] := by
  change add (mul [(1, -288)] (minor tbl 0x7315410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x6315410, [(1, 48)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 2422), (12, -5044), (18, -348), (20, -1090), (28, -40), (30, 2554), (42, 510), (44, 1046), (45, 348), (50, 288), (52, -336), (66, -314), (68, 1668), (70, -1064), (78, -462), (99, -348), (102, 834), (105, -696), (110, -672), (117, 546), (154, -902), (165, 84), (170, -1380), (182, 84), (231, 432), (238, -288), (242, 336), (245, 348), (273, -546), (385, -84)] := by
  change add (mul [(1, 48)] (minor tbl 0x6315410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x7215410, [(1, -144)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 2422), (12, -5044), (18, -348), (20, -514), (28, -328), (30, 2698), (42, 510), (44, 1046), (45, 348), (52, -336), (66, -314), (68, 1380), (70, -1064), (78, -462), (99, -348), (102, 690), (105, -696), (110, -528), (117, 546), (154, -1046), (165, 84), (170, -1380), (182, 84), (231, 432), (242, 336), (245, 348), (273, -546), (385, -84)] := by
  change add (mul [(1, -144)] (minor tbl 0x7215410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x6215410, [(1, 690)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 3802), (12, -4354), (18, -348), (20, -1204), (28, -1018), (30, 2008), (42, 1200), (44, 1046), (45, 348), (52, -336), (66, -314), (70, -1754), (78, -462), (98, 690), (99, -348), (105, -696), (110, -528), (117, 546), (154, -1046), (165, 84), (182, 84), (231, 432), (242, 336), (245, 348), (273, -546), (385, -84)] := by
  change add (mul [(1, 690)] (minor tbl 0x6215410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x4215410, [(1, -438)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 3802), (12, -4354), (18, -348), (20, 110), (28, -2332), (30, 2008), (42, 1200), (44, 1046), (45, 348), (52, 540), (66, -314), (70, -1754), (78, -24), (98, 690), (99, -348), (105, -696), (110, -528), (117, 546), (130, -876), (154, -1046), (165, 84), (182, 84), (231, 432), (242, 336), (245, 348), (273, -546), (385, -84)] := by
  change add (mul [(1, -438)] (minor tbl 0x4215410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x6317310, [(1, -48)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 3898), (12, -4450), (18, -348), (20, -34), (28, -2332), (30, 1960), (42, 1200), (44, 950), (45, 348), (50, 48), (52, 540), (66, -218), (70, -1802), (78, -24), (98, 690), (99, -348), (105, -696), (110, -528), (117, 546), (130, -876), (154, -1046), (165, 84), (170, 192), (175, 48), (182, 84), (231, 432), (242, 336), (245, 348), (273, -546), (385, -132), (425, -48)] := by
  change add (mul [(1, -48)] (minor tbl 0x6317310)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5217310, [(1, 84)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 3730), (12, -4450), (18, -180), (20, 302), (28, -2332), (30, 1624), (42, 1200), (44, 698), (45, 348), (50, -120), (52, 708), (66, 118), (70, -1802), (75, 84), (78, -192), (98, 690), (99, -432), (105, -696), (110, -528), (117, 546), (130, -792), (154, -1046), (165, 84), (170, 192), (175, 48), (182, 84), (231, 432), (242, 336), (245, 348), (273, -546), (385, -132), (425, -48)] := by
  change add (mul [(1, 84)] (minor tbl 0x5217310)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5316310, [(1, 48)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 3826), (12, -4642), (18, -84), (20, 398), (28, -2332), (30, 1768), (42, 1200), (44, 698), (45, 300), (50, -168), (52, 708), (66, 118), (70, -1754), (75, 84), (78, -192), (98, 690), (99, -432), (105, -648), (110, -528), (117, 546), (130, -792), (154, -1046), (165, 84), (182, 84), (231, 432), (242, 336), (245, 348), (273, -546), (385, -132)] := by
  change add (mul [(1, 48)] (minor tbl 0x5316310)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x4316310, [(1, 630)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 5086), (12, -5902), (18, -84), (20, -862), (28, -2332), (30, 3028), (42, 1200), (44, -562), (45, 300), (50, -168), (52, 708), (66, 1378), (70, -1124), (75, 84), (78, -192), (98, 690), (99, -432), (105, -648), (110, 102), (117, 546), (130, -792), (154, -1046), (165, -546), (175, -630), (182, 84), (231, 432), (242, 336), (245, 348), (273, -546), (385, 498)] := by
  change add (mul [(1, 630)] (minor tbl 0x4316310)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x7216310, [(1, -150)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 5086), (12, -5752), (18, -234), (20, -862), (28, -2332), (30, 2878), (42, 1050), (44, -412), (45, 300), (50, -168), (52, 708), (66, 1228), (68, -300), (70, -1124), (75, 84), (78, -192), (98, 690), (99, -432), (102, 300), (105, -498), (110, -48), (117, 546), (130, -792), (154, -896), (165, -396), (170, 300), (175, -630), (182, 84), (231, 432), (242, 336), (245, 348), (255, -150), (273, -546), (385, 348)] := by
  change add (mul [(1, -150)] (minor tbl 0x7216310)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x5216310, [(1, 498)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 4588), (12, -6250), (18, 1260), (20, -364), (27, -498), (28, -2830), (30, 2878), (42, 1050), (44, -412), (45, 300), (50, -168), (52, 708), (63, 498), (66, 1228), (68, 696), (70, -626), (75, 84), (78, -192), (98, 690), (99, -432), (102, -696), (105, -996), (110, -48), (117, 546), (130, -792), (154, -896), (165, -396), (170, -696), (175, -630), (182, 84), (231, 432), (242, 336), (245, 348), (255, 348), (273, -546), (385, 348)] := by
  change add (mul [(1, 498)] (minor tbl 0x5216310)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x4216310, [(1, -936)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 3652), (12, -3442), (18, -612), (20, 572), (27, -498), (28, -1894), (30, 1942), (42, 1050), (44, -412), (45, 300), (50, -168), (52, 708), (63, 498), (66, 292), (68, 696), (70, -1562), (75, 84), (78, -192), (98, 690), (99, 504), (102, -696), (105, -60), (110, -48), (117, 546), (130, -792), (154, -896), (165, -396), (170, -696), (175, -630), (182, 84), (231, -504), (242, 336), (245, 348), (255, 348), (273, -546), (385, 348)] := by
  change add (mul [(1, -936)] (minor tbl 0x4216310)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x3216310, [(1, -568)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 2516), (12, -1170), (18, -1748), (20, 2276), (27, -498), (28, -1894), (30, 238), (42, 1050), (44, -412), (45, 300), (50, -736), (52, 708), (63, 498), (66, 292), (68, 696), (70, -994), (75, 652), (78, -192), (98, 690), (99, 504), (102, -696), (105, 508), (110, -48), (117, 546), (130, -792), (154, -896), (165, -396), (170, -696), (175, -1198), (182, 84), (231, -504), (242, 336), (245, 348), (255, 348), (273, -546), (385, 348)] := by
  change add (mul [(1, -568)] (minor tbl 0x3216310)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x7215310, [(1, 348)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 2516), (12, -126), (18, -1748), (20, 2972), (27, -498), (28, -2590), (30, -1154), (42, 1050), (44, -1456), (45, 300), (50, -1432), (52, 708), (63, 498), (66, 292), (68, 696), (70, -298), (75, 1000), (78, -192), (98, 690), (99, 504), (102, -696), (105, 508), (110, 648), (117, 546), (130, -792), (154, -200), (165, -396), (170, -696), (175, -1198), (182, 84), (231, -504), (242, 336), (245, 348), (255, 348), (273, -546)] := by
  change add (mul [(1, 348)] (minor tbl 0x7215310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x6215310, [(1, -348)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 2168), (12, 222), (18, -1748), (20, 2972), (27, -498), (28, -1546), (30, -1502), (42, 6), (44, -1456), (45, 300), (50, -1432), (52, 708), (63, 498), (66, 292), (70, -646), (75, 1000), (78, -192), (98, 690), (99, 504), (105, 1204), (110, 648), (117, 546), (130, -792), (154, -200), (165, -396), (175, -1198), (182, 84), (231, -504), (242, 336), (273, -546)] := by
  change add (mul [(1, -348)] (minor tbl 0x6215310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x5215310, [(1, 968)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, -2672), (12, 4094), (18, -780), (20, 4908), (27, -498), (28, 390), (30, -3438), (42, -1930), (44, -1456), (45, 300), (50, -1432), (52, 708), (63, 498), (66, 292), (70, 322), (75, 1000), (78, -192), (98, 690), (99, 504), (105, 1204), (110, 648), (117, 546), (130, -792), (154, -200), (165, -396), (175, -1198), (182, 84), (231, -504), (242, 336), (273, -546)] := by
  change add (mul [(1, 968)] (minor tbl 0x5215310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x4215310, [(1, -58)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, -2382), (12, 3978), (18, -780), (20, 4792), (27, -498), (28, 274), (30, -3322), (42, -1930), (44, -1572), (45, 300), (50, -1432), (52, 592), (63, 498), (66, 234), (70, 264), (75, 1000), (78, -76), (98, 690), (99, 504), (105, 1204), (110, 648), (117, 546), (130, -676), (154, -84), (165, -396), (175, -1198), (182, 84), (195, -58), (231, -504), (242, 336), (273, -546)] := by
  change add (mul [(1, -58)] (minor tbl 0x4215310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x3215310, [(1, -240)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -1902), (12, 3018), (18, -300), (20, 5512), (27, -498), (28, 274), (30, -2362), (42, -1930), (44, -1572), (45, 60), (50, -1912), (52, 592), (63, 498), (66, 234), (70, -696), (75, 1000), (78, -76), (98, 690), (99, 504), (105, 1204), (110, 648), (117, 546), (130, -676), (154, -84), (165, -396), (175, -958), (182, 84), (195, -58), (231, -504), (242, 336), (273, -546)] := by
  change add (mul [(1, -240)] (minor tbl 0x3215310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4314310, [(1, 168)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, -2238), (12, 3018), (18, -300), (20, 6184), (27, -498), (28, 274), (30, -2362), (42, -1930), (44, -900), (45, 60), (50, -2248), (52, 592), (63, 498), (66, 234), (70, -696), (75, 1000), (78, -76), (98, 690), (99, 504), (105, 1204), (110, 984), (117, 546), (130, -676), (154, -84), (165, -396), (175, -958), (182, 84), (195, -58), (231, -504), (273, -546)] := by
  change add (mul [(1, 168)] (minor tbl 0x4314310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x6214310, [(1, 958)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 636), (12, 144), (18, -300), (20, 2352), (27, -498), (28, -684), (30, 1470), (42, -972), (44, -900), (45, 60), (50, -1290), (52, 592), (63, 498), (66, 234), (70, -696), (75, 42), (78, -76), (98, 690), (99, 504), (105, 246), (110, 984), (117, 546), (130, -676), (154, -84), (165, -396), (182, 84), (195, -58), (231, -504), (273, -546)] := by
  change add (mul [(1, 958)] (minor tbl 0x6214310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x4214310, [(1, 154)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, -134), (12, 452), (18, -300), (20, 2968), (27, -498), (28, -684), (30, 1162), (42, -972), (44, -592), (45, 60), (50, -1136), (52, 592), (63, 498), (66, 388), (70, -696), (75, 42), (78, -76), (98, 690), (99, 504), (105, 246), (110, 676), (117, 546), (130, -676), (154, -84), (165, -396), (182, 84), (195, -58), (231, -504), (273, -546)] := by
  change add (mul [(1, 154)] (minor tbl 0x4214310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x6217210, [(1, 546)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, -134), (12, 452), (18, 1338), (20, 2968), (27, -498), (28, -684), (30, 1162), (42, -972), (44, -592), (45, 60), (50, -1136), (52, 592), (63, -48), (66, 934), (70, -696), (75, 42), (78, 470), (98, 690), (99, -42), (102, -2184), (105, 246), (110, 676), (130, -676), (153, 546), (154, -84), (165, -396), (182, 84), (195, -58), (231, 42)] := by
  change add (mul [(1, 546)] (minor tbl 0x6217210)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x5217210, [(1, 42)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, -134), (12, 536), (18, 1254), (20, 2968), (27, -498), (28, -684), (30, 994), (42, -888), (44, -676), (45, 102), (50, -1136), (52, 676), (63, -48), (66, 1018), (70, -696), (75, 42), (78, 512), (98, 690), (99, -42), (102, -2184), (105, 246), (110, 676), (130, -676), (153, 546), (165, -396), (195, -58)] := by
  change add (mul [(1, 42)] (minor tbl 0x5217210)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4217210, [(1, -396)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, -134), (12, -256), (18, 2046), (20, 2968), (27, -498), (28, -684), (30, 202), (42, -888), (44, 116), (45, 102), (50, -1136), (52, -116), (63, -48), (66, 226), (70, -696), (75, 42), (78, 116), (98, 690), (99, -42), (102, -600), (105, 246), (110, -116), (130, 116), (153, 150), (195, -58)] := by
  change add (mul [(1, -396)] (minor tbl 0x4217210)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x3217210, [(1, -58)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, -134), (12, -140), (18, 2104), (20, 2968), (27, -498), (28, -684), (30, 86), (42, -888), (45, 102), (50, -1136), (63, -48), (66, 168), (70, -696), (75, 42), (98, 690), (99, -42), (102, -600), (105, 246), (153, 150)] := by
  change add (mul [(1, -58)] (minor tbl 0x3217210)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x6216210, [(1, -75)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, -134), (12, 10), (18, 1804), (20, 2968), (27, -348), (28, -684), (30, 86), (42, -1188), (45, 102), (50, -1136), (63, -198), (66, 168), (70, -696), (75, 42), (98, 690), (99, -42), (102, -600), (105, 246), (147, 150), (153, 150)] := by
  change add (mul [(1, -75)] (minor tbl 0x6216210)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x5216210, [(1, -150)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -134), (12, -140), (18, 1504), (20, 2968), (27, -348), (28, -684), (30, 86), (42, -1488), (45, 102), (50, -1136), (63, 102), (66, 168), (70, -696), (75, 42), (98, 690), (99, -42), (105, 246)] := by
  change add (mul [(1, -150)] (minor tbl 0x5216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x3216210, [(1, 102)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -134), (12, -446), (18, 1810), (20, 2968), (27, -348), (28, -684), (30, 188), (42, -1386), (50, -1136), (66, 168), (70, -696), (75, 42), (98, 690), (99, -42), (105, 348)] := by
  change add (mul [(1, 102)] (minor tbl 0x3216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x5215210, [(1, 345)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, -824), (12, 934), (18, 1120), (20, 2968), (27, -348), (28, 696), (30, 188), (42, -696), (50, -1136), (66, 168), (70, -696), (75, 42), (99, -42), (105, 348)] := by
  change add (mul [(1, 345)] (minor tbl 0x5215210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x3215210, [(1, 348)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -128), (12, 1978), (18, -968), (20, 2272), (30, 884), (50, -1136), (66, 168), (75, 42), (99, -42)] := by
  change add (mul [(1, 348)] (minor tbl 0x3215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, 42)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, -44), (12, 2104), (18, -1052), (20, 2104), (30, 1052), (50, -1052)] := by
  change add (mul [(1, 42)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -526)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 1008)] := by
  change add (mul [(1, -526)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0xcb6140329684202218000, scale := 1008,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 8 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 1008) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 8 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Pair4And1Rank6

#print axioms Pair4And1Rank6.all_checked
#print axioms Pair4And1Rank6.no_realization

namespace Pair5And0Rank0

private abbrev tbl := table 8 7 0x181d6a300683402220000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(8, 2), (12, 3), (18, -2), (20, -4), (30, 4), (50, 2), (66, -4), (75, -1), (99, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x3216210 = [(8, -2), (12, 3), (18, -1), (20, 4), (30, -3), (45, 1), (50, -2), (66, 1), (99, -1), (165, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x5216210 = [(8, 2), (12, -2), (20, -2), (28, -2), (30, 2), (42, 1), (66, 1), (70, 2), (99, -1), (105, -1), (231, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x6216210 = [(8, -2), (20, 4), (50, -2), (66, 6), (99, -2), (165, 2), (363, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x6217210 = [(8, -2), (12, -1), (20, 2), (28, 2), (30, 1), (66, 1), (70, -2), (99, -1), (231, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x3214310 = [(8, -2), (12, 2), (20, -3), (30, -2), (44, 2), (50, 6), (66, -2), (110, -2), (125, -1), (165, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_9 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x6214310 = [(8, -1), (12, 1), (20, -1), (44, -1), (50, 3), (66, 1), (68, 2), (102, -2), (125, -1), (165, -1), (170, -2), (255, 1), (275, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x7214310 = [(8, -2), (12, 4), (18, -2), (28, -3), (30, -4), (45, 1), (50, 2), (52, 2), (70, 4), (78, 1), (130, -2), (175, -1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_13 : minor tbl 0x3215310 = [(8, -2), (12, 4), (18, -2), (20, -3), (30, -4), (45, 1), (50, 2), (70, 4), (175, -1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x6215310 = [(8, 1), (12, -1), (20, -3), (30, 1), (44, -1), (50, 2), (66, 1), (70, 1), (165, -1), (175, -1), (385, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x7215310 = [(8, -2), (12, 2), (28, -3), (30, -2), (52, 2), (68, 2), (70, 4), (78, 1), (98, 2), (102, -2), (170, -2), (182, -2), (245, -1), (255, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x3216310 = [(20, 3), (30, -1), (50, -3), (75, 1), (110, -1), (165, -1), (275, 1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x4216310 = [(8, 1), (20, -1), (30, 1), (44, -3), (66, 1), (68, 2), (102, -2), (110, 3), (165, -2), (170, -2), (255, 1), (363, 1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x6216310 = [(8, 1), (12, -1), (20, -2), (30, 2), (44, -2), (50, 1), (66, 2), (75, -1), (110, 1), (242, 1), (275, 1), (363, -1), (605, -1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x7216310 = [(8, 2), (12, -2), (20, -2), (28, 1), (30, 2), (52, -2), (70, -1), (78, 1), (130, 2), (154, -1), (165, -1), (195, -1), (385, 1), (429, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x4316310 = [(20, 1), (50, 2), (110, 2), (170, -4), (275, -2), (425, 1), (605, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x4217310 = [(12, 2), (18, -2), (20, 3), (28, -3), (30, -4), (42, 2), (44, -2), (45, 1), (66, 2), (154, 2), (231, -1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x6217310 = [(8, 2), (12, -2), (20, -3), (28, -1), (30, 2), (42, 1), (50, 1), (70, 1), (105, -1), (110, 1), (154, -1), (165, -1), (231, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x4317310 = [(20, 2), (28, -2), (30, -4), (50, -2), (52, 2), (70, 2), (75, 1), (110, 2), (130, 1), (154, 2), (286, -2), (385, -1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x5317310 = [(20, 2), (28, -2), (30, 2), (42, 2), (50, -2), (52, 2), (70, 2), (78, -2), (105, -1), (130, 1), (170, -4), (425, 1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x6317310 = [(20, -4), (50, 4), (70, 1), (130, 1), (175, -1), (275, -1), (325, -1), (385, 1), (715, 1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_29 : minor tbl 0x7215410 = [(12, 2), (18, 1), (20, -2), (28, 2), (42, -2), (68, -2), (70, -1), (98, 1), (102, -1), (170, 2)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x7315410 = [(12, 4), (18, -2), (30, 1), (42, 1), (44, -2), (68, -2), (154, -1), (170, -1), (374, 2)] := by decide +kernel
private theorem minor_32 : minor tbl 0x4216410 = [(8, 4), (12, -1), (20, -3), (30, 2), (44, 1), (50, -1), (66, -1), (68, -2), (102, -1), (110, -1), (170, 2)] := by decide +kernel
private theorem minor_33 : minor tbl 0x5216410 = [(8, 2), (12, -2), (20, -1), (30, 2), (44, 1), (50, -1), (52, -2), (66, -1), (78, 1), (110, -1), (130, 2), (195, -1), (429, 1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x6216410 = [(12, -1), (20, 3), (30, 1), (44, 3), (50, -4), (68, -2), (102, 1), (110, -1), (125, 1), (165, 1), (170, 2), (242, -1), (255, -1), (275, -2), (363, -1), (561, 1), (605, 1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x7216410 = [(12, -4), (18, 1), (20, 2), (28, 2), (30, 4), (45, -1), (50, -2), (66, -1), (70, -3), (99, 1), (154, 1), (175, 1), (385, -1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x4316410 = [(8, 1), (50, 2), (68, -2), (110, -2), (170, -1), (242, -1), (374, 2)] := by decide +kernel
private theorem minor_37 : minor tbl 0x5316410 = [(8, -1), (20, -1), (44, 2), (50, 2), (110, -2), (130, 1), (242, -1), (325, -1), (715, 1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x4317410 = [(8, 2), (12, -2), (20, -2), (28, -2), (30, -1), (44, -2), (52, 3), (66, 2), (70, 2), (154, -1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x7317410 = [(20, -2), (28, 2), (30, 2), (42, 2), (52, 2), (70, 2), (78, -2), (98, -2), (105, -1), (154, -4), (182, 1), (539, 1)] := by decide +kernel
private theorem minor_40 : minor tbl 0x5417410 = [(12, 3), (52, 2), (68, -3), (78, -2), (182, 1)] := by decide +kernel
private theorem minor_41 : minor tbl 0x7216510 = [(12, -2), (28, 4), (30, 2), (66, -1), (68, -2), (70, -4), (98, -1), (102, 1), (154, 1), (170, 2), (245, 1), (255, -1), (539, -1), (561, 1)] := by decide +kernel
private theorem minor_42 : minor tbl 0x5416510 = [(8, -3), (52, 1), (68, 3), (130, -1), (286, -1)] := by decide +kernel

private def tail_43 : List WeightedMinor := []
private theorem value_43 : sumTerms tbl tail_43 = [] := rfl
private def tail_42 : List WeightedMinor := (0x5416510, [(1, 308)]) :: tail_43
private theorem value_42 : sumTerms tbl tail_42 = [(8, -924), (52, 308), (68, 924), (130, -308), (286, -308)] := by
  change add (mul [(1, 308)] (minor tbl 0x5416510)) (sumTerms tbl tail_43) = _
  rw [minor_42, value_43] <;> decide +kernel
private def tail_41 : List WeightedMinor := (0x7216510, [(1, 156)]) :: tail_42
private theorem value_41 : sumTerms tbl tail_41 = [(8, -924), (12, -312), (28, 624), (30, 312), (52, 308), (66, -156), (68, 612), (70, -624), (98, -156), (102, 156), (130, -308), (154, 156), (170, 312), (245, 156), (255, -156), (286, -308), (539, -156), (561, 156)] := by
  change add (mul [(1, 156)] (minor tbl 0x7216510)) (sumTerms tbl tail_42) = _
  rw [minor_41, value_42] <;> decide +kernel
private def tail_40 : List WeightedMinor := (0x5417410, [(1, 308)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(8, -924), (12, 612), (28, 624), (30, 312), (52, 924), (66, -156), (68, -312), (70, -624), (78, -616), (98, -156), (102, 156), (130, -308), (154, 156), (170, 312), (182, 308), (245, 156), (255, -156), (286, -308), (539, -156), (561, 156)] := by
  change add (mul [(1, 308)] (minor tbl 0x5417410)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x7317410, [(1, 156)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(8, -924), (12, 612), (20, -312), (28, 936), (30, 624), (42, 312), (52, 1236), (66, -156), (68, -312), (70, -312), (78, -928), (98, -468), (102, 156), (105, -156), (130, -308), (154, -468), (170, 312), (182, 464), (245, 156), (255, -156), (286, -308), (561, 156)] := by
  change add (mul [(1, 156)] (minor tbl 0x7317410)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x4317410, [(1, 308)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, -308), (12, -4), (20, -928), (28, 320), (30, 316), (42, 312), (44, -616), (52, 2160), (66, 460), (68, -312), (70, 304), (78, -928), (98, -468), (102, 156), (105, -156), (130, -308), (154, -776), (170, 312), (182, 464), (245, 156), (255, -156), (286, -308), (561, 156)] := by
  change add (mul [(1, 308)] (minor tbl 0x4317410)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x5316410, [(1, -224)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, -84), (12, -4), (20, -704), (28, 320), (30, 316), (42, 312), (44, -1064), (50, -448), (52, 2160), (66, 460), (68, -312), (70, 304), (78, -928), (98, -468), (102, 156), (105, -156), (110, 448), (130, -532), (154, -776), (170, 312), (182, 464), (242, 224), (245, 156), (255, -156), (286, -308), (325, 224), (561, 156), (715, -224)] := by
  change add (mul [(1, -224)] (minor tbl 0x5316410)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x4316410, [(1, 336)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, 252), (12, -4), (20, -704), (28, 320), (30, 316), (42, 312), (44, -1064), (50, 224), (52, 2160), (66, 460), (68, -984), (70, 304), (78, -928), (98, -468), (102, 156), (105, -156), (110, -224), (130, -532), (154, -776), (170, -24), (182, 464), (242, -112), (245, 156), (255, -156), (286, -308), (325, 224), (374, 672), (561, 156), (715, -224)] := by
  change add (mul [(1, 336)] (minor tbl 0x4316410)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x7216410, [(1, -636)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, 252), (12, 2540), (18, -636), (20, -1976), (28, -952), (30, -2228), (42, 312), (44, -1064), (45, 636), (50, 1496), (52, 2160), (66, 1096), (68, -984), (70, 2212), (78, -928), (98, -468), (99, -636), (102, 156), (105, -156), (110, -224), (130, -532), (154, -1412), (170, -24), (175, -636), (182, 464), (242, -112), (245, 156), (255, -156), (286, -308), (325, 224), (374, 672), (385, 636), (561, 156), (715, -224)] := by
  change add (mul [(1, -636)] (minor tbl 0x7216410)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x6216410, [(1, -156)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 252), (12, 2696), (18, -636), (20, -2444), (28, -952), (30, -2384), (42, 312), (44, -1532), (45, 636), (50, 2120), (52, 2160), (66, 1096), (68, -672), (70, 2212), (78, -928), (98, -468), (99, -636), (105, -156), (110, -68), (125, -156), (130, -532), (154, -1412), (165, -156), (170, -336), (175, -636), (182, 464), (242, 44), (245, 156), (275, 312), (286, -308), (325, 224), (363, 156), (374, 672), (385, 636), (605, -156), (715, -224)] := by
  change add (mul [(1, -156)] (minor tbl 0x6216410)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x5216410, [(1, 402)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 1056), (12, 1892), (18, -636), (20, -2846), (28, -952), (30, -1580), (42, 312), (44, -1130), (45, 636), (50, 1718), (52, 1356), (66, 694), (68, -672), (70, 2212), (78, -526), (98, -468), (99, -636), (105, -156), (110, -470), (125, -156), (130, 272), (154, -1412), (165, -156), (170, -336), (175, -636), (182, 464), (195, -402), (242, 44), (245, 156), (275, 312), (286, -308), (325, 224), (363, 156), (374, 672), (385, 636), (429, 402), (605, -156), (715, -224)] := by
  change add (mul [(1, 402)] (minor tbl 0x5216410)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x4216410, [(1, -12)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 1008), (12, 1904), (18, -636), (20, -2810), (28, -952), (30, -1604), (42, 312), (44, -1142), (45, 636), (50, 1730), (52, 1356), (66, 706), (68, -648), (70, 2212), (78, -526), (98, -468), (99, -636), (102, 12), (105, -156), (110, -458), (125, -156), (130, 272), (154, -1412), (165, -156), (170, -360), (175, -636), (182, 464), (195, -402), (242, 44), (245, 156), (275, 312), (286, -308), (325, 224), (363, 156), (374, 672), (385, 636), (429, 402), (605, -156), (715, -224)] := by
  change add (mul [(1, -12)] (minor tbl 0x4216410)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x7315410, [(1, -336)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, 1008), (12, 560), (18, 36), (20, -2810), (28, -952), (30, -1940), (42, -24), (44, -470), (45, 636), (50, 1730), (52, 1356), (66, 706), (68, 24), (70, 2212), (78, -526), (98, -468), (99, -636), (102, 12), (105, -156), (110, -458), (125, -156), (130, 272), (154, -1076), (165, -156), (170, -24), (175, -636), (182, 464), (195, -402), (242, 44), (245, 156), (275, 312), (286, -308), (325, 224), (363, 156), (385, 636), (429, 402), (605, -156), (715, -224)] := by
  change add (mul [(1, -336)] (minor tbl 0x7315410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5315410, [(1, -534)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 1008), (12, -1042), (18, 36), (20, -2810), (28, -952), (30, -1940), (42, -24), (44, 1132), (45, 636), (50, 1730), (52, 288), (66, 706), (68, 24), (70, 2212), (78, 542), (98, -468), (99, -636), (102, 12), (105, -156), (110, -458), (125, -156), (130, -262), (154, -1076), (165, -156), (170, -24), (175, -636), (182, 464), (195, -402), (242, 44), (245, 156), (275, 312), (286, -308), (325, 224), (363, 156), (385, 636), (429, 402), (605, -156), (715, -224)] := by
  change add (mul [(1, -534)] (minor tbl 0x5315410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x7215410, [(1, 12)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 1008), (12, -1018), (18, 48), (20, -2834), (28, -928), (30, -1940), (42, -48), (44, 1132), (45, 636), (50, 1730), (52, 288), (66, 706), (70, 2200), (78, 542), (98, -456), (99, -636), (105, -156), (110, -458), (125, -156), (130, -262), (154, -1076), (165, -156), (175, -636), (182, 464), (195, -402), (242, 44), (245, 156), (275, 312), (286, -308), (325, 224), (363, 156), (385, 636), (429, 402), (605, -156), (715, -224)] := by
  change add (mul [(1, 12)] (minor tbl 0x7215410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x5215410, [(1, 76)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 1008), (12, -1018), (18, 48), (20, -3062), (28, -700), (30, -1940), (42, -48), (44, 1132), (45, 636), (50, 1730), (52, 440), (66, 706), (70, 2200), (78, 618), (98, -456), (99, -636), (105, -156), (110, -458), (125, -156), (130, -262), (154, -1076), (165, -156), (175, -636), (182, 312), (195, -402), (242, 44), (245, 156), (275, 312), (286, -308), (325, 224), (363, 156), (385, 636), (429, 402), (605, -156), (715, -224)] := by
  change add (mul [(1, 76)] (minor tbl 0x5215410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x6317310, [(1, 224)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 1008), (12, -1018), (18, 48), (20, -3958), (28, -700), (30, -1940), (42, -48), (44, 1132), (45, 636), (50, 2626), (52, 440), (66, 706), (70, 2424), (78, 618), (98, -456), (99, -636), (105, -156), (110, -458), (125, -156), (130, -38), (154, -1076), (165, -156), (175, -860), (182, 312), (195, -402), (242, 44), (245, 156), (275, 88), (286, -308), (363, 156), (385, 860), (429, 402), (605, -156)] := by
  change add (mul [(1, 224)] (minor tbl 0x6317310)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x5317310, [(1, -84)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 1008), (12, -1018), (18, 48), (20, -4126), (28, -532), (30, -2108), (42, -216), (44, 1132), (45, 636), (50, 2794), (52, 272), (66, 706), (70, 2256), (78, 786), (98, -456), (99, -636), (105, -72), (110, -458), (125, -156), (130, -122), (154, -1076), (165, -156), (170, 336), (175, -860), (182, 312), (195, -402), (242, 44), (245, 156), (275, 88), (286, -308), (363, 156), (385, 860), (425, -84), (429, 402), (605, -156)] := by
  change add (mul [(1, -84)] (minor tbl 0x5317310)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x4317310, [(1, -154)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 1008), (12, -1018), (18, 48), (20, -4434), (28, -224), (30, -1492), (42, -216), (44, 1132), (45, 636), (50, 3102), (52, -36), (66, 706), (70, 1948), (75, -154), (78, 786), (98, -456), (99, -636), (105, -72), (110, -766), (125, -156), (130, -276), (154, -1384), (165, -156), (170, 336), (175, -860), (182, 312), (195, -402), (242, 44), (245, 156), (275, 88), (363, 156), (385, 1014), (425, -84), (429, 402), (605, -156)] := by
  change add (mul [(1, -154)] (minor tbl 0x4317310)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x6217310, [(1, 250)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 1508), (12, -1518), (18, 48), (20, -5184), (28, -474), (30, -992), (42, 34), (44, 1132), (45, 636), (50, 3352), (52, -36), (66, 706), (70, 2198), (75, -154), (78, 786), (98, -456), (99, -636), (105, -322), (110, -516), (125, -156), (130, -276), (154, -1634), (165, -406), (170, 336), (175, -860), (182, 312), (195, -402), (231, 250), (242, 44), (245, 156), (275, 88), (363, 156), (385, 1014), (425, -84), (429, 402), (605, -156)] := by
  change add (mul [(1, 250)] (minor tbl 0x6217310)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x4217310, [(1, 296)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 1508), (12, -926), (18, -544), (20, -4296), (28, -1362), (30, -2176), (42, 626), (44, 540), (45, 932), (50, 3352), (52, -36), (66, 1298), (70, 2198), (75, -154), (78, 786), (98, -456), (99, -636), (105, -322), (110, -516), (125, -156), (130, -276), (154, -1042), (165, -406), (170, 336), (175, -860), (182, 312), (195, -402), (231, -46), (242, 44), (245, 156), (275, 88), (363, 156), (385, 1014), (425, -84), (429, 402), (605, -156)] := by
  change add (mul [(1, 296)] (minor tbl 0x4217310)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x4316310, [(1, 84)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 1508), (12, -926), (18, -544), (20, -4212), (28, -1362), (30, -2176), (42, 626), (44, 540), (45, 932), (50, 3520), (52, -36), (66, 1298), (70, 2198), (75, -154), (78, 786), (98, -456), (99, -636), (105, -322), (110, -348), (125, -156), (130, -276), (154, -1042), (165, -406), (175, -860), (182, 312), (195, -402), (231, -46), (242, 44), (245, 156), (275, -80), (363, 156), (385, 1014), (429, 402), (605, -72)] := by
  change add (mul [(1, 84)] (minor tbl 0x4316310)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x7216310, [(1, -402)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 704), (12, -122), (18, -544), (20, -3408), (28, -1764), (30, -2980), (42, 626), (44, 540), (45, 932), (50, 3520), (52, 768), (66, 1298), (70, 2600), (75, -154), (78, 384), (98, -456), (99, -636), (105, -322), (110, -348), (125, -156), (130, -1080), (154, -640), (165, -4), (175, -860), (182, 312), (231, -46), (242, 44), (245, 156), (275, -80), (363, 156), (385, 612), (605, -72)] := by
  change add (mul [(1, -402)] (minor tbl 0x7216310)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x6216310, [(1, -72)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 632), (12, -50), (18, -544), (20, -3264), (28, -1764), (30, -3124), (42, 626), (44, 684), (45, 932), (50, 3448), (52, 768), (66, 1154), (70, 2600), (75, -82), (78, 384), (98, -456), (99, -636), (105, -322), (110, -420), (125, -156), (130, -1080), (154, -640), (165, -4), (175, -860), (182, 312), (231, -46), (242, -28), (245, 156), (275, -152), (363, 228), (385, 612)] := by
  change add (mul [(1, -72)] (minor tbl 0x6216310)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x4216310, [(1, -390)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 242), (12, -50), (18, -544), (20, -2874), (28, -1764), (30, -3514), (42, 626), (44, 1854), (45, 932), (50, 3448), (52, 768), (66, 764), (68, -780), (70, 2600), (75, -82), (78, 384), (98, -456), (99, -636), (102, 780), (105, -322), (110, -1590), (125, -156), (130, -1080), (154, -640), (165, 776), (170, 780), (175, -860), (182, 312), (231, -46), (242, -28), (245, 156), (255, -390), (275, -152), (363, -162), (385, 612)] := by
  change add (mul [(1, -390)] (minor tbl 0x4216310)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x3216310, [(1, -82)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 242), (12, -50), (18, -544), (20, -3120), (28, -1764), (30, -3432), (42, 626), (44, 1854), (45, 932), (50, 3694), (52, 768), (66, 764), (68, -780), (70, 2600), (75, -164), (78, 384), (98, -456), (99, -636), (102, 780), (105, -322), (110, -1508), (125, -156), (130, -1080), (154, -640), (165, 858), (170, 780), (175, -860), (182, 312), (231, -46), (242, -28), (245, 156), (255, -390), (275, -234), (363, -162), (385, 612)] := by
  change add (mul [(1, -82)] (minor tbl 0x3216310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x7215310, [(1, 156)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, -70), (12, 262), (18, -544), (20, -3120), (28, -2232), (30, -3744), (42, 626), (44, 1854), (45, 932), (50, 3694), (52, 1080), (66, 764), (68, -468), (70, 3224), (75, -164), (78, 540), (98, -144), (99, -636), (102, 468), (105, -322), (110, -1508), (125, -156), (130, -1080), (154, -640), (165, 858), (170, 468), (175, -860), (231, -46), (242, -28), (255, -234), (275, -234), (363, -162), (385, 612)] := by
  change add (mul [(1, 156)] (minor tbl 0x7215310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x6215310, [(1, -612)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, -682), (12, 874), (18, -544), (20, -1284), (28, -2232), (30, -4356), (42, 626), (44, 2466), (45, 932), (50, 2470), (52, 1080), (66, 152), (68, -468), (70, 2612), (75, -164), (78, 540), (98, -144), (99, -636), (102, 468), (105, -322), (110, -1508), (125, -156), (130, -1080), (154, -640), (165, 1470), (170, 468), (175, -248), (231, -46), (242, -28), (255, -234), (275, -234), (363, -162)] := by
  change add (mul [(1, -612)] (minor tbl 0x6215310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x5215310, [(1, 80)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, -1082), (12, 1194), (18, -464), (20, -1124), (28, -2072), (30, -4516), (42, 466), (44, 2466), (45, 932), (50, 2470), (52, 1080), (66, 152), (68, -468), (70, 2692), (75, -164), (78, 540), (98, -144), (99, -636), (102, 468), (105, -322), (110, -1508), (125, -156), (130, -1080), (154, -640), (165, 1470), (170, 468), (175, -248), (231, -46), (242, -28), (255, -234), (275, -234), (363, -162)] := by
  change add (mul [(1, 80)] (minor tbl 0x5215310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4215310, [(1, -320)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 518), (12, 554), (18, -464), (20, -1764), (28, -2712), (30, -3876), (42, 466), (44, 1826), (45, 932), (50, 2470), (52, 440), (66, -168), (68, -468), (70, 2372), (75, -164), (78, 1180), (98, -144), (99, -636), (102, 468), (105, -322), (110, -1508), (125, -156), (130, -440), (165, 1470), (170, 468), (175, -248), (195, -320), (231, -46), (242, -28), (255, -234), (275, -234), (363, -162)] := by
  change add (mul [(1, -320)] (minor tbl 0x4215310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x3215310, [(1, 292)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, -66), (12, 1722), (18, -1048), (20, -2640), (28, -2712), (30, -5044), (42, 466), (44, 1826), (45, 1224), (50, 3054), (52, 440), (66, -168), (68, -468), (70, 3540), (75, -164), (78, 1180), (98, -144), (99, -636), (102, 468), (105, -322), (110, -1508), (125, -156), (130, -440), (165, 1470), (170, 468), (175, -540), (195, -320), (231, -46), (242, -28), (255, -234), (275, -234), (363, -162)] := by
  change add (mul [(1, 292)] (minor tbl 0x3215310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4314310, [(1, -14)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, -38), (12, 1722), (18, -1048), (20, -2696), (28, -2712), (30, -5044), (42, 466), (44, 1770), (45, 1224), (50, 3082), (52, 440), (66, -168), (68, -468), (70, 3540), (75, -164), (78, 1180), (98, -144), (99, -636), (102, 468), (105, -322), (110, -1536), (125, -156), (130, -440), (165, 1470), (170, 468), (175, -540), (195, -320), (231, -46), (255, -234), (275, -234), (363, -162)] := by
  change add (mul [(1, -14)] (minor tbl 0x4314310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x7214310, [(1, -540)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 1042), (12, -438), (18, 32), (20, -2696), (28, -1092), (30, -2884), (42, 466), (44, 1770), (45, 684), (50, 2002), (52, -640), (66, -168), (68, -468), (70, 1380), (75, -164), (78, 640), (98, -144), (99, -636), (102, 468), (105, -322), (110, -1536), (125, -156), (130, 640), (165, 1470), (170, 468), (195, -320), (231, -46), (255, -234), (275, -234), (363, -162)] := by
  change add (mul [(1, -540)] (minor tbl 0x7214310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x6214310, [(1, 234)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 808), (12, -204), (18, 32), (20, -2930), (28, -1092), (30, -2884), (42, 466), (44, 1536), (45, 684), (50, 2704), (52, -640), (66, 66), (70, 1380), (75, -164), (78, 640), (98, -144), (99, -636), (105, -322), (110, -1536), (125, -390), (130, 640), (165, 1236), (195, -320), (231, -46), (363, -162)] := by
  change add (mul [(1, 234)] (minor tbl 0x6214310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x5214310, [(1, 320)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, -792), (12, 1076), (18, 352), (20, -1650), (28, -1092), (30, -4164), (42, 466), (44, 1536), (45, 684), (50, 3024), (66, 66), (70, 1380), (75, -164), (98, -144), (99, -636), (105, -322), (110, -1536), (125, -390), (165, 1236), (231, -46), (363, -162)] := by
  change add (mul [(1, 320)] (minor tbl 0x5214310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4214310, [(1, -378)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 1098), (12, 320), (18, 352), (20, -3162), (28, -1092), (30, -3408), (42, 466), (44, 780), (45, 684), (50, 2646), (66, -312), (70, 1380), (75, -164), (98, -144), (99, -636), (105, -322), (110, -780), (125, -390), (165, 1236), (231, -46), (363, -162)] := by
  change add (mul [(1, -378)] (minor tbl 0x4214310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x3214310, [(1, -390)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 1878), (12, -460), (18, 352), (20, -1992), (28, -1092), (30, -2628), (42, 466), (45, 684), (50, 306), (66, 468), (70, 1380), (75, -164), (98, -144), (99, -636), (105, -322), (165, 846), (231, -46), (363, -162)] := by
  change add (mul [(1, -390)] (minor tbl 0x3214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x6217210, [(1, 368)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 1142), (12, -828), (18, 352), (20, -1256), (28, -356), (30, -2260), (42, 466), (45, 684), (50, 306), (66, 836), (70, 644), (75, -164), (98, -144), (99, -1004), (105, -322), (165, 846), (231, 322), (363, -162)] := by
  change add (mul [(1, 368)] (minor tbl 0x6217210)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x6216210, [(1, -81)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 1304), (12, -828), (18, 352), (20, -1580), (28, -356), (30, -2260), (42, 466), (45, 684), (50, 468), (66, 350), (70, 644), (75, -164), (98, -144), (99, -842), (105, -322), (165, 684), (231, 322)] := by
  change add (mul [(1, -81)] (minor tbl 0x6216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x5216210, [(1, -322)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 660), (12, -184), (18, 352), (20, -936), (28, 288), (30, -2904), (42, 144), (45, 684), (50, 468), (66, 28), (75, -164), (98, -144), (99, -520), (165, 684)] := by
  change add (mul [(1, -322)] (minor tbl 0x5216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x3216210, [(1, -684)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 2028), (12, -2236), (18, 1036), (20, -3672), (28, 288), (30, -852), (42, 144), (50, 1836), (66, -656), (75, -164), (98, -144), (99, 164)] := by
  change add (mul [(1, -684)] (minor tbl 0x3216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, -72)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 2172), (12, -2524), (18, 1180), (20, -3672), (30, -852), (50, 1836), (66, -656), (75, -164), (99, 164)] := by
  change add (mul [(1, -72)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, -164)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 1844), (12, -3016), (18, 1508), (20, -3016), (30, -1508), (50, 1508)] := by
  change add (mul [(1, -164)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 754)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 336)] := by
  change add (mul [(1, 754)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x181d6a300683402220000, scale := 336,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 8 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 336) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 8 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Pair5And0Rank0

#print axioms Pair5And0Rank0.all_checked
#print axioms Pair5And0Rank0.no_realization

namespace Pair5And0Rank1

private abbrev tbl := table 8 7 0x381d6a300683402220000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(8, 2), (12, 3), (18, -2), (20, -4), (30, 4), (50, 2), (66, -4), (75, -1), (99, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x3215210 = [(8, 2), (12, 3), (18, -6), (20, -2), (27, 1), (28, -2), (30, 2), (42, 2), (70, 2), (105, -1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x3216210 = [(8, -2), (12, 3), (18, -1), (20, 4), (30, -3), (45, 1), (50, -2), (66, 1), (99, -1), (165, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x5216210 = [(8, 2), (12, -2), (20, -2), (28, -2), (30, 2), (42, 1), (66, 1), (70, 2), (99, -1), (105, -1), (231, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x6216210 = [(8, -2), (20, 4), (50, -2), (66, 6), (99, -2), (165, 2), (363, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x6217210 = [(8, -2), (12, 3), (18, -5), (20, 2), (27, 1), (28, 2), (30, 1), (66, 1), (70, -2), (99, -1), (231, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x3214310 = [(8, -2), (12, 2), (20, -3), (30, -2), (44, 2), (50, 6), (66, -2), (110, -2), (125, -1), (165, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_10 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x6214310 = [(8, -1), (12, 1), (20, -1), (44, -1), (50, 3), (66, 1), (68, 2), (102, -2), (125, -1), (165, -1), (170, -2), (255, 1), (275, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x7214310 = [(8, -2), (12, 4), (18, -2), (28, -3), (30, -4), (45, 1), (50, 2), (52, 2), (70, 4), (78, 1), (130, -2), (175, -1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_14 : minor tbl 0x3215310 = [(8, -2), (12, 4), (18, -2), (20, -3), (30, -4), (45, 1), (50, 2), (70, 4), (175, -1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x6215310 = [(8, 1), (12, -1), (20, -3), (30, 1), (44, -1), (50, 2), (66, 1), (70, 1), (165, -1), (175, -1), (385, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x7215310 = [(8, -2), (12, 2), (28, -3), (30, -2), (52, 2), (68, 2), (70, 4), (78, 1), (98, 2), (102, -2), (170, -2), (182, -2), (245, -1), (255, 1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x3216310 = [(20, 3), (30, -1), (50, -3), (75, 1), (110, -1), (165, -1), (275, 1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x4216310 = [(8, 1), (20, -1), (30, 1), (44, -3), (66, 1), (68, 2), (102, -2), (110, 3), (165, -2), (170, -2), (255, 1), (363, 1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x6216310 = [(8, 1), (12, -1), (20, -2), (30, 2), (44, -2), (50, 1), (66, 2), (75, -1), (110, 1), (242, 1), (275, 1), (363, -1), (605, -1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x7216310 = [(12, 2), (18, -2), (28, 1), (30, -1), (45, 1), (52, -2), (70, -1), (78, 1), (130, 2), (154, -1), (165, -1), (195, -1), (385, 1), (429, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x4316310 = [(20, 1), (50, 2), (110, 2), (170, -4), (275, -2), (425, 1), (605, 1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x4217310 = [(12, 2), (18, -2), (20, 3), (28, -3), (30, -4), (42, 2), (44, -2), (45, 1), (66, 2), (154, 2), (231, -1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x6217310 = [(12, 2), (18, -2), (20, -1), (28, -1), (30, -1), (42, 1), (45, 1), (50, 1), (70, 1), (105, -1), (110, 1), (154, -1), (165, -1), (231, 1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x5317310 = [(20, 2), (28, -2), (30, 2), (42, 2), (50, -2), (52, 2), (70, 2), (78, -2), (105, -1), (130, 1), (170, -4), (425, 1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x6317310 = [(30, -4), (50, 3), (70, 1), (75, 1), (130, 1), (175, -1), (275, -1), (325, -1), (385, 1), (715, 1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_29 : minor tbl 0x7215410 = [(12, 2), (18, 1), (20, -2), (28, 2), (42, -2), (68, -2), (70, -1), (98, 1), (102, -1), (170, 2)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x7315410 = [(12, 4), (18, -2), (30, 1), (42, 1), (44, -2), (68, -2), (154, -1), (170, -1), (374, 2)] := by decide +kernel
private theorem minor_32 : minor tbl 0x4216410 = [(8, 4), (12, -1), (20, -3), (30, 2), (44, 1), (50, -1), (66, -1), (68, -2), (102, -1), (110, -1), (170, 2)] := by decide +kernel
private theorem minor_33 : minor tbl 0x5216410 = [(8, 2), (12, -2), (20, -1), (30, 2), (44, 1), (50, -1), (52, -2), (66, -1), (78, 1), (110, -1), (130, 2), (195, -1), (429, 1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x6216410 = [(12, -1), (20, 3), (30, 1), (44, 3), (50, -4), (68, -2), (102, 1), (110, -1), (125, 1), (165, 1), (170, 2), (242, -1), (255, -1), (275, -2), (363, -1), (561, 1), (605, 1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x7216410 = [(8, 2), (12, -5), (28, 2), (30, 6), (45, -1), (50, -2), (66, -1), (70, -3), (99, 1), (154, 1), (175, 1), (385, -1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x4316410 = [(8, 1), (50, 2), (68, -2), (110, -2), (170, -1), (242, -1), (374, 2)] := by decide +kernel
private theorem minor_37 : minor tbl 0x5316410 = [(8, -1), (20, -1), (44, 2), (50, 2), (110, -2), (130, 1), (242, -1), (325, -1), (715, 1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x7316410 = [(12, -2), (20, 1), (28, 1), (50, 2), (66, 2), (70, -1), (75, -1), (110, -3), (165, 1), (385, 1), (847, -1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x7317410 = [(20, -2), (28, 2), (30, 2), (42, 2), (52, 2), (70, 2), (78, -2), (98, -2), (105, -1), (154, -4), (182, 1), (539, 1)] := by decide +kernel
private theorem minor_40 : minor tbl 0x6216510 = [(8, -2), (20, 4), (28, 1), (44, 3), (50, -2), (66, 1), (70, -2), (110, 1), (154, -2), (165, 1), (175, 1), (242, -1), (363, -1), (385, -2), (847, 1)] := by decide +kernel
private theorem minor_41 : minor tbl 0x7216510 = [(8, 2), (12, -3), (18, -1), (28, 2), (30, 2), (42, 2), (66, -1), (68, -2), (70, -4), (98, -1), (102, 1), (154, 1), (170, 2), (245, 1), (255, -1), (539, -1), (561, 1)] := by decide +kernel

private def tail_42 : List WeightedMinor := []
private theorem value_42 : sumTerms tbl tail_42 = [] := rfl
private def tail_41 : List WeightedMinor := (0x7216510, [(1, -1836)]) :: tail_42
private theorem value_41 : sumTerms tbl tail_41 = [(8, -3672), (12, 5508), (18, 1836), (28, -3672), (30, -3672), (42, -3672), (66, 1836), (68, 3672), (70, 7344), (98, 1836), (102, -1836), (154, -1836), (170, -3672), (245, -1836), (255, 1836), (539, 1836), (561, -1836)] := by
  change add (mul [(1, -1836)] (minor tbl 0x7216510)) (sumTerms tbl tail_42) = _
  rw [minor_41, value_42] <;> decide +kernel
private def tail_40 : List WeightedMinor := (0x6216510, [(1, -138)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(8, -3396), (12, 5508), (18, 1836), (20, -552), (28, -3810), (30, -3672), (42, -3672), (44, -414), (50, 276), (66, 1698), (68, 3672), (70, 7620), (98, 1836), (102, -1836), (110, -138), (154, -1560), (165, -138), (170, -3672), (175, -138), (242, 138), (245, -1836), (255, 1836), (363, 138), (385, 276), (539, 1836), (561, -1836), (847, -138)] := by
  change add (mul [(1, -138)] (minor tbl 0x6216510)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x7317410, [(1, -1836)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(8, -3396), (12, 5508), (18, 1836), (20, 3120), (28, -7482), (30, -7344), (42, -7344), (44, -414), (50, 276), (52, -3672), (66, 1698), (68, 3672), (70, 3948), (78, 3672), (98, 5508), (102, -1836), (105, 1836), (110, -138), (154, 5784), (165, -138), (170, -3672), (175, -138), (182, -1836), (242, 138), (245, -1836), (255, 1836), (363, 138), (385, 276), (561, -1836), (847, -138)] := by
  change add (mul [(1, -1836)] (minor tbl 0x7317410)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x7316410, [(1, -138)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, -3396), (12, 5784), (18, 1836), (20, 2982), (28, -7620), (30, -7344), (42, -7344), (44, -414), (52, -3672), (66, 1422), (68, 3672), (70, 4086), (75, 138), (78, 3672), (98, 5508), (102, -1836), (105, 1836), (110, 276), (154, 5784), (165, -276), (170, -3672), (175, -138), (182, -1836), (242, 138), (245, -1836), (255, 1836), (363, 138), (385, 138), (561, -1836)] := by
  change add (mul [(1, -138)] (minor tbl 0x7316410)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x5316410, [(1, -2346)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, -1050), (12, 5784), (18, 1836), (20, 5328), (28, -7620), (30, -7344), (42, -7344), (44, -5106), (50, -4692), (52, -3672), (66, 1422), (68, 3672), (70, 4086), (75, 138), (78, 3672), (98, 5508), (102, -1836), (105, 1836), (110, 4968), (130, -2346), (154, 5784), (165, -276), (170, -3672), (175, -138), (182, -1836), (242, 2484), (245, -1836), (255, 1836), (325, 2346), (363, 138), (385, 138), (561, -1836), (715, -2346)] := by
  change add (mul [(1, -2346)] (minor tbl 0x5316410)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x4316410, [(1, 3864)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, 2814), (12, 5784), (18, 1836), (20, 5328), (28, -7620), (30, -7344), (42, -7344), (44, -5106), (50, 3036), (52, -3672), (66, 1422), (68, -4056), (70, 4086), (75, 138), (78, 3672), (98, 5508), (102, -1836), (105, 1836), (110, -2760), (130, -2346), (154, 5784), (165, -276), (170, -7536), (175, -138), (182, -1836), (242, -1380), (245, -1836), (255, 1836), (325, 2346), (363, 138), (374, 7728), (385, 138), (561, -1836), (715, -2346)] := by
  change add (mul [(1, 3864)] (minor tbl 0x4316410)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x7216410, [(1, -4746)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, -6678), (12, 29514), (18, 1836), (20, 5328), (28, -17112), (30, -35820), (42, -7344), (44, -5106), (45, 4746), (50, 12528), (52, -3672), (66, 6168), (68, -4056), (70, 18324), (75, 138), (78, 3672), (98, 5508), (99, -4746), (102, -1836), (105, 1836), (110, -2760), (130, -2346), (154, 1038), (165, -276), (170, -7536), (175, -4884), (182, -1836), (242, -1380), (245, -1836), (255, 1836), (325, 2346), (363, 138), (374, 7728), (385, 4884), (561, -1836), (715, -2346)] := by
  change add (mul [(1, -4746)] (minor tbl 0x7216410)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x6216410, [(1, 1836)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, -6678), (12, 27678), (18, 1836), (20, 10836), (28, -17112), (30, -33984), (42, -7344), (44, 402), (45, 4746), (50, 5184), (52, -3672), (66, 6168), (68, -7728), (70, 18324), (75, 138), (78, 3672), (98, 5508), (99, -4746), (105, 1836), (110, -4596), (125, 1836), (130, -2346), (154, 1038), (165, 1560), (170, -3864), (175, -4884), (182, -1836), (242, -3216), (245, -1836), (275, -3672), (325, 2346), (363, -1698), (374, 7728), (385, 4884), (605, 1836), (715, -2346)] := by
  change add (mul [(1, 1836)] (minor tbl 0x6216410)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x5216410, [(1, 3702)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 726), (12, 20274), (18, 1836), (20, 7134), (28, -17112), (30, -26580), (42, -7344), (44, 4104), (45, 4746), (50, 1482), (52, -11076), (66, 2466), (68, -7728), (70, 18324), (75, 138), (78, 7374), (98, 5508), (99, -4746), (105, 1836), (110, -8298), (125, 1836), (130, 5058), (154, 1038), (165, 1560), (170, -3864), (175, -4884), (182, -1836), (195, -3702), (242, -3216), (245, -1836), (275, -3672), (325, 2346), (363, -1698), (374, 7728), (385, 4884), (429, 3702), (605, 1836), (715, -2346)] := by
  change add (mul [(1, 3702)] (minor tbl 0x5216410)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x4216410, [(1, -5280)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, -20394), (12, 25554), (18, 1836), (20, 22974), (28, -17112), (30, -37140), (42, -7344), (44, -1176), (45, 4746), (50, 6762), (52, -11076), (66, 7746), (68, 2832), (70, 18324), (75, 138), (78, 7374), (98, 5508), (99, -4746), (102, 5280), (105, 1836), (110, -3018), (125, 1836), (130, 5058), (154, 1038), (165, 1560), (170, -14424), (175, -4884), (182, -1836), (195, -3702), (242, -3216), (245, -1836), (275, -3672), (325, 2346), (363, -1698), (374, 7728), (385, 4884), (429, 3702), (605, 1836), (715, -2346)] := by
  change add (mul [(1, -5280)] (minor tbl 0x4216410)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x7315410, [(1, -3864)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -20394), (12, 10098), (18, 9564), (20, 22974), (28, -17112), (30, -41004), (42, -11208), (44, 6552), (45, 4746), (50, 6762), (52, -11076), (66, 7746), (68, 10560), (70, 18324), (75, 138), (78, 7374), (98, 5508), (99, -4746), (102, 5280), (105, 1836), (110, -3018), (125, 1836), (130, 5058), (154, 4902), (165, 1560), (170, -10560), (175, -4884), (182, -1836), (195, -3702), (242, -3216), (245, -1836), (275, -3672), (325, 2346), (363, -1698), (385, 4884), (429, 3702), (605, 1836), (715, -2346)] := by
  change add (mul [(1, -3864)] (minor tbl 0x7315410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5315410, [(1, 3492)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, -20394), (12, 20574), (18, 9564), (20, 22974), (28, -17112), (30, -41004), (42, -11208), (44, -3924), (45, 4746), (50, 6762), (52, -4092), (66, 7746), (68, 10560), (70, 18324), (75, 138), (78, 390), (98, 5508), (99, -4746), (102, 5280), (105, 1836), (110, -3018), (125, 1836), (130, 8550), (154, 4902), (165, 1560), (170, -10560), (175, -4884), (182, -1836), (195, -3702), (242, -3216), (245, -1836), (275, -3672), (325, 2346), (363, -1698), (385, 4884), (429, 3702), (605, 1836), (715, -2346)] := by
  change add (mul [(1, 3492)] (minor tbl 0x5315410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x7215410, [(1, 5280)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -20394), (12, 31134), (18, 14844), (20, 12414), (28, -6552), (30, -41004), (42, -21768), (44, -3924), (45, 4746), (50, 6762), (52, -4092), (66, 7746), (70, 13044), (75, 138), (78, 390), (98, 10788), (99, -4746), (105, 1836), (110, -3018), (125, 1836), (130, 8550), (154, 4902), (165, 1560), (175, -4884), (182, -1836), (195, -3702), (242, -3216), (245, -1836), (275, -3672), (325, 2346), (363, -1698), (385, 4884), (429, 3702), (605, 1836), (715, -2346)] := by
  change add (mul [(1, 5280)] (minor tbl 0x7215410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x5215410, [(1, 918)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -20394), (12, 31134), (18, 14844), (20, 9660), (28, -3798), (30, -41004), (42, -21768), (44, -3924), (45, 4746), (50, 6762), (52, -2256), (66, 7746), (70, 13044), (75, 138), (78, 1308), (98, 10788), (99, -4746), (105, 1836), (110, -3018), (125, 1836), (130, 8550), (154, 4902), (165, 1560), (175, -4884), (182, -3672), (195, -3702), (242, -3216), (245, -1836), (275, -3672), (325, 2346), (363, -1698), (385, 4884), (429, 3702), (605, 1836), (715, -2346)] := by
  change add (mul [(1, 918)] (minor tbl 0x5215410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x6317310, [(1, 2346)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -20394), (12, 31134), (18, 14844), (20, 9660), (28, -3798), (30, -50388), (42, -21768), (44, -3924), (45, 4746), (50, 13800), (52, -2256), (66, 7746), (70, 15390), (75, 2484), (78, 1308), (98, 10788), (99, -4746), (105, 1836), (110, -3018), (125, 1836), (130, 10896), (154, 4902), (165, 1560), (175, -7230), (182, -3672), (195, -3702), (242, -3216), (245, -1836), (275, -6018), (363, -1698), (385, 7230), (429, 3702), (605, 1836)] := by
  change add (mul [(1, 2346)] (minor tbl 0x6317310)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x5317310, [(1, -1656)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -20394), (12, 31134), (18, 14844), (20, 6348), (28, -486), (30, -53700), (42, -25080), (44, -3924), (45, 4746), (50, 17112), (52, -5568), (66, 7746), (70, 12078), (75, 2484), (78, 4620), (98, 10788), (99, -4746), (105, 3492), (110, -3018), (125, 1836), (130, 9240), (154, 4902), (165, 1560), (170, 6624), (175, -7230), (182, -3672), (195, -3702), (242, -3216), (245, -1836), (275, -6018), (363, -1698), (385, 7230), (425, -1656), (429, 3702), (605, 1836)] := by
  change add (mul [(1, -1656)] (minor tbl 0x5317310)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x6217310, [(1, -390)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, -20394), (12, 30354), (18, 15624), (20, 6738), (28, -96), (30, -53310), (42, -25470), (44, -3924), (45, 4356), (50, 16722), (52, -5568), (66, 7746), (70, 11688), (75, 2484), (78, 4620), (98, 10788), (99, -4746), (105, 3882), (110, -3408), (125, 1836), (130, 9240), (154, 5292), (165, 1950), (170, 6624), (175, -7230), (182, -3672), (195, -3702), (231, -390), (242, -3216), (245, -1836), (275, -6018), (363, -1698), (385, 7230), (425, -1656), (429, 3702), (605, 1836)] := by
  change add (mul [(1, -390)] (minor tbl 0x6217310)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x4217310, [(1, 1200)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, -20394), (12, 32754), (18, 13224), (20, 10338), (28, -3696), (30, -58110), (42, -23070), (44, -6324), (45, 5556), (50, 16722), (52, -5568), (66, 10146), (70, 11688), (75, 2484), (78, 4620), (98, 10788), (99, -4746), (105, 3882), (110, -3408), (125, 1836), (130, 9240), (154, 7692), (165, 1950), (170, 6624), (175, -7230), (182, -3672), (195, -3702), (231, -1590), (242, -3216), (245, -1836), (275, -6018), (363, -1698), (385, 7230), (425, -1656), (429, 3702), (605, 1836)] := by
  change add (mul [(1, 1200)] (minor tbl 0x4217310)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x4316310, [(1, 1656)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, -20394), (12, 32754), (18, 13224), (20, 11994), (28, -3696), (30, -58110), (42, -23070), (44, -6324), (45, 5556), (50, 20034), (52, -5568), (66, 10146), (70, 11688), (75, 2484), (78, 4620), (98, 10788), (99, -4746), (105, 3882), (110, -96), (125, 1836), (130, 9240), (154, 7692), (165, 1950), (175, -7230), (182, -3672), (195, -3702), (231, -1590), (242, -3216), (245, -1836), (275, -9330), (363, -1698), (385, 7230), (429, 3702), (605, 3492)] := by
  change add (mul [(1, 1656)] (minor tbl 0x4316310)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x7216310, [(1, -3702)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, -20394), (12, 25350), (18, 20628), (20, 11994), (28, -7398), (30, -54408), (42, -23070), (44, -6324), (45, 1854), (50, 20034), (52, 1836), (66, 10146), (70, 15390), (75, 2484), (78, 918), (98, 10788), (99, -4746), (105, 3882), (110, -96), (125, 1836), (130, 1836), (154, 11394), (165, 5652), (175, -7230), (182, -3672), (231, -1590), (242, -3216), (245, -1836), (275, -9330), (363, -1698), (385, 3528), (605, 3492)] := by
  change add (mul [(1, -3702)] (minor tbl 0x7216310)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x6216310, [(1, 3492)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, -16902), (12, 21858), (18, 20628), (20, 5010), (28, -7398), (30, -47424), (42, -23070), (44, -13308), (45, 1854), (50, 23526), (52, 1836), (66, 17130), (70, 15390), (75, -1008), (78, 918), (98, 10788), (99, -4746), (105, 3882), (110, 3396), (125, 1836), (130, 1836), (154, 11394), (165, 5652), (175, -7230), (182, -3672), (231, -1590), (242, 276), (245, -1836), (275, -5838), (363, -5190), (385, 3528)] := by
  change add (mul [(1, 3492)] (minor tbl 0x6216310)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x4216310, [(1, -1046)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, -17948), (12, 21858), (18, 20628), (20, 6056), (28, -7398), (30, -48470), (42, -23070), (44, -10170), (45, 1854), (50, 23526), (52, 1836), (66, 16084), (68, -2092), (70, 15390), (75, -1008), (78, 918), (98, 10788), (99, -4746), (102, 2092), (105, 3882), (110, 258), (125, 1836), (130, 1836), (154, 11394), (165, 7744), (170, 2092), (175, -7230), (182, -3672), (231, -1590), (242, 276), (245, -1836), (255, -1046), (275, -5838), (363, -6236), (385, 3528)] := by
  change add (mul [(1, -1046)] (minor tbl 0x4216310)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x3216310, [(1, 2956)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, -17948), (12, 21858), (18, 20628), (20, 14924), (28, -7398), (30, -51426), (42, -23070), (44, -10170), (45, 1854), (50, 14658), (52, 1836), (66, 16084), (68, -2092), (70, 15390), (75, 1948), (78, 918), (98, 10788), (99, -4746), (102, 2092), (105, 3882), (110, -2698), (125, 1836), (130, 1836), (154, 11394), (165, 4788), (170, 2092), (175, -7230), (182, -3672), (231, -1590), (242, 276), (245, -1836), (255, -1046), (275, -2882), (363, -6236), (385, 3528)] := by
  change add (mul [(1, 2956)] (minor tbl 0x3216310)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x7215310, [(1, -1836)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, -14276), (12, 18186), (18, 20628), (20, 14924), (28, -1890), (30, -47754), (42, -23070), (44, -10170), (45, 1854), (50, 14658), (52, -1836), (66, 16084), (68, -5764), (70, 8046), (75, 1948), (78, -918), (98, 7116), (99, -4746), (102, 5764), (105, 3882), (110, -2698), (125, 1836), (130, 1836), (154, 11394), (165, 4788), (170, 5764), (175, -7230), (231, -1590), (242, 276), (255, -2882), (275, -2882), (363, -6236), (385, 3528)] := by
  change add (mul [(1, -1836)] (minor tbl 0x7215310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x6215310, [(1, -3528)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, -17804), (12, 21714), (18, 20628), (20, 25508), (28, -1890), (30, -51282), (42, -23070), (44, -6642), (45, 1854), (50, 7602), (52, -1836), (66, 12556), (68, -5764), (70, 4518), (75, 1948), (78, -918), (98, 7116), (99, -4746), (102, 5764), (105, 3882), (110, -2698), (125, 1836), (130, 1836), (154, 11394), (165, 8316), (170, 5764), (175, -3702), (231, -1590), (242, 276), (255, -2882), (275, -2882), (363, -6236)] := by
  change add (mul [(1, -3528)] (minor tbl 0x6215310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x5215310, [(1, -5463)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 9511), (12, -138), (18, 15165), (20, 14582), (28, -12816), (30, -40356), (42, -12144), (44, -6642), (45, 1854), (50, 7602), (52, -1836), (66, 12556), (68, -5764), (70, -945), (75, 1948), (78, -918), (98, 7116), (99, -4746), (102, 5764), (105, 3882), (110, -2698), (125, 1836), (130, 1836), (154, 11394), (165, 8316), (170, 5764), (175, -3702), (231, -1590), (242, 276), (255, -2882), (275, -2882), (363, -6236)] := by
  change add (mul [(1, -5463)] (minor tbl 0x5215310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x4215310, [(1, 5697)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, -18974), (12, 11256), (18, 15165), (20, 25976), (28, -1422), (30, -51750), (42, -12144), (44, 4752), (45, 1854), (50, 7602), (52, 9558), (66, 18253), (68, -5764), (70, 4752), (75, 1948), (78, -12312), (98, 7116), (99, -4746), (102, 5764), (105, 3882), (110, -2698), (125, 1836), (130, -9558), (165, 8316), (170, 5764), (175, -3702), (195, 5697), (231, -1590), (242, 276), (255, -2882), (275, -2882), (363, -6236)] := by
  change add (mul [(1, 5697)] (minor tbl 0x4215310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x3215310, [(1, -4620)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -9734), (12, -7224), (18, 24405), (20, 39836), (28, -1422), (30, -33270), (42, -12144), (44, 4752), (45, -2766), (50, -1638), (52, 9558), (66, 18253), (68, -5764), (70, -13728), (75, 1948), (78, -12312), (98, 7116), (99, -4746), (102, 5764), (105, 3882), (110, -2698), (125, 1836), (130, -9558), (165, 8316), (170, 5764), (175, 918), (195, 5697), (231, -1590), (242, 276), (255, -2882), (275, -2882), (363, -6236)] := by
  change add (mul [(1, -4620)] (minor tbl 0x3215310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4314310, [(1, 138)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, -10010), (12, -7224), (18, 24405), (20, 40388), (28, -1422), (30, -33270), (42, -12144), (44, 5304), (45, -2766), (50, -1914), (52, 9558), (66, 18253), (68, -5764), (70, -13728), (75, 1948), (78, -12312), (98, 7116), (99, -4746), (102, 5764), (105, 3882), (110, -2422), (125, 1836), (130, -9558), (165, 8316), (170, 5764), (175, 918), (195, 5697), (231, -1590), (255, -2882), (275, -2882), (363, -6236)] := by
  change add (mul [(1, 138)] (minor tbl 0x4314310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x7214310, [(1, 918)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, -11846), (12, -3552), (18, 22569), (20, 40388), (28, -4176), (30, -36942), (42, -12144), (44, 5304), (45, -1848), (50, -78), (52, 11394), (66, 18253), (68, -5764), (70, -10056), (75, 1948), (78, -11394), (98, 7116), (99, -4746), (102, 5764), (105, 3882), (110, -2422), (125, 1836), (130, -11394), (165, 8316), (170, 5764), (195, 5697), (231, -1590), (255, -2882), (275, -2882), (363, -6236)] := by
  change add (mul [(1, 918)] (minor tbl 0x7214310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x6214310, [(1, 2882)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, -14728), (12, -670), (18, 22569), (20, 37506), (28, -4176), (30, -36942), (42, -12144), (44, 2422), (45, -1848), (50, 8568), (52, 11394), (66, 21135), (70, -10056), (75, 1948), (78, -11394), (98, 7116), (99, -4746), (105, 3882), (110, -2422), (125, -1046), (130, -11394), (165, 5434), (195, 5697), (231, -1590), (363, -6236)] := by
  change add (mul [(1, 2882)] (minor tbl 0x6214310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x5214310, [(1, -5697)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 13757), (12, -23458), (18, 16872), (20, 14718), (28, -4176), (30, -14154), (42, -12144), (44, 2422), (45, -1848), (50, 2871), (66, 21135), (70, -10056), (75, 1948), (98, 7116), (99, -4746), (105, 3882), (110, -2422), (125, -1046), (165, 5434), (231, -1590), (363, -6236)] := by
  change add (mul [(1, -5697)] (minor tbl 0x5214310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4214310, [(1, -165)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 14582), (12, -23788), (18, 16872), (20, 14058), (28, -4176), (30, -13824), (42, -12144), (44, 2092), (45, -1848), (50, 2706), (66, 20970), (70, -10056), (75, 1948), (98, 7116), (99, -4746), (105, 3882), (110, -2092), (125, -1046), (165, 5434), (231, -1590), (363, -6236)] := by
  change add (mul [(1, -165)] (minor tbl 0x4214310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x3214310, [(1, -1046)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 16674), (12, -25880), (18, 16872), (20, 17196), (28, -4176), (30, -11732), (42, -12144), (45, -1848), (50, -3570), (66, 23062), (70, -10056), (75, 1948), (98, 7116), (99, -4746), (105, 3882), (165, 4388), (231, -1590), (363, -6236)] := by
  change add (mul [(1, -1046)] (minor tbl 0x3214310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x6217210, [(1, -1146)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 18966), (12, -29318), (18, 22602), (20, 14904), (27, -1146), (28, -6468), (30, -12878), (42, -12144), (45, -1848), (50, -3570), (66, 21916), (70, -7764), (75, 1948), (98, 7116), (99, -3600), (105, 3882), (165, 4388), (231, -2736), (363, -6236)] := by
  change add (mul [(1, -1146)] (minor tbl 0x6217210)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x6216210, [(1, -3118)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 25202), (12, -29318), (18, 22602), (20, 2432), (27, -1146), (28, -6468), (30, -12878), (42, -12144), (45, -1848), (50, 2666), (66, 3208), (70, -7764), (75, 1948), (98, 7116), (99, 2636), (105, 3882), (165, -1848), (231, -2736)] := by
  change add (mul [(1, -3118)] (minor tbl 0x6216210)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x5216210, [(1, 2736)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 30674), (12, -34790), (18, 22602), (20, -3040), (27, -1146), (28, -11940), (30, -7406), (42, -9408), (45, -1848), (50, 2666), (66, 5944), (70, -2292), (75, 1948), (98, 7116), (99, -100), (105, 1146), (165, -1848)] := by
  change add (mul [(1, 2736)] (minor tbl 0x5216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x3216210, [(1, 1848)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 26978), (12, -29246), (18, 20754), (20, 4352), (27, -1146), (28, -11940), (30, -12950), (42, -9408), (50, -1030), (66, 7792), (70, -2292), (75, 1948), (98, 7116), (99, -1948), (105, 1146)] := by
  change add (mul [(1, 1848)] (minor tbl 0x3216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x5215210, [(1, 3558)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 19862), (12, -15014), (18, 13638), (20, 4352), (27, -1146), (28, 2292), (30, -12950), (42, -2292), (50, -1030), (66, 7792), (70, -2292), (75, 1948), (99, -1948), (105, 1146)] := by
  change add (mul [(1, 3558)] (minor tbl 0x5215210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x3215210, [(1, 1146)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 22154), (12, -11576), (18, 6762), (20, 2060), (30, -10658), (50, -1030), (66, 7792), (75, 1948), (99, -1948)] := by
  change add (mul [(1, 1146)] (minor tbl 0x3215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, 1948)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 26050), (12, -5732), (18, 2866), (20, -5732), (30, -2866), (50, 2866)] := by
  change add (mul [(1, 1948)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 1433)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 23184)] := by
  change add (mul [(1, 1433)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x381d6a300683402220000, scale := 23184,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 8 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 23184) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 8 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Pair5And0Rank1

#print axioms Pair5And0Rank1.all_checked
#print axioms Pair5And0Rank1.no_realization

namespace Pair5And0Rank2

private abbrev tbl := table 8 7 0x581d6a300683402220000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(8, 2), (12, 3), (18, -2), (20, -4), (30, 4), (50, 2), (66, -4), (75, -1), (99, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x3216210 = [(8, -2), (12, 3), (18, -1), (20, 4), (30, -3), (45, 1), (50, -2), (66, 1), (99, -1), (165, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x5216210 = [(8, 2), (12, -2), (20, -2), (28, -2), (30, 2), (42, 1), (66, 1), (70, 2), (99, -1), (105, -1), (231, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x6216210 = [(8, -2), (20, 4), (50, -2), (66, 6), (99, -2), (165, 2), (363, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x6217210 = [(8, -2), (12, 3), (18, -1), (20, 2), (28, 2), (30, -3), (45, 1), (66, 1), (70, -2), (99, -1), (231, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x3214310 = [(8, -2), (12, 2), (20, -3), (30, -2), (44, 2), (50, 6), (66, -2), (110, -2), (125, -1), (165, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_9 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x6214310 = [(8, -1), (12, 1), (20, -1), (44, -1), (50, 3), (66, 1), (68, 2), (102, -2), (125, -1), (165, -1), (170, -2), (255, 1), (275, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_12 : minor tbl 0x3215310 = [(8, -2), (12, 4), (18, -2), (20, -3), (30, -4), (45, 1), (50, 2), (70, 4), (175, -1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x6215310 = [(8, 1), (12, -1), (20, -3), (30, 1), (44, -1), (50, 2), (66, 1), (70, 1), (165, -1), (175, -1), (385, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x3216310 = [(20, 3), (30, -1), (50, -3), (75, 1), (110, -1), (165, -1), (275, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x4216310 = [(8, 1), (20, -1), (30, 1), (44, -3), (66, 1), (68, 2), (102, -2), (110, 3), (165, -2), (170, -2), (255, 1), (363, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x7216310 = [(20, 2), (28, 1), (30, -1), (50, -2), (52, -2), (70, -1), (75, 1), (78, 1), (130, 2), (154, -1), (165, -1), (195, -1), (385, 1), (429, 1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x4217310 = [(12, 2), (18, -2), (20, 3), (28, -3), (30, -4), (42, 2), (44, -2), (45, 1), (66, 2), (154, 2), (231, -1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x6217310 = [(20, 1), (28, -1), (30, -1), (42, 1), (50, -1), (70, 1), (75, 1), (105, -1), (110, 1), (154, -1), (165, -1), (231, 1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x6317310 = [(50, -1), (70, 1), (125, 1), (130, 1), (175, -1), (275, -1), (325, -1), (385, 1), (715, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x7215410 = [(12, 2), (18, 1), (20, -2), (28, 2), (42, -2), (68, -2), (70, -1), (98, 1), (102, -1), (170, 2)] := by decide +kernel
private theorem minor_23 : minor tbl 0x7315410 = [(12, 4), (18, -2), (30, 1), (42, 1), (44, -2), (68, -2), (154, -1), (170, -1), (374, 2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x4216410 = [(8, 4), (12, -1), (20, -3), (30, 2), (44, 1), (50, -1), (66, -1), (68, -2), (102, -1), (110, -1), (170, 2)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5216410 = [(8, 2), (12, -2), (20, -1), (30, 2), (44, 1), (50, -1), (52, -2), (66, -1), (78, 1), (110, -1), (130, 2), (195, -1), (429, 1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x7216410 = [(8, 2), (12, -3), (18, 1), (20, -2), (28, 2), (30, 3), (45, -1), (66, -1), (70, -3), (99, 1), (154, 1), (175, 1), (385, -1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x4316410 = [(8, 1), (50, 2), (68, -2), (110, -2), (170, -1), (242, -1), (374, 2)] := by decide +kernel
private theorem minor_28 : minor tbl 0x5316410 = [(8, -1), (20, -1), (44, 2), (50, 2), (110, -2), (130, 1), (242, -1), (325, -1), (715, 1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x7316410 = [(20, -1), (28, 1), (30, 1), (50, 1), (70, -1), (75, -1), (110, -1), (165, 1), (385, 1), (847, -1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x6216510 = [(8, -2), (20, 4), (28, 1), (44, 3), (50, -2), (66, 1), (70, -2), (110, 1), (154, -2), (165, 1), (175, 1), (242, -1), (363, -1), (385, -2), (847, 1)] := by decide +kernel

private def tail_31 : List WeightedMinor := []
private theorem value_31 : sumTerms tbl tail_31 = [] := rfl
private def tail_30 : List WeightedMinor := (0x6216510, [(1, -4)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 8), (20, -16), (28, -4), (44, -12), (50, 8), (66, -4), (70, 8), (110, -4), (154, 8), (165, -4), (175, -4), (242, 4), (363, 4), (385, 8), (847, -4)] := by
  change add (mul [(1, -4)] (minor tbl 0x6216510)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x7316410, [(1, -4)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 8), (20, -12), (28, -8), (30, -4), (44, -12), (50, 4), (66, -4), (70, 12), (75, 4), (154, 8), (165, -8), (175, -4), (242, 4), (363, 4), (385, 4)] := by
  change add (mul [(1, -4)] (minor tbl 0x7316410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x5316410, [(1, -4)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 12), (20, -8), (28, -8), (30, -4), (44, -20), (50, -4), (66, -4), (70, 12), (75, 4), (110, 8), (130, -4), (154, 8), (165, -8), (175, -4), (242, 8), (325, 4), (363, 4), (385, 4), (715, -4)] := by
  change add (mul [(1, -4)] (minor tbl 0x5316410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x4316410, [(1, 12)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 24), (20, -8), (28, -8), (30, -4), (44, -20), (50, 20), (66, -4), (68, -24), (70, 12), (75, 4), (110, -16), (130, -4), (154, 8), (165, -8), (170, -12), (175, -4), (242, -4), (325, 4), (363, 4), (374, 24), (385, 4), (715, -4)] := by
  change add (mul [(1, 12)] (minor tbl 0x4316410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x7216410, [(1, -22)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -20), (12, 66), (18, -22), (20, 36), (28, -52), (30, -70), (44, -20), (45, 22), (50, 20), (66, 18), (68, -24), (70, 78), (75, 4), (99, -22), (110, -16), (130, -4), (154, -14), (165, -8), (170, -12), (175, -26), (242, -4), (325, 4), (363, 4), (374, 24), (385, 26), (715, -4)] := by
  change add (mul [(1, -22)] (minor tbl 0x7216410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5216410, [(1, 8)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, -4), (12, 50), (18, -22), (20, 28), (28, -52), (30, -54), (44, -12), (45, 22), (50, 12), (52, -16), (66, 10), (68, -24), (70, 78), (75, 4), (78, 8), (99, -22), (110, -24), (130, 12), (154, -14), (165, -8), (170, -12), (175, -26), (195, -8), (242, -4), (325, 4), (363, 4), (374, 24), (385, 26), (429, 8), (715, -4)] := by
  change add (mul [(1, 8)] (minor tbl 0x5216410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x4216410, [(1, -18)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, -76), (12, 68), (18, -22), (20, 82), (28, -52), (30, -90), (44, -30), (45, 22), (50, 30), (52, -16), (66, 28), (68, 12), (70, 78), (75, 4), (78, 8), (99, -22), (102, 18), (110, -6), (130, 12), (154, -14), (165, -8), (170, -48), (175, -26), (195, -8), (242, -4), (325, 4), (363, 4), (374, 24), (385, 26), (429, 8), (715, -4)] := by
  change add (mul [(1, -18)] (minor tbl 0x4216410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x7315410, [(1, -12)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, -76), (12, 20), (18, 2), (20, 82), (28, -52), (30, -102), (42, -12), (44, -6), (45, 22), (50, 30), (52, -16), (66, 28), (68, 36), (70, 78), (75, 4), (78, 8), (99, -22), (102, 18), (110, -6), (130, 12), (154, -2), (165, -8), (170, -36), (175, -26), (195, -8), (242, -4), (325, 4), (363, 4), (385, 26), (429, 8), (715, -4)] := by
  change add (mul [(1, -12)] (minor tbl 0x7315410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x7215410, [(1, 18)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, -76), (12, 56), (18, 20), (20, 46), (28, -16), (30, -102), (42, -48), (44, -6), (45, 22), (50, 30), (52, -16), (66, 28), (70, 60), (75, 4), (78, 8), (98, 18), (99, -22), (110, -6), (130, 12), (154, -2), (165, -8), (175, -26), (195, -8), (242, -4), (325, 4), (363, 4), (385, 26), (429, 8), (715, -4)] := by
  change add (mul [(1, 18)] (minor tbl 0x7215410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x6317310, [(1, 4)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, -76), (12, 56), (18, 20), (20, 46), (28, -16), (30, -102), (42, -48), (44, -6), (45, 22), (50, 26), (52, -16), (66, 28), (70, 64), (75, 4), (78, 8), (98, 18), (99, -22), (110, -6), (125, 4), (130, 16), (154, -2), (165, -8), (175, -30), (195, -8), (242, -4), (275, -4), (363, 4), (385, 30), (429, 8)] := by
  change add (mul [(1, 4)] (minor tbl 0x6317310)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x6217310, [(1, 4)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, -76), (12, 56), (18, 20), (20, 50), (28, -20), (30, -106), (42, -44), (44, -6), (45, 22), (50, 22), (52, -16), (66, 28), (70, 68), (75, 8), (78, 8), (98, 18), (99, -22), (105, -4), (110, -2), (125, 4), (130, 16), (154, -6), (165, -12), (175, -30), (195, -8), (231, 4), (242, -4), (275, -4), (363, 4), (385, 30), (429, 8)] := by
  change add (mul [(1, 4)] (minor tbl 0x6217310)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x4217310, [(1, 4)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, -76), (12, 64), (18, 12), (20, 62), (28, -32), (30, -122), (42, -36), (44, -14), (45, 26), (50, 22), (52, -16), (66, 36), (70, 68), (75, 8), (78, 8), (98, 18), (99, -22), (105, -4), (110, -2), (125, 4), (130, 16), (154, 2), (165, -12), (175, -30), (195, -8), (242, -4), (275, -4), (363, 4), (385, 30), (429, 8)] := by
  change add (mul [(1, 4)] (minor tbl 0x4217310)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x7216310, [(1, -8)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, -76), (12, 64), (18, 12), (20, 46), (28, -40), (30, -114), (42, -36), (44, -14), (45, 26), (50, 38), (66, 36), (70, 76), (98, 18), (99, -22), (105, -4), (110, -2), (125, 4), (154, 10), (165, -4), (175, -30), (242, -4), (275, -4), (363, 4), (385, 22)] := by
  change add (mul [(1, -8)] (minor tbl 0x7216310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x4216310, [(1, -8)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, -84), (12, 64), (18, 12), (20, 54), (28, -40), (30, -122), (42, -36), (44, 10), (45, 26), (50, 38), (66, 28), (68, -16), (70, 76), (98, 18), (99, -22), (102, 16), (105, -4), (110, -26), (125, 4), (154, 10), (165, 12), (170, 16), (175, -30), (242, -4), (255, -8), (275, -4), (363, -4), (385, 22)] := by
  change add (mul [(1, -8)] (minor tbl 0x4216310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x3216310, [(1, -4)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, -84), (12, 64), (18, 12), (20, 42), (28, -40), (30, -118), (42, -36), (44, 10), (45, 26), (50, 50), (66, 28), (68, -16), (70, 76), (75, -4), (98, 18), (99, -22), (102, 16), (105, -4), (110, -22), (125, 4), (154, 10), (165, 16), (170, 16), (175, -30), (242, -4), (255, -8), (275, -8), (363, -4), (385, 22)] := by
  change add (mul [(1, -4)] (minor tbl 0x3216310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x6215310, [(1, -22)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, -106), (12, 86), (18, 12), (20, 108), (28, -40), (30, -140), (42, -36), (44, 32), (45, 26), (50, 6), (66, 6), (68, -16), (70, 54), (75, -4), (98, 18), (99, -22), (102, 16), (105, -4), (110, -22), (125, 4), (154, 10), (165, 38), (170, 16), (175, -8), (242, -4), (255, -8), (275, -8), (363, -4)] := by
  change add (mul [(1, -22)] (minor tbl 0x6215310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x5215310, [(1, -11)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -51), (12, 42), (18, 1), (20, 86), (28, -62), (30, -118), (42, -14), (44, 32), (45, 26), (50, 6), (66, 6), (68, -16), (70, 43), (75, -4), (98, 18), (99, -22), (102, 16), (105, -4), (110, -22), (125, 4), (154, 10), (165, 38), (170, 16), (175, -8), (242, -4), (255, -8), (275, -8), (363, -4)] := by
  change add (mul [(1, -11)] (minor tbl 0x5215310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4215310, [(1, 5)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, -76), (12, 52), (18, 1), (20, 96), (28, -52), (30, -128), (42, -14), (44, 42), (45, 26), (50, 6), (52, 10), (66, 11), (68, -16), (70, 48), (75, -4), (78, -10), (98, 18), (99, -22), (102, 16), (105, -4), (110, -22), (125, 4), (130, -10), (165, 38), (170, 16), (175, -8), (195, 5), (242, -4), (255, -8), (275, -8), (363, -4)] := by
  change add (mul [(1, 5)] (minor tbl 0x4215310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x3215310, [(1, -8)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, -60), (12, 20), (18, 17), (20, 120), (28, -52), (30, -96), (42, -14), (44, 42), (45, 18), (50, -10), (52, 10), (66, 11), (68, -16), (70, 16), (75, -4), (78, -10), (98, 18), (99, -22), (102, 16), (105, -4), (110, -22), (125, 4), (130, -10), (165, 38), (170, 16), (195, 5), (242, -4), (255, -8), (275, -8), (363, -4)] := by
  change add (mul [(1, -8)] (minor tbl 0x3215310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x4314310, [(1, -2)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, -56), (12, 20), (18, 17), (20, 112), (28, -52), (30, -96), (42, -14), (44, 34), (45, 18), (50, -6), (52, 10), (66, 11), (68, -16), (70, 16), (75, -4), (78, -10), (98, 18), (99, -22), (102, 16), (105, -4), (110, -26), (125, 4), (130, -10), (165, 38), (170, 16), (195, 5), (255, -8), (275, -8), (363, -4)] := by
  change add (mul [(1, -2)] (minor tbl 0x4314310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x6214310, [(1, 8)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, -64), (12, 28), (18, 17), (20, 104), (28, -52), (30, -96), (42, -14), (44, 26), (45, 18), (50, 18), (52, 10), (66, 19), (70, 16), (75, -4), (78, -10), (98, 18), (99, -22), (105, -4), (110, -26), (125, -4), (130, -10), (165, 30), (195, 5), (363, -4)] := by
  change add (mul [(1, 8)] (minor tbl 0x6214310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x5214310, [(1, -5)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, -39), (12, 8), (18, 12), (20, 84), (28, -52), (30, -76), (42, -14), (44, 26), (45, 18), (50, 13), (66, 19), (70, 16), (75, -4), (98, 18), (99, -22), (105, -4), (110, -26), (125, -4), (165, 30), (363, -4)] := by
  change add (mul [(1, -5)] (minor tbl 0x5214310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4214310, [(1, -9)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 6), (12, -10), (18, 12), (20, 48), (28, -52), (30, -58), (42, -14), (44, 8), (45, 18), (50, 4), (66, 10), (70, 16), (75, -4), (98, 18), (99, -22), (105, -4), (110, -8), (125, -4), (165, 30), (363, -4)] := by
  change add (mul [(1, -9)] (minor tbl 0x4214310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x3214310, [(1, -4)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 14), (12, -18), (18, 12), (20, 60), (28, -52), (30, -50), (42, -14), (45, 18), (50, -20), (66, 18), (70, 16), (75, -4), (98, 18), (99, -22), (105, -4), (165, 26), (363, -4)] := by
  change add (mul [(1, -4)] (minor tbl 0x3214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x6217210, [(1, 4)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 6), (12, -6), (18, 8), (20, 68), (28, -44), (30, -62), (42, -14), (45, 22), (50, -20), (66, 22), (70, 8), (75, -4), (98, 18), (99, -26), (105, -4), (165, 26), (231, 4), (363, -4)] := by
  change add (mul [(1, 4)] (minor tbl 0x6217210)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x6216210, [(1, -2)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 10), (12, -6), (18, 8), (20, 60), (28, -44), (30, -62), (42, -14), (45, 22), (50, -16), (66, 10), (70, 8), (75, -4), (98, 18), (99, -22), (105, -4), (165, 22), (231, 4)] := by
  change add (mul [(1, -2)] (minor tbl 0x6216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x5216210, [(1, -4)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 2), (12, 2), (18, 8), (20, 68), (28, -36), (30, -70), (42, -18), (45, 22), (50, -16), (66, 6), (75, -4), (98, 18), (99, -18), (165, 22)] := by
  change add (mul [(1, -4)] (minor tbl 0x5216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x3216210, [(1, -22)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 46), (12, -64), (18, 30), (20, -20), (28, -36), (30, -4), (42, -18), (50, 28), (66, -16), (75, -4), (98, 18), (99, 4)] := by
  change add (mul [(1, -22)] (minor tbl 0x3216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, 9)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 28), (12, -28), (18, 12), (20, -20), (30, -4), (50, 28), (66, -16), (75, -4), (99, 4)] := by
  change add (mul [(1, 9)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, -4)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 20), (12, -40), (18, 20), (20, -4), (30, -20), (50, 20)] := by
  change add (mul [(1, -4)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 10)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(20, 36)] := by
  change add (mul [(1, 10)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x581d6a300683402220000, scale := 36,
    factors := [(0, 0), (0, 0), (2, 0)], terms := tail_0 }

theorem all_checked : checked 8 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 36) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 8 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Pair5And0Rank2

#print axioms Pair5And0Rank2.all_checked
#print axioms Pair5And0Rank2.no_realization

namespace Pair5And0Rank3

private abbrev tbl := table 8 7 0x781d6a300683402220000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(8, 2), (12, 3), (18, -2), (20, -4), (30, 4), (50, 2), (66, -4), (75, -1), (99, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x3216210 = [(8, -2), (12, 3), (18, -1), (20, 4), (30, -3), (45, 1), (50, -2), (66, 1), (99, -1), (165, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x5216210 = [(8, 2), (12, -2), (20, -2), (28, -2), (30, 2), (42, 1), (66, 1), (70, 2), (99, -1), (105, -1), (231, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x6216210 = [(8, -2), (20, 4), (50, -2), (66, 6), (99, -2), (165, 2), (363, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x6217210 = [(8, -2), (12, 3), (18, -1), (20, 2), (28, 2), (30, 1), (42, -4), (63, 1), (66, 1), (70, -2), (99, -1), (231, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x3214310 = [(8, -2), (12, 2), (20, -3), (30, -2), (44, 2), (50, 6), (66, -2), (110, -2), (125, -1), (165, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_9 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x6214310 = [(8, -1), (12, 1), (20, -1), (44, -1), (50, 3), (66, 1), (68, 2), (102, -2), (125, -1), (165, -1), (170, -2), (255, 1), (275, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x7214310 = [(8, -2), (12, 4), (18, -2), (28, -3), (30, -4), (45, 1), (50, 2), (52, 2), (70, 4), (78, 1), (130, -2), (175, -1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_13 : minor tbl 0x3215310 = [(8, -2), (12, 4), (18, -2), (20, -3), (30, -4), (45, 1), (50, 2), (70, 4), (175, -1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x6215310 = [(8, 1), (12, -1), (20, -3), (30, 1), (44, -1), (50, 2), (66, 1), (70, 1), (165, -1), (175, -1), (385, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x7215310 = [(8, -2), (12, 2), (28, -3), (30, -2), (52, 2), (68, 2), (70, 4), (78, 1), (98, 2), (102, -2), (170, -2), (182, -2), (245, -1), (255, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x3216310 = [(20, 3), (30, -1), (50, -3), (75, 1), (110, -1), (165, -1), (275, 1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x4216310 = [(8, 1), (20, -1), (30, 1), (44, -3), (66, 1), (68, 2), (102, -2), (110, 3), (165, -2), (170, -2), (255, 1), (363, 1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x6216310 = [(8, 1), (12, -1), (20, -2), (30, 2), (44, -2), (50, 1), (66, 2), (75, -1), (110, 1), (242, 1), (275, 1), (363, -1), (605, -1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x7216310 = [(28, 3), (30, 1), (42, -2), (52, -2), (70, -3), (78, 1), (105, 1), (130, 2), (154, -1), (165, -1), (195, -1), (385, 1), (429, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x4316310 = [(20, 1), (50, 2), (110, 2), (170, -4), (275, -2), (425, 1), (605, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x5217310 = [(12, -2), (18, 2), (20, 3), (28, -3), (30, -2), (42, 4), (63, -1), (68, 2), (102, -2), (170, -2), (255, 1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x6217310 = [(20, -1), (28, 1), (30, 1), (42, -1), (50, 1), (70, -1), (110, 1), (154, -1), (165, -1), (231, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5317310 = [(20, 2), (28, -2), (30, 2), (42, 2), (50, -2), (52, 2), (70, 2), (78, -2), (105, -1), (130, 1), (170, -4), (425, 1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_27 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x5216410 = [(8, 2), (12, -2), (20, -1), (30, 2), (44, 1), (50, -1), (52, -2), (66, -1), (78, 1), (110, -1), (130, 2), (195, -1), (429, 1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x6216410 = [(12, -1), (20, 3), (30, 1), (44, 3), (50, -4), (68, -2), (102, 1), (110, -1), (125, 1), (165, 1), (170, 2), (242, -1), (255, -1), (275, -2), (363, -1), (561, 1), (605, 1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x7216410 = [(8, 2), (12, -3), (18, 1), (30, 4), (42, -1), (45, -1), (50, -2), (66, -1), (70, -1), (99, 1), (154, 1), (175, 1), (385, -1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x7317410 = [(20, -2), (28, 2), (30, 2), (42, 2), (52, 2), (70, 2), (78, -2), (98, -2), (105, -1), (154, -4), (182, 1), (539, 1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x7216510 = [(8, 2), (12, -1), (30, 2), (42, -1), (66, -1), (68, -2), (70, -4), (98, 1), (102, 1), (154, 1), (170, 2), (245, 1), (255, -1), (539, -1), (561, 1)] := by decide +kernel

private def tail_33 : List WeightedMinor := []
private theorem value_33 : sumTerms tbl tail_33 = [] := rfl
private def tail_32 : List WeightedMinor := (0x7216510, [(1, 16)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 32), (12, -16), (30, 32), (42, -16), (66, -16), (68, -32), (70, -64), (98, 16), (102, 16), (154, 16), (170, 32), (245, 16), (255, -16), (539, -16), (561, 16)] := by
  change add (mul [(1, 16)] (minor tbl 0x7216510)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x7317410, [(1, 16)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, 32), (12, -16), (20, -32), (28, 32), (30, 64), (42, 16), (52, 32), (66, -16), (68, -32), (70, -32), (78, -32), (98, -16), (102, 16), (105, -16), (154, -48), (170, 32), (182, 16), (245, 16), (255, -16), (561, 16)] := by
  change add (mul [(1, 16)] (minor tbl 0x7317410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x7216410, [(1, 24)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 80), (12, -88), (18, 24), (20, -32), (28, 32), (30, 160), (42, -8), (45, -24), (50, -48), (52, 32), (66, -40), (68, -32), (70, -56), (78, -32), (98, -16), (99, 24), (102, 16), (105, -16), (154, -24), (170, 32), (175, 24), (182, 16), (245, 16), (255, -16), (385, -24), (561, 16)] := by
  change add (mul [(1, 24)] (minor tbl 0x7216410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x6216410, [(1, -16)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 80), (12, -72), (18, 24), (20, -80), (28, 32), (30, 144), (42, -8), (44, -48), (45, -24), (50, 16), (52, 32), (66, -40), (70, -56), (78, -32), (98, -16), (99, 24), (105, -16), (110, 16), (125, -16), (154, -24), (165, -16), (175, 24), (182, 16), (242, 16), (245, 16), (275, 32), (363, 16), (385, -24), (605, -16)] := by
  change add (mul [(1, -16)] (minor tbl 0x6216410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x5216410, [(1, 12)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 104), (12, -96), (18, 24), (20, -92), (28, 32), (30, 168), (42, -8), (44, -36), (45, -24), (50, 4), (52, 8), (66, -52), (70, -56), (78, -20), (98, -16), (99, 24), (105, -16), (110, 4), (125, -16), (130, 24), (154, -24), (165, -16), (175, 24), (182, 16), (195, -12), (242, 16), (245, 16), (275, 32), (363, 16), (385, -24), (429, 12), (605, -16)] := by
  change add (mul [(1, 12)] (minor tbl 0x5216410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x5315410, [(1, 40)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 104), (12, 24), (18, 24), (20, -92), (28, 32), (30, 168), (42, -8), (44, -156), (45, -24), (50, 4), (52, 88), (66, -52), (70, -56), (78, -100), (98, -16), (99, 24), (105, -16), (110, 4), (125, -16), (130, 64), (154, -24), (165, -16), (175, 24), (182, 16), (195, -12), (242, 16), (245, 16), (275, 32), (363, 16), (385, -24), (429, 12), (605, -16)] := by
  change add (mul [(1, 40)] (minor tbl 0x5315410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x5215410, [(1, -8)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 104), (12, 24), (18, 24), (20, -68), (28, 8), (30, 168), (42, -8), (44, -156), (45, -24), (50, 4), (52, 72), (66, -52), (70, -56), (78, -108), (98, -16), (99, 24), (105, -16), (110, 4), (125, -16), (130, 64), (154, -24), (165, -16), (175, 24), (182, 32), (195, -12), (242, 16), (245, 16), (275, 32), (363, 16), (385, -24), (429, 12), (605, -16)] := by
  change add (mul [(1, -8)] (minor tbl 0x5215410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5317310, [(1, -56)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 104), (12, 24), (18, 24), (20, -180), (28, 120), (30, 56), (42, -120), (44, -156), (45, -24), (50, 116), (52, -40), (66, -52), (70, -168), (78, 4), (98, -16), (99, 24), (105, 40), (110, 4), (125, -16), (130, 8), (154, -24), (165, -16), (170, 224), (175, 24), (182, 32), (195, -12), (242, 16), (245, 16), (275, 32), (363, 16), (385, -24), (425, -56), (429, 12), (605, -16)] := by
  change add (mul [(1, -56)] (minor tbl 0x5317310)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x6217310, [(1, -48)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 104), (12, 24), (18, 24), (20, -132), (28, 72), (30, 8), (42, -72), (44, -156), (45, -24), (50, 68), (52, -40), (66, -52), (70, -120), (78, 4), (98, -16), (99, 24), (105, 40), (110, -44), (125, -16), (130, 8), (154, 24), (165, 32), (170, 224), (175, 24), (182, 32), (195, -12), (231, -48), (242, 16), (245, 16), (275, 32), (363, 16), (385, -24), (425, -56), (429, 12), (605, -16)] := by
  change add (mul [(1, -48)] (minor tbl 0x6217310)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x5217310, [(1, 20)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 104), (12, -16), (18, 64), (20, -72), (28, 12), (30, -32), (42, 8), (44, -156), (45, -24), (50, 68), (52, -40), (63, -20), (66, -52), (68, 40), (70, -120), (78, 4), (98, -16), (99, 24), (102, -40), (105, 40), (110, -44), (125, -16), (130, 8), (154, 24), (165, 32), (170, 184), (175, 24), (182, 32), (195, -12), (231, -48), (242, 16), (245, 16), (255, 20), (275, 32), (363, 16), (385, -24), (425, -56), (429, 12), (605, -16)] := by
  change add (mul [(1, 20)] (minor tbl 0x5217310)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x4316310, [(1, 56)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 104), (12, -16), (18, 64), (20, -16), (28, 12), (30, -32), (42, 8), (44, -156), (45, -24), (50, 180), (52, -40), (63, -20), (66, -52), (68, 40), (70, -120), (78, 4), (98, -16), (99, 24), (102, -40), (105, 40), (110, 68), (125, -16), (130, 8), (154, 24), (165, 32), (170, -40), (175, 24), (182, 32), (195, -12), (231, -48), (242, 16), (245, 16), (255, 20), (275, -80), (363, 16), (385, -24), (429, 12), (605, 40)] := by
  change add (mul [(1, 56)] (minor tbl 0x4316310)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x7216310, [(1, -12)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 104), (12, -16), (18, 64), (20, -16), (28, -24), (30, -44), (42, 32), (44, -156), (45, -24), (50, 180), (52, -16), (63, -20), (66, -52), (68, 40), (70, -84), (78, -8), (98, -16), (99, 24), (102, -40), (105, 28), (110, 68), (125, -16), (130, -16), (154, 36), (165, 44), (170, -40), (175, 24), (182, 32), (231, -48), (242, 16), (245, 16), (255, 20), (275, -80), (363, 16), (385, -36), (605, 40)] := by
  change add (mul [(1, -12)] (minor tbl 0x7216310)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x6216310, [(1, 40)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 144), (12, -56), (18, 64), (20, -96), (28, -24), (30, 36), (42, 32), (44, -236), (45, -24), (50, 220), (52, -16), (63, -20), (66, 28), (68, 40), (70, -84), (75, -40), (78, -8), (98, -16), (99, 24), (102, -40), (105, 28), (110, 108), (125, -16), (130, -16), (154, 36), (165, 44), (170, -40), (175, 24), (182, 32), (231, -48), (242, 56), (245, 16), (255, 20), (275, -40), (363, -24), (385, -36)] := by
  change add (mul [(1, 40)] (minor tbl 0x6216310)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x4216310, [(1, -34)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 110), (12, -56), (18, 64), (20, -62), (28, -24), (30, 2), (42, 32), (44, -134), (45, -24), (50, 220), (52, -16), (63, -20), (66, -6), (68, -28), (70, -84), (75, -40), (78, -8), (98, -16), (99, 24), (102, 28), (105, 28), (110, 6), (125, -16), (130, -16), (154, 36), (165, 112), (170, 28), (175, 24), (182, 32), (231, -48), (242, 56), (245, 16), (255, -14), (275, -40), (363, -58), (385, -36)] := by
  change add (mul [(1, -34)] (minor tbl 0x4216310)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x3216310, [(1, 42)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 110), (12, -56), (18, 64), (20, 64), (28, -24), (30, -40), (42, 32), (44, -134), (45, -24), (50, 94), (52, -16), (63, -20), (66, -6), (68, -28), (70, -84), (75, 2), (78, -8), (98, -16), (99, 24), (102, 28), (105, 28), (110, -36), (125, -16), (130, -16), (154, 36), (165, 70), (170, 28), (175, 24), (182, 32), (231, -48), (242, 56), (245, 16), (255, -14), (275, 2), (363, -58), (385, -36)] := by
  change add (mul [(1, 42)] (minor tbl 0x3216310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x7215310, [(1, 16)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 78), (12, -24), (18, 64), (20, 64), (28, -72), (30, -72), (42, 32), (44, -134), (45, -24), (50, 94), (52, 16), (63, -20), (66, -6), (68, 4), (70, -20), (75, 2), (78, 8), (98, 16), (99, 24), (102, -4), (105, 28), (110, -36), (125, -16), (130, -16), (154, 36), (165, 70), (170, -4), (175, 24), (231, -48), (242, 56), (255, 2), (275, 2), (363, -58), (385, -36)] := by
  change add (mul [(1, 16)] (minor tbl 0x7215310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x6215310, [(1, 36)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 114), (12, -60), (18, 64), (20, -44), (28, -72), (30, -36), (42, 32), (44, -170), (45, -24), (50, 166), (52, 16), (63, -20), (66, 30), (68, 4), (70, 16), (75, 2), (78, 8), (98, 16), (99, 24), (102, -4), (105, 28), (110, -36), (125, -16), (130, -16), (154, 36), (165, 34), (170, -4), (175, -12), (231, -48), (242, 56), (255, 2), (275, 2), (363, -58)] := by
  change add (mul [(1, 36)] (minor tbl 0x6215310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x5215310, [(1, -2)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 124), (12, -68), (18, 62), (20, -48), (28, -76), (30, -32), (42, 36), (44, -170), (45, -24), (50, 166), (52, 16), (63, -20), (66, 30), (68, 4), (70, 14), (75, 2), (78, 8), (98, 16), (99, 24), (102, -4), (105, 28), (110, -36), (125, -16), (130, -16), (154, 36), (165, 34), (170, -4), (175, -12), (231, -48), (242, 56), (255, 2), (275, 2), (363, -58)] := by
  change add (mul [(1, -2)] (minor tbl 0x5215310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4215310, [(1, 18)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 34), (12, -32), (18, 62), (20, -12), (28, -40), (30, -68), (42, 36), (44, -134), (45, -24), (50, 166), (52, 52), (63, -20), (66, 48), (68, 4), (70, 32), (75, 2), (78, -28), (98, 16), (99, 24), (102, -4), (105, 28), (110, -36), (125, -16), (130, -52), (165, 34), (170, -4), (175, -12), (195, 18), (231, -48), (242, 56), (255, 2), (275, 2), (363, -58)] := by
  change add (mul [(1, 18)] (minor tbl 0x4215310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x3215310, [(1, -4)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 42), (12, -48), (18, 70), (28, -40), (30, -52), (42, 36), (44, -134), (45, -28), (50, 158), (52, 52), (63, -20), (66, 48), (68, 4), (70, 16), (75, 2), (78, -28), (98, 16), (99, 24), (102, -4), (105, 28), (110, -36), (125, -16), (130, -52), (165, 34), (170, -4), (175, -8), (195, 18), (231, -48), (242, 56), (255, 2), (275, 2), (363, -58)] := by
  change add (mul [(1, -4)] (minor tbl 0x3215310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4314310, [(1, 28)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, -14), (12, -48), (18, 70), (20, 112), (28, -40), (30, -52), (42, 36), (44, -22), (45, -28), (50, 102), (52, 52), (63, -20), (66, 48), (68, 4), (70, 16), (75, 2), (78, -28), (98, 16), (99, 24), (102, -4), (105, 28), (110, 20), (125, -16), (130, -52), (165, 34), (170, -4), (175, -8), (195, 18), (231, -48), (255, 2), (275, 2), (363, -58)] := by
  change add (mul [(1, 28)] (minor tbl 0x4314310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x7214310, [(1, -8)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 2), (12, -80), (18, 86), (20, 112), (28, -16), (30, -20), (42, 36), (44, -22), (45, -36), (50, 86), (52, 36), (63, -20), (66, 48), (68, 4), (70, -16), (75, 2), (78, -36), (98, 16), (99, 24), (102, -4), (105, 28), (110, 20), (125, -16), (130, -36), (165, 34), (170, -4), (195, 18), (231, -48), (255, 2), (275, 2), (363, -58)] := by
  change add (mul [(1, -8)] (minor tbl 0x7214310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x6214310, [(1, -2)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 4), (12, -82), (18, 86), (20, 114), (28, -16), (30, -20), (42, 36), (44, -20), (45, -36), (50, 80), (52, 36), (63, -20), (66, 46), (70, -16), (75, 2), (78, -36), (98, 16), (99, 24), (105, 28), (110, 20), (125, -14), (130, -36), (165, 36), (195, 18), (231, -48), (363, -58)] := by
  change add (mul [(1, -2)] (minor tbl 0x6214310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x5214310, [(1, -18)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 94), (12, -154), (18, 68), (20, 42), (28, -16), (30, 52), (42, 36), (44, -20), (45, -36), (50, 62), (63, -20), (66, 46), (70, -16), (75, 2), (98, 16), (99, 24), (105, 28), (110, 20), (125, -14), (165, 36), (231, -48), (363, -58)] := by
  change add (mul [(1, -18)] (minor tbl 0x5214310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4214310, [(1, 24)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, -26), (12, -106), (18, 68), (20, 138), (28, -16), (30, 4), (42, 36), (44, 28), (45, -36), (50, 86), (63, -20), (66, 70), (70, -16), (75, 2), (98, 16), (99, 24), (105, 28), (110, -28), (125, -14), (165, 36), (231, -48), (363, -58)] := by
  change add (mul [(1, 24)] (minor tbl 0x4214310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x3214310, [(1, -14)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 2), (12, -134), (18, 68), (20, 180), (28, -16), (30, 32), (42, 36), (45, -36), (50, 2), (63, -20), (66, 98), (70, -16), (75, 2), (98, 16), (99, 24), (105, 28), (165, 22), (231, -48), (363, -58)] := by
  change add (mul [(1, -14)] (minor tbl 0x3214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x6217210, [(1, 20)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, -38), (12, -74), (18, 48), (20, 220), (28, 24), (30, 52), (42, -44), (45, -36), (50, 2), (66, 118), (70, -56), (75, 2), (98, 16), (99, 4), (105, 28), (165, 22), (231, -28), (363, -58)] := by
  change add (mul [(1, 20)] (minor tbl 0x6217210)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x6216210, [(1, -29)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 20), (12, -74), (18, 48), (20, 104), (28, 24), (30, 52), (42, -44), (45, -36), (50, 60), (66, -56), (70, -56), (75, 2), (98, 16), (99, 62), (105, 28), (165, -36), (231, -28)] := by
  change add (mul [(1, -29)] (minor tbl 0x6216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x5216210, [(1, 28)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 76), (12, -130), (18, 48), (20, 48), (28, -32), (30, 108), (42, -16), (45, -36), (50, 60), (66, -28), (75, 2), (98, 16), (99, 34), (165, -36)] := by
  change add (mul [(1, 28)] (minor tbl 0x5216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x3216210, [(1, 36)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 4), (12, -22), (18, 12), (20, 192), (28, -32), (42, -16), (50, -12), (66, 8), (75, 2), (98, 16), (99, -2)] := by
  change add (mul [(1, 36)] (minor tbl 0x3216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, 8)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -12), (12, 10), (18, -4), (20, 192), (50, -12), (66, 8), (75, 2), (99, -2)] := by
  change add (mul [(1, 8)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, 2)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, -8), (12, 16), (18, -8), (20, 184), (30, 8), (50, -8)] := by
  change add (mul [(1, 2)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -4)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(20, 168)] := by
  change add (mul [(1, -4)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x781d6a300683402220000, scale := 168,
    factors := [(0, 0), (0, 0), (2, 0)], terms := tail_0 }

theorem all_checked : checked 8 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 168) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 8 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Pair5And0Rank3

#print axioms Pair5And0Rank3.all_checked
#print axioms Pair5And0Rank3.no_realization

namespace Pair5And0Rank4

private abbrev tbl := table 8 7 0x981d6a300683402220000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(8, 2), (12, 3), (18, -2), (20, -4), (30, 4), (50, 2), (66, -4), (75, -1), (99, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x3216210 = [(8, -2), (12, 3), (18, -1), (20, 4), (30, -3), (45, 1), (50, -2), (66, 1), (99, -1), (165, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x5216210 = [(8, 2), (12, -2), (20, -2), (28, -2), (30, 2), (42, 1), (66, 1), (70, 2), (99, -1), (105, -1), (231, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x6216210 = [(8, -2), (20, 4), (50, -2), (66, 6), (99, -2), (165, 2), (363, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x6217210 = [(8, -2), (12, 3), (18, -1), (20, 2), (28, 2), (30, 1), (66, -3), (70, -2), (231, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x3214310 = [(8, -2), (12, 2), (20, -3), (30, -2), (44, 2), (50, 6), (66, -2), (110, -2), (125, -1), (165, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_9 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x6214310 = [(8, -1), (12, 1), (20, -1), (44, -1), (50, 3), (66, 1), (68, 2), (102, -2), (125, -1), (165, -1), (170, -2), (255, 1), (275, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x7214310 = [(8, -2), (12, 4), (18, -2), (28, -3), (30, -4), (45, 1), (50, 2), (52, 2), (70, 4), (78, 1), (130, -2), (175, -1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_13 : minor tbl 0x3215310 = [(8, -2), (12, 4), (18, -2), (20, -3), (30, -4), (45, 1), (50, 2), (70, 4), (175, -1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x6215310 = [(8, 1), (12, -1), (20, -3), (30, 1), (44, -1), (50, 2), (66, 1), (70, 1), (165, -1), (175, -1), (385, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x7215310 = [(8, -2), (12, 2), (28, -3), (30, -2), (52, 2), (68, 2), (70, 4), (78, 1), (98, 2), (102, -2), (170, -2), (182, -2), (245, -1), (255, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x3216310 = [(20, 3), (30, -1), (50, -3), (75, 1), (110, -1), (165, -1), (275, 1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x4216310 = [(8, 1), (20, -1), (30, 1), (44, -3), (66, 1), (68, 2), (102, -2), (110, 3), (165, -2), (170, -2), (255, 1), (363, 1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x6216310 = [(8, 1), (12, -1), (20, -2), (30, 2), (44, -2), (50, 1), (66, 2), (75, -1), (110, 1), (242, 1), (275, 1), (363, -1), (605, -1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x7216310 = [(28, 1), (30, 1), (44, 2), (52, -2), (66, -2), (70, -1), (78, 1), (110, -2), (130, 2), (154, -1), (195, -1), (385, 1), (429, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x4316310 = [(20, 1), (50, 2), (110, 2), (170, -4), (275, -2), (425, 1), (605, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x4217310 = [(12, 2), (18, -2), (20, 3), (28, -3), (30, -4), (42, 2), (44, -2), (45, 1), (66, 2), (154, 2), (231, -1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x6217310 = [(20, -1), (28, -1), (30, 1), (42, 1), (44, 2), (50, 1), (66, -2), (70, 1), (105, -1), (110, -1), (154, -1), (231, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5317310 = [(20, 2), (28, -2), (30, 2), (42, 2), (50, -2), (52, 2), (70, 2), (78, -2), (105, -1), (130, 1), (170, -4), (425, 1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x6317310 = [(50, 3), (70, 1), (110, -4), (130, 1), (175, -1), (325, -1), (385, 1), (715, 1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_28 : minor tbl 0x7215410 = [(12, 2), (18, 1), (20, -2), (28, 2), (42, -2), (68, -2), (70, -1), (98, 1), (102, -1), (170, 2)] := by decide +kernel
private theorem minor_29 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x7315410 = [(12, 4), (18, -2), (30, 1), (42, 1), (44, -2), (68, -2), (154, -1), (170, -1), (374, 2)] := by decide +kernel
private theorem minor_31 : minor tbl 0x4216410 = [(8, 4), (12, -1), (20, -3), (30, 2), (44, 1), (50, -1), (66, -1), (68, -2), (102, -1), (110, -1), (170, 2)] := by decide +kernel
private theorem minor_32 : minor tbl 0x5216410 = [(8, 2), (12, -2), (20, -1), (30, 2), (44, 1), (50, -1), (52, -2), (66, -1), (78, 1), (110, -1), (130, 2), (195, -1), (429, 1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x6216410 = [(12, -1), (20, 3), (30, 1), (44, 3), (50, -4), (68, -2), (102, 1), (110, -1), (125, 1), (165, 1), (170, 2), (242, -1), (255, -1), (275, -2), (363, -1), (561, 1), (605, 1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x7216410 = [(8, 2), (12, -3), (18, 1), (28, 2), (30, 4), (44, -2), (45, -1), (50, -2), (66, -2), (70, -3), (99, 1), (110, 2), (154, 1), (175, 1), (385, -1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x4316410 = [(8, 1), (50, 2), (68, -2), (110, -2), (170, -1), (242, -1), (374, 2)] := by decide +kernel
private theorem minor_36 : minor tbl 0x5316410 = [(8, -1), (20, -1), (44, 2), (50, 2), (110, -2), (130, 1), (242, -1), (325, -1), (715, 1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x7316410 = [(20, 1), (28, 1), (30, 1), (44, -2), (50, 2), (70, -1), (75, -1), (110, -4), (165, 1), (242, 2), (385, 1), (847, -1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x7317410 = [(20, -2), (28, 2), (30, 2), (42, 2), (52, 2), (70, 2), (78, -2), (98, -2), (105, -1), (154, -4), (182, 1), (539, 1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x6216510 = [(8, -2), (20, 4), (28, 1), (44, 3), (50, -2), (66, 1), (70, -2), (110, 1), (154, -2), (165, 1), (175, 1), (242, -1), (363, -1), (385, -2), (847, 1)] := by decide +kernel
private theorem minor_40 : minor tbl 0x7216510 = [(8, 2), (12, -1), (28, 2), (30, 2), (44, -2), (66, -2), (68, -2), (70, -4), (98, -1), (102, 1), (154, 3), (170, 2), (245, 1), (255, -1), (539, -1), (561, 1)] := by decide +kernel

private def tail_41 : List WeightedMinor := []
private theorem value_41 : sumTerms tbl tail_41 = [] := rfl
private def tail_40 : List WeightedMinor := (0x7216510, [(1, -432)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(8, -864), (12, 432), (28, -864), (30, -864), (44, 864), (66, 864), (68, 864), (70, 1728), (98, 432), (102, -432), (154, -1296), (170, -864), (245, -432), (255, 432), (539, 432), (561, -432)] := by
  change add (mul [(1, -432)] (minor tbl 0x7216510)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x6216510, [(1, 96)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(8, -1056), (12, 432), (20, 384), (28, -768), (30, -864), (44, 1152), (50, -192), (66, 960), (68, 864), (70, 1536), (98, 432), (102, -432), (110, 96), (154, -1488), (165, 96), (170, -864), (175, 96), (242, -96), (245, -432), (255, 432), (363, -96), (385, -192), (539, 432), (561, -432), (847, 96)] := by
  change add (mul [(1, 96)] (minor tbl 0x6216510)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x7317410, [(1, -432)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, -1056), (12, 432), (20, 1248), (28, -1632), (30, -1728), (42, -864), (44, 1152), (50, -192), (52, -864), (66, 960), (68, 864), (70, 672), (78, 864), (98, 1296), (102, -432), (105, 432), (110, 96), (154, 240), (165, 96), (170, -864), (175, 96), (182, -432), (242, -96), (245, -432), (255, 432), (363, -96), (385, -192), (561, -432), (847, 96)] := by
  change add (mul [(1, -432)] (minor tbl 0x7317410)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x7316410, [(1, 96)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, -1056), (12, 432), (20, 1344), (28, -1536), (30, -1632), (42, -864), (44, 960), (52, -864), (66, 960), (68, 864), (70, 576), (75, -96), (78, 864), (98, 1296), (102, -432), (105, 432), (110, -288), (154, 240), (165, 192), (170, -864), (175, 96), (182, -432), (242, 96), (245, -432), (255, 432), (363, -96), (385, -96), (561, -432)] := by
  change add (mul [(1, 96)] (minor tbl 0x7316410)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x5316410, [(1, -6)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, -1050), (12, 432), (20, 1350), (28, -1536), (30, -1632), (42, -864), (44, 948), (50, -12), (52, -864), (66, 960), (68, 864), (70, 576), (75, -96), (78, 864), (98, 1296), (102, -432), (105, 432), (110, -276), (130, -6), (154, 240), (165, 192), (170, -864), (175, 96), (182, -432), (242, 102), (245, -432), (255, 432), (325, 6), (363, -96), (385, -96), (561, -432), (715, -6)] := by
  change add (mul [(1, -6)] (minor tbl 0x5316410)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x4316410, [(1, -96)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, -1146), (12, 432), (20, 1350), (28, -1536), (30, -1632), (42, -864), (44, 948), (50, -204), (52, -864), (66, 960), (68, 1056), (70, 576), (75, -96), (78, 864), (98, 1296), (102, -432), (105, 432), (110, -84), (130, -6), (154, 240), (165, 192), (170, -768), (175, 96), (182, -432), (242, 198), (245, -432), (255, 432), (325, 6), (363, -96), (374, -192), (385, -96), (561, -432), (715, -6)] := by
  change add (mul [(1, -96)] (minor tbl 0x4316410)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x7216410, [(1, 2112)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 3078), (12, -5904), (18, 2112), (20, 1350), (28, 2688), (30, 6816), (42, -864), (44, -3276), (45, -2112), (50, -4428), (52, -864), (66, -3264), (68, 1056), (70, -5760), (75, -96), (78, 864), (98, 1296), (99, 2112), (102, -432), (105, 432), (110, 4140), (130, -6), (154, 2352), (165, 192), (170, -768), (175, 2208), (182, -432), (242, 198), (245, -432), (255, 432), (325, 6), (363, -96), (374, -192), (385, -2208), (561, -432), (715, -6)] := by
  change add (mul [(1, 2112)] (minor tbl 0x7216410)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x6216410, [(1, 432)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 3078), (12, -6336), (18, 2112), (20, 2646), (28, 2688), (30, 7248), (42, -864), (44, -1980), (45, -2112), (50, -6156), (52, -864), (66, -3264), (68, 192), (70, -5760), (75, -96), (78, 864), (98, 1296), (99, 2112), (105, 432), (110, 3708), (125, 432), (130, -6), (154, 2352), (165, 624), (170, 96), (175, 2208), (182, -432), (242, -234), (245, -432), (275, -864), (325, 6), (363, -528), (374, -192), (385, -2208), (605, 432), (715, -6)] := by
  change add (mul [(1, 432)] (minor tbl 0x6216410)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x5216410, [(1, -1134)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 810), (12, -4068), (18, 2112), (20, 3780), (28, 2688), (30, 4980), (42, -864), (44, -3114), (45, -2112), (50, -5022), (52, 1404), (66, -2130), (68, 192), (70, -5760), (75, -96), (78, -270), (98, 1296), (99, 2112), (105, 432), (110, 4842), (125, 432), (130, -2274), (154, 2352), (165, 624), (170, 96), (175, 2208), (182, -432), (195, 1134), (242, -234), (245, -432), (275, -864), (325, 6), (363, -528), (374, -192), (385, -2208), (429, -1134), (605, 432), (715, -6)] := by
  change add (mul [(1, -1134)] (minor tbl 0x5216410)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x4216410, [(1, 372)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, 2298), (12, -4440), (18, 2112), (20, 2664), (28, 2688), (30, 5724), (42, -864), (44, -2742), (45, -2112), (50, -5394), (52, 1404), (66, -2502), (68, -552), (70, -5760), (75, -96), (78, -270), (98, 1296), (99, 2112), (102, -372), (105, 432), (110, 4470), (125, 432), (130, -2274), (154, 2352), (165, 624), (170, 840), (175, 2208), (182, -432), (195, 1134), (242, -234), (245, -432), (275, -864), (325, 6), (363, -528), (374, -192), (385, -2208), (429, -1134), (605, 432), (715, -6)] := by
  change add (mul [(1, 372)] (minor tbl 0x4216410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x7315410, [(1, 96)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 2298), (12, -4056), (18, 1920), (20, 2664), (28, 2688), (30, 5820), (42, -768), (44, -2934), (45, -2112), (50, -5394), (52, 1404), (66, -2502), (68, -744), (70, -5760), (75, -96), (78, -270), (98, 1296), (99, 2112), (102, -372), (105, 432), (110, 4470), (125, 432), (130, -2274), (154, 2256), (165, 624), (170, 744), (175, 2208), (182, -432), (195, 1134), (242, -234), (245, -432), (275, -864), (325, 6), (363, -528), (385, -2208), (429, -1134), (605, 432), (715, -6)] := by
  change add (mul [(1, 96)] (minor tbl 0x7315410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x5315410, [(1, 630)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 2298), (12, -2166), (18, 1920), (20, 2664), (28, 2688), (30, 5820), (42, -768), (44, -4824), (45, -2112), (50, -5394), (52, 2664), (66, -2502), (68, -744), (70, -5760), (75, -96), (78, -1530), (98, 1296), (99, 2112), (102, -372), (105, 432), (110, 4470), (125, 432), (130, -1644), (154, 2256), (165, 624), (170, 744), (175, 2208), (182, -432), (195, 1134), (242, -234), (245, -432), (275, -864), (325, 6), (363, -528), (385, -2208), (429, -1134), (605, 432), (715, -6)] := by
  change add (mul [(1, 630)] (minor tbl 0x5315410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x7215410, [(1, -372)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 2298), (12, -2910), (18, 1548), (20, 3408), (28, 1944), (30, 5820), (42, -24), (44, -4824), (45, -2112), (50, -5394), (52, 2664), (66, -2502), (70, -5388), (75, -96), (78, -1530), (98, 924), (99, 2112), (105, 432), (110, 4470), (125, 432), (130, -1644), (154, 2256), (165, 624), (175, 2208), (182, -432), (195, 1134), (242, -234), (245, -432), (275, -864), (325, 6), (363, -528), (385, -2208), (429, -1134), (605, 432), (715, -6)] := by
  change add (mul [(1, -372)] (minor tbl 0x7215410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x5215410, [(1, 216)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 2298), (12, -2910), (18, 1548), (20, 2760), (28, 2592), (30, 5820), (42, -24), (44, -4824), (45, -2112), (50, -5394), (52, 3096), (66, -2502), (70, -5388), (75, -96), (78, -1314), (98, 924), (99, 2112), (105, 432), (110, 4470), (125, 432), (130, -1644), (154, 2256), (165, 624), (175, 2208), (182, -864), (195, 1134), (242, -234), (245, -432), (275, -864), (325, 6), (363, -528), (385, -2208), (429, -1134), (605, 432), (715, -6)] := by
  change add (mul [(1, 216)] (minor tbl 0x5215410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x6317310, [(1, 6)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 2298), (12, -2910), (18, 1548), (20, 2760), (28, 2592), (30, 5820), (42, -24), (44, -4824), (45, -2112), (50, -5376), (52, 3096), (66, -2502), (70, -5382), (75, -96), (78, -1314), (98, 924), (99, 2112), (105, 432), (110, 4446), (125, 432), (130, -1638), (154, 2256), (165, 624), (175, 2202), (182, -864), (195, 1134), (242, -234), (245, -432), (275, -864), (363, -528), (385, -2202), (429, -1134), (605, 432)] := by
  change add (mul [(1, 6)] (minor tbl 0x6317310)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5317310, [(1, -198)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 2298), (12, -2910), (18, 1548), (20, 2364), (28, 2988), (30, 5424), (42, -420), (44, -4824), (45, -2112), (50, -4980), (52, 2700), (66, -2502), (70, -5778), (75, -96), (78, -918), (98, 924), (99, 2112), (105, 630), (110, 4446), (125, 432), (130, -1836), (154, 2256), (165, 624), (170, 792), (175, 2202), (182, -864), (195, 1134), (242, -234), (245, -432), (275, -864), (363, -528), (385, -2202), (425, -198), (429, -1134), (605, 432)] := by
  change add (mul [(1, -198)] (minor tbl 0x5317310)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x6217310, [(1, 120)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 2298), (12, -2910), (18, 1548), (20, 2244), (28, 2868), (30, 5544), (42, -300), (44, -4584), (45, -2112), (50, -4860), (52, 2700), (66, -2742), (70, -5658), (75, -96), (78, -918), (98, 924), (99, 2112), (105, 510), (110, 4326), (125, 432), (130, -1836), (154, 2136), (165, 624), (170, 792), (175, 2202), (182, -864), (195, 1134), (231, 120), (242, -234), (245, -432), (275, -864), (363, -528), (385, -2202), (425, -198), (429, -1134), (605, 432)] := by
  change add (mul [(1, 120)] (minor tbl 0x6217310)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x4217310, [(1, -1254)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 2298), (12, -5418), (18, 4056), (20, -1518), (28, 6630), (30, 10560), (42, -2808), (44, -2076), (45, -3366), (50, -4860), (52, 2700), (66, -5250), (70, -5658), (75, -96), (78, -918), (98, 924), (99, 2112), (105, 510), (110, 4326), (125, 432), (130, -1836), (154, -372), (165, 624), (170, 792), (175, 2202), (182, -864), (195, 1134), (231, 1374), (242, -234), (245, -432), (275, -864), (363, -528), (385, -2202), (425, -198), (429, -1134), (605, 432)] := by
  change add (mul [(1, -1254)] (minor tbl 0x4217310)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x4316310, [(1, 198)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 2298), (12, -5418), (18, 4056), (20, -1320), (28, 6630), (30, 10560), (42, -2808), (44, -2076), (45, -3366), (50, -4464), (52, 2700), (66, -5250), (70, -5658), (75, -96), (78, -918), (98, 924), (99, 2112), (105, 510), (110, 4722), (125, 432), (130, -1836), (154, -372), (165, 624), (175, 2202), (182, -864), (195, 1134), (231, 1374), (242, -234), (245, -432), (275, -1260), (363, -528), (385, -2202), (429, -1134), (605, 630)] := by
  change add (mul [(1, 198)] (minor tbl 0x4316310)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x7216310, [(1, 1134)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 2298), (12, -5418), (18, 4056), (20, -1320), (28, 7764), (30, 11694), (42, -2808), (44, 192), (45, -3366), (50, -4464), (52, 432), (66, -7518), (70, -6792), (75, -96), (78, 216), (98, 924), (99, 2112), (105, 510), (110, 2454), (125, 432), (130, 432), (154, -1506), (165, 624), (175, 2202), (182, -864), (231, 1374), (242, -234), (245, -432), (275, -1260), (363, -528), (385, -1068), (605, 630)] := by
  change add (mul [(1, 1134)] (minor tbl 0x7216310)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x6216310, [(1, 630)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 2928), (12, -6048), (18, 4056), (20, -2580), (28, 7764), (30, 12954), (42, -2808), (44, -1068), (45, -3366), (50, -3834), (52, 432), (66, -6258), (70, -6792), (75, -726), (78, 216), (98, 924), (99, 2112), (105, 510), (110, 3084), (125, 432), (130, 432), (154, -1506), (165, 624), (175, 2202), (182, -864), (231, 1374), (242, 396), (245, -432), (275, -630), (363, -1158), (385, -1068)] := by
  change add (mul [(1, 630)] (minor tbl 0x6216310)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x4216310, [(1, 1054)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 3982), (12, -6048), (18, 4056), (20, -3634), (28, 7764), (30, 14008), (42, -2808), (44, -4230), (45, -3366), (50, -3834), (52, 432), (66, -5204), (68, 2108), (70, -6792), (75, -726), (78, 216), (98, 924), (99, 2112), (102, -2108), (105, 510), (110, 6246), (125, 432), (130, 432), (154, -1506), (165, -1484), (170, -2108), (175, 2202), (182, -864), (231, 1374), (242, 396), (245, -432), (255, 1054), (275, -630), (363, -104), (385, -1068)] := by
  change add (mul [(1, 1054)] (minor tbl 0x4216310)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x3216310, [(1, 1252)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 3982), (12, -6048), (18, 4056), (20, 122), (28, 7764), (30, 12756), (42, -2808), (44, -4230), (45, -3366), (50, -7590), (52, 432), (66, -5204), (68, 2108), (70, -6792), (75, 526), (78, 216), (98, 924), (99, 2112), (102, -2108), (105, 510), (110, 4994), (125, 432), (130, 432), (154, -1506), (165, -2736), (170, -2108), (175, 2202), (182, -864), (231, 1374), (242, 396), (245, -432), (255, 1054), (275, 622), (363, -104), (385, -1068)] := by
  change add (mul [(1, 1252)] (minor tbl 0x3216310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x7215310, [(1, -432)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 4846), (12, -6912), (18, 4056), (20, 122), (28, 9060), (30, 13620), (42, -2808), (44, -4230), (45, -3366), (50, -7590), (52, -432), (66, -5204), (68, 1244), (70, -8520), (75, 526), (78, -216), (98, 60), (99, 2112), (102, -1244), (105, 510), (110, 4994), (125, 432), (130, 432), (154, -1506), (165, -2736), (170, -1244), (175, 2202), (231, 1374), (242, 396), (255, 622), (275, 622), (363, -104), (385, -1068)] := by
  change add (mul [(1, -432)] (minor tbl 0x7215310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x6215310, [(1, 1068)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 5914), (12, -7980), (18, 4056), (20, -3082), (28, 9060), (30, 14688), (42, -2808), (44, -5298), (45, -3366), (50, -5454), (52, -432), (66, -4136), (68, 1244), (70, -7452), (75, 526), (78, -216), (98, 60), (99, 2112), (102, -1244), (105, 510), (110, 4994), (125, 432), (130, 432), (154, -1506), (165, -3804), (170, -1244), (175, 1134), (231, 1374), (242, 396), (255, 622), (275, 622), (363, -104)] := by
  change add (mul [(1, 1068)] (minor tbl 0x6215310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x5215310, [(1, -1119)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 11509), (12, -12456), (18, 2937), (20, -5320), (28, 6822), (30, 16926), (42, -570), (44, -5298), (45, -3366), (50, -5454), (52, -432), (66, -4136), (68, 1244), (70, -8571), (75, 526), (78, -216), (98, 60), (99, 2112), (102, -1244), (105, 510), (110, 4994), (125, 432), (130, 432), (154, -1506), (165, -3804), (170, -1244), (175, 1134), (231, 1374), (242, 396), (255, 622), (275, 622), (363, -104)] := by
  change add (mul [(1, -1119)] (minor tbl 0x5215310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4215310, [(1, -753)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 15274), (12, -13962), (18, 2937), (20, -6826), (28, 5316), (30, 18432), (42, -570), (44, -6804), (45, -3366), (50, -5454), (52, -1938), (66, -4889), (68, 1244), (70, -9324), (75, 526), (78, 1290), (98, 60), (99, 2112), (102, -1244), (105, 510), (110, 4994), (125, 432), (130, 1938), (165, -3804), (170, -1244), (175, 1134), (195, -753), (231, 1374), (242, 396), (255, 622), (275, 622), (363, -104)] := by
  change add (mul [(1, -753)] (minor tbl 0x4215310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x3215310, [(1, 918)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 13438), (12, -10290), (18, 1101), (20, -9580), (28, 5316), (30, 14760), (42, -570), (44, -6804), (45, -2448), (50, -3618), (52, -1938), (66, -4889), (68, 1244), (70, -5652), (75, 526), (78, 1290), (98, 60), (99, 2112), (102, -1244), (105, 510), (110, 4994), (125, 432), (130, 1938), (165, -3804), (170, -1244), (175, 216), (195, -753), (231, 1374), (242, 396), (255, 622), (275, 622), (363, -104)] := by
  change add (mul [(1, 918)] (minor tbl 0x3215310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4314310, [(1, 198)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 13042), (12, -10290), (18, 1101), (20, -8788), (28, 5316), (30, 14760), (42, -570), (44, -6012), (45, -2448), (50, -4014), (52, -1938), (66, -4889), (68, 1244), (70, -5652), (75, 526), (78, 1290), (98, 60), (99, 2112), (102, -1244), (105, 510), (110, 5390), (125, 432), (130, 1938), (165, -3804), (170, -1244), (175, 216), (195, -753), (231, 1374), (255, 622), (275, 622), (363, -104)] := by
  change add (mul [(1, 198)] (minor tbl 0x4314310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x7214310, [(1, 216)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 12610), (12, -9426), (18, 669), (20, -8788), (28, 4668), (30, 13896), (42, -570), (44, -6012), (45, -2232), (50, -3582), (52, -1506), (66, -4889), (68, 1244), (70, -4788), (75, 526), (78, 1506), (98, 60), (99, 2112), (102, -1244), (105, 510), (110, 5390), (125, 432), (130, 1506), (165, -3804), (170, -1244), (195, -753), (231, 1374), (255, 622), (275, 622), (363, -104)] := by
  change add (mul [(1, 216)] (minor tbl 0x7214310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x6214310, [(1, -622)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 13232), (12, -10048), (18, 669), (20, -8166), (28, 4668), (30, 13896), (42, -570), (44, -5390), (45, -2232), (50, -5448), (52, -1506), (66, -5511), (70, -4788), (75, 526), (78, 1506), (98, 60), (99, 2112), (105, 510), (110, 5390), (125, 1054), (130, 1506), (165, -3182), (195, -753), (231, 1374), (363, -104)] := by
  change add (mul [(1, -622)] (minor tbl 0x6214310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x5214310, [(1, 753)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 9467), (12, -7036), (18, 1422), (20, -5154), (28, 4668), (30, 10884), (42, -570), (44, -5390), (45, -2232), (50, -4695), (66, -5511), (70, -4788), (75, 526), (98, 60), (99, 2112), (105, 510), (110, 5390), (125, 1054), (165, -3182), (231, 1374), (363, -104)] := by
  change add (mul [(1, 753)] (minor tbl 0x5214310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4214310, [(1, 1641)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 1262), (12, -3754), (18, 1422), (20, 1410), (28, 4668), (30, 7602), (42, -570), (44, -2108), (45, -2232), (50, -3054), (66, -3870), (70, -4788), (75, 526), (98, 60), (99, 2112), (105, 510), (110, 2108), (125, 1054), (165, -3182), (231, 1374), (363, -104)] := by
  change add (mul [(1, 1641)] (minor tbl 0x4214310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x3214310, [(1, 1054)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, -846), (12, -1646), (18, 1422), (20, -1752), (28, 4668), (30, 5494), (42, -570), (45, -2232), (50, 3270), (66, -5978), (70, -4788), (75, 526), (98, 60), (99, 2112), (105, 510), (165, -2128), (231, 1374), (363, -104)] := by
  change add (mul [(1, 1054)] (minor tbl 0x3214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x6217210, [(1, -1884)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 2922), (12, -7298), (18, 3306), (20, -5520), (28, 900), (30, 3610), (42, -570), (45, -2232), (50, 3270), (66, -326), (70, -1020), (75, 526), (98, 60), (99, 2112), (105, 510), (165, -2128), (231, -510), (363, -104)] := by
  change add (mul [(1, -1884)] (minor tbl 0x6217210)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x6216210, [(1, -52)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 3026), (12, -7298), (18, 3306), (20, -5728), (28, 900), (30, 3610), (42, -570), (45, -2232), (50, 3374), (66, -638), (70, -1020), (75, 526), (98, 60), (99, 2216), (105, 510), (165, -2232), (231, -510)] := by
  change add (mul [(1, -52)] (minor tbl 0x6216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x5216210, [(1, 510)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 4046), (12, -8318), (18, 3306), (20, -6748), (28, -120), (30, 4630), (42, -60), (45, -2232), (50, 3374), (66, -128), (75, 526), (98, 60), (99, 1706), (165, -2232)] := by
  change add (mul [(1, 510)] (minor tbl 0x5216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x3216210, [(1, 2232)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, -418), (12, -1622), (18, 1074), (20, 2180), (28, -120), (30, -2066), (42, -60), (50, -1090), (66, 2104), (75, 526), (98, 60), (99, -526)] := by
  change add (mul [(1, 2232)] (minor tbl 0x3216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, 30)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -478), (12, -1502), (18, 1014), (20, 2180), (30, -2066), (50, -1090), (66, 2104), (75, 526), (99, -526)] := by
  change add (mul [(1, 30)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, 526)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 574), (12, 76), (18, -38), (20, 76), (30, 38), (50, -38)] := by
  change add (mul [(1, 526)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -19)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 612)] := by
  change add (mul [(1, -19)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x981d6a300683402220000, scale := 612,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 8 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 612) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 8 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Pair5And0Rank4

#print axioms Pair5And0Rank4.all_checked
#print axioms Pair5And0Rank4.no_realization

namespace Pair5And0Rank5

private abbrev tbl := table 8 7 0xb81d6a300683402220000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(8, 2), (12, 3), (18, -2), (20, -4), (30, 4), (50, 2), (66, -4), (75, -1), (99, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x3216210 = [(8, -2), (12, 3), (18, -1), (20, 4), (30, -3), (45, 1), (50, -2), (66, 1), (99, -1), (165, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x5216210 = [(8, 2), (12, -2), (20, -2), (28, -2), (30, 2), (42, 1), (66, 1), (70, 2), (99, -1), (105, -1), (231, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x6216210 = [(8, -2), (20, 4), (50, -2), (66, 6), (99, -2), (165, 2), (363, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x6217210 = [(8, -2), (12, 3), (18, -1), (20, 2), (28, 2), (30, 1), (66, 1), (70, -2), (78, -4), (99, -1), (117, 1), (231, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_8 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x7214310 = [(8, -2), (12, 4), (18, -2), (28, -3), (30, -4), (45, 1), (50, 2), (52, 2), (70, 4), (78, 1), (130, -2), (175, -1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_11 : minor tbl 0x3215310 = [(8, -2), (12, 4), (18, -2), (20, -3), (30, -4), (45, 1), (50, 2), (70, 4), (175, -1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x6215310 = [(8, 1), (12, -1), (20, -3), (30, 1), (44, -1), (50, 2), (66, 1), (70, 1), (165, -1), (175, -1), (385, 1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x3216310 = [(20, 3), (30, -1), (50, -3), (75, 1), (110, -1), (165, -1), (275, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x6216310 = [(8, 1), (12, -1), (20, -2), (30, 2), (44, -2), (50, 1), (66, 2), (75, -1), (110, 1), (242, 1), (275, 1), (363, -1), (605, -1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x7216310 = [(28, 1), (30, 1), (70, -1), (78, -1), (154, -1), (165, -1), (385, 1), (429, 1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x4316310 = [(20, 1), (50, 2), (110, 2), (170, -4), (275, -2), (425, 1), (605, 1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x4217310 = [(12, 2), (18, -2), (20, 3), (28, -3), (30, -4), (42, 2), (44, -2), (45, 1), (66, 2), (154, 2), (231, -1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x6217310 = [(20, -1), (28, -1), (30, 1), (42, 1), (50, 1), (52, 2), (70, 1), (78, -2), (105, -1), (110, 1), (130, -2), (154, -1), (165, -1), (195, 1), (231, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x4317310 = [(20, 2), (28, -2), (30, -4), (50, -2), (52, 2), (70, 2), (75, 1), (110, 2), (130, 1), (154, 2), (286, -2), (385, -1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x5317310 = [(20, 2), (28, -2), (30, 2), (42, 2), (50, -2), (52, 2), (70, 2), (78, -2), (105, -1), (130, 1), (170, -4), (425, 1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x6317310 = [(50, 3), (70, 1), (130, -3), (175, -1), (275, -1), (385, 1), (715, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x7315410 = [(12, 4), (18, -2), (30, 1), (42, 1), (44, -2), (68, -2), (154, -1), (170, -1), (374, 2)] := by decide +kernel
private theorem minor_27 : minor tbl 0x5216410 = [(8, 2), (12, -2), (20, -1), (30, 2), (44, 1), (50, -1), (52, -2), (66, -1), (78, 1), (110, -1), (130, 2), (195, -1), (429, 1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x7216410 = [(8, 2), (12, -3), (18, 1), (28, 2), (30, 4), (45, -1), (50, -2), (52, -2), (66, -1), (70, -3), (78, -1), (99, 1), (130, 2), (154, 1), (175, 1), (385, -1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x4316410 = [(8, 1), (50, 2), (68, -2), (110, -2), (170, -1), (242, -1), (374, 2)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5316410 = [(8, -1), (20, -1), (44, 2), (50, 2), (110, -2), (130, 1), (242, -1), (325, -1), (715, 1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x7316410 = [(20, 1), (28, 1), (30, 1), (50, 2), (52, -2), (70, -1), (75, -1), (110, -3), (130, -1), (165, 1), (286, 2), (385, 1), (847, -1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x6216510 = [(8, -2), (20, 4), (28, 1), (44, 3), (50, -2), (66, 1), (70, -2), (110, 1), (154, -2), (165, 1), (175, 1), (242, -1), (363, -1), (385, -2), (847, 1)] := by decide +kernel

private def tail_33 : List WeightedMinor := []
private theorem value_33 : sumTerms tbl tail_33 = [] := rfl
private def tail_32 : List WeightedMinor := (0x6216510, [(1, -2)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 4), (20, -8), (28, -2), (44, -6), (50, 4), (66, -2), (70, 4), (110, -2), (154, 4), (165, -2), (175, -2), (242, 2), (363, 2), (385, 4), (847, -2)] := by
  change add (mul [(1, -2)] (minor tbl 0x6216510)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x7316410, [(1, -2)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, 4), (20, -10), (28, -4), (30, -2), (44, -6), (52, 4), (66, -2), (70, 6), (75, 2), (110, 4), (130, 2), (154, 4), (165, -4), (175, -2), (242, 2), (286, -4), (363, 2), (385, 2)] := by
  change add (mul [(1, -2)] (minor tbl 0x7316410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5316410, [(1, -2)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 6), (20, -8), (28, -4), (30, -2), (44, -10), (50, -4), (52, 4), (66, -2), (70, 6), (75, 2), (110, 8), (154, 4), (165, -4), (175, -2), (242, 4), (286, -4), (325, 2), (363, 2), (385, 2), (715, -2)] := by
  change add (mul [(1, -2)] (minor tbl 0x5316410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x4316410, [(1, 2)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 8), (20, -8), (28, -4), (30, -2), (44, -10), (52, 4), (66, -2), (68, -4), (70, 6), (75, 2), (110, 4), (154, 4), (165, -4), (170, -2), (175, -2), (242, 2), (286, -4), (325, 2), (363, 2), (374, 4), (385, 2), (715, -2)] := by
  change add (mul [(1, 2)] (minor tbl 0x4316410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x7216410, [(1, 6)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 20), (12, -18), (18, 6), (20, -8), (28, 8), (30, 22), (44, -10), (45, -6), (50, -12), (52, -8), (66, -8), (68, -4), (70, -12), (75, 2), (78, -6), (99, 6), (110, 4), (130, 12), (154, 10), (165, -4), (170, -2), (175, 4), (242, 2), (286, -4), (325, 2), (363, 2), (374, 4), (385, -4), (715, -2)] := by
  change add (mul [(1, 6)] (minor tbl 0x7216410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x5216410, [(1, 1)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 22), (12, -20), (18, 6), (20, -9), (28, 8), (30, 24), (44, -9), (45, -6), (50, -13), (52, -10), (66, -9), (68, -4), (70, -12), (75, 2), (78, -5), (99, 6), (110, 3), (130, 14), (154, 10), (165, -4), (170, -2), (175, 4), (195, -1), (242, 2), (286, -4), (325, 2), (363, 2), (374, 4), (385, -4), (429, 1), (715, -2)] := by
  change add (mul [(1, 1)] (minor tbl 0x5216410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x7315410, [(1, -2)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 22), (12, -28), (18, 10), (20, -9), (28, 8), (30, 22), (42, -2), (44, -5), (45, -6), (50, -13), (52, -10), (66, -9), (70, -12), (75, 2), (78, -5), (99, 6), (110, 3), (130, 14), (154, 12), (165, -4), (175, 4), (195, -1), (242, 2), (286, -4), (325, 2), (363, 2), (385, -4), (429, 1), (715, -2)] := by
  change add (mul [(1, -2)] (minor tbl 0x7315410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5315410, [(1, 6)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 22), (12, -10), (18, 10), (20, -9), (28, 8), (30, 22), (42, -2), (44, -23), (45, -6), (50, -13), (52, 2), (66, -9), (70, -12), (75, 2), (78, -17), (99, 6), (110, 3), (130, 20), (154, 12), (165, -4), (175, 4), (195, -1), (242, 2), (286, -4), (325, 2), (363, 2), (385, -4), (429, 1), (715, -2)] := by
  change add (mul [(1, 6)] (minor tbl 0x5315410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x6317310, [(1, 2)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 22), (12, -10), (18, 10), (20, -9), (28, 8), (30, 22), (42, -2), (44, -23), (45, -6), (50, -7), (52, 2), (66, -9), (70, -10), (75, 2), (78, -17), (99, 6), (110, 3), (130, 14), (154, 12), (165, -4), (175, 2), (195, -1), (242, 2), (275, -2), (286, -4), (325, 2), (363, 2), (385, -2), (429, 1)] := by
  change add (mul [(1, 2)] (minor tbl 0x6317310)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x5317310, [(1, -6)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 22), (12, -10), (18, 10), (20, -21), (28, 20), (30, 10), (42, -14), (44, -23), (45, -6), (50, 5), (52, -10), (66, -9), (70, -22), (75, 2), (78, -5), (99, 6), (105, 6), (110, 3), (130, 8), (154, 12), (165, -4), (170, 24), (175, 2), (195, -1), (242, 2), (275, -2), (286, -4), (325, 2), (363, 2), (385, -2), (425, -6), (429, 1)] := by
  change add (mul [(1, -6)] (minor tbl 0x5317310)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x4317310, [(1, -2)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 22), (12, -10), (18, 10), (20, -25), (28, 24), (30, 18), (42, -14), (44, -23), (45, -6), (50, 9), (52, -14), (66, -9), (70, -26), (78, -5), (99, 6), (105, 6), (110, -1), (130, 6), (154, 8), (165, -4), (170, 24), (175, 2), (195, -1), (242, 2), (275, -2), (325, 2), (363, 2), (425, -6), (429, 1)] := by
  change add (mul [(1, -2)] (minor tbl 0x4317310)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x6217310, [(1, -7)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 22), (12, -10), (18, 10), (20, -18), (28, 31), (30, 11), (42, -21), (44, -23), (45, -6), (50, 2), (52, -28), (66, -9), (70, -33), (78, 9), (99, 6), (105, 13), (110, -8), (130, 20), (154, 15), (165, 3), (170, 24), (175, 2), (195, -8), (231, -7), (242, 2), (275, -2), (325, 2), (363, 2), (425, -6), (429, 1)] := by
  change add (mul [(1, -7)] (minor tbl 0x6217310)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x4217310, [(1, -4)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 22), (12, -18), (18, 18), (20, -30), (28, 43), (30, 27), (42, -29), (44, -15), (45, -10), (50, 2), (52, -28), (66, -17), (70, -33), (78, 9), (99, 6), (105, 13), (110, -8), (130, 20), (154, 7), (165, 3), (170, 24), (175, 2), (195, -8), (231, -3), (242, 2), (275, -2), (325, 2), (363, 2), (425, -6), (429, 1)] := by
  change add (mul [(1, -4)] (minor tbl 0x4217310)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x4316310, [(1, 6)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 22), (12, -18), (18, 18), (20, -24), (28, 43), (30, 27), (42, -29), (44, -15), (45, -10), (50, 14), (52, -28), (66, -17), (70, -33), (78, 9), (99, 6), (105, 13), (110, 4), (130, 20), (154, 7), (165, 3), (175, 2), (195, -8), (231, -3), (242, 2), (275, -14), (325, 2), (363, 2), (429, 1), (605, 6)] := by
  change add (mul [(1, 6)] (minor tbl 0x4316310)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x7216310, [(1, -1)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 22), (12, -18), (18, 18), (20, -24), (28, 42), (30, 26), (42, -29), (44, -15), (45, -10), (50, 14), (52, -28), (66, -17), (70, -32), (78, 10), (99, 6), (105, 13), (110, 4), (130, 20), (154, 8), (165, 4), (175, 2), (195, -8), (231, -3), (242, 2), (275, -14), (325, 2), (363, 2), (385, -1), (605, 6)] := by
  change add (mul [(1, -1)] (minor tbl 0x7216310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x6216310, [(1, 6)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 28), (12, -24), (18, 18), (20, -36), (28, 42), (30, 38), (42, -29), (44, -27), (45, -10), (50, 20), (52, -28), (66, -5), (70, -32), (75, -6), (78, 10), (99, 6), (105, 13), (110, 10), (130, 20), (154, 8), (165, 4), (175, 2), (195, -8), (231, -3), (242, 8), (275, -8), (325, 2), (363, -4), (385, -1)] := by
  change add (mul [(1, 6)] (minor tbl 0x6216310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x3216310, [(1, 8)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 28), (12, -24), (18, 18), (20, -12), (28, 42), (30, 30), (42, -29), (44, -27), (45, -10), (50, -4), (52, -28), (66, -5), (70, -32), (75, 2), (78, 10), (99, 6), (105, 13), (110, 2), (130, 20), (154, 8), (165, -4), (175, 2), (195, -8), (231, -3), (242, 8), (325, 2), (363, -4), (385, -1)] := by
  change add (mul [(1, 8)] (minor tbl 0x3216310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x4315310, [(1, -2)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 32), (12, -28), (18, 18), (20, -20), (28, 42), (30, 28), (42, -29), (44, -31), (45, -10), (52, -28), (66, -1), (70, -32), (75, 2), (78, 10), (99, 6), (105, 13), (130, 28), (154, 8), (165, -4), (175, 2), (195, -8), (231, -3), (242, 8), (363, -4), (385, -1)] := by
  change add (mul [(1, -2)] (minor tbl 0x4315310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x6215310, [(1, 1)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 33), (12, -29), (18, 18), (20, -23), (28, 42), (30, 29), (42, -29), (44, -32), (45, -10), (50, 2), (52, -28), (70, -31), (75, 2), (78, 10), (99, 6), (105, 13), (130, 28), (154, 8), (165, -5), (175, 1), (195, -8), (231, -3), (242, 8), (363, -4)] := by
  change add (mul [(1, 1)] (minor tbl 0x6215310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x5215310, [(1, -3)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 48), (12, -41), (18, 15), (20, -29), (28, 36), (30, 35), (42, -23), (44, -32), (45, -10), (50, 2), (52, -28), (70, -34), (75, 2), (78, 10), (99, 6), (105, 13), (130, 28), (154, 8), (165, -5), (175, 1), (195, -8), (231, -3), (242, 8), (363, -4)] := by
  change add (mul [(1, -3)] (minor tbl 0x5215310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4215310, [(1, 4)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 28), (12, -33), (18, 15), (20, -21), (28, 44), (30, 27), (42, -23), (44, -24), (45, -10), (50, 2), (52, -20), (66, 4), (70, -30), (75, 2), (78, 2), (99, 6), (105, 13), (130, 20), (165, -5), (175, 1), (195, -4), (231, -3), (242, 8), (363, -4)] := by
  change add (mul [(1, 4)] (minor tbl 0x4215310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x3215310, [(1, -5)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 38), (12, -53), (18, 25), (20, -6), (28, 44), (30, 47), (42, -23), (44, -24), (45, -15), (50, -8), (52, -20), (66, 4), (70, -50), (75, 2), (78, 2), (99, 6), (105, 13), (130, 20), (165, -5), (175, 6), (195, -4), (231, -3), (242, 8), (363, -4)] := by
  change add (mul [(1, -5)] (minor tbl 0x3215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4314310, [(1, 4)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 30), (12, -53), (18, 25), (20, 10), (28, 44), (30, 47), (42, -23), (44, -8), (45, -15), (50, -16), (52, -20), (66, 4), (70, -50), (75, 2), (78, 2), (99, 6), (105, 13), (110, 8), (130, 20), (165, -5), (175, 6), (195, -4), (231, -3), (363, -4)] := by
  change add (mul [(1, 4)] (minor tbl 0x4314310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x7214310, [(1, 6)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 18), (12, -29), (18, 13), (20, 10), (28, 26), (30, 23), (42, -23), (44, -8), (45, -9), (50, -4), (52, -8), (66, 4), (70, -26), (75, 2), (78, 8), (99, 6), (105, 13), (110, 8), (130, 8), (165, -5), (195, -4), (231, -3), (363, -4)] := by
  change add (mul [(1, 6)] (minor tbl 0x7214310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x5214310, [(1, 4)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, -2), (12, -13), (18, 17), (20, 26), (28, 26), (30, 7), (42, -23), (44, -8), (45, -9), (66, 4), (70, -26), (75, 2), (99, 6), (105, 13), (110, 8), (165, -5), (231, -3), (363, -4)] := by
  change add (mul [(1, 4)] (minor tbl 0x5214310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x4214310, [(1, 4)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, -22), (12, -5), (18, 17), (20, 42), (28, 26), (30, -1), (42, -23), (45, -9), (50, 4), (66, 8), (70, -26), (75, 2), (99, 6), (105, 13), (165, -5), (231, -3), (363, -4)] := by
  change add (mul [(1, 4)] (minor tbl 0x4214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x6217210, [(1, -10)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, -2), (12, -35), (18, 27), (20, 22), (28, 6), (30, -11), (42, -23), (45, -9), (50, 4), (66, -2), (70, -6), (75, 2), (78, 40), (99, 16), (105, 13), (117, -10), (165, -5), (231, -13), (363, -4)] := by
  change add (mul [(1, -10)] (minor tbl 0x6217210)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x6216210, [(1, -2)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 2), (12, -35), (18, 27), (20, 14), (28, 6), (30, -11), (42, -23), (45, -9), (50, 8), (66, -14), (70, -6), (75, 2), (78, 40), (99, 20), (105, 13), (117, -10), (165, -9), (231, -13)] := by
  change add (mul [(1, -2)] (minor tbl 0x6216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x5216210, [(1, 13)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 28), (12, -61), (18, 27), (20, -12), (28, -20), (30, 15), (42, -10), (45, -9), (50, 8), (66, -1), (70, 20), (75, 2), (78, 40), (99, 7), (117, -10), (165, -9)] := by
  change add (mul [(1, 13)] (minor tbl 0x5216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x3216210, [(1, 9)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 10), (12, -34), (18, 18), (20, 24), (28, -20), (30, -12), (42, -10), (50, -10), (66, 8), (70, 20), (75, 2), (78, 40), (99, -2), (117, -10)] := by
  change add (mul [(1, 9)] (minor tbl 0x3216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x4215210, [(1, 10)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -10), (12, 6), (18, -2), (20, 44), (30, -2), (50, -10), (66, 8), (75, 2), (99, -2)] := by
  change add (mul [(1, 10)] (minor tbl 0x4215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, 2)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, -6), (12, 12), (18, -6), (20, 36), (30, 6), (50, -6)] := by
  change add (mul [(1, 2)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -3)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(20, 24)] := by
  change add (mul [(1, -3)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0xb81d6a300683402220000, scale := 24,
    factors := [(0, 0), (0, 0), (2, 0)], terms := tail_0 }

theorem all_checked : checked 8 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 24) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 8 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Pair5And0Rank5

#print axioms Pair5And0Rank5.all_checked
#print axioms Pair5And0Rank5.no_realization

namespace Pair5And0Rank6

private abbrev tbl := table 8 7 0xd81d6a300683402220000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(8, 2), (12, 3), (18, -2), (20, -4), (30, 4), (50, 2), (66, -4), (75, -1), (99, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x3216210 = [(8, -2), (12, 3), (18, -1), (20, 4), (30, -3), (45, 1), (50, -2), (66, 1), (99, -1), (165, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x4216210 = [(8, 2), (12, 2), (18, -1), (20, -4), (30, 3), (50, 2), (66, 1), (75, -1), (99, -1), (102, -4), (153, 1), (165, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x5216210 = [(8, 2), (12, -2), (20, -2), (28, -2), (30, 2), (42, 1), (66, 1), (70, 2), (99, -1), (105, -1), (231, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x6216210 = [(8, -2), (20, 4), (50, -2), (66, 6), (99, -2), (165, 2), (363, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x6217210 = [(8, -2), (12, 3), (18, -1), (20, 2), (28, 2), (30, 1), (66, 1), (70, -2), (99, -1), (102, -4), (153, 1), (231, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x3214310 = [(8, -2), (12, 2), (20, -3), (30, -2), (44, 2), (50, 6), (66, -2), (110, -2), (125, -1), (165, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_10 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x6214310 = [(8, -1), (12, 1), (20, -1), (44, -1), (50, 3), (66, 1), (68, 2), (102, -2), (125, -1), (165, -1), (170, -2), (255, 1), (275, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x7214310 = [(8, -2), (12, 4), (18, -2), (28, -3), (30, -4), (45, 1), (50, 2), (52, 2), (70, 4), (78, 1), (130, -2), (175, -1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_14 : minor tbl 0x3215310 = [(8, -2), (12, 4), (18, -2), (20, -3), (30, -4), (45, 1), (50, 2), (70, 4), (175, -1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x6215310 = [(8, 1), (12, -1), (20, -3), (30, 1), (44, -1), (50, 2), (66, 1), (70, 1), (165, -1), (175, -1), (385, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x3216310 = [(20, 3), (30, -1), (50, -3), (75, 1), (110, -1), (165, -1), (275, 1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x4216310 = [(8, 1), (20, -1), (30, 1), (44, -3), (66, 1), (68, 2), (102, -2), (110, 3), (165, -2), (170, -2), (255, 1), (363, 1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x6216310 = [(8, 1), (12, -1), (20, -2), (30, 2), (44, -2), (50, 1), (66, 2), (75, -1), (110, 1), (242, 1), (275, 1), (363, -1), (605, -1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x7216310 = [(28, 1), (30, 1), (52, -2), (68, 2), (70, -1), (78, 1), (102, -2), (130, 2), (154, -1), (165, -1), (170, -2), (195, -1), (255, 1), (385, 1), (429, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x4316310 = [(20, 1), (50, 2), (110, 2), (170, -4), (275, -2), (425, 1), (605, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x4217310 = [(12, 2), (18, -2), (20, 3), (28, -3), (30, -4), (42, 2), (44, -2), (45, 1), (66, 2), (154, 2), (231, -1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x6217310 = [(20, -1), (28, -1), (30, 1), (42, 1), (50, 1), (68, 2), (70, 1), (102, -2), (105, -1), (110, 1), (154, -1), (165, -1), (170, -2), (231, 1), (255, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5317310 = [(20, 2), (28, -2), (30, 2), (42, 2), (50, -2), (52, 2), (70, 2), (78, -2), (105, -1), (130, 1), (170, -4), (425, 1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x6317310 = [(50, 3), (70, 1), (130, 1), (170, -4), (175, -1), (275, -1), (325, -1), (385, 1), (425, 1), (715, 1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_28 : minor tbl 0x6215410 = [(8, -2), (12, -1), (20, 1), (28, 1), (50, -1), (68, 2), (70, 1), (102, 1), (110, -1), (154, 1), (238, -2)] := by decide +kernel
private theorem minor_29 : minor tbl 0x7215410 = [(12, 2), (18, 1), (20, -2), (28, 2), (42, -2), (68, -2), (70, -1), (98, 1), (102, -1), (170, 2)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x6315410 = [(8, -2), (12, 1), (20, -1), (30, 1), (44, 1), (66, 1), (68, 2), (102, -2), (110, -1), (170, 1), (242, -1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x4216410 = [(8, 4), (12, -1), (20, -3), (30, 2), (44, 1), (50, -1), (66, -1), (68, -2), (102, -1), (110, -1), (170, 2)] := by decide +kernel
private theorem minor_33 : minor tbl 0x5216410 = [(8, 2), (12, -2), (20, -1), (30, 2), (44, 1), (50, -1), (52, -2), (66, -1), (78, 1), (110, -1), (130, 2), (195, -1), (429, 1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x7216410 = [(8, 2), (12, -3), (18, 1), (28, 2), (30, 4), (45, -1), (50, -2), (66, -1), (68, -2), (70, -3), (99, 1), (102, -1), (154, 1), (170, 2), (175, 1), (385, -1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x4316410 = [(8, 1), (50, 2), (68, -2), (110, -2), (170, -1), (242, -1), (374, 2)] := by decide +kernel
private theorem minor_36 : minor tbl 0x5316410 = [(8, -1), (20, -1), (44, 2), (50, 2), (110, -2), (130, 1), (242, -1), (325, -1), (715, 1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x7316410 = [(20, 1), (28, 1), (30, 1), (50, 2), (68, -2), (70, -1), (75, -1), (110, -3), (165, 1), (170, -1), (374, 2), (385, 1), (847, -1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x5417410 = [(12, 3), (52, 2), (68, -3), (78, -2), (182, 1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x6417410 = [(8, -1), (12, 1), (20, 2), (28, 1), (30, 1), (44, -1), (66, 1), (68, -1), (70, -2), (102, -2), (154, 1), (238, 1)] := by decide +kernel
private theorem minor_40 : minor tbl 0x6216510 = [(8, -2), (20, 4), (28, 1), (44, 3), (50, -2), (66, 1), (70, -2), (110, 1), (154, -2), (165, 1), (175, 1), (242, -1), (363, -1), (385, -2), (847, 1)] := by decide +kernel

private def tail_41 : List WeightedMinor := []
private theorem value_41 : sumTerms tbl tail_41 = [] := rfl
private def tail_40 : List WeightedMinor := (0x6216510, [(1, -120)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(8, 240), (20, -480), (28, -120), (44, -360), (50, 240), (66, -120), (70, 240), (110, -120), (154, 240), (165, -120), (175, -120), (242, 120), (363, 120), (385, 240), (847, -120)] := by
  change add (mul [(1, -120)] (minor tbl 0x6216510)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x6417410, [(1, 72)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(8, 168), (12, 72), (20, -336), (28, -48), (30, 72), (44, -432), (50, 240), (66, -48), (68, -72), (70, 96), (102, -144), (110, -120), (154, 312), (165, -120), (175, -120), (238, 72), (242, 120), (363, 120), (385, 240), (847, -120)] := by
  change add (mul [(1, 72)] (minor tbl 0x6417410)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x5417410, [(1, -72)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, 168), (12, -144), (20, -336), (28, -48), (30, 72), (44, -432), (50, 240), (52, -144), (66, -48), (68, 144), (70, 96), (78, 144), (102, -144), (110, -120), (154, 312), (165, -120), (175, -120), (182, -72), (238, 72), (242, 120), (363, 120), (385, 240), (847, -120)] := by
  change add (mul [(1, -72)] (minor tbl 0x5417410)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x7316410, [(1, -120)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, 168), (12, -144), (20, -456), (28, -168), (30, -48), (44, -432), (52, -144), (66, -48), (68, 384), (70, 216), (75, 120), (78, 144), (102, -144), (110, 240), (154, 312), (165, -240), (170, 120), (175, -120), (182, -72), (238, 72), (242, 120), (363, 120), (374, -240), (385, 120)] := by
  change add (mul [(1, -120)] (minor tbl 0x7316410)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x5316410, [(1, -120)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, 288), (12, -144), (20, -336), (28, -168), (30, -48), (44, -672), (50, -240), (52, -144), (66, -48), (68, 384), (70, 216), (75, 120), (78, 144), (102, -144), (110, 480), (130, -120), (154, 312), (165, -240), (170, 120), (175, -120), (182, -72), (238, 72), (242, 240), (325, 120), (363, 120), (374, -240), (385, 120), (715, -120)] := by
  change add (mul [(1, -120)] (minor tbl 0x5316410)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x4316410, [(1, 120)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, 408), (12, -144), (20, -336), (28, -168), (30, -48), (44, -672), (52, -144), (66, -48), (68, 144), (70, 216), (75, 120), (78, 144), (102, -144), (110, 240), (130, -120), (154, 312), (165, -240), (175, -120), (182, -72), (238, 72), (242, 120), (325, 120), (363, 120), (385, 120), (715, -120)] := by
  change add (mul [(1, 120)] (minor tbl 0x4316410)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x7216410, [(1, -228)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, -48), (12, 540), (18, -228), (20, -336), (28, -624), (30, -960), (44, -672), (45, 228), (50, 456), (52, -144), (66, 180), (68, 600), (70, 900), (75, 120), (78, 144), (99, -228), (102, 84), (110, 240), (130, -120), (154, 84), (165, -240), (170, -456), (175, -348), (182, -72), (238, 72), (242, 120), (325, 120), (363, 120), (385, 348), (715, -120)] := by
  change add (mul [(1, -228)] (minor tbl 0x7216410)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x5216410, [(1, 168)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 288), (12, 204), (18, -228), (20, -504), (28, -624), (30, -624), (44, -504), (45, 228), (50, 288), (52, -480), (66, 12), (68, 600), (70, 900), (75, 120), (78, 312), (99, -228), (102, 84), (110, 72), (130, 216), (154, 84), (165, -240), (170, -456), (175, -348), (182, -72), (195, -168), (238, 72), (242, 120), (325, 120), (363, 120), (385, 348), (429, 168), (715, -120)] := by
  change add (mul [(1, 168)] (minor tbl 0x5216410)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x4216410, [(1, 48)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 480), (12, 156), (18, -228), (20, -648), (28, -624), (30, -528), (44, -456), (45, 228), (50, 240), (52, -480), (66, -36), (68, 504), (70, 900), (75, 120), (78, 312), (99, -228), (102, 36), (110, 24), (130, 216), (154, 84), (165, -240), (170, -360), (175, -348), (182, -72), (195, -168), (238, 72), (242, 120), (325, 120), (363, 120), (385, 348), (429, 168), (715, -120)] := by
  change add (mul [(1, 48)] (minor tbl 0x4216410)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x6315410, [(1, -72)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, 624), (12, 84), (18, -228), (20, -576), (28, -624), (30, -600), (44, -528), (45, 228), (50, 240), (52, -480), (66, -108), (68, 360), (70, 900), (75, 120), (78, 312), (99, -228), (102, 180), (110, 96), (130, 216), (154, 84), (165, -240), (170, -432), (175, -348), (182, -72), (195, -168), (238, 72), (242, 192), (325, 120), (363, 120), (385, 348), (429, 168), (715, -120)] := by
  change add (mul [(1, -72)] (minor tbl 0x6315410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5315410, [(1, 144)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 624), (12, 516), (18, -228), (20, -576), (28, -624), (30, -600), (44, -960), (45, 228), (50, 240), (52, -192), (66, -108), (68, 360), (70, 900), (75, 120), (78, 24), (99, -228), (102, 180), (110, 96), (130, 360), (154, 84), (165, -240), (170, -432), (175, -348), (182, -72), (195, -168), (238, 72), (242, 192), (325, 120), (363, 120), (385, 348), (429, 168), (715, -120)] := by
  change add (mul [(1, 144)] (minor tbl 0x5315410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x7215410, [(1, 216)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 624), (12, 948), (18, -12), (20, -1008), (28, -192), (30, -600), (42, -432), (44, -960), (45, 228), (50, 240), (52, -192), (66, -108), (68, -72), (70, 684), (75, 120), (78, 24), (98, 216), (99, -228), (102, -36), (110, 96), (130, 360), (154, 84), (165, -240), (175, -348), (182, -72), (195, -168), (238, 72), (242, 192), (325, 120), (363, 120), (385, 348), (429, 168), (715, -120)] := by
  change add (mul [(1, 216)] (minor tbl 0x7215410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x6215410, [(1, 36)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 552), (12, 912), (18, -12), (20, -972), (28, -156), (30, -600), (42, -432), (44, -960), (45, 228), (50, 204), (52, -192), (66, -108), (70, 720), (75, 120), (78, 24), (98, 216), (99, -228), (110, 60), (130, 360), (154, 120), (165, -240), (175, -348), (182, -72), (195, -168), (242, 192), (325, 120), (363, 120), (385, 348), (429, 168), (715, -120)] := by
  change add (mul [(1, 36)] (minor tbl 0x6215410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x5215410, [(1, -36)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 552), (12, 912), (18, -12), (20, -864), (28, -264), (30, -600), (42, -432), (44, -960), (45, 228), (50, 204), (52, -264), (66, -108), (70, 720), (75, 120), (78, -12), (98, 216), (99, -228), (110, 60), (130, 360), (154, 120), (165, -240), (175, -348), (195, -168), (242, 192), (325, 120), (363, 120), (385, 348), (429, 168), (715, -120)] := by
  change add (mul [(1, -36)] (minor tbl 0x5215410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x6317310, [(1, 120)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 552), (12, 912), (18, -12), (20, -864), (28, -264), (30, -600), (42, -432), (44, -960), (45, 228), (50, 564), (52, -264), (66, -108), (70, 840), (75, 120), (78, -12), (98, 216), (99, -228), (110, 60), (130, 480), (154, 120), (165, -240), (170, -480), (175, -468), (195, -168), (242, 192), (275, -120), (363, 120), (385, 468), (425, 120), (429, 168)] := by
  change add (mul [(1, 120)] (minor tbl 0x6317310)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5317310, [(1, -72)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 552), (12, 912), (18, -12), (20, -1008), (28, -120), (30, -744), (42, -576), (44, -960), (45, 228), (50, 708), (52, -408), (66, -108), (70, 696), (75, 120), (78, 132), (98, 216), (99, -228), (105, 72), (110, 60), (130, 408), (154, 120), (165, -240), (170, -192), (175, -468), (195, -168), (242, 192), (275, -120), (363, 120), (385, 468), (425, 48), (429, 168)] := by
  change add (mul [(1, -72)] (minor tbl 0x5317310)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x6217310, [(1, 120)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 552), (12, 912), (18, -12), (20, -1128), (28, -240), (30, -624), (42, -456), (44, -960), (45, 228), (50, 828), (52, -408), (66, -108), (68, 240), (70, 816), (75, 120), (78, 132), (98, 216), (99, -228), (102, -240), (105, -48), (110, 180), (130, 408), (165, -360), (170, -432), (175, -468), (195, -168), (231, 120), (242, 192), (255, 120), (275, -120), (363, 120), (385, 468), (425, 48), (429, 168)] := by
  change add (mul [(1, 120)] (minor tbl 0x6217310)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x4217310, [(1, 84)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 552), (12, 1080), (18, -180), (20, -876), (28, -492), (30, -960), (42, -288), (44, -1128), (45, 312), (50, 828), (52, -408), (66, 60), (68, 240), (70, 816), (75, 120), (78, 132), (98, 216), (99, -228), (102, -240), (105, -48), (110, 180), (130, 408), (154, 168), (165, -360), (170, -432), (175, -468), (195, -168), (231, 36), (242, 192), (255, 120), (275, -120), (363, 120), (385, 468), (425, 48), (429, 168)] := by
  change add (mul [(1, 84)] (minor tbl 0x4217310)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x4316310, [(1, -48)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 552), (12, 1080), (18, -180), (20, -924), (28, -492), (30, -960), (42, -288), (44, -1128), (45, 312), (50, 732), (52, -408), (66, 60), (68, 240), (70, 816), (75, 120), (78, 132), (98, 216), (99, -228), (102, -240), (105, -48), (110, 84), (130, 408), (154, 168), (165, -360), (170, -240), (175, -468), (195, -168), (231, 36), (242, 192), (255, 120), (275, -24), (363, 120), (385, 468), (429, 168), (605, -48)] := by
  change add (mul [(1, -48)] (minor tbl 0x4316310)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x7216310, [(1, -168)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 552), (12, 1080), (18, -180), (20, -924), (28, -660), (30, -1128), (42, -288), (44, -1128), (45, 312), (50, 732), (52, -72), (66, 60), (68, -96), (70, 984), (75, 120), (78, -36), (98, 216), (99, -228), (102, 96), (105, -48), (110, 84), (130, 72), (154, 336), (165, -192), (170, 96), (175, -468), (231, 36), (242, 192), (255, -48), (275, -24), (363, 120), (385, 300), (605, -48)] := by
  change add (mul [(1, -168)] (minor tbl 0x7216310)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x6216310, [(1, -48)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 504), (12, 1128), (18, -180), (20, -828), (28, -660), (30, -1224), (42, -288), (44, -1032), (45, 312), (50, 684), (52, -72), (66, -36), (68, -96), (70, 984), (75, 168), (78, -36), (98, 216), (99, -228), (102, 96), (105, -48), (110, 36), (130, 72), (154, 336), (165, -192), (170, 96), (175, -468), (231, 36), (242, 144), (255, -48), (275, -72), (363, 168), (385, 300)] := by
  change add (mul [(1, -48)] (minor tbl 0x6216310)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x4216310, [(1, -134)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 370), (12, 1128), (18, -180), (20, -694), (28, -660), (30, -1358), (42, -288), (44, -630), (45, 312), (50, 684), (52, -72), (66, -170), (68, -364), (70, 984), (75, 168), (78, -36), (98, 216), (99, -228), (102, 364), (105, -48), (110, -366), (130, 72), (154, 336), (165, 76), (170, 364), (175, -468), (231, 36), (242, 144), (255, -182), (275, -72), (363, 34), (385, 300)] := by
  change add (mul [(1, -134)] (minor tbl 0x4216310)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x3216310, [(1, -110)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 370), (12, 1128), (18, -180), (20, -1024), (28, -660), (30, -1248), (42, -288), (44, -630), (45, 312), (50, 1014), (52, -72), (66, -170), (68, -364), (70, 984), (75, 58), (78, -36), (98, 216), (99, -228), (102, 364), (105, -48), (110, -256), (130, 72), (154, 336), (165, 186), (170, 364), (175, -468), (231, 36), (242, 144), (255, -182), (275, -182), (363, 34), (385, 300)] := by
  change add (mul [(1, -110)] (minor tbl 0x3216310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x6215310, [(1, -300)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 70), (12, 1428), (18, -180), (20, -124), (28, -660), (30, -1548), (42, -288), (44, -330), (45, 312), (50, 414), (52, -72), (66, -470), (68, -364), (70, 684), (75, 58), (78, -36), (98, 216), (99, -228), (102, 364), (105, -48), (110, -256), (130, 72), (154, 336), (165, 486), (170, 364), (175, -168), (231, 36), (242, 144), (255, -182), (275, -182), (363, 34)] := by
  change add (mul [(1, -300)] (minor tbl 0x6215310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x5215310, [(1, -60)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 370), (12, 1188), (18, -240), (20, -244), (28, -780), (30, -1428), (42, -168), (44, -330), (45, 312), (50, 414), (52, -72), (66, -470), (68, -364), (70, 624), (75, 58), (78, -36), (98, 216), (99, -228), (102, 364), (105, -48), (110, -256), (130, 72), (154, 336), (165, 486), (170, 364), (175, -168), (231, 36), (242, 144), (255, -182), (275, -182), (363, 34)] := by
  change add (mul [(1, -60)] (minor tbl 0x5215310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x4215310, [(1, 168)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, -470), (12, 1524), (18, -240), (20, 92), (28, -444), (30, -1764), (42, -168), (44, 6), (45, 312), (50, 414), (52, 264), (66, -302), (68, -364), (70, 792), (75, 58), (78, -372), (98, 216), (99, -228), (102, 364), (105, -48), (110, -256), (130, -264), (165, 486), (170, 364), (175, -168), (195, 168), (231, 36), (242, 144), (255, -182), (275, -182), (363, 34)] := by
  change add (mul [(1, 168)] (minor tbl 0x4215310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x3215310, [(1, -204)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -62), (12, 708), (18, 168), (20, 704), (28, -444), (30, -948), (42, -168), (44, 6), (45, 108), (50, 6), (52, 264), (66, -302), (68, -364), (70, -24), (75, 58), (78, -372), (98, 216), (99, -228), (102, 364), (105, -48), (110, -256), (130, -264), (165, 486), (170, 364), (175, 36), (195, 168), (231, 36), (242, 144), (255, -182), (275, -182), (363, 34)] := by
  change add (mul [(1, -204)] (minor tbl 0x3215310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4314310, [(1, 72)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, -206), (12, 708), (18, 168), (20, 992), (28, -444), (30, -948), (42, -168), (44, 294), (45, 108), (50, -138), (52, 264), (66, -302), (68, -364), (70, -24), (75, 58), (78, -372), (98, 216), (99, -228), (102, 364), (105, -48), (110, -112), (130, -264), (165, 486), (170, 364), (175, 36), (195, 168), (231, 36), (255, -182), (275, -182), (363, 34)] := by
  change add (mul [(1, 72)] (minor tbl 0x4314310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x7214310, [(1, 36)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, -278), (12, 852), (18, 96), (20, 992), (28, -552), (30, -1092), (42, -168), (44, 294), (45, 144), (50, -66), (52, 336), (66, -302), (68, -364), (70, 120), (75, 58), (78, -336), (98, 216), (99, -228), (102, 364), (105, -48), (110, -112), (130, -336), (165, 486), (170, 364), (195, 168), (231, 36), (255, -182), (275, -182), (363, 34)] := by
  change add (mul [(1, 36)] (minor tbl 0x7214310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x6214310, [(1, 182)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, -460), (12, 1034), (18, 96), (20, 810), (28, -552), (30, -1092), (42, -168), (44, 112), (45, 144), (50, 480), (52, 336), (66, -120), (70, 120), (75, 58), (78, -336), (98, 216), (99, -228), (105, -48), (110, -112), (125, -182), (130, -336), (165, 304), (195, 168), (231, 36), (363, 34)] := by
  change add (mul [(1, 182)] (minor tbl 0x6214310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x5214310, [(1, -168)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 380), (12, 362), (18, -72), (20, 138), (28, -552), (30, -420), (42, -168), (44, 112), (45, 144), (50, 312), (66, -120), (70, 120), (75, 58), (98, 216), (99, -228), (105, -48), (110, -112), (125, -182), (165, 304), (231, 36), (363, 34)] := by
  change add (mul [(1, -168)] (minor tbl 0x5214310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4214310, [(1, 126)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, -250), (12, 614), (18, -72), (20, 642), (28, -552), (30, -672), (42, -168), (44, 364), (45, 144), (50, 438), (66, 6), (70, 120), (75, 58), (98, 216), (99, -228), (105, -48), (110, -364), (125, -182), (165, 304), (231, 36), (363, 34)] := by
  change add (mul [(1, 126)] (minor tbl 0x4214310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x3214310, [(1, -182)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 114), (12, 250), (18, -72), (20, 1188), (28, -552), (30, -308), (42, -168), (45, 144), (50, -654), (66, 370), (70, 120), (75, 58), (98, 216), (99, -228), (105, -48), (165, 122), (231, 36), (363, 34)] := by
  change add (mul [(1, -182)] (minor tbl 0x3214310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x6217210, [(1, 12)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 90), (12, 286), (18, -84), (20, 1212), (28, -528), (30, -296), (42, -168), (45, 144), (50, -654), (66, 382), (70, 96), (75, 58), (98, 216), (99, -240), (102, -48), (105, -48), (153, 12), (165, 122), (231, 48), (363, 34)] := by
  change add (mul [(1, 12)] (minor tbl 0x6217210)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x6216210, [(1, 17)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 56), (12, 286), (18, -84), (20, 1280), (28, -528), (30, -296), (42, -168), (45, 144), (50, -688), (66, 484), (70, 96), (75, 58), (98, 216), (99, -274), (102, -48), (105, -48), (153, 12), (165, 156), (231, 48)] := by
  change add (mul [(1, 17)] (minor tbl 0x6216210)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x5216210, [(1, -48)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -40), (12, 382), (18, -84), (20, 1376), (28, -432), (30, -392), (42, -216), (45, 144), (50, -688), (66, 436), (75, 58), (98, 216), (99, -226), (102, -48), (153, 12), (165, 156)] := by
  change add (mul [(1, -48)] (minor tbl 0x5216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x4216210, [(1, -12)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -64), (12, 358), (18, -72), (20, 1424), (28, -432), (30, -428), (42, -216), (45, 144), (50, -712), (66, 424), (75, 70), (98, 216), (99, -214), (165, 144)] := by
  change add (mul [(1, -12)] (minor tbl 0x4216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x3216210, [(1, -144)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 224), (12, -74), (18, 72), (20, 848), (28, -432), (30, 4), (42, -216), (50, -424), (66, 280), (75, 70), (98, 216), (99, -70)] := by
  change add (mul [(1, -144)] (minor tbl 0x3216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, 108)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 8), (12, 358), (18, -144), (20, 848), (30, 4), (50, -424), (66, 280), (75, 70), (99, -70)] := by
  change add (mul [(1, 108)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, 70)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 148), (12, 568), (18, -284), (20, 568), (30, 284), (50, -284)] := by
  change add (mul [(1, 70)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -142)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 432)] := by
  change add (mul [(1, -142)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0xd81d6a300683402220000, scale := 432,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 8 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 432) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 8 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Pair5And0Rank6

#print axioms Pair5And0Rank6.all_checked
#print axioms Pair5And0Rank6.no_realization

namespace Pair5And4Rank5

private abbrev tbl := table 8 7 0xb80d423086814022e0000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(8, 2), (12, 3), (18, -2), (20, -4), (30, 4), (50, 2), (66, -4), (75, -1), (99, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x3215210 = [(8, 2), (12, 3), (18, -6), (20, -2), (27, 1), (28, -2), (30, 2), (42, 2), (70, 2), (105, -1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x3216210 = [(8, -2), (12, 3), (18, -1), (20, 4), (30, -3), (45, 1), (50, -2), (66, 1), (99, -1), (165, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x4216210 = [(8, 2), (12, 2), (18, -1), (20, -4), (30, 3), (50, 2), (66, 1), (75, -1), (99, -1), (102, -4), (153, 1), (165, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x5216210 = [(8, 2), (12, -2), (20, -2), (28, -2), (30, 2), (42, 1), (66, 1), (70, 2), (99, -1), (105, -1), (231, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x6216210 = [(8, -2), (20, 4), (50, -2), (66, 6), (99, -2), (165, 2), (363, -2)] := by decide +kernel
private theorem minor_9 : minor tbl 0x3217210 = [(12, -3), (18, 3), (30, 1), (42, 1), (45, -1), (63, -1), (105, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x5217210 = [(12, 1), (18, 2), (42, 2), (63, -2), (102, -4), (147, 1), (153, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x6217210 = [(12, -1), (18, 1), (30, 1), (42, 3), (45, -1), (63, -1), (66, 2), (78, -4), (99, 1), (105, 1), (117, 1), (231, -2)] := by decide +kernel
private theorem minor_12 : minor tbl 0x7217210 = [(12, -2), (18, 4), (27, -2), (42, 4), (63, 2), (147, -2)] := by decide +kernel
private theorem minor_13 : minor tbl 0x3214310 = [(8, -2), (12, 2), (20, -3), (30, -2), (44, 2), (50, 6), (66, -2), (110, -2), (125, -1), (165, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_15 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x6214310 = [(8, -1), (12, 1), (20, -1), (44, -1), (50, 3), (66, 1), (68, 2), (102, -2), (125, -1), (165, -1), (170, -2), (255, 1), (275, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x7214310 = [(8, 3), (12, -3), (20, -4), (28, -1), (30, 4), (42, 1), (50, 1), (75, -1), (105, -1), (175, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x3215310 = [(8, -2), (12, 4), (18, -2), (20, -3), (30, -4), (45, 1), (50, 2), (70, 4), (175, -1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x6215310 = [(8, 1), (12, -1), (20, -3), (30, 1), (44, -1), (50, 2), (66, 1), (70, 1), (165, -1), (175, -1), (385, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x3216310 = [(20, 3), (30, -1), (50, -3), (75, 1), (110, -1), (165, -1), (275, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x4216310 = [(8, 1), (20, -1), (30, 1), (44, -3), (66, 1), (68, 2), (102, -2), (110, 3), (165, -2), (170, -2), (255, 1), (363, 1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x6216310 = [(8, 1), (12, -1), (20, -2), (30, 2), (44, -2), (50, 1), (66, 2), (75, -1), (110, 1), (242, 1), (275, 1), (363, -1), (605, -1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x7216310 = [(8, -1), (12, 1), (20, 1), (28, -1), (30, -1), (42, 1), (44, -1), (52, 2), (66, 1), (70, 1), (78, -2), (110, 1), (130, -2), (154, 1), (195, 1), (231, -1), (385, -1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x4316310 = [(20, 1), (50, 2), (110, 2), (170, -4), (275, -2), (425, 1), (605, 1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x3217310 = [(8, 2), (12, -4), (18, 2), (20, -3), (30, 3), (50, 1), (70, -1), (75, -1), (105, -1), (175, 1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5217310 = [(8, -1), (12, -1), (18, 3), (20, 1), (27, -1), (28, -1), (63, 1), (68, 2), (70, 1), (102, -2), (105, -1), (170, -2), (255, 1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x5317310 = [(8, 2), (12, -4), (18, 2), (20, 2), (30, 3), (45, -1), (50, -1), (70, 1), (105, 1), (170, -4), (175, -1), (425, 1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x6317310 = [(20, -1), (30, 1), (50, 1), (70, 2), (75, -1), (110, 3), (130, -4), (165, 1), (175, 1), (275, -1), (325, 1), (385, -2)] := by decide +kernel
private theorem minor_33 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_34 : minor tbl 0x7215410 = [(8, 2), (12, 1), (20, -1), (28, -1), (30, -1), (42, 1), (68, -2), (70, -1), (98, 1), (102, -1), (170, 2)] := by decide +kernel
private theorem minor_35 : minor tbl 0x4216410 = [(8, 4), (12, -1), (20, -3), (30, 2), (44, 1), (50, -1), (66, -1), (68, -2), (102, -1), (110, -1), (170, 2)] := by decide +kernel
private theorem minor_36 : minor tbl 0x7216410 = [(8, -2), (12, 2), (20, 3), (28, 2), (30, -3), (44, 1), (50, -1), (52, -2), (66, 2), (70, -1), (75, 1), (78, -1), (105, 1), (110, -1), (130, 2), (154, -1), (165, -1), (175, -1), (231, -1), (385, 1)] := by decide +kernel

private def tail_37 : List WeightedMinor := []
private theorem value_37 : sumTerms tbl tail_37 = [] := rfl
private def tail_36 : List WeightedMinor := (0x7216410, [(1, -24)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, 48), (12, -48), (20, -72), (28, -48), (30, 72), (44, -24), (50, 24), (52, 48), (66, -48), (70, 24), (75, -24), (78, 24), (105, -24), (110, 24), (130, -48), (154, 24), (165, 24), (175, 24), (231, 24), (385, -24)] := by
  change add (mul [(1, -24)] (minor tbl 0x7216410)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x4216410, [(1, 32)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, 176), (12, -80), (20, -168), (28, -48), (30, 136), (44, 8), (50, -8), (52, 48), (66, -80), (68, -64), (70, 24), (75, -24), (78, 24), (102, -32), (105, -24), (110, -8), (130, -48), (154, 24), (165, 24), (170, 64), (175, 24), (231, 24), (385, -24)] := by
  change add (mul [(1, 32)] (minor tbl 0x4216410)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x7215410, [(1, -32)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 112), (12, -112), (20, -136), (28, -16), (30, 168), (42, -32), (44, 8), (50, -8), (52, 48), (66, -80), (70, 56), (75, -24), (78, 24), (98, -32), (105, -24), (110, -8), (130, -48), (154, 24), (165, 24), (175, 24), (231, 24), (385, -24)] := by
  change add (mul [(1, -32)] (minor tbl 0x7215410)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x4215410, [(1, 24)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 112), (12, -112), (20, -208), (28, 56), (30, 168), (42, -32), (44, 8), (50, -8), (66, -80), (70, 56), (75, -24), (98, -32), (105, -24), (110, -8), (154, 24), (165, 24), (175, 24), (231, 24), (385, -24)] := by
  change add (mul [(1, 24)] (minor tbl 0x4215410)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x6317310, [(1, 44)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 112), (12, -112), (20, -252), (28, 56), (30, 212), (42, -32), (44, 8), (50, 36), (66, -80), (70, 144), (75, -68), (98, -32), (105, -24), (110, 124), (130, -176), (154, 24), (165, 68), (175, 68), (231, 24), (275, -44), (325, 44), (385, -112)] := by
  change add (mul [(1, 44)] (minor tbl 0x6317310)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x5317310, [(1, -44)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, 24), (12, 64), (18, -88), (20, -340), (28, 56), (30, 80), (42, -32), (44, 8), (45, 44), (50, 80), (66, -80), (70, 100), (75, -68), (98, -32), (105, -68), (110, 124), (130, -176), (154, 24), (165, 68), (170, 176), (175, 112), (231, 24), (275, -44), (325, 44), (385, -112), (425, -44)] := by
  change add (mul [(1, -44)] (minor tbl 0x5317310)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5217310, [(1, -28)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 52), (12, 92), (18, -172), (20, -368), (27, 28), (28, 84), (30, 80), (42, -32), (44, 8), (45, 44), (50, 80), (63, -28), (66, -80), (68, -56), (70, 72), (75, -68), (98, -32), (102, 56), (105, -40), (110, 124), (130, -176), (154, 24), (165, 68), (170, 232), (175, 112), (231, 24), (255, -28), (275, -44), (325, 44), (385, -112), (425, -44)] := by
  change add (mul [(1, -28)] (minor tbl 0x5217310)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x3217310, [(1, -588)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -1124), (12, 2444), (18, -1348), (20, 1396), (27, 28), (28, 84), (30, -1684), (42, -32), (44, 8), (45, 44), (50, -508), (63, -28), (66, -80), (68, -56), (70, 660), (75, 520), (98, -32), (102, 56), (105, 548), (110, 124), (130, -176), (154, 24), (165, 68), (170, 232), (175, -476), (231, 24), (255, -28), (275, -44), (325, 44), (385, -112), (425, -44)] := by
  change add (mul [(1, -588)] (minor tbl 0x3217310)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x4316310, [(1, 44)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -1124), (12, 2444), (18, -1348), (20, 1440), (27, 28), (28, 84), (30, -1684), (42, -32), (44, 8), (45, 44), (50, -420), (63, -28), (66, -80), (68, -56), (70, 660), (75, 520), (98, -32), (102, 56), (105, 548), (110, 212), (130, -176), (154, 24), (165, 68), (170, 56), (175, -476), (231, 24), (255, -28), (275, -132), (325, 44), (385, -112), (605, 44)] := by
  change add (mul [(1, 44)] (minor tbl 0x4316310)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x7216310, [(1, 124)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -1248), (12, 2568), (18, -1348), (20, 1564), (27, 28), (28, -40), (30, -1808), (42, 92), (44, -116), (45, 44), (50, -420), (52, 248), (63, -28), (66, 44), (68, -56), (70, 784), (75, 520), (78, -248), (98, -32), (102, 56), (105, 548), (110, 336), (130, -424), (154, 148), (165, 68), (170, 56), (175, -476), (195, 124), (231, -100), (255, -28), (275, -132), (325, 44), (385, -236), (605, 44)] := by
  change add (mul [(1, 124)] (minor tbl 0x7216310)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x6216310, [(1, 44)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -1204), (12, 2524), (18, -1348), (20, 1476), (27, 28), (28, -40), (30, -1720), (42, 92), (44, -204), (45, 44), (50, -376), (52, 248), (63, -28), (66, 132), (68, -56), (70, 784), (75, 476), (78, -248), (98, -32), (102, 56), (105, 548), (110, 380), (130, -424), (154, 148), (165, 68), (170, 56), (175, -476), (195, 124), (231, -100), (242, 44), (255, -28), (275, -88), (325, 44), (363, -44), (385, -236)] := by
  change add (mul [(1, 44)] (minor tbl 0x6216310)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x4216310, [(1, -146)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, -1350), (12, 2524), (18, -1348), (20, 1622), (27, 28), (28, -40), (30, -1866), (42, 92), (44, 234), (45, 44), (50, -376), (52, 248), (63, -28), (66, -14), (68, -348), (70, 784), (75, 476), (78, -248), (98, -32), (102, 348), (105, 548), (110, -58), (130, -424), (154, 148), (165, 360), (170, 348), (175, -476), (195, 124), (231, -100), (242, 44), (255, -174), (275, -88), (325, 44), (363, -190), (385, -236)] := by
  change add (mul [(1, -146)] (minor tbl 0x4216310)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x3216310, [(1, -86)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, -1350), (12, 2524), (18, -1348), (20, 1364), (27, 28), (28, -40), (30, -1780), (42, 92), (44, 234), (45, 44), (50, -118), (52, 248), (63, -28), (66, -14), (68, -348), (70, 784), (75, 390), (78, -248), (98, -32), (102, 348), (105, 548), (110, 28), (130, -424), (154, 148), (165, 446), (170, 348), (175, -476), (195, 124), (231, -100), (242, 44), (255, -174), (275, -174), (325, 44), (363, -190), (385, -236)] := by
  change add (mul [(1, -86)] (minor tbl 0x3216310)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x4315310, [(1, -44)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, -1262), (12, 2436), (18, -1348), (20, 1188), (27, 28), (28, -40), (30, -1824), (42, 92), (44, 146), (45, 44), (50, -30), (52, 248), (63, -28), (66, 74), (68, -348), (70, 784), (75, 390), (78, -248), (98, -32), (102, 348), (105, 548), (110, -16), (130, -248), (154, 148), (165, 446), (170, 348), (175, -476), (195, 124), (231, -100), (242, 44), (255, -174), (275, -174), (363, -190), (385, -236)] := by
  change add (mul [(1, -44)] (minor tbl 0x4315310)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x6215310, [(1, 236)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, -1026), (12, 2200), (18, -1348), (20, 480), (27, 28), (28, -40), (30, -1588), (42, 92), (44, -90), (45, 44), (50, 442), (52, 248), (63, -28), (66, 310), (68, -348), (70, 1020), (75, 390), (78, -248), (98, -32), (102, 348), (105, 548), (110, -16), (130, -248), (154, 148), (165, 210), (170, 348), (175, -712), (195, 124), (231, -100), (242, 44), (255, -174), (275, -174), (363, -190)] := by
  change add (mul [(1, 236)] (minor tbl 0x6215310)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x5215310, [(1, 410)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, -3076), (12, 3840), (18, -938), (20, 1300), (27, 28), (28, 780), (30, -2408), (42, -728), (44, -90), (45, 44), (50, 442), (52, 248), (63, -28), (66, 310), (68, -348), (70, 1430), (75, 390), (78, -248), (98, -32), (102, 348), (105, 548), (110, -16), (130, -248), (154, 148), (165, 210), (170, 348), (175, -712), (195, 124), (231, -100), (242, 44), (255, -174), (275, -174), (363, -190)] := by
  change add (mul [(1, 410)] (minor tbl 0x5215310)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x4215310, [(1, 74)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, -3446), (12, 3988), (18, -938), (20, 1448), (27, 28), (28, 928), (30, -2556), (42, -728), (44, 58), (45, 44), (50, 442), (52, 396), (63, -28), (66, 384), (68, -348), (70, 1504), (75, 390), (78, -396), (98, -32), (102, 348), (105, 548), (110, -16), (130, -396), (165, 210), (170, 348), (175, -712), (195, 198), (231, -100), (242, 44), (255, -174), (275, -174), (363, -190)] := by
  change add (mul [(1, 74)] (minor tbl 0x4215310)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x3215310, [(1, -552)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, -2342), (12, 1780), (18, 166), (20, 3104), (27, 28), (28, 928), (30, -348), (42, -728), (44, 58), (45, -508), (50, -662), (52, 396), (63, -28), (66, 384), (68, -348), (70, -704), (75, 390), (78, -396), (98, -32), (102, 348), (105, 548), (110, -16), (130, -396), (165, 210), (170, 348), (175, -160), (195, 198), (231, -100), (242, 44), (255, -174), (275, -174), (363, -190)] := by
  change add (mul [(1, -552)] (minor tbl 0x3215310)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x4314310, [(1, 22)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, -2386), (12, 1780), (18, 166), (20, 3192), (27, 28), (28, 928), (30, -348), (42, -728), (44, 146), (45, -508), (50, -706), (52, 396), (63, -28), (66, 384), (68, -348), (70, -704), (75, 390), (78, -396), (98, -32), (102, 348), (105, 548), (110, 28), (130, -396), (165, 210), (170, 348), (175, -160), (195, 198), (231, -100), (255, -174), (275, -174), (363, -190)] := by
  change add (mul [(1, 22)] (minor tbl 0x4314310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x7214310, [(1, 160)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, -1906), (12, 1300), (18, 166), (20, 2552), (27, 28), (28, 768), (30, 292), (42, -568), (44, 146), (45, -508), (50, -546), (52, 396), (63, -28), (66, 384), (68, -348), (70, -704), (75, 230), (78, -396), (98, -32), (102, 348), (105, 388), (110, 28), (130, -396), (165, 210), (170, 348), (195, 198), (231, -100), (255, -174), (275, -174), (363, -190)] := by
  change add (mul [(1, 160)] (minor tbl 0x7214310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x6214310, [(1, 174)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, -2080), (12, 1474), (18, 166), (20, 2378), (27, 28), (28, 768), (30, 292), (42, -568), (44, -28), (45, -508), (50, -24), (52, 396), (63, -28), (66, 558), (70, -704), (75, 230), (78, -396), (98, -32), (105, 388), (110, 28), (125, -174), (130, -396), (165, 36), (195, 198), (231, -100), (363, -190)] := by
  change add (mul [(1, 174)] (minor tbl 0x6214310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x5214310, [(1, -198)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, -1090), (12, 682), (18, -32), (20, 1586), (27, 28), (28, 768), (30, 1084), (42, -568), (44, -28), (45, -508), (50, -222), (63, -28), (66, 558), (70, -704), (75, 230), (98, -32), (105, 388), (110, 28), (125, -174), (165, 36), (231, -100), (363, -190)] := by
  change add (mul [(1, -198)] (minor tbl 0x5214310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4214310, [(1, 188)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -2030), (12, 1058), (18, -32), (20, 2338), (27, 28), (28, 768), (30, 708), (42, -568), (44, 348), (45, -508), (50, -34), (63, -28), (66, 746), (70, -704), (75, 230), (98, -32), (105, 388), (110, -348), (125, -174), (165, 36), (231, -100), (363, -190)] := by
  change add (mul [(1, 188)] (minor tbl 0x4214310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x3214310, [(1, -174)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, -1682), (12, 710), (18, -32), (20, 2860), (27, 28), (28, 768), (30, 1056), (42, -568), (45, -508), (50, -1078), (63, -28), (66, 1094), (70, -704), (75, 230), (98, -32), (105, 388), (165, -138), (231, -100), (363, -190)] := by
  change add (mul [(1, -174)] (minor tbl 0x3214310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x7217210, [(1, 38)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, -1682), (12, 634), (18, 120), (20, 2860), (27, -48), (28, 768), (30, 1056), (42, -416), (45, -508), (50, -1078), (63, 48), (66, 1094), (70, -704), (75, 230), (98, -32), (105, 388), (147, -76), (165, -138), (231, -100), (363, -190)] := by
  change add (mul [(1, 38)] (minor tbl 0x7217210)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x6217210, [(1, 68)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, -1682), (12, 566), (18, 188), (20, 2860), (27, -48), (28, 768), (30, 1124), (42, -212), (45, -576), (50, -1078), (63, -20), (66, 1230), (70, -704), (75, 230), (78, -272), (98, -32), (99, 68), (105, 456), (117, 68), (147, -76), (165, -138), (231, -236), (363, -190)] := by
  change add (mul [(1, 68)] (minor tbl 0x6217210)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x5217210, [(1, 76)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, -1682), (12, 642), (18, 340), (20, 2860), (27, -48), (28, 768), (30, 1124), (42, -60), (45, -576), (50, -1078), (63, -172), (66, 1230), (70, -704), (75, 230), (78, -272), (98, -32), (99, 68), (102, -304), (105, 456), (117, 68), (153, 76), (165, -138), (231, -236), (363, -190)] := by
  change add (mul [(1, 76)] (minor tbl 0x5217210)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x3217210, [(1, -172)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, -1682), (12, 1158), (18, -176), (20, 2860), (27, -48), (28, 768), (30, 952), (42, -232), (45, -404), (50, -1078), (66, 1230), (70, -704), (75, 230), (78, -272), (98, -32), (99, 68), (102, -304), (105, 284), (117, 68), (153, 76), (165, -138), (231, -236), (363, -190)] := by
  change add (mul [(1, -172)] (minor tbl 0x3217210)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x6216210, [(1, -95)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, -1492), (12, 1158), (18, -176), (20, 2480), (27, -48), (28, 768), (30, 952), (42, -232), (45, -404), (50, -888), (66, 660), (70, -704), (75, 230), (78, -272), (98, -32), (99, 258), (102, -304), (105, 284), (117, 68), (153, 76), (165, -328), (231, -236)] := by
  change add (mul [(1, -95)] (minor tbl 0x6216210)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x5216210, [(1, 236)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, -1020), (12, 686), (18, -176), (20, 2008), (27, -48), (28, 296), (30, 1424), (42, 4), (45, -404), (50, -888), (66, 896), (70, -232), (75, 230), (78, -272), (98, -32), (99, 22), (102, -304), (105, 48), (117, 68), (153, 76), (165, -328)] := by
  change add (mul [(1, 236)] (minor tbl 0x5216210)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x4216210, [(1, -76)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, -1172), (12, 534), (18, -100), (20, 2312), (27, -48), (28, 296), (30, 1196), (42, 4), (45, -404), (50, -1040), (66, 820), (70, -232), (75, 306), (78, -272), (98, -32), (99, 98), (105, 48), (117, 68), (165, -404)] := by
  change add (mul [(1, -76)] (minor tbl 0x4216210)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x3216210, [(1, 404)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -1980), (12, 1746), (18, -504), (20, 3928), (27, -48), (28, 296), (30, -16), (42, 4), (50, -1848), (66, 1224), (70, -232), (75, 306), (78, -272), (98, -32), (99, -306), (105, 48), (117, 68)] := by
  change add (mul [(1, 404)] (minor tbl 0x3216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x5215210, [(1, -16)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -1948), (12, 1682), (18, -472), (20, 3928), (27, -48), (28, 232), (30, -16), (42, -28), (50, -1848), (66, 1224), (70, -232), (75, 306), (78, -272), (99, -306), (105, 48), (117, 68)] := by
  change add (mul [(1, -16)] (minor tbl 0x5215210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x4215210, [(1, -68)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, -1812), (12, 1410), (18, -336), (20, 3792), (27, -48), (28, 96), (30, -84), (42, -96), (50, -1848), (66, 1224), (70, -96), (75, 306), (99, -306), (105, 48)] := by
  change add (mul [(1, -68)] (minor tbl 0x4215210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x3215210, [(1, 48)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -1716), (12, 1554), (18, -624), (20, 3696), (30, 12), (50, -1848), (66, 1224), (75, 306), (99, -306)] := by
  change add (mul [(1, 48)] (minor tbl 0x3215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, 306)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, -1104), (12, 2472), (18, -1236), (20, 2472), (30, 1236), (50, -1236)] := by
  change add (mul [(1, 306)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -618)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 132)] := by
  change add (mul [(1, -618)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0xb80d423086814022e0000, scale := 132,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 8 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 132) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 8 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Pair5And4Rank5

#print axioms Pair5And4Rank5.all_checked
#print axioms Pair5And4Rank5.no_realization

end Erdos132.CoreFourGenericPairs
