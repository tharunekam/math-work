import ReflectedGramSoundness
import PatternRestriction

namespace Erdos132.CoreFourSingleGram

open Erdos132.ReflectedSparse Erdos132.ReflectedPattern
open Erdos132.PatternRestriction

set_option maxHeartbeats 0
set_option maxRecDepth 150000

namespace Core4Spokes030564

private abbrev tbl := table 7 7 0x4d6981a0c0440000

private theorem minor_0 : minor tbl 0x5216210 = [(8, 2), (12, 3), (18, -2), (28, -4), (42, 4), (66, -4), (98, 2), (99, 1), (147, -1)] := by decide +kernel
private theorem minor_1 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x6316510 = [(20, -2), (28, 2), (42, -4), (52, 2), (70, 2), (98, -2), (110, 2), (147, 1), (154, 2), (182, 1), (286, -2), (385, -1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x5416510 = [(44, -3), (52, -2), (68, 3), (182, -1), (286, 2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x5314320 = [(8, 2), (12, 3), (18, -2), (20, -2), (28, -2), (52, -2), (66, -4), (70, 2), (78, 2), (99, 1), (110, 2), (130, -1), (154, 2), (385, -1)] := by decide +kernel

private def tail_5 : List WeightedMinor := []
private theorem value_5 : sumTerms tbl tail_5 = [] := rfl
private def tail_4 : List WeightedMinor := (0x5314320, [(1, 1)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 2), (12, 3), (18, -2), (20, -2), (28, -2), (52, -2), (66, -4), (70, 2), (78, 2), (99, 1), (110, 2), (130, -1), (154, 2), (385, -1)] := by
  change add (mul [(1, 1)] (minor tbl 0x5314320)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x5416510, [(1, -1)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 2), (12, 3), (18, -2), (20, -2), (28, -2), (44, 3), (66, -4), (68, -3), (70, 2), (78, 2), (99, 1), (110, 2), (130, -1), (154, 2), (182, 1), (286, -2), (385, -1)] := by
  change add (mul [(1, -1)] (minor tbl 0x5416510)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x6316510, [(1, -1)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 2), (12, 3), (18, -2), (28, -4), (42, 4), (44, 3), (52, -2), (66, -4), (68, -3), (78, 2), (98, 2), (99, 1), (130, -1), (147, -1)] := by
  change add (mul [(1, -1)] (minor tbl 0x6316510)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x5315410, [(1, 1)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 2), (12, 6), (18, -2), (28, -4), (42, 4), (66, -4), (68, -3), (98, 2), (99, 1), (147, -1)] := by
  change add (mul [(1, 1)] (minor tbl 0x5315410)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x5216210, [(1, -1)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(12, 3), (68, -3)] := by
  change add (mul [(1, -1)] (minor tbl 0x5216210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x4d6981a0c0440000, scale := 3,
    factors := [(0, 0), (0, 0), (1, 7)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 3) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes030564

#print axioms Core4Spokes030564.all_checked
#print axioms Core4Spokes030564.no_realization

namespace Core4Spokes030614

private abbrev tbl := table 7 7 0x437181a0c0440000

private theorem minor_0 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x5416410 = [(12, 3), (44, -3), (52, 2), (78, -2), (182, 1)] := by decide +kernel

private def tail_4 : List WeightedMinor := []
private theorem value_4 : sumTerms tbl tail_4 = [] := rfl
private def tail_3 : List WeightedMinor := (0x5416410, [(1, -2)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(12, -6), (44, 6), (52, -4), (78, 4), (182, -2)] := by
  change add (mul [(1, -2)] (minor tbl 0x5416410)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5315410, [(1, 2)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(130, 2), (182, -2)] := by
  change add (mul [(1, 2)] (minor tbl 0x5315410)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x5215410, [(1, -1)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(20, 3), (28, -3), (52, -2), (78, -1), (130, 2)] := by
  change add (mul [(1, -1)] (minor tbl 0x5215410)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x4215410, [(1, -1)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(20, 6), (28, -6)] := by
  change add (mul [(1, -1)] (minor tbl 0x4215410)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x437181a0c0440000, scale := 6,
    factors := [(0, 0), (0, 0), (2, 4)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 6) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes030614

#print axioms Core4Spokes030614.all_checked
#print axioms Core4Spokes030614.no_realization

namespace Core4Spokes034506

private abbrev tbl := table 7 7 0x616991a0c0440000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_2 : minor tbl 0x6216210 = [(18, -2), (42, 4), (66, 4), (98, -2), (154, 4), (231, -2), (242, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4216310 = [(12, -2), (28, -3), (30, -1), (42, 2), (44, 2), (66, 2), (110, 1), (154, 2), (231, -1), (242, -2)] := by decide +kernel
private theorem minor_9 : minor tbl 0x6216310 = [(28, -4), (30, -2), (42, 2), (70, 2), (78, 2), (98, -1), (110, 2), (154, 2), (182, 2), (273, -1), (286, -2), (385, -1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4316310 = [(20, -2), (28, -2), (50, -1), (52, 2), (70, 2), (110, 2), (130, 1), (154, 2), (286, -2), (385, -1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x6316310 = [(50, -2), (70, 4), (98, -2), (130, 4), (182, 4), (338, -2), (455, -2)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_13 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_14 : minor tbl 0x6215410 = [(8, 2), (12, 1), (20, -2), (68, -2), (70, -1), (98, 1), (102, -1), (170, 2)] := by decide +kernel
private theorem minor_15 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_16 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x6315410 = [(8, 2), (20, 1), (42, 1), (44, -2), (68, -2), (154, -1), (170, -1), (374, 2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x4216410 = [(12, -3), (28, -2), (42, 2), (44, 3), (70, -1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x5216410 = [(8, 2), (12, -2), (20, -2), (28, -2), (42, 2), (44, 3), (68, -2), (70, -1), (78, 2), (102, -1), (170, 2), (182, 2), (273, -1), (286, -2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x4316410 = [(20, -3), (28, -2), (52, 3), (70, 2), (154, -1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5316410 = [(8, 2), (20, -2), (28, -2), (44, -2), (52, 3), (68, -2), (70, 2), (130, 2), (154, -1), (170, -1), (182, 2), (338, -2), (374, 2), (455, -1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x5416410 = [(8, 3), (68, -3), (182, 1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x6216510 = [(12, -2), (28, 2), (42, 2), (44, 2), (98, -6), (102, 2), (154, 1), (238, 2), (343, 1), (357, -1), (374, -2)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5316510 = [(8, 2), (12, -2), (20, -2), (28, -2), (42, -1), (52, 3), (68, -2), (70, 2), (102, 2), (170, -1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x6314320 = [(12, 2), (20, -3), (44, -2), (52, 3), (66, -2), (78, -2), (110, 4), (242, 2), (286, -2), (429, 1), (605, -1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x6414320 = [(12, 2), (20, -2), (44, -2), (50, -1), (52, 2), (66, 1), (78, -2), (110, 2), (130, 1), (242, -1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x6216320 = [(12, 2), (28, -2), (44, -2), (66, -2), (78, -2), (110, 4), (154, -1), (182, 2), (242, 2), (286, -2), (429, 1), (605, -1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x5216520 = [(28, 2), (42, 2), (44, 2), (66, -2), (68, -2), (98, -6), (102, 2), (154, 1), (238, 2), (343, 1), (357, -1)] := by decide +kernel

private def tail_30 : List WeightedMinor := []
private theorem value_30 : sumTerms tbl tail_30 = [] := rfl
private def tail_29 : List WeightedMinor := (0x5216520, [(1, -27)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(28, -54), (42, -54), (44, -54), (66, 54), (68, 54), (98, 162), (102, -54), (154, -27), (238, -54), (343, -27), (357, 27)] := by
  change add (mul [(1, -27)] (minor tbl 0x5216520)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x6216320, [(1, -9)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(12, -18), (28, -36), (42, -54), (44, -36), (66, 72), (68, 54), (78, 18), (98, 162), (102, -54), (110, -36), (154, -18), (182, -18), (238, -54), (242, -18), (286, 18), (343, -27), (357, 27), (429, -9), (605, 9)] := by
  change add (mul [(1, -9)] (minor tbl 0x6216320)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x6414320, [(1, -28)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(12, -74), (20, 56), (28, -36), (42, -54), (44, 20), (50, 28), (52, -56), (66, 44), (68, 54), (78, 74), (98, 162), (102, -54), (110, -92), (130, -28), (154, -18), (182, -18), (238, -54), (242, 10), (286, 18), (343, -27), (357, 27), (429, -9), (605, 9)] := by
  change add (mul [(1, -28)] (minor tbl 0x6414320)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x6314320, [(1, 9)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(12, -56), (20, 29), (28, -36), (42, -54), (44, 2), (50, 28), (52, -29), (66, 26), (68, 54), (78, 56), (98, 162), (102, -54), (110, -56), (130, -28), (154, -18), (182, -18), (238, -54), (242, 28), (343, -27), (357, 27)] := by
  change add (mul [(1, 9)] (minor tbl 0x6314320)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5316510, [(1, 9)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 18), (12, -74), (20, 11), (28, -54), (42, -63), (44, 2), (50, 28), (52, -2), (66, 26), (68, 36), (70, 18), (78, 56), (98, 162), (102, -36), (110, -56), (130, -28), (154, -18), (170, -9), (182, -18), (238, -54), (242, 28), (343, -27), (357, 27)] := by
  change add (mul [(1, 9)] (minor tbl 0x5316510)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x6216510, [(1, 27)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 18), (12, -128), (20, 11), (42, -9), (44, 56), (50, 28), (52, -2), (66, 26), (68, 36), (70, 18), (78, 56), (102, 18), (110, -56), (130, -28), (154, 9), (170, -9), (182, -18), (242, 28), (374, -54)] := by
  change add (mul [(1, 27)] (minor tbl 0x6216510)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x5416410, [(1, -18)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, -36), (12, -128), (20, 11), (42, -9), (44, 56), (50, 28), (52, -2), (66, 26), (68, 90), (70, 18), (78, 56), (102, 18), (110, -56), (130, -28), (154, 9), (170, -9), (182, -36), (242, 28), (374, -54)] := by
  change add (mul [(1, -18)] (minor tbl 0x5416410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5316410, [(1, 24)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 12), (12, -128), (20, -37), (28, -48), (42, -9), (44, 8), (50, 28), (52, 70), (66, 26), (68, 42), (70, 66), (78, 56), (102, 18), (110, -56), (130, 20), (154, -15), (170, -33), (182, 12), (242, 28), (338, -48), (374, -6), (455, -24)] := by
  change add (mul [(1, 24)] (minor tbl 0x5316410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x4316410, [(1, 6)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 12), (12, -128), (20, -55), (28, -60), (42, -9), (44, 8), (50, 28), (52, 88), (66, 26), (68, 42), (70, 78), (78, 56), (102, 18), (110, -56), (130, 20), (154, -21), (170, -33), (182, 12), (242, 28), (338, -48), (374, -6), (455, -24)] := by
  change add (mul [(1, 6)] (minor tbl 0x4316410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x5216410, [(1, 2)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 16), (12, -132), (20, -59), (28, -64), (42, -5), (44, 14), (50, 28), (52, 88), (66, 26), (68, 38), (70, 76), (78, 60), (102, 16), (110, -56), (130, 20), (154, -21), (170, -29), (182, 16), (242, 28), (273, -2), (286, -4), (338, -48), (374, -6), (455, -24)] := by
  change add (mul [(1, 2)] (minor tbl 0x5216410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x4216410, [(1, 14)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 16), (12, -174), (20, -59), (28, -92), (42, 23), (44, 56), (50, 28), (52, 88), (66, 26), (68, 38), (70, 62), (78, 60), (102, 16), (110, -56), (130, 20), (154, -21), (170, -29), (182, 16), (242, 28), (273, -2), (286, -4), (338, -48), (374, -6), (455, -24)] := by
  change add (mul [(1, 14)] (minor tbl 0x4216410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x5415410, [(1, -12)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 16), (12, -174), (20, -59), (28, -92), (42, 23), (44, 56), (50, 28), (52, 16), (66, 26), (68, 38), (70, 62), (78, 60), (102, 16), (110, -56), (130, 20), (154, -21), (170, -29), (182, 16), (242, 28), (273, -2), (286, -4), (338, -24), (374, -6), (455, -24)] := by
  change add (mul [(1, -12)] (minor tbl 0x5415410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x6315410, [(1, 3)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 22), (12, -174), (20, -56), (28, -92), (42, 26), (44, 50), (50, 28), (52, 16), (66, 26), (68, 32), (70, 62), (78, 60), (102, 16), (110, -56), (130, 20), (154, -24), (170, -32), (182, 16), (242, 28), (273, -2), (286, -4), (338, -24), (455, -24)] := by
  change add (mul [(1, 3)] (minor tbl 0x6315410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x5315410, [(1, 16)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 22), (12, -126), (20, -56), (28, -92), (42, 26), (44, 2), (50, 28), (52, 48), (66, 26), (68, 32), (70, 62), (78, 28), (102, 16), (110, -56), (130, 36), (154, -24), (170, -32), (182, 16), (242, 28), (273, -2), (286, -4), (338, -24), (455, -24)] := by
  change add (mul [(1, 16)] (minor tbl 0x5315410)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x4315410, [(1, 2)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 22), (12, -120), (20, -56), (28, -92), (42, 26), (44, -4), (50, 28), (52, 44), (66, 26), (68, 32), (70, 62), (78, 28), (102, 16), (110, -56), (130, 34), (154, -24), (170, -32), (182, 16), (242, 28), (273, -2), (338, -24), (455, -24)] := by
  change add (mul [(1, 2)] (minor tbl 0x4315410)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x6215410, [(1, 16)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 54), (12, -104), (20, -88), (28, -92), (42, 26), (44, -4), (50, 28), (52, 44), (66, 26), (70, 46), (78, 28), (98, 16), (110, -56), (130, 34), (154, -24), (182, 16), (242, 28), (273, -2), (338, -24), (455, -24)] := by
  change add (mul [(1, 16)] (minor tbl 0x6215410)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x5215410, [(1, -18)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 54), (12, -104), (20, -34), (28, -146), (42, 26), (44, -4), (50, 28), (52, 8), (66, 26), (70, 46), (78, 10), (98, 16), (110, -56), (130, 34), (154, -24), (182, 52), (242, 28), (273, -2), (338, -24), (455, -24)] := by
  change add (mul [(1, -18)] (minor tbl 0x5215410)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4215410, [(1, 6)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 54), (12, -104), (20, -52), (28, -128), (42, 26), (44, -4), (50, 28), (52, -4), (66, 26), (70, 46), (78, 4), (98, 16), (110, -56), (130, 46), (154, -24), (182, 52), (242, 28), (273, -2), (338, -24), (455, -24)] := by
  change add (mul [(1, 6)] (minor tbl 0x4215410)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x6316310, [(1, -12)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 54), (12, -104), (20, -52), (28, -128), (42, 26), (44, -4), (50, 52), (52, -4), (66, 26), (70, -2), (78, 4), (98, 40), (110, -56), (130, -2), (154, -24), (182, 4), (242, 28), (273, -2)] := by
  change add (mul [(1, -12)] (minor tbl 0x6316310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4316310, [(1, 2)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 54), (12, -104), (20, -56), (28, -132), (42, 26), (44, -4), (50, 50), (66, 26), (70, 2), (78, 4), (98, 40), (110, -52), (154, -20), (182, 4), (242, 28), (273, -2), (286, -4), (385, -2)] := by
  change add (mul [(1, 2)] (minor tbl 0x4316310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x6216310, [(1, -2)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 54), (12, -104), (20, -56), (28, -124), (30, 4), (42, 22), (44, -4), (50, 50), (66, 26), (70, -2), (98, 42), (110, -56), (154, -24), (242, 28)] := by
  change add (mul [(1, -2)] (minor tbl 0x6216310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4216310, [(1, -36)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 54), (12, -32), (20, -56), (28, -16), (30, 40), (42, -50), (44, -76), (50, 50), (66, -46), (70, -2), (98, 42), (110, -92), (154, -96), (231, 36), (242, 100)] := by
  change add (mul [(1, -36)] (minor tbl 0x4216310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x5215310, [(1, 14)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, -16), (12, 24), (18, 14), (20, -28), (28, 12), (30, 12), (42, -78), (44, -76), (50, 50), (66, -46), (70, 12), (98, 42), (110, -92), (154, -96), (231, 36), (242, 100)] := by
  change add (mul [(1, 14)] (minor tbl 0x5215310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x4215310, [(1, -12)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 44), (18, 14), (20, -52), (28, -12), (30, 36), (42, -78), (44, -100), (50, 50), (52, -24), (66, -58), (78, 24), (98, 42), (110, -92), (130, 24), (154, -72), (195, -12), (231, 36), (242, 100)] := by
  change add (mul [(1, -12)] (minor tbl 0x4215310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4314310, [(1, 32)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -20), (18, 14), (20, 76), (28, -12), (30, 36), (42, -78), (44, 28), (50, -14), (52, -24), (66, -58), (78, 24), (98, 42), (110, -28), (130, 24), (154, -72), (195, -12), (231, 36), (242, 36)] := by
  change add (mul [(1, 32)] (minor tbl 0x4314310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x5214310, [(1, 12)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -80), (12, 48), (18, 26), (20, 124), (28, -12), (30, -12), (42, -78), (44, 28), (50, -2), (66, -58), (98, 42), (110, -28), (154, -72), (231, 36), (242, 36)] := by
  change add (mul [(1, 12)] (minor tbl 0x5214310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x4214310, [(1, -14)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, -10), (12, 20), (18, 26), (20, 68), (28, -12), (30, 16), (42, -78), (50, -16), (66, -72), (98, 42), (154, -72), (231, 36), (242, 36)] := by
  change add (mul [(1, -14)] (minor tbl 0x4214310)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x6216210, [(1, 18)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -10), (12, 20), (18, -10), (20, 68), (28, -12), (30, 16), (42, -6), (50, -16), (98, 6)] := by
  change add (mul [(1, 18)] (minor tbl 0x6216210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x5215210, [(1, 3)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, -16), (12, 32), (18, -16), (20, 68), (30, 16), (50, -16)] := by
  change add (mul [(1, 3)] (minor tbl 0x5215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -8)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(20, 36)] := by
  change add (mul [(1, -8)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x616991a0c0440000, scale := 36,
    factors := [(0, 0), (0, 0), (2, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 36) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes034506

#print axioms Core4Spokes034506.all_checked
#print axioms Core4Spokes034506.no_realization

namespace Core4Spokes034561

private abbrev tbl := table 7 7 0x1d6991a0c0440000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3215210 = [(8, 2), (12, 3), (18, -6), (20, -2), (27, 1), (28, -2), (30, 2), (42, 2), (70, 2), (105, -1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x3216210 = [(12, 2), (18, -2), (28, 2), (30, 2), (42, 1), (44, -2), (66, 2), (70, -2), (78, -4), (110, 2), (117, 1), (165, -1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x5216210 = [(12, 2), (18, -6), (27, 1), (28, -2), (42, 4), (44, 2), (66, 1), (98, 2), (147, -1), (154, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x6216210 = [(18, -2), (42, 4), (66, 4), (98, -2), (154, 4), (231, -2), (242, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x6214310 = [(8, -2), (12, 2), (28, -3), (30, -2), (50, 2), (52, 2), (68, 2), (70, 4), (78, 1), (102, -2), (130, -2), (170, -2), (175, -1), (255, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x6215310 = [(8, -2), (12, 4), (18, -2), (28, -3), (30, -4), (45, 1), (52, 2), (70, 4), (78, 1), (98, 2), (182, -2), (245, -1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4216310 = [(8, -2), (20, 2), (28, -3), (30, -2), (42, 2), (44, 2), (66, 2), (68, 2), (102, -2), (110, 1), (154, 2), (170, -2), (231, -1), (242, -2), (255, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x5216310 = [(8, -2), (12, 2), (20, 2), (28, -3), (30, -4), (42, 4), (44, 2), (45, 1), (63, -1), (66, -2), (110, 1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x6316310 = [(50, -2), (70, 4), (98, -2), (130, 4), (182, 4), (338, -2), (455, -2)] := by decide +kernel
private theorem minor_16 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_17 : minor tbl 0x6215410 = [(12, -2), (18, -1), (20, -2), (28, 2), (30, 2), (68, 2), (70, -1), (98, 1), (102, 1), (238, -2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x6315410 = [(30, -1), (42, 1), (44, -2), (66, 2), (68, 2), (102, -2), (154, -1), (170, 1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x4216410 = [(8, 2), (12, -2), (20, -2), (28, -2), (42, 2), (44, 3), (68, -2), (70, -1), (102, -1), (170, 2)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5316410 = [(8, 2), (12, -2), (20, -2), (28, -2), (30, -1), (44, -2), (52, 3), (66, 2), (70, 2), (130, 2), (154, -1), (182, 2), (338, -2), (455, -1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x5216510 = [(8, 2), (12, -4), (18, -1), (28, -4), (42, 4), (44, 3), (98, -1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x6316510 = [(20, -2), (28, 2), (30, 2), (42, -2), (52, 2), (70, 2), (78, -2), (98, -2), (105, -1), (147, 1), (182, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x6416510 = [(8, -2), (12, 2), (28, 4), (42, 1), (68, 2), (98, -2), (102, -2), (182, -4), (238, 1), (637, 1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x4215320 = [(8, -2), (12, 2), (20, -3), (42, -2), (44, 2), (50, 2), (52, 2), (66, -2), (70, 4), (78, 1), (130, -2), (154, -2), (175, -1), (231, 1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x5215320 = [(8, -2), (12, 4), (18, -2), (28, -3), (42, -4), (63, 1), (70, 4), (98, 2), (245, -1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x6515320 = [(12, -2), (18, 6), (27, -1), (28, 2), (30, -2), (42, -2), (44, -2), (52, 2), (66, -1), (70, -2), (78, -2), (105, 1), (110, 2), (182, 1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x6516320 = [(30, 2), (42, -2), (70, -2), (78, -4), (98, 2), (110, 2), (117, 1), (154, -2), (165, -1), (182, 4), (231, 1), (637, -1)] := by decide +kernel

private def tail_30 : List WeightedMinor := []
private theorem value_30 : sumTerms tbl tail_30 = [] := rfl
private def tail_29 : List WeightedMinor := (0x6516320, [(1, 12)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(30, 24), (42, -24), (70, -24), (78, -48), (98, 24), (110, 24), (117, 12), (154, -24), (165, -12), (182, 48), (231, 12), (637, -12)] := by
  change add (mul [(1, 12)] (minor tbl 0x6516320)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x6515320, [(1, 4)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(12, -8), (18, 24), (27, -4), (28, 8), (30, 16), (42, -32), (44, -8), (52, 8), (66, -4), (70, -32), (78, -56), (98, 24), (105, 4), (110, 32), (117, 12), (154, -24), (165, -12), (182, 52), (231, 12), (637, -12)] := by
  change add (mul [(1, 4)] (minor tbl 0x6515320)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x5215320, [(1, 4)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -8), (12, 8), (18, 16), (27, -4), (28, -4), (30, 16), (42, -48), (44, -8), (52, 8), (63, 4), (66, -4), (70, -16), (78, -56), (98, 32), (105, 4), (110, 32), (117, 12), (154, -24), (165, -12), (182, 52), (231, 12), (245, -4), (637, -12)] := by
  change add (mul [(1, 4)] (minor tbl 0x5215320)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x4215320, [(1, -18)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 28), (12, -28), (18, 16), (20, 54), (27, -4), (28, -4), (30, 16), (42, -12), (44, -44), (50, -36), (52, -28), (63, 4), (66, 32), (70, -88), (78, -74), (98, 32), (105, 4), (110, 32), (117, 12), (130, 36), (154, 12), (165, -12), (175, 18), (182, 52), (231, -6), (245, -4), (637, -12)] := by
  change add (mul [(1, -18)] (minor tbl 0x4215320)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x6416510, [(1, 12)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 4), (12, -4), (18, 16), (20, 54), (27, -4), (28, 44), (30, 16), (44, -44), (50, -36), (52, -28), (63, 4), (66, 32), (68, 24), (70, -88), (78, -74), (98, 8), (102, -24), (105, 4), (110, 32), (117, 12), (130, 36), (154, 12), (165, -12), (175, 18), (182, 4), (231, -6), (238, 12), (245, -4)] := by
  change add (mul [(1, 12)] (minor tbl 0x6416510)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x6316510, [(1, -12)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 4), (12, -4), (18, 16), (20, 78), (27, -4), (28, 20), (30, -8), (42, 24), (44, -44), (50, -36), (52, -52), (63, 4), (66, 32), (68, 24), (70, -112), (78, -50), (98, 32), (102, -24), (105, 16), (110, 32), (117, 12), (130, 36), (147, -12), (154, 12), (165, -12), (175, 18), (182, -8), (231, -6), (238, 12), (245, -4)] := by
  change add (mul [(1, -12)] (minor tbl 0x6316510)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x5216510, [(1, -2)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(12, 4), (18, 18), (20, 78), (27, -4), (28, 28), (30, -8), (42, 16), (44, -50), (50, -36), (52, -52), (63, 4), (66, 32), (68, 24), (70, -112), (78, -50), (98, 34), (102, -24), (105, 16), (110, 32), (117, 12), (130, 36), (147, -12), (154, 12), (165, -12), (175, 18), (182, -8), (231, -6), (238, 12), (245, -4)] := by
  change add (mul [(1, -2)] (minor tbl 0x5216510)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5316410, [(1, 14)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 28), (12, -24), (18, 18), (20, 50), (27, -4), (30, -22), (42, 16), (44, -78), (50, -36), (52, -10), (63, 4), (66, 60), (68, 24), (70, -84), (78, -50), (98, 34), (102, -24), (105, 16), (110, 32), (117, 12), (130, 64), (147, -12), (154, -2), (165, -12), (175, 18), (182, 20), (231, -6), (238, 12), (245, -4), (338, -28), (455, -14)] := by
  change add (mul [(1, 14)] (minor tbl 0x5316410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x4216410, [(1, 6)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 40), (12, -36), (18, 18), (20, 38), (27, -4), (28, -12), (30, -22), (42, 28), (44, -60), (50, -36), (52, -10), (63, 4), (66, 60), (68, 12), (70, -90), (78, -50), (98, 34), (102, -30), (105, 16), (110, 32), (117, 12), (130, 64), (147, -12), (154, -2), (165, -12), (170, 12), (175, 18), (182, 20), (231, -6), (238, 12), (245, -4), (338, -28), (455, -14)] := by
  change add (mul [(1, 6)] (minor tbl 0x4216410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x5415410, [(1, -7)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 40), (12, -36), (18, 18), (20, 38), (27, -4), (28, -12), (30, -22), (42, 28), (44, -60), (50, -36), (52, -52), (63, 4), (66, 60), (68, 12), (70, -90), (78, -50), (98, 34), (102, -30), (105, 16), (110, 32), (117, 12), (130, 64), (147, -12), (154, -2), (165, -12), (170, 12), (175, 18), (182, 20), (231, -6), (238, 12), (245, -4), (338, -14), (455, -14)] := by
  change add (mul [(1, -7)] (minor tbl 0x5415410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x6315410, [(1, -12)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 40), (12, -36), (18, 18), (20, 38), (27, -4), (28, -12), (30, -10), (42, 16), (44, -36), (50, -36), (52, -52), (63, 4), (66, 36), (68, -12), (70, -90), (78, -50), (98, 34), (102, -6), (105, 16), (110, 32), (117, 12), (130, 64), (147, -12), (154, 10), (165, -12), (175, 18), (182, 20), (231, -6), (238, 12), (245, -4), (338, -14), (455, -14)] := by
  change add (mul [(1, -12)] (minor tbl 0x6315410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x5315410, [(1, 8)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 40), (12, -12), (18, 18), (20, 38), (27, -4), (28, -12), (30, -10), (42, 16), (44, -60), (50, -36), (52, -36), (63, 4), (66, 36), (68, -12), (70, -90), (78, -66), (98, 34), (102, -6), (105, 16), (110, 32), (117, 12), (130, 72), (147, -12), (154, 10), (165, -12), (175, 18), (182, 20), (231, -6), (238, 12), (245, -4), (338, -14), (455, -14)] := by
  change add (mul [(1, 8)] (minor tbl 0x5315410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x6215410, [(1, 6)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 40), (12, -24), (18, 12), (20, 26), (27, -4), (30, 2), (42, 16), (44, -60), (50, -36), (52, -36), (63, 4), (66, 36), (70, -96), (78, -66), (98, 40), (105, 16), (110, 32), (117, 12), (130, 72), (147, -12), (154, 10), (165, -12), (175, 18), (182, 20), (231, -6), (245, -4), (338, -14), (455, -14)] := by
  change add (mul [(1, 6)] (minor tbl 0x6215410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x4215410, [(1, -4)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 40), (12, -24), (18, 12), (20, 38), (27, -4), (28, -12), (30, 2), (42, 16), (44, -60), (50, -36), (52, -28), (63, 4), (66, 36), (70, -96), (78, -62), (98, 40), (105, 16), (110, 32), (117, 12), (130, 64), (147, -12), (154, 10), (165, -12), (175, 18), (182, 20), (231, -6), (245, -4), (338, -14), (455, -14)] := by
  change add (mul [(1, -4)] (minor tbl 0x4215410)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x6316310, [(1, -7)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 40), (12, -24), (18, 12), (20, 38), (27, -4), (28, -12), (30, 2), (42, 16), (44, -60), (50, -22), (52, -28), (63, 4), (66, 36), (70, -124), (78, -62), (98, 54), (105, 16), (110, 32), (117, 12), (130, 36), (147, -12), (154, 10), (165, -12), (175, 18), (182, -8), (231, -6), (245, -4)] := by
  change add (mul [(1, -7)] (minor tbl 0x6316310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x5216310, [(1, 4)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 32), (12, -16), (18, 12), (20, 46), (27, -4), (28, -24), (30, -14), (42, 32), (44, -52), (45, 4), (50, -22), (52, -28), (66, 28), (70, -124), (78, -62), (98, 54), (105, 16), (110, 36), (117, 12), (130, 36), (147, -12), (154, 10), (165, -12), (175, 18), (182, -8), (231, -6), (245, -4)] := by
  change add (mul [(1, 4)] (minor tbl 0x5216310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4216310, [(1, -18)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 68), (12, -16), (18, 12), (20, 10), (27, -4), (28, 30), (30, 22), (42, -4), (44, -88), (45, 4), (50, -22), (52, -28), (66, -8), (68, -36), (70, -124), (78, -62), (98, 54), (102, 36), (105, 16), (110, 18), (117, 12), (130, 36), (147, -12), (154, -26), (165, -12), (170, 36), (175, 18), (182, -8), (231, 12), (242, 36), (245, -4), (255, -18)] := by
  change add (mul [(1, -18)] (minor tbl 0x4216310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x6215310, [(1, -4)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 76), (12, -32), (18, 20), (20, 10), (27, -4), (28, 42), (30, 38), (42, -4), (44, -88), (50, -22), (52, -36), (66, -8), (68, -36), (70, -140), (78, -66), (98, 46), (102, 36), (105, 16), (110, 18), (117, 12), (130, 36), (147, -12), (154, -26), (165, -12), (170, 36), (175, 18), (231, 12), (242, 36), (255, -18)] := by
  change add (mul [(1, -4)] (minor tbl 0x6215310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x5215310, [(1, 1)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 71), (12, -28), (18, 21), (20, 12), (27, -4), (28, 44), (30, 36), (42, -6), (44, -88), (50, -22), (52, -36), (66, -8), (68, -36), (70, -139), (78, -66), (98, 46), (102, 36), (105, 16), (110, 18), (117, 12), (130, 36), (147, -12), (154, -26), (165, -12), (170, 36), (175, 18), (231, 12), (242, 36), (255, -18)] := by
  change add (mul [(1, 1)] (minor tbl 0x5215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4215310, [(1, 11)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 16), (12, -6), (18, 21), (20, 34), (27, -4), (28, 66), (30, 14), (42, -6), (44, -66), (50, -22), (52, -14), (66, 3), (68, -36), (70, -128), (78, -88), (98, 46), (102, 36), (105, 16), (110, 18), (117, 12), (130, 14), (147, -12), (154, -48), (165, -12), (170, 36), (175, 18), (195, 11), (231, 12), (242, 36), (255, -18)] := by
  change add (mul [(1, 11)] (minor tbl 0x4215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4314310, [(1, 12)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, -8), (12, -6), (18, 21), (20, 82), (27, -4), (28, 66), (30, 14), (42, -6), (44, -18), (50, -46), (52, -14), (66, 3), (68, -36), (70, -128), (78, -88), (98, 46), (102, 36), (105, 16), (110, 42), (117, 12), (130, 14), (147, -12), (154, -48), (165, -12), (170, 36), (175, 18), (195, 11), (231, 12), (242, 12), (255, -18)] := by
  change add (mul [(1, 12)] (minor tbl 0x4314310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x6214310, [(1, 18)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, -44), (12, 30), (18, 21), (20, 82), (27, -4), (28, 12), (30, -22), (42, -6), (44, -18), (50, -10), (52, 22), (66, 3), (70, -56), (78, -70), (98, 46), (105, 16), (110, 42), (117, 12), (130, -22), (147, -12), (154, -48), (165, -12), (195, 11), (231, 12), (242, 12)] := by
  change add (mul [(1, 18)] (minor tbl 0x6214310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x5214310, [(1, -11)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 11), (12, -14), (18, 10), (20, 38), (27, -4), (28, 12), (30, 22), (42, -6), (44, -18), (50, -21), (66, 3), (70, -56), (78, -48), (98, 46), (105, 16), (110, 42), (117, 12), (147, -12), (154, -48), (165, -12), (231, 12), (242, 12)] := by
  change add (mul [(1, -11)] (minor tbl 0x5214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x4214310, [(1, 9)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, -34), (12, 4), (18, 10), (20, 74), (27, -4), (28, 12), (30, 4), (42, -6), (50, -12), (66, 12), (70, -56), (78, -48), (98, 46), (105, 16), (110, 24), (117, 12), (147, -12), (154, -48), (165, -12), (231, 12), (242, 12)] := by
  change add (mul [(1, 9)] (minor tbl 0x4214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x6216210, [(1, 6)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -34), (12, 4), (18, -2), (20, 74), (27, -4), (28, 12), (30, 4), (42, 18), (50, -12), (66, 36), (70, -56), (78, -48), (98, 34), (105, 16), (110, 24), (117, 12), (147, -12), (154, -24), (165, -12)] := by
  change add (mul [(1, 6)] (minor tbl 0x6216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x5216210, [(1, -12)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -34), (12, -20), (18, 70), (20, 74), (27, -16), (28, 36), (30, 4), (42, -30), (44, -24), (50, -12), (66, 24), (70, -56), (78, -48), (98, 10), (105, 16), (110, 24), (117, 12), (165, -12)] := by
  change add (mul [(1, -12)] (minor tbl 0x5216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x3216210, [(1, -12)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, -34), (12, -44), (18, 94), (20, 74), (27, -16), (28, 12), (30, -20), (42, -42), (50, -12), (70, -32), (98, 10), (105, 16)] := by
  change add (mul [(1, -12)] (minor tbl 0x3216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, 5)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -44), (12, -24), (18, 84), (20, 74), (27, -16), (28, 32), (30, -20), (42, -32), (50, -12), (70, -32), (105, 16)] := by
  change add (mul [(1, 5)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3215210, [(1, 16)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, -12), (12, 24), (18, -12), (20, 42), (30, 12), (50, -12)] := by
  change add (mul [(1, 16)] (minor tbl 0x3215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -6)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(20, 18)] := by
  change add (mul [(1, -6)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x1d6991a0c0440000, scale := 18,
    factors := [(0, 0), (0, 0), (2, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 18) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes034561

#print axioms Core4Spokes034561.all_checked
#print axioms Core4Spokes034561.no_realization

namespace Core4Spokes034566

private abbrev tbl := table 7 7 0x6d6991a0c0440000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x5216210 = [(12, 2), (18, -2), (28, -2), (42, 4), (44, 2), (66, 1), (98, 2), (102, -4), (147, -1), (153, 1), (154, -2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x6214310 = [(8, -2), (12, 2), (28, -3), (30, -2), (50, 2), (52, 2), (68, 2), (70, 4), (78, 1), (102, -2), (130, -2), (170, -2), (175, -1), (255, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x6215310 = [(8, -2), (12, 2), (28, -3), (30, -2), (52, 2), (68, 2), (70, 4), (78, 1), (98, 2), (102, -2), (170, -2), (182, -2), (245, -1), (255, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x4216310 = [(8, -2), (20, 2), (28, -3), (30, -2), (42, 2), (44, 2), (66, 2), (68, 2), (102, -2), (110, 1), (154, 2), (170, -2), (231, -1), (242, -2), (255, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x5216310 = [(8, -2), (18, 2), (20, 2), (28, -3), (30, -2), (42, 4), (44, 2), (63, -1), (66, -2), (68, 2), (102, -2), (110, 1), (170, -2), (255, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x6216310 = [(28, -4), (30, -2), (42, 2), (70, 2), (78, 2), (98, -1), (110, 2), (154, 2), (182, 2), (273, -1), (286, -2), (385, -1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x6316310 = [(50, -2), (70, 4), (98, -2), (130, 4), (182, 4), (338, -2), (455, -2)] := by decide +kernel
private theorem minor_15 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_16 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_17 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x6315410 = [(12, 2), (42, 1), (44, -2), (102, -2), (154, -1), (374, 2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x4216410 = [(8, 2), (12, -2), (20, -2), (28, -2), (42, 2), (44, 3), (68, -2), (70, -1), (102, -1), (170, 2)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5216410 = [(8, 2), (12, -2), (20, -2), (28, -2), (42, 2), (44, 3), (68, -2), (70, -1), (78, 2), (102, -1), (170, 2), (182, 2), (273, -1), (286, -2)] := by decide +kernel
private theorem minor_23 : minor tbl 0x4316410 = [(8, 2), (20, -2), (28, -2), (44, -2), (52, 3), (68, -2), (70, 2), (154, -1), (170, -1), (374, 2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5316410 = [(8, 2), (20, -2), (28, -2), (44, -2), (52, 3), (68, -2), (70, 2), (130, 2), (154, -1), (170, -1), (182, 2), (338, -2), (374, 2), (455, -1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5416410 = [(52, 2), (182, 1), (442, -2)] := by decide +kernel
private theorem minor_26 : minor tbl 0x6316510 = [(20, -2), (28, 2), (42, -4), (52, 2), (70, 2), (98, -2), (147, 1), (170, 2), (182, 1), (238, 2), (442, -2), (595, -1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x4314320 = [(8, 2), (20, -4), (44, 3), (50, 2), (66, -4), (110, 4), (242, -2), (275, -1), (363, 1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x6314320 = [(8, 2), (20, -2), (44, -2), (52, 3), (66, -2), (68, -2), (78, -2), (102, 2), (110, 4), (170, -1), (242, 2), (286, -2), (429, 1), (605, -1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x6414320 = [(20, 2), (44, -4), (50, -2), (52, 2), (66, 2), (78, -2), (102, 2), (110, 2), (130, 1), (170, -4), (242, -1), (374, 2), (425, 1), (561, -1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x6514320 = [(12, -2), (18, 2), (28, 2), (44, -2), (52, 2), (66, -1), (70, -2), (78, -4), (102, 4), (110, 2), (130, 2), (153, -1), (170, -2), (182, 1), (238, -2), (286, 2), (338, -2), (507, 1), (595, 1), (715, -1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x4215320 = [(8, -2), (12, 2), (20, -3), (42, -2), (44, 2), (50, 2), (52, 2), (66, -2), (70, 4), (78, 1), (130, -2), (154, -2), (175, -1), (231, 1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x5215320 = [(8, -2), (12, 4), (18, -2), (28, -3), (42, -4), (63, 1), (70, 4), (98, 2), (245, -1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x6215320 = [(8, -2), (12, 2), (42, -2), (44, -3), (52, 2), (68, 2), (70, 2), (78, -2), (102, 1), (110, 2), (154, 2), (170, -2), (182, -2), (273, 1), (385, -1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x5415320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, -4), (117, 1), (130, 2), (154, -1), (182, 2), (455, -1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x6415320 = [(20, 2), (44, -4), (50, -2), (52, 2), (66, 2), (78, -4), (102, 2), (110, 2), (130, 3), (170, -4), (242, -1), (286, 2), (338, -2), (374, 2), (425, 1), (507, 1), (561, -1), (715, -1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x4216320 = [(12, 2), (20, -2), (28, -2), (50, 2), (66, -4), (68, 2), (70, -1), (102, 1), (110, 4), (154, 2), (170, -2), (242, -2), (275, -1), (363, 1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x6216320 = [(12, 2), (28, -2), (44, -2), (66, -2), (78, -2), (110, 4), (154, -1), (182, 2), (242, 2), (286, -2), (429, 1), (605, -1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x6326320 = [(8, -2), (44, 4), (52, 4), (242, -2), (286, 2), (338, -2)] := by decide +kernel

private def tail_39 : List WeightedMinor := []
private theorem value_39 : sumTerms tbl tail_39 = [] := rfl
private def tail_38 : List WeightedMinor := (0x6326320, [(1, -21)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, 42), (44, -84), (52, -84), (242, 42), (286, -42), (338, 42)] := by
  change add (mul [(1, -21)] (minor tbl 0x6326320)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x6216320, [(1, 12)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, 42), (12, 24), (28, -24), (44, -108), (52, -84), (66, -24), (78, -24), (110, 48), (154, -12), (182, 24), (242, 66), (286, -66), (338, 42), (429, 12), (605, -12)] := by
  change add (mul [(1, 12)] (minor tbl 0x6216320)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x4216320, [(1, -3)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, 42), (12, 18), (20, 6), (28, -18), (44, -108), (50, -6), (52, -84), (66, -12), (68, -6), (70, 3), (78, -24), (102, -3), (110, 36), (154, -18), (170, 6), (182, 24), (242, 72), (275, 3), (286, -66), (338, 42), (363, -3), (429, 12), (605, -12)] := by
  change add (mul [(1, -3)] (minor tbl 0x4216320)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x6415320, [(1, -18)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, 42), (12, 18), (20, -30), (28, -18), (44, -36), (50, 30), (52, -120), (66, -48), (68, -6), (70, 3), (78, 48), (102, -39), (130, -54), (154, -18), (170, 78), (182, 24), (242, 90), (275, 3), (286, -102), (338, 78), (363, -3), (374, -36), (425, -18), (429, 12), (507, -18), (561, 18), (605, -12), (715, 18)] := by
  change add (mul [(1, -18)] (minor tbl 0x6415320)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x5415320, [(1, -26)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 42), (12, -34), (18, 52), (20, -82), (28, 34), (30, -26), (44, 16), (50, 82), (52, -120), (66, -100), (68, -6), (70, -49), (78, 152), (102, -39), (117, -26), (130, -106), (154, 8), (170, 78), (182, -28), (242, 90), (275, 3), (286, -102), (338, 78), (363, -3), (374, -36), (425, -18), (429, 12), (455, 26), (507, -18), (561, 18), (605, -12), (715, 18)] := by
  change add (mul [(1, -26)] (minor tbl 0x5415320)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x6215320, [(1, -18)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 78), (12, -70), (18, 52), (20, -82), (28, 34), (30, -26), (42, 36), (44, 70), (50, 82), (52, -156), (66, -100), (68, -42), (70, -85), (78, 188), (102, -57), (110, -36), (117, -26), (130, -106), (154, -28), (170, 114), (182, 8), (242, 90), (273, -18), (275, 3), (286, -102), (338, 78), (363, -3), (374, -36), (385, 18), (425, -18), (429, 12), (455, 26), (507, -18), (561, 18), (605, -12), (715, 18)] := by
  change add (mul [(1, -18)] (minor tbl 0x6215320)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x5215320, [(1, -30)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 138), (12, -190), (18, 112), (20, -82), (28, 124), (30, -26), (42, 156), (44, 70), (50, 82), (52, -156), (63, -30), (66, -100), (68, -42), (70, -205), (78, 188), (98, -60), (102, -57), (110, -36), (117, -26), (130, -106), (154, -28), (170, 114), (182, 8), (242, 90), (245, 30), (273, -18), (275, 3), (286, -102), (338, 78), (363, -3), (374, -36), (385, 18), (425, -18), (429, 12), (455, 26), (507, -18), (561, 18), (605, -12), (715, 18)] := by
  change add (mul [(1, -30)] (minor tbl 0x5215320)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x4215320, [(1, 36)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, 66), (12, -118), (18, 112), (20, -190), (28, 124), (30, -26), (42, 84), (44, 142), (50, 154), (52, -84), (63, -30), (66, -172), (68, -42), (70, -61), (78, 224), (98, -60), (102, -57), (110, -36), (117, -26), (130, -178), (154, -100), (170, 114), (175, -36), (182, 8), (231, 36), (242, 90), (245, 30), (273, -18), (275, 3), (286, -102), (338, 78), (363, -3), (374, -36), (385, 18), (425, -18), (429, 12), (455, 26), (507, -18), (561, 18), (605, -12), (715, 18)] := by
  change add (mul [(1, 36)] (minor tbl 0x4215320)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x6514320, [(1, 18)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 66), (12, -154), (18, 148), (20, -190), (28, 160), (30, -26), (42, 84), (44, 106), (50, 154), (52, -48), (63, -30), (66, -190), (68, -42), (70, -97), (78, 152), (98, -60), (102, 15), (117, -26), (130, -142), (153, -18), (154, -100), (170, 78), (175, -36), (182, 26), (231, 36), (238, -36), (242, 90), (245, 30), (273, -18), (275, 3), (286, -66), (338, 42), (363, -3), (374, -36), (385, 18), (425, -18), (429, 12), (455, 26), (561, 18), (595, 18), (605, -12)] := by
  change add (mul [(1, 18)] (minor tbl 0x6514320)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x6414320, [(1, 18)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 66), (12, -154), (18, 148), (20, -154), (28, 160), (30, -26), (42, 84), (44, 34), (50, 118), (52, -12), (63, -30), (66, -154), (68, -42), (70, -97), (78, 116), (98, -60), (102, 51), (110, 36), (117, -26), (130, -124), (153, -18), (154, -100), (170, 6), (175, -36), (182, 26), (231, 36), (238, -36), (242, 72), (245, 30), (273, -18), (275, 3), (286, -66), (338, 42), (363, -3), (385, 18), (429, 12), (455, 26), (595, 18), (605, -12)] := by
  change add (mul [(1, 18)] (minor tbl 0x6414320)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x6314320, [(1, -12)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 42), (12, -154), (18, 148), (20, -130), (28, 160), (30, -26), (42, 84), (44, 58), (50, 118), (52, -48), (63, -30), (66, -130), (68, -18), (70, -97), (78, 140), (98, -60), (102, 27), (110, -12), (117, -26), (130, -124), (153, -18), (154, -100), (170, 18), (175, -36), (182, 26), (231, 36), (238, -36), (242, 48), (245, 30), (273, -18), (275, 3), (286, -42), (338, 42), (363, -3), (385, 18), (455, 26), (595, 18)] := by
  change add (mul [(1, -12)] (minor tbl 0x6314320)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x4314320, [(1, 3)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 48), (12, -154), (18, 148), (20, -142), (28, 160), (30, -26), (42, 84), (44, 67), (50, 124), (52, -48), (63, -30), (66, -142), (68, -18), (70, -97), (78, 140), (98, -60), (102, 27), (117, -26), (130, -124), (153, -18), (154, -100), (170, 18), (175, -36), (182, 26), (231, 36), (238, -36), (242, 42), (245, 30), (273, -18), (286, -42), (338, 42), (385, 18), (455, 26), (595, 18)] := by
  change add (mul [(1, 3)] (minor tbl 0x4314320)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x6316510, [(1, 18)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 48), (12, -154), (18, 148), (20, -178), (28, 196), (30, -26), (42, 12), (44, 67), (50, 124), (52, -12), (63, -30), (66, -142), (68, -18), (70, -61), (78, 140), (98, -96), (102, 27), (117, -26), (130, -124), (147, 18), (153, -18), (154, -100), (170, 54), (175, -36), (182, 44), (231, 36), (242, 42), (245, 30), (273, -18), (286, -42), (338, 42), (385, 18), (442, -36), (455, 26)] := by
  change add (mul [(1, 18)] (minor tbl 0x6316510)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5416410, [(1, -18)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 48), (12, -154), (18, 148), (20, -178), (28, 196), (30, -26), (42, 12), (44, 67), (50, 124), (52, -48), (63, -30), (66, -142), (68, -18), (70, -61), (78, 140), (98, -96), (102, 27), (117, -26), (130, -124), (147, 18), (153, -18), (154, -100), (170, 54), (175, -36), (182, 26), (231, 36), (242, 42), (245, 30), (273, -18), (286, -42), (338, 42), (385, 18), (455, 26)] := by
  change add (mul [(1, -18)] (minor tbl 0x5416410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5316410, [(1, -12)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 24), (12, -154), (18, 148), (20, -154), (28, 220), (30, -26), (42, 12), (44, 91), (50, 124), (52, -84), (63, -30), (66, -142), (68, 6), (70, -85), (78, 140), (98, -96), (102, 27), (117, -26), (130, -148), (147, 18), (153, -18), (154, -88), (170, 66), (175, -36), (182, 2), (231, 36), (242, 42), (245, 30), (273, -18), (286, -42), (338, 66), (374, -24), (385, 18), (455, 38)] := by
  change add (mul [(1, -12)] (minor tbl 0x5316410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x4316410, [(1, 24)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 72), (12, -154), (18, 148), (20, -202), (28, 172), (30, -26), (42, 12), (44, 43), (50, 124), (52, -12), (63, -30), (66, -142), (68, -42), (70, -37), (78, 140), (98, -96), (102, 27), (117, -26), (130, -148), (147, 18), (153, -18), (154, -112), (170, 42), (175, -36), (182, 2), (231, 36), (242, 42), (245, 30), (273, -18), (286, -42), (338, 66), (374, 24), (385, 18), (455, 38)] := by
  change add (mul [(1, 24)] (minor tbl 0x4316410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5216410, [(1, -36)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(12, -82), (18, 148), (20, -130), (28, 244), (30, -26), (42, -60), (44, -65), (50, 124), (52, -12), (63, -30), (66, -142), (68, 30), (70, -1), (78, 68), (98, -96), (102, 63), (117, -26), (130, -148), (147, 18), (153, -18), (154, -112), (170, -30), (175, -36), (182, -70), (231, 36), (242, 42), (245, 30), (273, 18), (286, 30), (338, 66), (374, 24), (385, 18), (455, 38)] := by
  change add (mul [(1, -36)] (minor tbl 0x5216410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x4216410, [(1, 15)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 30), (12, -112), (18, 148), (20, -160), (28, 214), (30, -26), (42, -30), (44, -20), (50, 124), (52, -12), (63, -30), (66, -142), (70, -16), (78, 68), (98, -96), (102, 48), (117, -26), (130, -148), (147, 18), (153, -18), (154, -112), (175, -36), (182, -70), (231, 36), (242, 42), (245, 30), (273, 18), (286, 30), (338, 66), (374, 24), (385, 18), (455, 38)] := by
  change add (mul [(1, 15)] (minor tbl 0x4216410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x5415410, [(1, 14)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 30), (12, -112), (18, 148), (20, -160), (28, 214), (30, -26), (42, -30), (44, -20), (50, 124), (52, 72), (63, -30), (66, -142), (70, -16), (78, 68), (98, -96), (102, 48), (117, -26), (130, -148), (147, 18), (153, -18), (154, -112), (175, -36), (182, -70), (231, 36), (242, 42), (245, 30), (273, 18), (286, 30), (338, 38), (374, 24), (385, 18), (455, 38)] := by
  change add (mul [(1, 14)] (minor tbl 0x5415410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x6315410, [(1, -12)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 30), (12, -136), (18, 148), (20, -160), (28, 214), (30, -26), (42, -42), (44, 4), (50, 124), (52, 72), (63, -30), (66, -142), (70, -16), (78, 68), (98, -96), (102, 72), (117, -26), (130, -148), (147, 18), (153, -18), (154, -100), (175, -36), (182, -70), (231, 36), (242, 42), (245, 30), (273, 18), (286, 30), (338, 38), (385, 18), (455, 38)] := by
  change add (mul [(1, -12)] (minor tbl 0x6315410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x5315410, [(1, -11)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 30), (12, -169), (18, 148), (20, -160), (28, 214), (30, -26), (42, -42), (44, 37), (50, 124), (52, 50), (63, -30), (66, -142), (70, -16), (78, 90), (98, -96), (102, 72), (117, -26), (130, -159), (147, 18), (153, -18), (154, -100), (175, -36), (182, -70), (231, 36), (242, 42), (245, 30), (273, 18), (286, 30), (338, 38), (385, 18), (455, 38)] := by
  change add (mul [(1, -11)] (minor tbl 0x5315410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x4315410, [(1, 3)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 30), (12, -160), (18, 148), (20, -160), (28, 214), (30, -26), (42, -42), (44, 28), (50, 124), (52, 44), (63, -30), (66, -142), (70, -16), (78, 90), (98, -96), (102, 72), (117, -26), (130, -162), (147, 18), (153, -18), (154, -100), (175, -36), (182, -70), (231, 36), (242, 42), (245, 30), (273, 18), (286, 36), (338, 38), (385, 18), (455, 38)] := by
  change add (mul [(1, 3)] (minor tbl 0x4315410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x5215410, [(1, -9)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 30), (12, -160), (18, 148), (20, -133), (28, 187), (30, -26), (42, -42), (44, 28), (50, 124), (52, 26), (63, -30), (66, -142), (70, -16), (78, 81), (98, -96), (102, 72), (117, -26), (130, -162), (147, 18), (153, -18), (154, -100), (175, -36), (182, -52), (231, 36), (242, 42), (245, 30), (273, 18), (286, 36), (338, 38), (385, 18), (455, 38)] := by
  change add (mul [(1, -9)] (minor tbl 0x5215410)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x4215410, [(1, 7)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 30), (12, -160), (18, 148), (20, -154), (28, 208), (30, -26), (42, -42), (44, 28), (50, 124), (52, 12), (63, -30), (66, -142), (70, -16), (78, 74), (98, -96), (102, 72), (117, -26), (130, -148), (147, 18), (153, -18), (154, -100), (175, -36), (182, -52), (231, 36), (242, 42), (245, 30), (273, 18), (286, 36), (338, 38), (385, 18), (455, 38)] := by
  change add (mul [(1, 7)] (minor tbl 0x4215410)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x6316310, [(1, 19)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 30), (12, -160), (18, 148), (20, -154), (28, 208), (30, -26), (42, -42), (44, 28), (50, 86), (52, 12), (63, -30), (66, -142), (70, 60), (78, 74), (98, -134), (102, 72), (117, -26), (130, -72), (147, 18), (153, -18), (154, -100), (175, -36), (182, 24), (231, 36), (242, 42), (245, 30), (273, 18), (286, 36), (385, 18)] := by
  change add (mul [(1, 19)] (minor tbl 0x6316310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x6216310, [(1, 18)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 30), (12, -160), (18, 148), (20, -154), (28, 136), (30, -62), (42, -6), (44, 28), (50, 86), (52, 12), (63, -30), (66, -142), (70, 96), (78, 110), (98, -152), (102, 72), (110, 36), (117, -26), (130, -72), (147, 18), (153, -18), (154, -64), (175, -36), (182, 60), (231, 36), (242, 42), (245, 30)] := by
  change add (mul [(1, 18)] (minor tbl 0x6216310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x5216310, [(1, -30)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 90), (12, -160), (18, 88), (20, -214), (28, 226), (30, -2), (42, -126), (44, -32), (50, 86), (52, 12), (66, -82), (68, -60), (70, 96), (78, 110), (98, -152), (102, 132), (110, 6), (117, -26), (130, -72), (147, 18), (153, -18), (154, -64), (170, 60), (175, -36), (182, 60), (231, 36), (242, 42), (245, 30), (255, -30)] := by
  change add (mul [(1, -30)] (minor tbl 0x5216310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x4216310, [(1, 36)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 18), (12, -160), (18, 88), (20, -142), (28, 118), (30, -74), (42, -54), (44, 40), (50, 86), (52, 12), (66, -10), (68, 12), (70, 96), (78, 110), (98, -152), (102, 60), (110, 42), (117, -26), (130, -72), (147, 18), (153, -18), (154, 8), (170, -12), (175, -36), (182, 60), (242, -30), (245, 30), (255, 6)] := by
  change add (mul [(1, 36)] (minor tbl 0x4216310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x6215310, [(1, 30)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, -42), (12, -100), (18, 88), (20, -142), (28, 28), (30, -134), (42, -54), (44, 40), (50, 86), (52, 72), (66, -10), (68, 72), (70, 216), (78, 140), (98, -92), (110, 42), (117, -26), (130, -72), (147, 18), (153, -18), (154, 8), (170, -72), (175, -36), (242, -30), (255, 36)] := by
  change add (mul [(1, 30)] (minor tbl 0x6215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x5215310, [(1, -6)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, -12), (12, -124), (18, 82), (20, -154), (28, 16), (30, -122), (42, -42), (44, 40), (50, 86), (52, 72), (66, -10), (68, 72), (70, 210), (78, 140), (98, -92), (110, 42), (117, -26), (130, -72), (147, 18), (153, -18), (154, 8), (170, -72), (175, -36), (242, -30), (255, 36)] := by
  change add (mul [(1, -6)] (minor tbl 0x5215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4215310, [(1, -14)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 58), (12, -152), (18, 82), (20, -182), (28, -12), (30, -94), (42, -42), (44, 12), (50, 86), (52, 44), (66, -24), (68, 72), (70, 196), (78, 168), (98, -92), (110, 42), (117, -26), (130, -44), (147, 18), (153, -18), (154, 36), (170, -72), (175, -36), (195, -14), (242, -30), (255, 36)] := by
  change add (mul [(1, -14)] (minor tbl 0x4215310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x4314310, [(1, -15)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 88), (12, -152), (18, 82), (20, -242), (28, -12), (30, -94), (42, -42), (44, -48), (50, 116), (52, 44), (66, -24), (68, 72), (70, 196), (78, 168), (98, -92), (110, 12), (117, -26), (130, -44), (147, 18), (153, -18), (154, 36), (170, -72), (175, -36), (195, -14), (255, 36)] := by
  change add (mul [(1, -15)] (minor tbl 0x4314310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x6214310, [(1, -36)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 160), (12, -224), (18, 82), (20, -242), (28, 96), (30, -22), (42, -42), (44, -48), (50, 44), (52, -28), (66, -24), (70, 52), (78, 132), (98, -92), (102, 72), (110, 12), (117, -26), (130, 28), (147, 18), (153, -18), (154, 36), (195, -14)] := by
  change add (mul [(1, -36)] (minor tbl 0x6214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x5214310, [(1, 14)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 90), (12, -168), (18, 96), (20, -186), (28, 96), (30, -78), (42, -42), (44, -48), (50, 58), (66, -24), (70, 52), (78, 104), (98, -92), (102, 72), (110, 12), (117, -26), (147, 18), (153, -18), (154, 36)] := by
  change add (mul [(1, 14)] (minor tbl 0x5214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x4214310, [(1, 6)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 60), (12, -156), (18, 96), (20, -162), (28, 96), (30, -90), (42, -42), (44, -36), (50, 64), (66, -18), (70, 52), (78, 104), (98, -92), (102, 72), (117, -26), (147, 18), (153, -18), (154, 36)] := by
  change add (mul [(1, 6)] (minor tbl 0x4214310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x5216210, [(1, 18)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 60), (12, -120), (18, 60), (20, -162), (28, 60), (30, -90), (42, 30), (50, 64), (70, 52), (78, 104), (98, -56), (117, -26)] := by
  change add (mul [(1, 18)] (minor tbl 0x5216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, -28)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 116), (12, -232), (18, 116), (20, -162), (28, -52), (30, -90), (42, -26), (50, 64), (70, 52), (78, 104), (117, -26)] := by
  change add (mul [(1, -28)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x4215210, [(1, 26)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 64), (12, -128), (18, 64), (20, -110), (30, -64), (50, 64)] := by
  change add (mul [(1, 26)] (minor tbl 0x4215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 32)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(20, 18)] := by
  change add (mul [(1, 32)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x6d6991a0c0440000, scale := 18,
    factors := [(0, 0), (0, 0), (2, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 18) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes034566

#print axioms Core4Spokes034566.all_checked
#print axioms Core4Spokes034566.no_realization

namespace Core4Spokes035664

private abbrev tbl := table 7 7 0x4d7195a0c0440000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x3216210 = [(12, 2), (18, -2), (28, 2), (30, 2), (42, 1), (52, -2), (70, -2), (78, 2), (102, -4), (130, 2), (153, 1), (195, -1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x5216210 = [(12, 2), (18, -2), (28, -2), (42, 4), (52, 2), (66, -4), (78, 1), (98, 2), (99, 1), (147, -1), (182, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x6216210 = [(18, -2), (42, 4), (78, 4), (98, -2), (182, 4), (273, -2), (338, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x6214310 = [(8, -2), (12, 2), (28, -3), (30, -2), (50, 2), (68, 4), (70, 4), (102, -1), (170, -4), (175, -1), (255, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x6215310 = [(8, -2), (12, 2), (28, -3), (30, -2), (44, 2), (66, -2), (68, 2), (70, 4), (98, 2), (102, 1), (110, -2), (165, 1), (238, -2), (245, -1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4216310 = [(8, -2), (20, 2), (28, -3), (30, -2), (42, 2), (52, 2), (66, 2), (68, 2), (102, -2), (130, 1), (154, 2), (170, -2), (231, -1), (255, 1), (286, -2)] := by decide +kernel
private theorem minor_14 : minor tbl 0x5216310 = [(8, -2), (18, 2), (20, 2), (28, -3), (30, -2), (42, 4), (44, 2), (52, 2), (63, -1), (66, -2), (78, -2), (110, -2), (130, 1), (165, 1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x6216310 = [(28, -4), (30, -2), (42, 2), (70, 2), (98, -1), (102, 2), (130, 2), (182, 2), (238, 2), (357, -1), (442, -2), (455, -1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x6316310 = [(50, -2), (70, 4), (98, -2), (170, 4), (238, 4), (578, -2), (595, -2)] := by decide +kernel
private theorem minor_17 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x6215410 = [(20, -2), (28, 2), (44, -2), (66, -1), (68, 2), (70, -1), (98, 1), (102, 1), (110, 2), (238, -2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x6315410 = [(12, 2), (42, 1), (44, -4), (68, 2), (102, -2), (110, -1), (154, -1), (170, 1), (242, 2)] := by decide +kernel
private theorem minor_23 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x4216410 = [(8, 2), (12, -2), (20, -2), (28, -2), (42, 2), (52, 3), (68, -2), (70, -1), (102, -1), (170, 2)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5216410 = [(8, 2), (12, -2), (20, -2), (28, -2), (42, 2), (44, -2), (52, 3), (66, -1), (70, -1), (78, 2), (110, 2), (182, 2), (273, -1), (338, -2)] := by decide +kernel
private theorem minor_26 : minor tbl 0x4316410 = [(8, 2), (20, -2), (28, -2), (44, -2), (68, 1), (70, 2), (154, -1), (170, -1), (374, 2)] := by decide +kernel
private theorem minor_27 : minor tbl 0x5316410 = [(8, 2), (20, -2), (28, -2), (44, -4), (68, 3), (70, 2), (110, -1), (130, 2), (154, -1), (182, 2), (242, 2), (442, -2), (455, -1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x5416410 = [(44, -3), (52, 2), (68, 3), (182, 1), (442, -2)] := by decide +kernel
private theorem minor_29 : minor tbl 0x6416410 = [(8, -2), (28, 4), (68, 4), (98, -2), (238, 2), (578, -2)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5216510 = [(8, 2), (12, -2), (28, -4), (42, 2), (44, -2), (52, 3), (66, -1), (98, -1), (154, 2)] := by decide +kernel
private theorem minor_31 : minor tbl 0x5316510 = [(8, 2), (12, -2), (20, -2), (28, -2), (42, -1), (44, -2), (66, 2), (68, 3), (70, 2), (110, -1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x6316510 = [(20, -2), (28, 2), (42, -4), (68, 2), (70, 2), (98, -2), (110, 2), (147, 1), (154, 2), (238, 1), (374, -2), (385, -1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x5416510 = [(44, -3), (52, -2), (68, 3), (182, -1), (286, 2)] := by decide +kernel
private theorem minor_34 : minor tbl 0x6516510 = [(8, -2), (28, 4), (44, 4), (98, -2), (154, 2), (242, -2)] := by decide +kernel
private theorem minor_35 : minor tbl 0x4314320 = [(8, 2), (20, -4), (44, 3), (50, 2), (66, -4), (110, 4), (242, -2), (275, -1), (363, 1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x5314320 = [(8, 2), (12, 3), (18, -2), (20, -2), (28, -2), (52, -2), (66, -4), (70, 2), (78, 2), (99, 1), (110, 2), (130, -1), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x6514320 = [(12, -2), (18, 2), (28, 2), (52, -2), (68, 2), (70, -2), (78, -3), (102, 2), (130, 4), (153, -1), (170, -2), (238, -1), (338, 2), (442, -2), (595, 1), (663, 1), (845, -1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x4215320 = [(8, -2), (12, 2), (20, -3), (42, -2), (44, 2), (50, 2), (52, 2), (66, -2), (70, 4), (78, 1), (130, -2), (154, -2), (175, -1), (231, 1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x5215320 = [(8, -2), (12, 4), (18, -2), (28, -3), (42, -4), (63, 1), (70, 4), (98, 2), (245, -1)] := by decide +kernel
private theorem minor_40 : minor tbl 0x6215320 = [(8, -2), (12, 2), (42, -2), (44, 2), (52, -3), (66, 1), (68, 2), (70, 2), (102, -2), (110, -2), (130, 2), (182, 2), (238, -2), (357, 1), (455, -1)] := by decide +kernel
private theorem minor_41 : minor tbl 0x5415320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, -4), (117, 1), (130, 2), (154, -1), (182, 2), (455, -1)] := by decide +kernel
private theorem minor_42 : minor tbl 0x6415320 = [(20, 2), (44, -2), (50, -2), (52, -2), (66, 4), (68, 2), (78, -2), (102, -2), (110, -4), (130, 4), (170, 1), (242, 2), (275, 1), (286, -1), (338, 2), (363, -1), (442, -2), (663, 1), (845, -1)] := by decide +kernel

private def tail_43 : List WeightedMinor := []
private theorem value_43 : sumTerms tbl tail_43 = [] := rfl
private def tail_42 : List WeightedMinor := (0x6415320, [(1, 174)]) :: tail_43
private theorem value_42 : sumTerms tbl tail_42 = [(20, 348), (44, -348), (50, -348), (52, -348), (66, 696), (68, 348), (78, -348), (102, -348), (110, -696), (130, 696), (170, 174), (242, 348), (275, 174), (286, -174), (338, 348), (363, -174), (442, -348), (663, 174), (845, -174)] := by
  change add (mul [(1, 174)] (minor tbl 0x6415320)) (sumTerms tbl tail_43) = _
  rw [minor_42, value_43] <;> decide +kernel
private def tail_41 : List WeightedMinor := (0x5415320, [(1, 69)]) :: tail_42
private theorem value_41 : sumTerms tbl tail_41 = [(12, 138), (18, -138), (20, 486), (28, -138), (30, 69), (44, -486), (50, -486), (52, -348), (66, 834), (68, 348), (70, 138), (78, -624), (102, -348), (110, -696), (117, 69), (130, 834), (154, -69), (170, 174), (182, 138), (242, 348), (275, 174), (286, -174), (338, 348), (363, -174), (442, -348), (455, -69), (663, 174), (845, -174)] := by
  change add (mul [(1, 69)] (minor tbl 0x5415320)) (sumTerms tbl tail_42) = _
  rw [minor_41, value_42] <;> decide +kernel
private def tail_40 : List WeightedMinor := (0x6215320, [(1, -153)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(8, 306), (12, -168), (18, -138), (20, 486), (28, -138), (30, 69), (42, 306), (44, -792), (50, -486), (52, 111), (66, 681), (68, 42), (70, -168), (78, -624), (102, -42), (110, -390), (117, 69), (130, 528), (154, -69), (170, 174), (182, -168), (238, 306), (242, 348), (275, 174), (286, -174), (338, 348), (357, -153), (363, -174), (442, -348), (455, 84), (663, 174), (845, -174)] := by
  change add (mul [(1, -153)] (minor tbl 0x6215320)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x5215320, [(1, -57)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(8, 420), (12, -396), (18, -24), (20, 486), (28, 33), (30, 69), (42, 534), (44, -792), (50, -486), (52, 111), (63, -57), (66, 681), (68, 42), (70, -396), (78, -624), (98, -114), (102, -42), (110, -390), (117, 69), (130, 528), (154, -69), (170, 174), (182, -168), (238, 306), (242, 348), (245, 57), (275, 174), (286, -174), (338, 348), (357, -153), (363, -174), (442, -348), (455, 84), (663, 174), (845, -174)] := by
  change add (mul [(1, -57)] (minor tbl 0x5215320)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x4215320, [(1, -207)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, 834), (12, -810), (18, -24), (20, 1107), (28, 33), (30, 69), (42, 948), (44, -1206), (50, -900), (52, -303), (63, -57), (66, 1095), (68, 42), (70, -1224), (78, -831), (98, -114), (102, -42), (110, -390), (117, 69), (130, 942), (154, 345), (170, 174), (175, 207), (182, -168), (231, -207), (238, 306), (242, 348), (245, 57), (275, 174), (286, -174), (338, 348), (357, -153), (363, -174), (442, -348), (455, 84), (663, 174), (845, -174)] := by
  change add (mul [(1, -207)] (minor tbl 0x4215320)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x6514320, [(1, -174)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, 834), (12, -462), (18, -372), (20, 1107), (28, -315), (30, 69), (42, 948), (44, -1206), (50, -900), (52, 45), (63, -57), (66, 1095), (68, -306), (70, -876), (78, -309), (98, -114), (102, -390), (110, -390), (117, 69), (130, 246), (153, 174), (154, 345), (170, 522), (175, 207), (182, -168), (231, -207), (238, 480), (242, 348), (245, 57), (275, 174), (286, -174), (357, -153), (363, -174), (455, 84), (595, -174)] := by
  change add (mul [(1, -174)] (minor tbl 0x6514320)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x5314320, [(1, -24)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, 786), (12, -534), (18, -324), (20, 1155), (28, -267), (30, 69), (42, 948), (44, -1206), (50, -900), (52, 93), (63, -57), (66, 1191), (68, -306), (70, -924), (78, -357), (98, -114), (99, -24), (102, -390), (110, -438), (117, 69), (130, 270), (153, 174), (154, 297), (170, 522), (175, 207), (182, -168), (231, -207), (238, 480), (242, 348), (245, 57), (275, 174), (286, -174), (357, -153), (363, -174), (385, 24), (455, 84), (595, -174)] := by
  change add (mul [(1, -24)] (minor tbl 0x5314320)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x4314320, [(1, 174)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, 1134), (12, -534), (18, -324), (20, 459), (28, -267), (30, 69), (42, 948), (44, -684), (50, -552), (52, 93), (63, -57), (66, 495), (68, -306), (70, -924), (78, -357), (98, -114), (99, -24), (102, -390), (110, 258), (117, 69), (130, 270), (153, 174), (154, 297), (170, 522), (175, 207), (182, -168), (231, -207), (238, 480), (245, 57), (286, -174), (357, -153), (385, 24), (455, 84), (595, -174)] := by
  change add (mul [(1, 174)] (minor tbl 0x4314320)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x6516510, [(1, 150)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 834), (12, -534), (18, -324), (20, 459), (28, 333), (30, 69), (42, 948), (44, -84), (50, -552), (52, 93), (63, -57), (66, 495), (68, -306), (70, -924), (78, -357), (98, -414), (99, -24), (102, -390), (110, 258), (117, 69), (130, 270), (153, 174), (154, 597), (170, 522), (175, 207), (182, -168), (231, -207), (238, 480), (242, -300), (245, 57), (286, -174), (357, -153), (385, 24), (455, 84), (595, -174)] := by
  change add (mul [(1, 150)] (minor tbl 0x6516510)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x5416510, [(1, -246)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 834), (12, -534), (18, -324), (20, 459), (28, 333), (30, 69), (42, 948), (44, 654), (50, -552), (52, 585), (63, -57), (66, 495), (68, -1044), (70, -924), (78, -357), (98, -414), (99, -24), (102, -390), (110, 258), (117, 69), (130, 270), (153, 174), (154, 597), (170, 522), (175, 207), (182, 78), (231, -207), (238, 480), (242, -300), (245, 57), (286, -666), (357, -153), (385, 24), (455, 84), (595, -174)] := by
  change add (mul [(1, -246)] (minor tbl 0x5416510)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x6316510, [(1, 24)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 834), (12, -534), (18, -324), (20, 411), (28, 381), (30, 69), (42, 852), (44, 654), (50, -552), (52, 585), (63, -57), (66, 495), (68, -996), (70, -876), (78, -357), (98, -462), (99, -24), (102, -390), (110, 306), (117, 69), (130, 270), (147, 24), (153, 174), (154, 645), (170, 522), (175, 207), (182, 78), (231, -207), (238, 504), (242, -300), (245, 57), (286, -666), (357, -153), (374, -48), (455, 84), (595, -174)] := by
  change add (mul [(1, 24)] (minor tbl 0x6316510)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x5316510, [(1, -61)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, 712), (12, -412), (18, -324), (20, 533), (28, 503), (30, 69), (42, 913), (44, 776), (50, -552), (52, 585), (63, -57), (66, 373), (68, -1179), (70, -998), (78, -357), (98, -462), (99, -24), (102, -390), (110, 367), (117, 69), (130, 270), (147, 24), (153, 174), (154, 645), (170, 522), (175, 207), (182, 78), (231, -207), (238, 504), (242, -300), (245, 57), (286, -666), (357, -153), (374, -48), (455, 84), (595, -174)] := by
  change add (mul [(1, -61)] (minor tbl 0x5316510)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5216510, [(1, -144)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 424), (12, -124), (18, -324), (20, 533), (28, 1079), (30, 69), (42, 625), (44, 1064), (50, -552), (52, 153), (63, -57), (66, 517), (68, -1179), (70, -998), (78, -357), (98, -318), (99, -24), (102, -390), (110, 367), (117, 69), (130, 270), (147, 24), (153, 174), (154, 357), (170, 522), (175, 207), (182, 78), (231, -207), (238, 504), (242, -300), (245, 57), (286, -666), (357, -153), (374, -48), (455, 84), (595, -174)] := by
  change add (mul [(1, -144)] (minor tbl 0x5216510)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x6416410, [(1, 87)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 250), (12, -124), (18, -324), (20, 533), (28, 1427), (30, 69), (42, 625), (44, 1064), (50, -552), (52, 153), (63, -57), (66, 517), (68, -831), (70, -998), (78, -357), (98, -492), (99, -24), (102, -390), (110, 367), (117, 69), (130, 270), (147, 24), (153, 174), (154, 357), (170, 522), (175, 207), (182, 78), (231, -207), (238, 678), (242, -300), (245, 57), (286, -666), (357, -153), (374, -48), (455, 84), (578, -174), (595, -174)] := by
  change add (mul [(1, 87)] (minor tbl 0x6416410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x5416410, [(1, -84)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 250), (12, -124), (18, -324), (20, 533), (28, 1427), (30, 69), (42, 625), (44, 1316), (50, -552), (52, -15), (63, -57), (66, 517), (68, -1083), (70, -998), (78, -357), (98, -492), (99, -24), (102, -390), (110, 367), (117, 69), (130, 270), (147, 24), (153, 174), (154, 357), (170, 522), (175, 207), (182, -6), (231, -207), (238, 678), (242, -300), (245, 57), (286, -666), (357, -153), (374, -48), (442, 168), (455, 84), (578, -174), (595, -174)] := by
  change add (mul [(1, -84)] (minor tbl 0x5416410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x5316410, [(1, 237)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 724), (12, -124), (18, -324), (20, 59), (28, 953), (30, 69), (42, 625), (44, 368), (50, -552), (52, -15), (63, -57), (66, 517), (68, -372), (70, -524), (78, -357), (98, -492), (99, -24), (102, -390), (110, 130), (117, 69), (130, 744), (147, 24), (153, 174), (154, 120), (170, 522), (175, 207), (182, 468), (231, -207), (238, 678), (242, 174), (245, 57), (286, -666), (357, -153), (374, -48), (442, -306), (455, -153), (578, -174), (595, -174)] := by
  change add (mul [(1, 237)] (minor tbl 0x5316410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x4316410, [(1, 24)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 772), (12, -124), (18, -324), (20, 11), (28, 905), (30, 69), (42, 625), (44, 320), (50, -552), (52, -15), (63, -57), (66, 517), (68, -348), (70, -476), (78, -357), (98, -492), (99, -24), (102, -390), (110, 130), (117, 69), (130, 744), (147, 24), (153, 174), (154, 96), (170, 498), (175, 207), (182, 468), (231, -207), (238, 678), (242, 174), (245, 57), (286, -666), (357, -153), (442, -306), (455, -153), (578, -174), (595, -174)] := by
  change add (mul [(1, 24)] (minor tbl 0x4316410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5216410, [(1, 78)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 928), (12, -280), (18, -324), (20, -145), (28, 749), (30, 69), (42, 781), (44, 164), (50, -552), (52, 219), (63, -57), (66, 439), (68, -348), (70, -554), (78, -201), (98, -492), (99, -24), (102, -390), (110, 286), (117, 69), (130, 744), (147, 24), (153, 174), (154, 96), (170, 498), (175, 207), (182, 624), (231, -207), (238, 678), (242, 174), (245, 57), (273, -78), (286, -666), (338, -156), (357, -153), (442, -306), (455, -153), (578, -174), (595, -174)] := by
  change add (mul [(1, 78)] (minor tbl 0x5216410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x4216410, [(1, 103)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 1134), (12, -486), (18, -324), (20, -351), (28, 543), (30, 69), (42, 987), (44, 164), (50, -552), (52, 528), (63, -57), (66, 439), (68, -554), (70, -657), (78, -201), (98, -492), (99, -24), (102, -493), (110, 286), (117, 69), (130, 744), (147, 24), (153, 174), (154, 96), (170, 704), (175, 207), (182, 624), (231, -207), (238, 678), (242, 174), (245, 57), (273, -78), (286, -666), (338, -156), (357, -153), (442, -306), (455, -153), (578, -174), (595, -174)] := by
  change add (mul [(1, 103)] (minor tbl 0x4216410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x5415410, [(1, -39)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 1134), (12, -486), (18, -324), (20, -351), (28, 543), (30, 69), (42, 987), (44, 164), (50, -552), (52, 294), (63, -57), (66, 439), (68, -554), (70, -657), (78, -201), (98, -492), (99, -24), (102, -493), (110, 286), (117, 69), (130, 744), (147, 24), (153, 174), (154, 96), (170, 704), (175, 207), (182, 624), (231, -207), (238, 678), (242, 174), (245, 57), (273, -78), (286, -666), (338, -78), (357, -153), (442, -306), (455, -153), (578, -174), (595, -174)] := by
  change add (mul [(1, -39)] (minor tbl 0x5415410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x6315410, [(1, 58)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 1134), (12, -370), (18, -324), (20, -351), (28, 543), (30, 69), (42, 1045), (44, -68), (50, -552), (52, 294), (63, -57), (66, 439), (68, -438), (70, -657), (78, -201), (98, -492), (99, -24), (102, -609), (110, 228), (117, 69), (130, 744), (147, 24), (153, 174), (154, 38), (170, 762), (175, 207), (182, 624), (231, -207), (238, 678), (242, 290), (245, 57), (273, -78), (286, -666), (338, -78), (357, -153), (442, -306), (455, -153), (578, -174), (595, -174)] := by
  change add (mul [(1, 58)] (minor tbl 0x6315410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x5315410, [(1, 92)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 1134), (12, -94), (18, -324), (20, -351), (28, 543), (30, 69), (42, 1045), (44, -344), (50, -552), (52, 478), (63, -57), (66, 439), (68, -438), (70, -657), (78, -385), (98, -492), (99, -24), (102, -609), (110, 228), (117, 69), (130, 836), (147, 24), (153, 174), (154, 38), (170, 762), (175, 207), (182, 624), (231, -207), (238, 678), (242, 290), (245, 57), (273, -78), (286, -666), (338, -78), (357, -153), (442, -306), (455, -153), (578, -174), (595, -174)] := by
  change add (mul [(1, 92)] (minor tbl 0x5315410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x4315410, [(1, 126)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 1134), (12, 284), (18, -324), (20, -351), (28, 543), (30, 69), (42, 1045), (44, -722), (50, -552), (52, 226), (63, -57), (66, 439), (68, -438), (70, -657), (78, -385), (98, -492), (99, -24), (102, -609), (110, 228), (117, 69), (130, 710), (147, 24), (153, 174), (154, 38), (170, 762), (175, 207), (182, 624), (231, -207), (238, 678), (242, 290), (245, 57), (273, -78), (286, -414), (338, -78), (357, -153), (442, -306), (455, -153), (578, -174), (595, -174)] := by
  change add (mul [(1, 126)] (minor tbl 0x4315410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x6215410, [(1, -45)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 1134), (12, 284), (18, -324), (20, -261), (28, 453), (30, 69), (42, 1045), (44, -632), (50, -552), (52, 226), (63, -57), (66, 484), (68, -528), (70, -612), (78, -385), (98, -537), (99, -24), (102, -654), (110, 138), (117, 69), (130, 710), (147, 24), (153, 174), (154, 38), (170, 762), (175, 207), (182, 624), (231, -207), (238, 768), (242, 290), (245, 57), (273, -78), (286, -414), (338, -78), (357, -153), (442, -306), (455, -153), (578, -174), (595, -174)] := by
  change add (mul [(1, -45)] (minor tbl 0x6215410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x5215410, [(1, 57)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 1134), (12, 284), (18, -324), (20, -432), (28, 624), (30, 69), (42, 1045), (44, -632), (50, -552), (52, 340), (63, -57), (66, 484), (68, -528), (70, -612), (78, -328), (98, -537), (99, -24), (102, -654), (110, 138), (117, 69), (130, 710), (147, 24), (153, 174), (154, 38), (170, 762), (175, 207), (182, 510), (231, -207), (238, 768), (242, 290), (245, 57), (273, -78), (286, -414), (338, -78), (357, -153), (442, -306), (455, -153), (578, -174), (595, -174)] := by
  change add (mul [(1, 57)] (minor tbl 0x5215410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x4215410, [(1, -70)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 1134), (12, 284), (18, -324), (20, -222), (28, 414), (30, 69), (42, 1045), (44, -632), (50, -552), (52, 480), (63, -57), (66, 484), (68, -528), (70, -612), (78, -258), (98, -537), (99, -24), (102, -654), (110, 138), (117, 69), (130, 570), (147, 24), (153, 174), (154, 38), (170, 762), (175, 207), (182, 510), (231, -207), (238, 768), (242, 290), (245, 57), (273, -78), (286, -414), (338, -78), (357, -153), (442, -306), (455, -153), (578, -174), (595, -174)] := by
  change add (mul [(1, -70)] (minor tbl 0x4215410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x6316310, [(1, -87)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 1134), (12, 284), (18, -324), (20, -222), (28, 414), (30, 69), (42, 1045), (44, -632), (50, -378), (52, 480), (63, -57), (66, 484), (68, -528), (70, -960), (78, -258), (98, -363), (99, -24), (102, -654), (110, 138), (117, 69), (130, 570), (147, 24), (153, 174), (154, 38), (170, 414), (175, 207), (182, 510), (231, -207), (238, 420), (242, 290), (245, 57), (273, -78), (286, -414), (338, -78), (357, -153), (442, -306), (455, -153)] := by
  change add (mul [(1, -87)] (minor tbl 0x6316310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x6216310, [(1, -153)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 1134), (12, 284), (18, -324), (20, -222), (28, 1026), (30, 375), (42, 739), (44, -632), (50, -378), (52, 480), (63, -57), (66, 484), (68, -528), (70, -1266), (78, -258), (98, -210), (99, -24), (102, -960), (110, 138), (117, 69), (130, 264), (147, 24), (153, 174), (154, 38), (170, 414), (175, 207), (182, 204), (231, -207), (238, 114), (242, 290), (245, 57), (273, -78), (286, -414), (338, -78)] := by
  change add (mul [(1, -153)] (minor tbl 0x6216310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x5216310, [(1, -57)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 1248), (12, 284), (18, -438), (20, -336), (28, 1197), (30, 489), (42, 511), (44, -746), (50, -378), (52, 366), (66, 598), (68, -528), (70, -1266), (78, -144), (98, -210), (99, -24), (102, -960), (110, 252), (117, 69), (130, 207), (147, 24), (153, 174), (154, 38), (165, -57), (170, 414), (175, 207), (182, 204), (231, -207), (238, 114), (242, 290), (245, 57), (273, -78), (286, -414), (338, -78)] := by
  change add (mul [(1, -57)] (minor tbl 0x5216310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4216310, [(1, -207)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 1662), (12, 284), (18, -438), (20, -750), (28, 1818), (30, 903), (42, 97), (44, -746), (50, -378), (52, -48), (66, 184), (68, -942), (70, -1266), (78, -144), (98, -210), (99, -24), (102, -546), (110, 252), (117, 69), (147, 24), (153, 174), (154, -376), (165, -57), (170, 828), (175, 207), (182, 204), (238, 114), (242, 290), (245, 57), (255, -207), (273, -78), (338, -78)] := by
  change add (mul [(1, -207)] (minor tbl 0x4216310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x6215310, [(1, 57)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 1548), (12, 398), (18, -438), (20, -750), (28, 1647), (30, 789), (42, 97), (44, -632), (50, -378), (52, -48), (66, 70), (68, -828), (70, -1038), (78, -144), (98, -96), (99, -24), (102, -489), (110, 138), (117, 69), (147, 24), (153, 174), (154, -376), (170, 828), (175, 207), (182, 204), (242, 290), (255, -207), (273, -78), (338, -78)] := by
  change add (mul [(1, 57)] (minor tbl 0x6215310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x5215310, [(1, -88)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 1988), (12, 46), (18, -526), (20, -926), (28, 1471), (30, 965), (42, 273), (44, -632), (50, -378), (52, -48), (66, 70), (68, -828), (70, -1126), (78, -144), (98, -96), (99, -24), (102, -489), (110, 138), (117, 69), (147, 24), (153, 174), (154, -376), (170, 828), (175, 207), (182, 204), (242, 290), (255, -207), (273, -78), (338, -78)] := by
  change add (mul [(1, -88)] (minor tbl 0x5215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4215310, [(1, -188)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 2928), (12, -330), (18, -526), (20, -1302), (28, 1095), (30, 1341), (42, 273), (44, -1008), (50, -378), (52, -424), (66, -118), (68, -828), (70, -1314), (78, 232), (98, -96), (99, -24), (102, -489), (110, 138), (117, 69), (130, 376), (147, 24), (153, 174), (170, 828), (175, 207), (182, 204), (195, -188), (242, 290), (255, -207), (273, -78), (338, -78)] := by
  change add (mul [(1, -188)] (minor tbl 0x4215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4314310, [(1, 145)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 2638), (12, -330), (18, -526), (20, -722), (28, 1095), (30, 1341), (42, 273), (44, -428), (50, -668), (52, -424), (66, -118), (68, -828), (70, -1314), (78, 232), (98, -96), (99, -24), (102, -489), (110, 428), (117, 69), (130, 376), (147, 24), (153, 174), (170, 828), (175, 207), (182, 204), (195, -188), (255, -207), (273, -78), (338, -78)] := by
  change add (mul [(1, 145)] (minor tbl 0x4314310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x6214310, [(1, 207)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 2224), (12, 84), (18, -526), (20, -722), (28, 474), (30, 927), (42, 273), (44, -428), (50, -254), (52, -424), (66, -118), (70, -486), (78, 232), (98, -96), (99, -24), (102, -696), (110, 428), (117, 69), (130, 376), (147, 24), (153, 174), (182, 204), (195, -188), (273, -78), (338, -78)] := by
  change add (mul [(1, 207)] (minor tbl 0x6214310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x5214310, [(1, 14)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 2154), (12, 140), (18, -512), (20, -666), (28, 474), (30, 871), (42, 273), (44, -428), (50, -240), (52, -396), (66, -118), (70, -486), (78, 204), (98, -96), (99, -24), (102, -696), (110, 428), (117, 69), (130, 348), (147, 24), (153, 174), (182, 204), (195, -174), (273, -78), (338, -78)] := by
  change add (mul [(1, 14)] (minor tbl 0x5214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x4214310, [(1, 214)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 1084), (12, 568), (18, -512), (20, 190), (28, 474), (30, 443), (42, 273), (50, -26), (52, -396), (66, 96), (70, -486), (78, 204), (98, -96), (99, -24), (102, -696), (117, 69), (130, 348), (147, 24), (153, 174), (182, 204), (195, -174), (273, -78), (338, -78)] := by
  change add (mul [(1, 214)] (minor tbl 0x4214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x6216210, [(1, -39)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 1084), (12, 568), (18, -434), (20, 190), (28, 474), (30, 443), (42, 117), (50, -26), (52, -396), (66, 96), (70, -486), (78, 48), (98, -18), (99, -24), (102, -696), (117, 69), (130, 348), (147, 24), (153, 174), (182, 48), (195, -174)] := by
  change add (mul [(1, -39)] (minor tbl 0x6216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x5216210, [(1, 24)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 1084), (12, 616), (18, -482), (20, 190), (28, 426), (30, 443), (42, 213), (50, -26), (52, -348), (70, -486), (78, 72), (98, 30), (102, -696), (117, 69), (130, 348), (153, 174), (195, -174)] := by
  change add (mul [(1, 24)] (minor tbl 0x5216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x3216210, [(1, -174)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 1084), (12, 268), (18, -134), (20, 190), (28, 78), (30, 95), (42, 39), (50, -26), (70, -138), (78, -276), (98, 30), (117, 69)] := by
  change add (mul [(1, -174)] (minor tbl 0x3216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, 15)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 1054), (12, 328), (18, -164), (20, 190), (28, 138), (30, 95), (42, 69), (50, -26), (70, -138), (78, -276), (117, 69)] := by
  change add (mul [(1, 15)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x4215210, [(1, -69)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 1192), (12, 52), (18, -26), (20, 52), (30, 26), (50, -26)] := by
  change add (mul [(1, -69)] (minor tbl 0x4215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -13)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 1218)] := by
  change add (mul [(1, -13)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x4d7195a0c0440000, scale := 1218,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 1218) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes035664

#print axioms Core4Spokes035664.all_checked
#print axioms Core4Spokes035664.no_realization

namespace Core4Spokes036564

private abbrev tbl := table 7 7 0x4d6999a0c0440000

private theorem minor_0 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x5216210 = [(12, 2), (18, -2), (28, -2), (42, 4), (66, -4), (68, 2), (98, 2), (99, 1), (102, 1), (147, -1), (238, -2)] := by decide +kernel
private theorem minor_2 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x6215310 = [(8, -2), (12, 2), (28, -3), (30, -2), (44, 2), (52, 2), (66, -2), (70, 4), (78, 1), (98, 2), (110, -2), (165, 1), (182, -2), (245, -1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x5216310 = [(8, -2), (18, 2), (20, 2), (28, -3), (30, -2), (42, 4), (44, 2), (63, -1), (66, -2), (68, 2), (102, -2), (110, -2), (165, 1), (170, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x6316310 = [(50, -2), (70, 4), (98, -2), (130, 4), (182, 4), (338, -2), (455, -2)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_10 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_11 : minor tbl 0x6215410 = [(20, -2), (28, 2), (44, -2), (66, -1), (68, 2), (70, -1), (98, 1), (102, 1), (110, 2), (238, -2)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_13 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x6315410 = [(12, 2), (42, 1), (44, -4), (68, 2), (102, -2), (110, -1), (154, -1), (170, 1), (242, 2)] := by decide +kernel
private theorem minor_15 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_16 : minor tbl 0x4216410 = [(8, 2), (12, -2), (20, -2), (28, -2), (42, 2), (68, 1), (70, -1), (102, -1), (170, 2)] := by decide +kernel
private theorem minor_17 : minor tbl 0x5316410 = [(8, 2), (20, -2), (28, -2), (44, -4), (52, 3), (70, 2), (110, -1), (130, 2), (154, -1), (182, 2), (242, 2), (338, -2), (455, -1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x5216510 = [(8, 2), (12, -2), (28, -4), (42, 2), (44, -2), (66, -1), (68, 3), (98, -1), (154, 2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x6316510 = [(20, -2), (28, 2), (42, -4), (52, 2), (70, 2), (98, -2), (110, 2), (147, 1), (154, 2), (182, 1), (286, -2), (385, -1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x5314320 = [(8, 2), (12, 3), (18, -2), (20, -2), (28, -2), (52, -2), (66, -4), (70, 2), (78, 2), (99, 1), (110, 2), (130, -1), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x5215320 = [(8, -2), (12, 4), (18, -2), (28, -3), (42, -4), (63, 1), (70, 4), (98, 2), (245, -1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x6515320 = [(12, -2), (18, 2), (28, 2), (52, 2), (66, 4), (68, -2), (70, -2), (78, -2), (99, -1), (102, -1), (110, -2), (154, -2), (170, 2), (182, 1), (385, 1)] := by decide +kernel

private def tail_23 : List WeightedMinor := []
private theorem value_23 : sumTerms tbl tail_23 = [] := rfl
private def tail_22 : List WeightedMinor := (0x6515320, [(1, 1)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(12, -2), (18, 2), (28, 2), (52, 2), (66, 4), (68, -2), (70, -2), (78, -2), (99, -1), (102, -1), (110, -2), (154, -2), (170, 2), (182, 1), (385, 1)] := by
  change add (mul [(1, 1)] (minor tbl 0x6515320)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x5215320, [(1, -2)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 4), (12, -10), (18, 6), (28, 8), (42, 8), (52, 2), (63, -2), (66, 4), (68, -2), (70, -10), (78, -2), (98, -4), (99, -1), (102, -1), (110, -2), (154, -2), (170, 2), (182, 1), (245, 2), (385, 1)] := by
  change add (mul [(1, -2)] (minor tbl 0x5215320)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x5314320, [(1, 4)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 12), (12, 2), (18, -2), (20, -8), (42, 8), (52, -6), (63, -2), (66, -12), (68, -2), (70, -2), (78, 6), (98, -4), (99, 3), (102, -1), (110, 6), (130, -4), (154, 6), (170, 2), (182, 1), (245, 2), (385, -3)] := by
  change add (mul [(1, 4)] (minor tbl 0x5314320)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x6316510, [(1, -3)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 12), (12, 2), (18, -2), (20, -2), (28, -6), (42, 20), (52, -12), (63, -2), (66, -12), (68, -2), (70, -8), (78, 6), (98, 2), (99, 3), (102, -1), (130, -4), (147, -3), (170, 2), (182, -2), (245, 2), (286, 6)] := by
  change add (mul [(1, -3)] (minor tbl 0x6316510)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x5216510, [(1, 1)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 14), (18, -2), (20, -2), (28, -10), (42, 22), (44, -2), (52, -12), (63, -2), (66, -13), (68, 1), (70, -8), (78, 6), (98, 1), (99, 3), (102, -1), (130, -4), (147, -3), (154, 2), (170, 2), (182, -2), (245, 2), (286, 6)] := by
  change add (mul [(1, 1)] (minor tbl 0x5216510)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x5316410, [(1, -4)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 6), (18, -2), (20, 6), (28, -2), (42, 22), (44, 14), (52, -24), (63, -2), (66, -13), (68, 1), (70, -16), (78, 6), (98, 1), (99, 3), (102, -1), (110, 4), (130, -12), (147, -3), (154, 6), (170, 2), (182, -10), (242, -8), (245, 2), (286, 6), (338, 8), (455, 4)] := by
  change add (mul [(1, -4)] (minor tbl 0x5316410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x4216410, [(1, -1)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 4), (12, 2), (18, -2), (20, 8), (42, 20), (44, 14), (52, -24), (63, -2), (66, -13), (70, -15), (78, 6), (98, 1), (99, 3), (110, 4), (130, -12), (147, -3), (154, 6), (182, -10), (242, -8), (245, 2), (286, 6), (338, 8), (455, 4)] := by
  change add (mul [(1, -1)] (minor tbl 0x4216410)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x5415410, [(1, 2)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 4), (12, 2), (18, -2), (20, 8), (42, 20), (44, 14), (52, -12), (63, -2), (66, -13), (70, -15), (78, 6), (98, 1), (99, 3), (110, 4), (130, -12), (147, -3), (154, 6), (182, -10), (242, -8), (245, 2), (286, 6), (338, 4), (455, 4)] := by
  change add (mul [(1, 2)] (minor tbl 0x5415410)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x6315410, [(1, 2)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 4), (12, 6), (18, -2), (20, 8), (42, 22), (44, 6), (52, -12), (63, -2), (66, -13), (68, 4), (70, -15), (78, 6), (98, 1), (99, 3), (102, -4), (110, 2), (130, -12), (147, -3), (154, 4), (170, 2), (182, -10), (242, -4), (245, 2), (286, 6), (338, 4), (455, 4)] := by
  change add (mul [(1, 2)] (minor tbl 0x6315410)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x5315410, [(1, 3)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 4), (12, 15), (18, -2), (20, 8), (42, 22), (44, -3), (52, -6), (63, -2), (66, -13), (68, 4), (70, -15), (98, 1), (99, 3), (102, -4), (110, 2), (130, -9), (147, -3), (154, 4), (170, 2), (182, -10), (242, -4), (245, 2), (286, 6), (338, 4), (455, 4)] := by
  change add (mul [(1, 3)] (minor tbl 0x5315410)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4315410, [(1, -3)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 4), (12, 6), (18, -2), (20, 8), (42, 22), (44, 6), (63, -2), (66, -13), (68, 4), (70, -15), (98, 1), (99, 3), (102, -4), (110, 2), (130, -6), (147, -3), (154, 4), (170, 2), (182, -10), (242, -4), (245, 2), (338, 4), (455, 4)] := by
  change add (mul [(1, -3)] (minor tbl 0x4315410)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x6215410, [(1, 3)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 4), (12, 6), (18, -2), (20, 2), (28, 6), (42, 22), (63, -2), (66, -16), (68, 10), (70, -18), (98, 4), (99, 3), (102, -1), (110, 8), (130, -6), (147, -3), (154, 4), (170, 2), (182, -10), (238, -6), (242, -4), (245, 2), (338, 4), (455, 4)] := by
  change add (mul [(1, 3)] (minor tbl 0x6215410)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x5215410, [(1, -3)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 4), (12, 6), (18, -2), (20, 11), (28, -3), (42, 22), (52, -6), (63, -2), (66, -16), (68, 10), (70, -18), (78, -3), (98, 4), (99, 3), (102, -1), (110, 8), (130, -6), (147, -3), (154, 4), (170, 2), (182, -4), (238, -6), (242, -4), (245, 2), (338, 4), (455, 4)] := by
  change add (mul [(1, -3)] (minor tbl 0x5215410)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4215410, [(1, -1)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 4), (12, 6), (18, -2), (20, 14), (28, -6), (42, 22), (52, -4), (63, -2), (66, -16), (68, 10), (70, -18), (78, -2), (98, 4), (99, 3), (102, -1), (110, 8), (130, -8), (147, -3), (154, 4), (170, 2), (182, -4), (238, -6), (242, -4), (245, 2), (338, 4), (455, 4)] := by
  change add (mul [(1, -1)] (minor tbl 0x4215410)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x6316310, [(1, 2)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 4), (12, 6), (18, -2), (20, 14), (28, -6), (42, 22), (50, -4), (52, -4), (63, -2), (66, -16), (68, 10), (70, -10), (78, -2), (99, 3), (102, -1), (110, 8), (147, -3), (154, 4), (170, 2), (182, 4), (238, -6), (242, -4), (245, 2)] := by
  change add (mul [(1, 2)] (minor tbl 0x6316310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x5216310, [(1, -2)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 8), (12, 6), (18, -6), (20, 10), (30, 4), (42, 14), (44, -4), (50, -4), (52, -4), (66, -12), (68, 6), (70, -10), (78, -2), (99, 3), (102, 3), (110, 12), (147, -3), (154, 4), (165, -2), (182, 4), (238, -6), (242, -4), (245, 2)] := by
  change add (mul [(1, -2)] (minor tbl 0x5216310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x6215310, [(1, 2)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 4), (12, 10), (18, -6), (20, 10), (28, -6), (42, 14), (50, -4), (66, -16), (68, 6), (70, -2), (98, 4), (99, 3), (102, 3), (110, 8), (147, -3), (154, 4), (238, -6), (242, -4)] := by
  change add (mul [(1, 2)] (minor tbl 0x6215310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4215310, [(1, 2)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -6), (12, 14), (18, -6), (20, 14), (28, -2), (30, -4), (42, 14), (44, 4), (50, -4), (52, 4), (66, -14), (68, 6), (78, -4), (98, 4), (99, 3), (102, 3), (110, 8), (130, -4), (147, -3), (195, 2), (238, -6), (242, -4)] := by
  change add (mul [(1, 2)] (minor tbl 0x4215310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x4314310, [(1, -2)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -2), (12, 14), (18, -6), (20, 6), (28, -2), (30, -4), (42, 14), (44, -4), (52, 4), (66, -14), (68, 6), (78, -4), (98, 4), (99, 3), (102, 3), (110, 4), (130, -4), (147, -3), (195, 2), (238, -6)] := by
  change add (mul [(1, -2)] (minor tbl 0x4314310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x5214310, [(1, -2)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 8), (12, 6), (18, -8), (20, -2), (28, -2), (30, 4), (42, 14), (44, -4), (50, -2), (66, -14), (68, 6), (98, 4), (99, 3), (102, 3), (110, 4), (147, -3), (238, -6)] := by
  change add (mul [(1, -2)] (minor tbl 0x5214310)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x4214310, [(1, 2)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -2), (12, 10), (18, -8), (20, 6), (28, -2), (42, 14), (66, -12), (68, 6), (98, 4), (99, 3), (102, 3), (147, -3), (238, -6)] := by
  change add (mul [(1, 2)] (minor tbl 0x4214310)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x5216210, [(1, -3)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, -2), (12, 4), (18, -2), (20, 6), (28, 4), (42, 2), (98, -2)] := by
  change add (mul [(1, -3)] (minor tbl 0x5216210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x5215210, [(1, -1)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(20, 6)] := by
  change add (mul [(1, -1)] (minor tbl 0x5215210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x4d6999a0c0440000, scale := 6,
    factors := [(0, 0), (0, 0), (2, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 6) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes036564

#print axioms Core4Spokes036564.all_checked
#print axioms Core4Spokes036564.no_realization

namespace Core4Spokes051364

private abbrev tbl := table 7 7 0x4d5985a140440000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3215210 = [(8, 2), (12, 3), (18, -6), (20, -2), (27, 1), (28, -2), (30, 2), (42, 2), (70, 2), (105, -1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x6216210 = [(78, 8), (117, -2), (338, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x6214310 = [(8, -2), (12, 2), (28, 2), (30, -2), (42, 1), (50, 2), (52, -3), (68, 2), (70, -2), (102, -2), (130, 4), (170, -2), (255, 1), (325, -1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x4216310 = [(8, -2), (12, 2), (20, 2), (30, -1), (52, -3), (68, 2), (78, 2), (102, -2), (170, -2), (255, 1), (286, 2), (429, -1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x6216310 = [(52, -4), (78, 4), (130, 2), (182, 2), (195, -1), (273, -1), (338, -1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_14 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_15 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_16 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x6315410 = [(12, 2), (44, -4), (68, 2), (78, 1), (102, -2), (110, -1), (170, 1), (242, 2), (286, -1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x5216510 = [(8, 2), (12, 1), (28, -2), (44, -2), (52, -2), (66, -1), (78, 2), (154, 2), (182, -1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x5316510 = [(8, 2), (12, -2), (20, -2), (28, 3), (44, -2), (52, -2), (66, 2), (78, -1), (110, -1), (130, 2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x6516510 = [(8, -2), (44, 4), (52, 4), (242, -2), (286, 2), (338, -2)] := by decide +kernel
private theorem minor_22 : minor tbl 0x4314320 = [(8, 2), (20, -4), (44, 3), (50, 2), (66, -4), (110, 4), (242, -2), (275, -1), (363, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x5314320 = [(8, 2), (12, 3), (18, -2), (20, -2), (28, -2), (52, -2), (66, -4), (70, 2), (78, 2), (99, 1), (110, 2), (130, -1), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5414320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, 2), (130, -4), (154, -1), (286, 2), (325, 1), (429, -1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x4215320 = [(8, -2), (12, 2), (20, -3), (42, -2), (44, 2), (50, 2), (52, 2), (66, -2), (70, 4), (78, 1), (130, -2), (154, -2), (175, -1), (231, 1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x6415320 = [(12, -2), (20, 2), (28, 2), (30, 2), (42, -2), (44, -2), (50, -2), (66, 3), (70, 1), (110, -4), (130, 2), (182, -2), (195, -1), (242, 2), (273, 1), (275, 1), (363, -1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x6515320 = [(12, -4), (18, 1), (28, 4), (30, 2), (42, -2), (66, 4), (70, -2), (98, 1), (99, -1), (110, -2), (154, -2), (385, 1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x5216320 = [(12, 2), (18, -6), (27, 1), (28, -2), (30, 2), (42, 2), (44, 2), (52, -2), (66, 1), (70, 2), (78, 2), (105, -1), (110, -2), (182, -1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x4316320 = [(20, -2), (42, -2), (44, 2), (50, 2), (52, 2), (66, -2), (68, -2), (70, 4), (102, 2), (130, -2), (154, -2), (170, -1), (175, -1), (231, 1), (286, 1)] := by decide +kernel

private def tail_30 : List WeightedMinor := []
private theorem value_30 : sumTerms tbl tail_30 = [] := rfl
private def tail_29 : List WeightedMinor := (0x4316320, [(1, 18)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(20, -36), (42, -36), (44, 36), (50, 36), (52, 36), (66, -36), (68, -36), (70, 72), (102, 36), (130, -36), (154, -36), (170, -18), (175, -18), (231, 18), (286, 18)] := by
  change add (mul [(1, 18)] (minor tbl 0x4316320)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x5216320, [(1, -8)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(12, -16), (18, 48), (20, -36), (27, -8), (28, 16), (30, -16), (42, -52), (44, 20), (50, 36), (52, 52), (66, -44), (68, -36), (70, 56), (78, -16), (102, 36), (105, 8), (110, 16), (130, -36), (154, -36), (170, -18), (175, -18), (182, 8), (231, 18), (286, 18)] := by
  change add (mul [(1, -8)] (minor tbl 0x5216320)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x6515320, [(1, 2)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(12, -24), (18, 50), (20, -36), (27, -8), (28, 24), (30, -12), (42, -56), (44, 20), (50, 36), (52, 52), (66, -36), (68, -36), (70, 52), (78, -16), (98, 2), (99, -2), (102, 36), (105, 8), (110, 12), (130, -36), (154, -40), (170, -18), (175, -18), (182, 8), (231, 18), (286, 18), (385, 2)] := by
  change add (mul [(1, 2)] (minor tbl 0x6515320)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x6415320, [(1, -6)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(12, -12), (18, 50), (20, -48), (27, -8), (28, 12), (30, -24), (42, -44), (44, 32), (50, 48), (52, 52), (66, -54), (68, -36), (70, 46), (78, -16), (98, 2), (99, -2), (102, 36), (105, 8), (110, 36), (130, -48), (154, -40), (170, -18), (175, -18), (182, 20), (195, 6), (231, 18), (242, -12), (273, -6), (275, -6), (286, 18), (363, 6), (385, 2)] := by
  change add (mul [(1, -6)] (minor tbl 0x6415320)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x4215320, [(1, -18)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 36), (12, -48), (18, 50), (20, 6), (27, -8), (28, 12), (30, -24), (42, -8), (44, -4), (50, 12), (52, 16), (66, -18), (68, -36), (70, -26), (78, -34), (98, 2), (99, -2), (102, 36), (105, 8), (110, 36), (130, -12), (154, -4), (170, -18), (182, 20), (195, 6), (242, -12), (273, -6), (275, -6), (286, 18), (363, 6), (385, 2)] := by
  change add (mul [(1, -18)] (minor tbl 0x4215320)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5414320, [(1, -2)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 36), (12, -52), (18, 54), (20, 2), (27, -8), (28, 16), (30, -26), (42, -8), (50, 16), (52, 16), (66, -22), (68, -36), (70, -30), (78, -38), (98, 2), (99, -2), (102, 36), (105, 8), (110, 36), (130, -4), (154, -2), (170, -18), (182, 20), (195, 6), (242, -12), (273, -6), (275, -6), (286, 14), (325, -2), (363, 6), (385, 2), (429, 2)] := by
  change add (mul [(1, -2)] (minor tbl 0x5414320)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x5314320, [(1, 2)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 40), (12, -46), (18, 50), (20, -2), (27, -8), (28, 12), (30, -26), (42, -8), (50, 16), (52, 12), (66, -30), (68, -36), (70, -26), (78, -34), (98, 2), (102, 36), (105, 8), (110, 40), (130, -6), (154, 2), (170, -18), (182, 20), (195, 6), (242, -12), (273, -6), (275, -6), (286, 14), (325, -2), (363, 6), (429, 2)] := by
  change add (mul [(1, 2)] (minor tbl 0x5314320)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x4314320, [(1, -6)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 28), (12, -46), (18, 50), (20, 22), (27, -8), (28, 12), (30, -26), (42, -8), (44, -18), (50, 4), (52, 12), (66, -6), (68, -36), (70, -26), (78, -34), (98, 2), (102, 36), (105, 8), (110, 16), (130, -6), (154, 2), (170, -18), (182, 20), (195, 6), (273, -6), (286, 14), (325, -2), (429, 2)] := by
  change add (mul [(1, -6)] (minor tbl 0x4314320)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x6516510, [(1, 6)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 16), (12, -46), (18, 50), (20, 22), (27, -8), (28, 12), (30, -26), (42, -8), (44, 6), (50, 4), (52, 36), (66, -6), (68, -36), (70, -26), (78, -34), (98, 2), (102, 36), (105, 8), (110, 16), (130, -6), (154, 2), (170, -18), (182, 20), (195, 6), (242, -12), (273, -6), (286, 26), (325, -2), (338, -12), (429, 2)] := by
  change add (mul [(1, 6)] (minor tbl 0x6516510)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x5316510, [(1, -4)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 8), (12, -38), (18, 50), (20, 30), (27, -8), (30, -26), (42, -8), (44, 14), (50, 4), (52, 44), (66, -14), (68, -36), (70, -26), (78, -30), (98, 2), (102, 36), (105, 8), (110, 20), (130, -14), (154, 2), (170, -18), (182, 20), (195, 6), (242, -12), (273, -6), (286, 26), (325, -2), (338, -12), (429, 2)] := by
  change add (mul [(1, -4)] (minor tbl 0x5316510)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x5216510, [(1, 16)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 40), (12, -22), (18, 50), (20, 30), (27, -8), (28, -32), (30, -26), (42, -8), (44, -18), (50, 4), (52, 12), (66, -30), (68, -36), (70, -26), (78, 2), (98, 2), (102, 36), (105, 8), (110, 20), (130, -14), (154, 34), (170, -18), (182, 4), (195, 6), (242, -12), (273, -6), (286, 26), (325, -2), (338, -12), (429, 2)] := by
  change add (mul [(1, 16)] (minor tbl 0x5216510)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x5415410, [(1, -8)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 40), (12, -22), (18, 50), (20, 30), (27, -8), (28, -32), (30, -26), (42, -8), (44, -18), (50, 4), (52, -36), (66, -30), (68, -36), (70, -26), (78, 2), (98, 2), (102, 36), (105, 8), (110, 20), (130, -14), (154, 34), (170, -18), (182, 4), (195, 6), (242, -12), (273, -6), (286, 26), (325, -2), (338, 4), (429, 2)] := by
  change add (mul [(1, -8)] (minor tbl 0x5415410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x6315410, [(1, 18)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 40), (12, 14), (18, 50), (20, 30), (27, -8), (28, -32), (30, -26), (42, -8), (44, -90), (50, 4), (52, -36), (66, -30), (70, -26), (78, 20), (98, 2), (105, 8), (110, 2), (130, -14), (154, 34), (182, 4), (195, 6), (242, 24), (273, -6), (286, 8), (325, -2), (338, 4), (429, 2)] := by
  change add (mul [(1, 18)] (minor tbl 0x6315410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x5315410, [(1, 12)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 40), (12, 50), (18, 50), (20, 30), (27, -8), (28, -32), (30, -26), (42, -8), (44, -126), (50, 4), (52, -12), (66, -30), (70, -26), (78, -4), (98, 2), (105, 8), (110, 2), (130, -2), (154, 34), (182, 4), (195, 6), (242, 24), (273, -6), (286, 8), (325, -2), (338, 4), (429, 2)] := by
  change add (mul [(1, 12)] (minor tbl 0x5315410)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x4315410, [(1, -6)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 40), (12, 32), (18, 50), (20, 30), (27, -8), (28, -32), (30, -26), (42, -8), (44, -108), (50, 4), (66, -30), (70, -26), (78, -4), (98, 2), (105, 8), (110, 2), (130, 4), (154, 34), (182, 4), (195, 6), (242, 24), (273, -6), (286, -4), (325, -2), (338, 4), (429, 2)] := by
  change add (mul [(1, -6)] (minor tbl 0x4315410)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x5215410, [(1, -4)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 40), (12, 32), (18, 50), (20, 42), (27, -8), (28, -44), (30, -26), (42, -8), (44, -108), (50, 4), (52, -8), (66, -30), (70, -26), (78, -8), (98, 2), (105, 8), (110, 2), (130, 4), (154, 34), (182, 12), (195, 6), (242, 24), (273, -6), (286, -4), (325, -2), (338, 4), (429, 2)] := by
  change add (mul [(1, -4)] (minor tbl 0x5215410)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4215410, [(1, -4)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 40), (12, 32), (18, 50), (20, 54), (27, -8), (28, -56), (30, -26), (42, -8), (44, -108), (50, 4), (66, -30), (70, -26), (78, -4), (98, 2), (105, 8), (110, 2), (130, -4), (154, 34), (182, 12), (195, 6), (242, 24), (273, -6), (286, -4), (325, -2), (338, 4), (429, 2)] := by
  change add (mul [(1, -4)] (minor tbl 0x4215410)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x6216310, [(1, -6)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 40), (12, 32), (18, 50), (20, 54), (27, -8), (28, -56), (30, -26), (42, -8), (44, -108), (50, 4), (52, 24), (66, -30), (70, -26), (78, -28), (98, 2), (105, 8), (110, 2), (130, -16), (154, 34), (195, 12), (242, 24), (286, -4), (325, -2), (338, 10), (429, 2)] := by
  change add (mul [(1, -6)] (minor tbl 0x6216310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x4216310, [(1, 2)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 36), (12, 36), (18, 50), (20, 58), (27, -8), (28, -56), (30, -28), (42, -8), (44, -108), (50, 4), (52, 18), (66, -30), (68, 4), (70, -26), (78, -24), (98, 2), (102, -4), (105, 8), (110, 2), (130, -16), (154, 34), (170, -4), (195, 12), (242, 24), (255, 2), (325, -2), (338, 10)] := by
  change add (mul [(1, 2)] (minor tbl 0x4216310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x5215310, [(1, 9)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, -9), (12, 72), (18, 59), (20, 76), (27, -8), (28, -38), (30, -46), (42, -26), (44, -108), (50, 4), (52, 18), (66, -30), (68, 4), (70, -17), (78, -24), (98, 2), (102, -4), (105, 8), (110, 2), (130, -16), (154, 34), (170, -4), (195, 12), (242, 24), (255, 2), (325, -2), (338, 10)] := by
  change add (mul [(1, 9)] (minor tbl 0x5215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4215310, [(1, 17)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, -94), (12, 106), (18, 59), (20, 110), (27, -8), (28, -4), (30, -80), (42, -26), (44, -74), (50, 4), (52, 52), (66, -13), (68, 4), (78, -58), (98, 2), (102, -4), (105, 8), (110, 2), (130, -50), (170, -4), (195, 29), (242, 24), (255, 2), (325, -2), (338, 10)] := by
  change add (mul [(1, 17)] (minor tbl 0x4215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4314310, [(1, 12)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, -118), (12, 106), (18, 59), (20, 158), (27, -8), (28, -4), (30, -80), (42, -26), (44, -26), (50, -20), (52, 52), (66, -13), (68, 4), (78, -58), (98, 2), (102, -4), (105, 8), (110, 26), (130, -50), (170, -4), (195, 29), (255, 2), (325, -2), (338, 10)] := by
  change add (mul [(1, 12)] (minor tbl 0x4314310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x6214310, [(1, -2)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, -114), (12, 102), (18, 59), (20, 158), (27, -8), (28, -8), (30, -76), (42, -28), (44, -26), (50, -24), (52, 58), (66, -13), (70, 4), (78, -58), (98, 2), (105, 8), (110, 26), (130, -58), (195, 29), (338, 10)] := by
  change add (mul [(1, -2)] (minor tbl 0x6214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x5214310, [(1, -29)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 31), (12, -14), (18, 30), (20, 42), (27, -8), (28, -8), (30, 40), (42, -28), (44, -26), (50, -53), (66, -13), (70, 4), (98, 2), (105, 8), (110, 26), (338, 10)] := by
  change add (mul [(1, -29)] (minor tbl 0x5214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4214310, [(1, 13)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -34), (12, 12), (18, 30), (20, 94), (27, -8), (28, -8), (30, 14), (42, -28), (50, -40), (70, 4), (98, 2), (105, 8), (338, 10)] := by
  change add (mul [(1, 13)] (minor tbl 0x4214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x6216210, [(1, 5)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -34), (12, 12), (18, 30), (20, 94), (27, -8), (28, -8), (30, 14), (42, -28), (50, -40), (70, 4), (78, 40), (98, 2), (105, 8), (117, -10)] := by
  change add (mul [(1, 5)] (minor tbl 0x6216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x5215210, [(1, 1)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, -36), (12, 16), (18, 28), (20, 94), (27, -8), (28, -4), (30, 14), (42, -26), (50, -40), (70, 4), (78, 40), (105, 8), (117, -10)] := by
  change add (mul [(1, 1)] (minor tbl 0x5215210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x4215210, [(1, 10)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -56), (12, 56), (18, 8), (20, 114), (27, -8), (28, 16), (30, 24), (42, -16), (50, -40), (70, -16), (105, 8)] := by
  change add (mul [(1, 10)] (minor tbl 0x4215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3215210, [(1, 8)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, -40), (12, 80), (18, -40), (20, 98), (30, 40), (50, -40)] := by
  change add (mul [(1, 8)] (minor tbl 0x3215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -20)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(20, 18)] := by
  change add (mul [(1, -20)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x4d5985a140440000, scale := 18,
    factors := [(0, 0), (0, 0), (2, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 18) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes051364

#print axioms Core4Spokes051364.all_checked
#print axioms Core4Spokes051364.no_realization

namespace Core4Spokes054306

private abbrev tbl := table 7 7 0x615991a140440000

private theorem minor_0 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x4316410 = [(20, -3), (28, 3), (52, -2), (130, 2), (286, -1)] := by decide +kernel

private def tail_4 : List WeightedMinor := []
private theorem value_4 : sumTerms tbl tail_4 = [] := rfl
private def tail_3 : List WeightedMinor := (0x4316410, [(1, 2)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(20, -6), (28, 6), (52, -4), (130, 4), (286, -2)] := by
  change add (mul [(1, 2)] (minor tbl 0x4316410)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5315410, [(1, 1)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(12, 3), (20, -6), (28, 6), (44, -3), (52, -2), (78, -2), (130, 5), (286, -2)] := by
  change add (mul [(1, 1)] (minor tbl 0x5315410)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x4315410, [(1, 1)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(12, 6), (20, -6), (28, 6), (44, -6), (52, -4), (78, -2), (130, 4)] := by
  change add (mul [(1, 1)] (minor tbl 0x4315410)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x4215410, [(1, -2)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(12, 6), (44, -6)] := by
  change add (mul [(1, -2)] (minor tbl 0x4215410)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x615991a140440000, scale := 6,
    factors := [(0, 0), (0, 0), (1, 5)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 6) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes054306

#print axioms Core4Spokes054306.all_checked
#print axioms Core4Spokes054306.no_realization

namespace Core4Spokes054366

private abbrev tbl := table 7 7 0x6d5991a140440000

private theorem minor_0 : minor tbl 0x4216210 = [(12, 2), (18, -2), (30, 2), (44, 2), (52, -2), (66, 1), (78, 2), (102, -4), (110, -2), (130, 2), (153, 1), (195, -1)] := by decide +kernel
private theorem minor_1 : minor tbl 0x5216210 = [(12, 2), (18, -2), (42, 2), (44, 2), (52, -2), (66, 1), (78, 2), (102, -4), (153, 1), (154, -2), (182, 2), (273, -1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x6216310 = [(30, -2), (42, 2), (52, -4), (78, 2), (110, 2), (130, 2), (154, -2), (182, 2), (273, -1), (286, 2), (338, -1), (715, -1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x4316310 = [(20, 2), (28, 2), (50, -2), (52, -2), (70, 1), (110, 2), (130, 2), (154, -2), (170, -4), (286, 2), (425, 1), (715, -1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x5316310 = [(20, 2), (28, 2), (30, 2), (42, -2), (50, -2), (52, -2), (70, 1), (78, 2), (130, 2), (170, -4), (195, -1), (425, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel

private def tail_10 : List WeightedMinor := []
private theorem value_10 : sumTerms tbl tail_10 = [] := rfl
private def tail_9 : List WeightedMinor := (0x5415410, [(1, 1)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(52, 6), (338, -2)] := by
  change add (mul [(1, 1)] (minor tbl 0x5415410)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x5316310, [(1, -2)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(20, -4), (28, -4), (30, -4), (42, 4), (50, 4), (52, 10), (70, -2), (78, -4), (130, -4), (170, 8), (195, 2), (338, -2), (425, -2)] := by
  change add (mul [(1, -2)] (minor tbl 0x5316310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x4316310, [(1, 2)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(30, -4), (42, 4), (52, 6), (78, -4), (110, 4), (154, -4), (195, 2), (286, 4), (338, -2), (715, -2)] := by
  change add (mul [(1, 2)] (minor tbl 0x4316310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x6216310, [(1, -2)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(52, 14), (78, -8), (130, -4), (182, -4), (195, 2), (273, 2)] := by
  change add (mul [(1, -2)] (minor tbl 0x6216310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x5215310, [(1, 2)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -10), (12, 8), (18, 2), (20, 4), (28, 4), (30, -4), (42, -4), (52, 14), (70, 2), (78, -8), (130, -4), (182, -4), (195, 2), (273, 2)] := by
  change add (mul [(1, 2)] (minor tbl 0x5215310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x4215310, [(1, -2)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(12, 4), (18, 2), (42, -4), (44, -4), (52, 10), (66, -2), (78, -4), (154, 4), (182, -4), (273, 2)] := by
  change add (mul [(1, -2)] (minor tbl 0x4215310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x5214310, [(1, -2)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 10), (12, -4), (20, -8), (30, 8), (42, -4), (44, -4), (50, -2), (52, 6), (66, -2), (130, 4), (154, 4), (182, -4), (195, -2), (273, 2)] := by
  change add (mul [(1, -2)] (minor tbl 0x5214310)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x4214310, [(1, 2)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(30, 4), (42, -4), (52, 6), (110, -4), (130, 4), (154, 4), (182, -4), (195, -2), (273, 2)] := by
  change add (mul [(1, 2)] (minor tbl 0x4214310)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x5216210, [(1, 2)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(12, 4), (18, -4), (30, 4), (44, 4), (52, 2), (66, 2), (78, 4), (102, -8), (110, -4), (130, 4), (153, 2), (195, -2)] := by
  change add (mul [(1, 2)] (minor tbl 0x5216210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x4216210, [(1, -2)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(52, 6)] := by
  change add (mul [(1, -2)] (minor tbl 0x4216210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x6d5991a140440000, scale := 6,
    factors := [(0, 0), (0, 0), (5, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 6) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes054366

#print axioms Core4Spokes054366.all_checked
#print axioms Core4Spokes054366.no_realization

namespace Core4Spokes054636

private abbrev tbl := table 7 7 0x677191a140440000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_2 : minor tbl 0x6216210 = [(18, -2), (66, 4), (78, 4), (242, -2), (286, 4), (338, -2), (429, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x6214310 = [(8, -2), (12, 2), (28, 2), (30, -2), (42, -2), (50, 2), (52, -3), (68, 2), (70, -2), (102, 1), (105, 1), (130, 4), (170, -2), (325, -1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4216310 = [(8, -2), (20, 2), (28, 2), (30, -2), (42, -2), (44, 2), (52, -3), (66, 2), (70, -2), (78, 2), (105, 1), (110, 1), (242, -2), (286, 2), (429, -1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x6316310 = [(50, -2), (130, 4), (170, 4), (338, -2), (442, 4), (578, -2), (1105, -2)] := by decide +kernel
private theorem minor_11 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_12 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_13 : minor tbl 0x6215410 = [(20, -2), (28, 4), (42, 1), (68, -2), (98, -2), (102, -1), (130, -1), (170, 2), (182, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_16 : minor tbl 0x4216410 = [(8, 2), (12, -2), (20, -2), (28, -2), (42, -1), (44, 3), (52, -2), (70, 2), (78, 2), (130, -1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x5216410 = [(8, 2), (12, -2), (20, -2), (44, 3), (52, -2), (68, -2), (78, 4), (102, -1), (130, -1), (170, 2), (286, -2), (338, 2), (507, -1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x4316410 = [(8, 2), (20, -2), (28, -2), (44, -2), (52, -2), (68, 3), (70, -1), (130, 2), (154, 2), (286, -1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x5416410 = [(28, 3), (52, 2), (68, -3), (182, -2), (338, 1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x5316510 = [(8, 2), (12, -2), (20, -2), (52, -2), (68, 1), (78, -1), (102, 2), (130, 2), (170, -1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x6316510 = [(20, -2), (52, 2), (68, 2), (78, -4), (130, 2), (170, 2), (338, -2), (442, 3), (507, 1), (578, -2), (1105, -1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x6516510 = [(8, -2), (52, 4), (68, 4), (338, -2), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_23 : minor tbl 0x5314320 = [(8, 2), (12, 3), (18, -2), (20, -2), (28, -2), (52, -2), (66, -4), (70, 2), (78, 2), (99, 1), (110, 2), (130, -1), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5414320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, 2), (130, -4), (154, -1), (286, 2), (325, 1), (429, -1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x6414320 = [(20, 2), (42, 2), (44, -4), (50, -2), (66, 2), (68, 2), (70, -4), (102, -2), (110, 2), (154, 2), (170, 1), (175, 1), (231, -1), (242, -1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x4215320 = [(8, -2), (12, 2), (20, -3), (42, -2), (44, 2), (50, 2), (52, 2), (66, -2), (70, 4), (78, 1), (130, -2), (154, -2), (175, -1), (231, 1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x5216320 = [(12, 2), (18, -2), (28, -2), (52, -2), (66, -4), (68, 2), (70, 2), (78, 2), (99, 1), (102, 1), (110, 2), (154, 2), (170, -2), (182, -1), (385, -1)] := by decide +kernel

private def tail_28 : List WeightedMinor := []
private theorem value_28 : sumTerms tbl tail_28 = [] := rfl
private def tail_27 : List WeightedMinor := (0x5216320, [(1, -45)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(12, -90), (18, 90), (28, 90), (52, 90), (66, 180), (68, -90), (70, -90), (78, -90), (99, -45), (102, -45), (110, -90), (154, -90), (170, 90), (182, 45), (385, 45)] := by
  change add (mul [(1, -45)] (minor tbl 0x5216320)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x4215320, [(1, 6)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -12), (12, -78), (18, 90), (20, -18), (28, 90), (42, -12), (44, 12), (50, 12), (52, 102), (66, 168), (68, -90), (70, -66), (78, -84), (99, -45), (102, -45), (110, -90), (130, -12), (154, -102), (170, 90), (175, -6), (182, 45), (231, 6), (385, 45)] := by
  change add (mul [(1, 6)] (minor tbl 0x4215320)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x6414320, [(1, 6)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, -12), (12, -78), (18, 90), (20, -6), (28, 90), (44, -12), (52, 102), (66, 180), (68, -78), (70, -90), (78, -84), (99, -45), (102, -57), (110, -78), (130, -12), (154, -90), (170, 96), (182, 45), (242, -6), (385, 45)] := by
  change add (mul [(1, 6)] (minor tbl 0x6414320)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5414320, [(1, 4)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, -12), (12, -70), (18, 82), (20, 2), (28, 82), (30, 4), (44, -20), (50, -8), (52, 102), (66, 188), (68, -78), (70, -82), (78, -76), (99, -45), (102, -57), (110, -78), (130, -28), (154, -94), (170, 96), (182, 45), (242, -6), (286, 8), (325, 4), (385, 45), (429, -4)] := by
  change add (mul [(1, 4)] (minor tbl 0x5414320)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x5314320, [(1, 45)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 78), (12, 65), (18, -8), (20, -88), (28, -8), (30, 4), (44, -20), (50, -8), (52, 12), (66, 8), (68, -78), (70, 8), (78, 14), (102, -57), (110, 12), (130, -73), (154, -4), (170, 96), (182, 45), (242, -6), (286, 8), (325, 4), (429, -4)] := by
  change add (mul [(1, 45)] (minor tbl 0x5314320)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x6516510, [(1, 9)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 60), (12, 65), (18, -8), (20, -88), (28, -8), (30, 4), (44, -20), (50, -8), (52, 48), (66, 8), (68, -42), (70, 8), (78, 14), (102, -57), (110, 12), (130, -73), (154, -4), (170, 96), (182, 45), (242, -6), (286, 8), (325, 4), (338, -18), (429, -4), (442, 18), (578, -18)] := by
  change add (mul [(1, 9)] (minor tbl 0x6516510)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x6316510, [(1, -18)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 60), (12, 65), (18, -8), (20, -52), (28, -8), (30, 4), (44, -20), (50, -8), (52, 12), (66, 8), (68, -78), (70, 8), (78, 86), (102, -57), (110, 12), (130, -109), (154, -4), (170, 60), (182, 45), (242, -6), (286, 8), (325, 4), (338, 18), (429, -4), (442, -36), (507, -18), (578, 18), (1105, 18)] := by
  change add (mul [(1, -18)] (minor tbl 0x6316510)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x5316510, [(1, 6)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 72), (12, 53), (18, -8), (20, -64), (28, -8), (30, 4), (44, -20), (50, -8), (66, 8), (68, -72), (70, 8), (78, 80), (102, -45), (110, 12), (130, -97), (154, -4), (170, 54), (182, 45), (242, -6), (286, 8), (325, 4), (338, 18), (429, -4), (442, -36), (507, -18), (578, 18), (1105, 18)] := by
  change add (mul [(1, 6)] (minor tbl 0x5316510)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x5416410, [(1, 42)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 72), (12, 53), (18, -8), (20, -64), (28, 118), (30, 4), (44, -20), (50, -8), (52, 84), (66, 8), (68, -198), (70, 8), (78, 80), (102, -45), (110, 12), (130, -97), (154, -4), (170, 54), (182, -39), (242, -6), (286, 8), (325, 4), (338, 60), (429, -4), (442, -36), (507, -18), (578, 18), (1105, 18)] := by
  change add (mul [(1, 42)] (minor tbl 0x5416410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x4316410, [(1, 36)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 144), (12, 53), (18, -8), (20, -136), (28, 46), (30, 4), (44, -92), (50, -8), (52, 12), (66, 8), (68, -90), (70, -28), (78, 80), (102, -45), (110, 12), (130, -25), (154, 68), (170, 54), (182, -39), (242, -6), (286, -28), (325, 4), (338, 60), (429, -4), (442, -36), (507, -18), (578, 18), (1105, 18)] := by
  change add (mul [(1, 36)] (minor tbl 0x4316410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x5216410, [(1, -18)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 108), (12, 89), (18, -8), (20, -100), (28, 46), (30, 4), (44, -146), (50, -8), (52, 48), (66, 8), (68, -54), (70, -28), (78, 8), (102, -27), (110, 12), (130, -7), (154, 68), (170, 18), (182, -39), (242, -6), (286, 8), (325, 4), (338, 24), (429, -4), (442, -36), (578, 18), (1105, 18)] := by
  change add (mul [(1, -18)] (minor tbl 0x5216410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x4216410, [(1, -3)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 102), (12, 95), (18, -8), (20, -94), (28, 52), (30, 4), (42, 3), (44, -155), (50, -8), (52, 54), (66, 8), (68, -54), (70, -34), (78, 2), (102, -27), (110, 12), (130, -4), (154, 68), (170, 18), (182, -39), (242, -6), (286, 8), (325, 4), (338, 24), (429, -4), (442, -36), (578, 18), (1105, 18)] := by
  change add (mul [(1, -3)] (minor tbl 0x4216410)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x5415410, [(1, -10)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 102), (12, 95), (18, -8), (20, -94), (28, 52), (30, 4), (42, 3), (44, -155), (50, -8), (52, -6), (66, 8), (68, -54), (70, -34), (78, 2), (102, -27), (110, 12), (130, -4), (154, 68), (170, 18), (182, -39), (242, -6), (286, 8), (325, 4), (338, 44), (429, -4), (442, -36), (578, 18), (1105, 18)] := by
  change add (mul [(1, -10)] (minor tbl 0x5415410)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x5315410, [(1, -1)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 102), (12, 92), (18, -8), (20, -94), (28, 52), (30, 4), (42, 3), (44, -152), (50, -8), (52, -8), (66, 8), (68, -54), (70, -34), (78, 4), (102, -27), (110, 12), (130, -5), (154, 68), (170, 18), (182, -39), (242, -6), (286, 8), (325, 4), (338, 44), (429, -4), (442, -36), (578, 18), (1105, 18)] := by
  change add (mul [(1, -1)] (minor tbl 0x5315410)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x6215410, [(1, 3)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 102), (12, 92), (18, -8), (20, -100), (28, 64), (30, 4), (42, 6), (44, -152), (50, -8), (52, -8), (66, 8), (68, -60), (70, -34), (78, 4), (98, -6), (102, -30), (110, 12), (130, -8), (154, 68), (170, 24), (182, -36), (242, -6), (286, 8), (325, 4), (338, 44), (429, -4), (442, -36), (578, 18), (1105, 18)] := by
  change add (mul [(1, 3)] (minor tbl 0x6215410)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x5215410, [(1, -18)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 102), (12, 92), (18, -8), (20, -46), (28, 10), (30, 4), (42, 6), (44, -152), (50, -8), (52, -44), (66, 8), (68, -60), (70, -34), (78, -14), (98, -6), (102, -30), (110, 12), (130, -8), (154, 68), (170, 24), (242, -6), (286, 8), (325, 4), (338, 44), (429, -4), (442, -36), (578, 18), (1105, 18)] := by
  change add (mul [(1, -18)] (minor tbl 0x5215410)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x4215410, [(1, -22)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 102), (12, 92), (18, -8), (20, 20), (28, -56), (30, 4), (42, 6), (44, -152), (50, -8), (66, 8), (68, -60), (70, -34), (78, 8), (98, -6), (102, -30), (110, 12), (130, -52), (154, 68), (170, 24), (242, -6), (286, 8), (325, 4), (338, 44), (429, -4), (442, -36), (578, 18), (1105, 18)] := by
  change add (mul [(1, -22)] (minor tbl 0x4215410)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x6316310, [(1, 9)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 102), (12, 92), (18, -8), (20, 20), (28, -56), (30, 4), (42, 6), (44, -152), (50, -26), (66, 8), (68, -60), (70, -34), (78, 8), (98, -6), (102, -30), (110, 12), (130, -16), (154, 68), (170, 60), (242, -6), (286, 8), (325, 4), (338, 26), (429, -4)] := by
  change add (mul [(1, 9)] (minor tbl 0x6316310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4216310, [(1, -30)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 162), (12, 92), (18, -8), (20, -40), (28, -116), (30, 64), (42, 66), (44, -212), (50, -26), (52, 90), (66, -52), (68, -60), (70, 26), (78, -52), (98, -6), (102, -30), (105, -30), (110, -18), (130, -16), (154, 68), (170, 60), (242, 54), (286, -52), (325, 4), (338, 26), (429, 26)] := by
  change add (mul [(1, -30)] (minor tbl 0x4216310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4315310, [(1, 26)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 110), (12, 144), (18, -8), (20, 64), (28, -116), (30, 90), (42, 66), (44, -160), (50, -78), (52, 90), (66, -104), (68, -60), (70, 26), (78, -52), (98, -6), (102, -30), (105, -30), (110, 8), (130, -120), (154, 68), (170, 60), (242, 54), (286, -52), (325, 30), (338, 26), (429, 26)] := by
  change add (mul [(1, 26)] (minor tbl 0x4315310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x4215310, [(1, 34)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, -60), (12, 212), (18, -8), (20, 132), (28, -48), (30, 22), (42, 66), (44, -92), (50, -78), (52, 158), (66, -70), (68, -60), (70, 60), (78, -120), (98, -6), (102, -30), (105, -30), (110, 8), (130, -188), (170, 60), (195, 34), (242, 54), (286, -52), (325, 30), (338, 26), (429, 26)] := by
  change add (mul [(1, 34)] (minor tbl 0x4215310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x4314310, [(1, 14)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, -88), (12, 212), (18, -8), (20, 188), (28, -48), (30, 22), (42, 66), (44, -36), (50, -106), (52, 158), (66, -70), (68, -60), (70, 60), (78, -120), (98, -6), (102, -30), (105, -30), (110, 36), (130, -188), (170, 60), (195, 34), (242, 26), (286, -52), (325, 30), (338, 26), (429, 26)] := by
  change add (mul [(1, 14)] (minor tbl 0x4314310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x6214310, [(1, 30)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -148), (12, 272), (18, -8), (20, 188), (28, 12), (30, -38), (42, 6), (44, -36), (50, -46), (52, 68), (66, -70), (78, -120), (98, -6), (110, 36), (130, -68), (195, 34), (242, 26), (286, -52), (338, 26), (429, 26)] := by
  change add (mul [(1, 30)] (minor tbl 0x6214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x5214310, [(1, -34)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 22), (12, 136), (18, -42), (20, 52), (28, 12), (30, 98), (42, 6), (44, -36), (50, -80), (66, -70), (78, -52), (98, -6), (110, 36), (242, 26), (286, -52), (338, 26), (429, 26)] := by
  change add (mul [(1, -34)] (minor tbl 0x5214310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x4214310, [(1, 18)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, -68), (12, 172), (18, -42), (20, 124), (28, 12), (30, 62), (42, 6), (50, -62), (66, -52), (78, -52), (98, -6), (242, 26), (286, -52), (338, 26), (429, 26)] := by
  change add (mul [(1, 18)] (minor tbl 0x4214310)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x6216210, [(1, 13)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -68), (12, 172), (18, -68), (20, 124), (28, 12), (30, 62), (42, 6), (50, -62), (98, -6)] := by
  change add (mul [(1, 13)] (minor tbl 0x6216210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x5215210, [(1, -3)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, -62), (12, 160), (18, -62), (20, 124), (30, 62), (50, -62)] := by
  change add (mul [(1, -3)] (minor tbl 0x5215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -31)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(12, 36)] := by
  change add (mul [(1, -31)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x677191a140440000, scale := 36,
    factors := [(0, 0), (0, 0), (1, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 36) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes054636

#print axioms Core4Spokes054636.all_checked
#print axioms Core4Spokes054636.no_realization

namespace Core4Spokes056634

private abbrev tbl := table 7 7 0x477199a140440000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_2 : minor tbl 0x6216210 = [(18, -2), (78, 4), (102, 4), (338, -2), (442, 4), (578, -2), (663, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x6214310 = [(8, -2), (12, 2), (28, 2), (30, -2), (42, -2), (50, 2), (52, -3), (68, 2), (70, -2), (102, 1), (105, 1), (130, 4), (170, -2), (325, -1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x6215310 = [(8, -2), (12, 2), (30, -2), (44, 2), (52, -3), (66, -2), (68, 2), (70, 2), (102, 1), (110, -2), (130, 2), (165, 1), (182, 2), (238, -2), (455, -1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4216310 = [(8, -2), (20, 2), (28, 2), (30, -2), (42, -2), (52, -3), (66, 2), (68, 2), (70, -2), (78, 2), (105, 1), (170, 1), (286, 2), (374, -2), (429, -1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x5216310 = [(8, -2), (18, 2), (20, 2), (30, -2), (44, 2), (52, -3), (66, -2), (68, 2), (78, 4), (102, -2), (110, -2), (117, -1), (165, 1), (170, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x6216310 = [(30, -2), (52, -4), (78, 2), (102, 2), (130, 2), (170, 2), (338, -1), (442, 4), (578, -2), (663, -1), (1105, -1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x6316310 = [(50, -2), (130, 4), (170, 4), (338, -2), (442, 4), (578, -2), (1105, -2)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_15 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_16 : minor tbl 0x6215410 = [(20, -2), (28, 4), (42, 1), (44, -2), (66, -1), (98, -2), (110, 2), (130, -1), (182, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x6315410 = [(12, 2), (28, 2), (42, -2), (44, -4), (70, 1), (78, 1), (110, -1), (242, 2), (286, -1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x4216410 = [(8, 2), (12, -2), (20, -2), (28, -2), (42, -1), (52, -2), (68, 3), (70, 2), (78, 2), (130, -1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x4316410 = [(8, 2), (20, -2), (28, -2), (44, -2), (52, -2), (68, 3), (70, -1), (130, 2), (154, 2), (286, -1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5416410 = [(28, 3), (44, -3), (52, 2), (182, -2), (338, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x6416410 = [(8, -2), (28, 4), (52, 4), (98, -2), (182, 2), (338, -2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5216510 = [(8, 2), (12, -2), (28, -2), (44, -2), (52, -2), (66, -1), (68, 3), (78, 2), (154, 2), (182, -1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5316510 = [(8, 2), (12, -2), (20, -2), (44, -2), (52, -2), (66, 2), (68, 3), (78, -1), (110, -1), (130, 2)] := by decide +kernel
private theorem minor_26 : minor tbl 0x5416510 = [(28, 3), (44, -3), (52, -2), (286, 2), (338, -1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x5414320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, 2), (130, -4), (154, -1), (286, 2), (325, 1), (429, -1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x6414320 = [(20, 2), (42, 2), (44, -2), (50, -2), (66, 2), (70, -4), (102, -2), (154, 2), (170, 3), (175, 1), (231, -1), (374, -1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x6514320 = [(12, -2), (18, 2), (28, 2), (42, 4), (63, -1), (70, -4), (78, -2), (98, -2), (102, -3), (130, 2), (170, 2), (238, 1), (245, 1), (663, 1), (1105, -1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x4215320 = [(8, -2), (12, 2), (20, -3), (42, -2), (44, 2), (50, 2), (52, 2), (66, -2), (70, 4), (78, 1), (130, -2), (154, -2), (175, -1), (231, 1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x5215320 = [(8, -2), (12, 4), (18, -2), (28, -3), (42, -4), (63, 1), (70, 4), (98, 2), (245, -1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x5415320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, -4), (117, 1), (130, 2), (154, -1), (182, 2), (455, -1)] := by decide +kernel

private def tail_33 : List WeightedMinor := []
private theorem value_33 : sumTerms tbl tail_33 = [] := rfl
private def tail_32 : List WeightedMinor := (0x5415320, [(1, -27)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(12, -54), (18, 54), (20, -54), (28, 54), (30, -27), (44, 54), (50, 54), (66, -54), (70, -54), (78, 108), (117, -27), (130, -54), (154, 27), (182, -54), (455, 27)] := by
  change add (mul [(1, -27)] (minor tbl 0x5415320)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x5215320, [(1, 54)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -108), (12, 162), (18, -54), (20, -54), (28, -108), (30, -27), (42, -216), (44, 54), (50, 54), (63, 54), (66, -54), (70, 162), (78, 108), (98, 108), (117, -27), (130, -54), (154, 27), (182, -54), (245, -54), (455, 27)] := by
  change add (mul [(1, 54)] (minor tbl 0x5215320)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x4215320, [(1, 18)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, -144), (12, 198), (18, -54), (20, -108), (28, -108), (30, -27), (42, -252), (44, 90), (50, 90), (52, 36), (63, 54), (66, -90), (70, 234), (78, 126), (98, 108), (117, -27), (130, -90), (154, -9), (175, -18), (182, -54), (231, 18), (245, -54), (455, 27)] := by
  change add (mul [(1, 18)] (minor tbl 0x4215320)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x6514320, [(1, 54)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -144), (12, 90), (18, 54), (20, -108), (30, -27), (42, -36), (44, 90), (50, 90), (52, 36), (66, -90), (70, 18), (78, 18), (102, -162), (117, -27), (130, 18), (154, -9), (170, 108), (175, -18), (182, -54), (231, 18), (238, 54), (455, 27), (663, 54), (1105, -54)] := by
  change add (mul [(1, 54)] (minor tbl 0x6514320)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x6414320, [(1, 18)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -144), (12, 90), (18, 54), (20, -72), (30, -27), (44, 54), (50, 54), (52, 36), (66, -54), (70, -54), (78, 18), (102, -198), (117, -27), (130, 18), (154, 27), (170, 162), (182, -54), (238, 54), (374, -18), (455, 27), (663, 54), (1105, -54)] := by
  change add (mul [(1, 18)] (minor tbl 0x6414320)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x5414320, [(1, 9)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -144), (12, 108), (18, 36), (20, -54), (28, -18), (30, -18), (44, 36), (50, 36), (52, 36), (66, -36), (70, -36), (78, 36), (102, -198), (117, -27), (130, -18), (154, 18), (170, 162), (182, -54), (238, 54), (286, 18), (325, 9), (374, -18), (429, -9), (455, 27), (663, 54), (1105, -54)] := by
  change add (mul [(1, 9)] (minor tbl 0x5414320)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x5416510, [(1, -102)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -144), (12, 108), (18, 36), (20, -54), (28, -324), (30, -18), (44, 342), (50, 36), (52, 240), (66, -36), (70, -36), (78, 36), (102, -198), (117, -27), (130, -18), (154, 18), (170, 162), (182, -54), (238, 54), (286, -186), (325, 9), (338, 102), (374, -18), (429, -9), (455, 27), (663, 54), (1105, -54)] := by
  change add (mul [(1, -102)] (minor tbl 0x5416510)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5316510, [(1, 87)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 30), (12, -66), (18, 36), (20, -228), (28, -324), (30, -18), (44, 168), (50, 36), (52, 66), (66, 138), (68, 261), (70, -36), (78, -51), (102, -198), (110, -87), (117, -27), (130, 156), (154, 18), (170, 162), (182, -54), (238, 54), (286, -186), (325, 9), (338, 102), (374, -18), (429, -9), (455, 27), (663, 54), (1105, -54)] := by
  change add (mul [(1, 87)] (minor tbl 0x5316510)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5216510, [(1, 105)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 240), (12, -276), (18, 36), (20, -228), (28, -534), (30, -18), (44, -42), (50, 36), (52, -144), (66, 33), (68, 576), (70, -36), (78, 159), (102, -198), (110, -87), (117, -27), (130, 156), (154, 228), (170, 162), (182, -159), (238, 54), (286, -186), (325, 9), (338, 102), (374, -18), (429, -9), (455, 27), (663, 54), (1105, -54)] := by
  change add (mul [(1, 105)] (minor tbl 0x5216510)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x6416410, [(1, 18)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 204), (12, -276), (18, 36), (20, -228), (28, -462), (30, -18), (44, -42), (50, 36), (52, -72), (66, 33), (68, 576), (70, -36), (78, 159), (98, -36), (102, -198), (110, -87), (117, -27), (130, 156), (154, 228), (170, 162), (182, -123), (238, 54), (286, -186), (325, 9), (338, 66), (374, -18), (429, -9), (455, 27), (663, 54), (1105, -54)] := by
  change add (mul [(1, 18)] (minor tbl 0x6416410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5416410, [(1, -102)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 204), (12, -276), (18, 36), (20, -228), (28, -768), (30, -18), (44, 264), (50, 36), (52, -276), (66, 33), (68, 576), (70, -36), (78, 159), (98, -36), (102, -198), (110, -87), (117, -27), (130, 156), (154, 228), (170, 162), (182, 81), (238, 54), (286, -186), (325, 9), (338, -36), (374, -18), (429, -9), (455, 27), (663, 54), (1105, -54)] := by
  change add (mul [(1, -102)] (minor tbl 0x5416410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x4316410, [(1, -141)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, -78), (12, -276), (18, 36), (20, 54), (28, -486), (30, -18), (44, 546), (50, 36), (52, 6), (66, 33), (68, 153), (70, 105), (78, 159), (98, -36), (102, -198), (110, -87), (117, -27), (130, -126), (154, -54), (170, 162), (182, 81), (238, 54), (286, -45), (325, 9), (338, -36), (374, -18), (429, -9), (455, 27), (663, 54), (1105, -54)] := by
  change add (mul [(1, -141)] (minor tbl 0x4316410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x4216410, [(1, -51)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, -180), (12, -174), (18, 36), (20, 156), (28, -384), (30, -18), (42, 51), (44, 546), (50, 36), (52, 108), (66, 33), (70, 3), (78, 57), (98, -36), (102, -198), (110, -87), (117, -27), (130, -75), (154, -54), (170, 162), (182, 81), (238, 54), (286, -45), (325, 9), (338, -36), (374, -18), (429, -9), (455, 27), (663, 54), (1105, -54)] := by
  change add (mul [(1, -51)] (minor tbl 0x4216410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x6315410, [(1, 111)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, -180), (12, 48), (18, 36), (20, 156), (28, -162), (30, -18), (42, -171), (44, 102), (50, 36), (52, 108), (66, 33), (70, 114), (78, 168), (98, -36), (102, -198), (110, -198), (117, -27), (130, -75), (154, -54), (170, 162), (182, 81), (238, 54), (242, 222), (286, -156), (325, 9), (338, -36), (374, -18), (429, -9), (455, 27), (663, 54), (1105, -54)] := by
  change add (mul [(1, 111)] (minor tbl 0x6315410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x5315410, [(1, 85)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, -180), (12, 303), (18, 36), (20, 156), (28, -162), (30, -18), (42, -171), (44, -153), (50, 36), (52, 278), (66, 33), (70, 114), (78, -2), (98, -36), (102, -198), (110, -198), (117, -27), (130, 10), (154, -54), (170, 162), (182, 81), (238, 54), (242, 222), (286, -156), (325, 9), (338, -36), (374, -18), (429, -9), (455, 27), (663, 54), (1105, -54)] := by
  change add (mul [(1, 85)] (minor tbl 0x5315410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x4315410, [(1, 87)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, -180), (12, 564), (18, 36), (20, 156), (28, -162), (30, -18), (42, -171), (44, -414), (50, 36), (52, 104), (66, 33), (70, 114), (78, -2), (98, -36), (102, -198), (110, -198), (117, -27), (130, -77), (154, -54), (170, 162), (182, 81), (238, 54), (242, 222), (286, 18), (325, 9), (338, -36), (374, -18), (429, -9), (455, 27), (663, 54), (1105, -54)] := by
  change add (mul [(1, 87)] (minor tbl 0x4315410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x6215410, [(1, 75)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, -180), (12, 564), (18, 36), (20, 6), (28, 138), (30, -18), (42, -96), (44, -564), (50, 36), (52, 104), (66, -42), (70, 114), (78, -2), (98, -186), (102, -198), (110, -48), (117, -27), (130, -152), (154, -54), (170, 162), (182, 156), (238, 54), (242, 222), (286, 18), (325, 9), (338, -36), (374, -18), (429, -9), (455, 27), (663, 54), (1105, -54)] := by
  change add (mul [(1, 75)] (minor tbl 0x6215410)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x5215410, [(1, 105)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, -180), (12, 564), (18, 36), (20, -309), (28, 453), (30, -18), (42, -96), (44, -564), (50, 36), (52, 314), (66, -42), (70, 114), (78, 103), (98, -186), (102, -198), (110, -48), (117, -27), (130, -152), (154, -54), (170, 162), (182, -54), (238, 54), (242, 222), (286, 18), (325, 9), (338, -36), (374, -18), (429, -9), (455, 27), (663, 54), (1105, -54)] := by
  change add (mul [(1, 105)] (minor tbl 0x5215410)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4215410, [(1, 85)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -180), (12, 564), (18, 36), (20, -564), (28, 708), (30, -18), (42, -96), (44, -564), (50, 36), (52, 144), (66, -42), (70, 114), (78, 18), (98, -186), (102, -198), (110, -48), (117, -27), (130, 18), (154, -54), (170, 162), (182, -54), (238, 54), (242, 222), (286, 18), (325, 9), (338, -36), (374, -18), (429, -9), (455, 27), (663, 54), (1105, -54)] := by
  change add (mul [(1, 85)] (minor tbl 0x4215410)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x6316310, [(1, -45)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, -180), (12, 564), (18, 36), (20, -564), (28, 708), (30, -18), (42, -96), (44, -564), (50, 126), (52, 144), (66, -42), (70, 114), (78, 18), (98, -186), (102, -198), (110, -48), (117, -27), (130, -162), (154, -54), (170, -18), (182, -54), (238, 54), (242, 222), (286, 18), (325, 9), (338, 54), (374, -18), (429, -9), (442, -180), (455, 27), (578, 90), (663, 54), (1105, 36)] := by
  change add (mul [(1, -45)] (minor tbl 0x6316310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x6216310, [(1, 36)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, -180), (12, 564), (18, 36), (20, -564), (28, 708), (30, -90), (42, -96), (44, -564), (50, 126), (66, -42), (70, 114), (78, 90), (98, -186), (102, -126), (110, -48), (117, -27), (130, -90), (154, -54), (170, 54), (182, -54), (238, 54), (242, 222), (286, 18), (325, 9), (338, 18), (374, -18), (429, -9), (442, -36), (455, 27), (578, 18), (663, 18)] := by
  change add (mul [(1, 36)] (minor tbl 0x6216310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x5216310, [(1, -27)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, -126), (12, 564), (18, -18), (20, -618), (28, 708), (30, -36), (42, -96), (44, -618), (50, 126), (52, 81), (66, 12), (68, -54), (70, 114), (78, -18), (98, -186), (102, -72), (110, 6), (130, -90), (154, -54), (165, -27), (170, 27), (182, -54), (238, 54), (242, 222), (286, 18), (325, 9), (338, 18), (374, -18), (429, -9), (442, -36), (455, 27), (578, 18), (663, 18)] := by
  change add (mul [(1, -27)] (minor tbl 0x5216310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4216310, [(1, -9)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, -108), (12, 564), (18, -18), (20, -636), (28, 690), (30, -18), (42, -78), (44, -618), (50, 126), (52, 108), (66, -6), (68, -72), (70, 132), (78, -36), (98, -186), (102, -72), (105, -9), (110, 6), (130, -90), (154, -54), (165, -27), (170, 18), (182, -54), (238, 54), (242, 222), (325, 9), (338, 18), (442, -36), (455, 27), (578, 18), (663, 18)] := by
  change add (mul [(1, -9)] (minor tbl 0x4216310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x6215310, [(1, 27)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, -162), (12, 618), (18, -18), (20, -636), (28, 690), (30, -72), (42, -78), (44, -564), (50, 126), (52, 27), (66, -60), (68, -18), (70, 186), (78, -36), (98, -186), (102, -45), (105, -9), (110, -48), (130, -36), (154, -54), (170, 18), (242, 222), (325, 9), (338, 18), (442, -36), (578, 18), (663, 18)] := by
  change add (mul [(1, 27)] (minor tbl 0x6215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x5215310, [(1, -141)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 543), (12, 54), (18, -159), (20, -918), (28, 408), (30, 210), (42, 204), (44, -564), (50, 126), (52, 27), (66, -60), (68, -18), (70, 45), (78, -36), (98, -186), (102, -45), (105, -9), (110, -48), (130, -36), (154, -54), (170, 18), (242, 222), (325, 9), (338, 18), (442, -36), (578, 18), (663, 18)] := by
  change add (mul [(1, -141)] (minor tbl 0x5215310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x4215310, [(1, -27)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 678), (18, -159), (20, -972), (28, 354), (30, 264), (42, 204), (44, -618), (50, 126), (52, -27), (66, -87), (68, -18), (70, 18), (78, 18), (98, -186), (102, -45), (105, -9), (110, -48), (130, 18), (170, 18), (195, -27), (242, 222), (325, 9), (338, 18), (442, -36), (578, 18), (663, 18)] := by
  change add (mul [(1, -27)] (minor tbl 0x4215310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x4314310, [(1, 111)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 456), (18, -159), (20, -528), (28, 354), (30, 264), (42, 204), (44, -174), (50, -96), (52, -27), (66, -87), (68, -18), (70, 18), (78, 18), (98, -186), (102, -45), (105, -9), (110, 174), (130, 18), (170, 18), (195, -27), (325, 9), (338, 18), (442, -36), (578, 18), (663, 18)] := by
  change add (mul [(1, 111)] (minor tbl 0x4314310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x6214310, [(1, 9)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 438), (12, 18), (18, -159), (20, -528), (28, 372), (30, 246), (42, 186), (44, -174), (50, -78), (52, -54), (66, -87), (78, 18), (98, -186), (102, -36), (110, 174), (130, 54), (195, -27), (338, 18), (442, -36), (578, 18), (663, 18)] := by
  change add (mul [(1, 9)] (minor tbl 0x6214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x5214310, [(1, 27)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 303), (12, 126), (18, -132), (20, -420), (28, 372), (30, 138), (42, 186), (44, -174), (50, -51), (66, -87), (78, -36), (98, -186), (102, -36), (110, 174), (338, 18), (442, -36), (578, 18), (663, 18)] := by
  change add (mul [(1, 27)] (minor tbl 0x5214310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x4214310, [(1, 87)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, -132), (12, 300), (18, -132), (20, -72), (28, 372), (30, -36), (42, 186), (50, 36), (78, -36), (98, -186), (102, -36), (338, 18), (442, -36), (578, 18), (663, 18)] := by
  change add (mul [(1, 87)] (minor tbl 0x4214310)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x6216210, [(1, 9)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -132), (12, 300), (18, -150), (20, -72), (28, 372), (30, -36), (42, 186), (50, 36), (98, -186)] := by
  change add (mul [(1, 9)] (minor tbl 0x6216210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x5215210, [(1, -93)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 54), (12, -72), (18, 36), (20, -72), (30, -36), (50, 36)] := by
  change add (mul [(1, -93)] (minor tbl 0x5215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 18)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 18)] := by
  change add (mul [(1, 18)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x477199a140440000, scale := 18,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 18) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes056634

#print axioms Core4Spokes056634.all_checked
#print axioms Core4Spokes056634.no_realization

namespace Core4Spokes064300

private abbrev tbl := table 7 7 0x15991a180440000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x6514320 = [(12, 2), (18, 1), (20, -2), (28, 2), (42, -2), (44, -2), (66, -1), (70, -1), (78, -2), (98, 1), (110, 2), (130, 2), (182, -2), (273, 1), (286, 2), (715, -1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x6415320 = [(12, 2), (20, -2), (28, 2), (42, -2), (44, -2), (50, -1), (66, 1), (70, 1), (78, -2), (110, 2), (130, 2), (182, -2), (242, -1), (273, 1), (286, 2), (715, -1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x4325320 = [(8, -2), (12, 2), (20, 2), (28, 2), (30, 1), (44, 2), (52, -3), (66, -2), (70, -2), (154, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x6326320 = [(8, -2), (28, 4), (44, 4), (98, -2), (154, 2), (242, -2)] := by decide +kernel

private def tail_5 : List WeightedMinor := []
private theorem value_5 : sumTerms tbl tail_5 = [] := rfl
private def tail_4 : List WeightedMinor := (0x6326320, [(1, 1)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -2), (28, 4), (44, 4), (98, -2), (154, 2), (242, -2)] := by
  change add (mul [(1, 1)] (minor tbl 0x6326320)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x4325320, [(1, -2)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 2), (12, -4), (20, -4), (30, -2), (52, 6), (66, 4), (70, 4), (98, -2), (242, -2)] := by
  change add (mul [(1, -2)] (minor tbl 0x4325320)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x6415320, [(1, -2)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 2), (12, -8), (28, -4), (30, -2), (42, 4), (44, 4), (50, 2), (52, 6), (66, 2), (70, 2), (78, 4), (98, -2), (110, -4), (130, -4), (182, 4), (273, -2), (286, -4), (715, 2)] := by
  change add (mul [(1, -2)] (minor tbl 0x6415320)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x6514320, [(1, 2)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 2), (12, -4), (18, 2), (20, -4), (30, -2), (50, 2), (52, 6)] := by
  change add (mul [(1, 2)] (minor tbl 0x6514320)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 1)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(52, 6)] := by
  change add (mul [(1, 1)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x15991a180440000, scale := 6,
    factors := [(0, 0), (0, 0), (5, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 6) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes064300

#print axioms Core4Spokes064300.all_checked
#print axioms Core4Spokes064300.no_realization

namespace Core4Spokes064536

private abbrev tbl := table 7 7 0x676991a180440000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x6214310 = [(8, -2), (12, 2), (28, 2), (30, -2), (42, -2), (50, 2), (52, 2), (68, -3), (70, -2), (78, 1), (105, 1), (130, -2), (170, 4), (425, -1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x4216310 = [(8, -2), (20, 2), (28, 2), (30, -2), (42, -2), (44, 2), (66, 2), (68, -3), (70, -2), (102, 2), (105, 1), (110, 1), (242, -2), (374, 2), (561, -1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x6316310 = [(50, -2), (130, 4), (170, 4), (338, -2), (442, 4), (578, -2), (1105, -2)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_10 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_11 : minor tbl 0x6215410 = [(20, -2), (28, 4), (42, 1), (68, -2), (98, -2), (102, -1), (170, 1), (238, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x6315410 = [(12, 2), (28, 2), (42, -2), (44, -2), (68, -2), (70, 1), (102, 1), (170, -1), (374, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_15 : minor tbl 0x4216410 = [(8, 2), (12, -2), (20, -2), (28, -2), (42, -1), (44, 3), (68, -2), (70, 2), (102, 2), (170, -1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x4316410 = [(8, 2), (20, -2), (28, -2), (44, -2), (52, 3), (68, -2), (70, -1), (154, 2), (170, 2), (374, -1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x5316410 = [(8, 2), (20, -2), (44, -2), (52, 3), (68, -4), (130, 2), (170, 1), (338, -2), (374, 1), (442, 2), (1105, -1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x5416410 = [(28, 3), (52, 2), (68, -3), (182, -2), (442, 1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x6416410 = [(8, -2), (28, 4), (68, 4), (98, -2), (238, 2), (578, -2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x5216510 = [(8, 2), (12, -2), (28, -2), (44, 3), (68, -4), (102, 1), (238, 1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x5316510 = [(8, 2), (12, -2), (20, -2), (52, 3), (68, -4), (102, 1), (170, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5416510 = [(28, 3), (52, -2), (68, -3), (442, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x6516510 = [(8, -2), (68, 8), (578, -2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x4314320 = [(8, 2), (20, -4), (44, 3), (50, 2), (66, -4), (110, 4), (242, -2), (275, -1), (363, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5314320 = [(8, 2), (12, 3), (18, -2), (20, -2), (28, -2), (52, -2), (66, -4), (70, 2), (78, 2), (99, 1), (110, 2), (130, -1), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x6514320 = [(12, -2), (18, 2), (28, 2), (42, 4), (44, -2), (52, 2), (63, -1), (66, -1), (70, -4), (78, -4), (98, -2), (110, 2), (130, 2), (182, 1), (245, 1), (286, 2), (338, -2), (507, 1), (715, -1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x5215320 = [(8, -2), (12, 4), (18, -2), (28, -3), (42, -4), (63, 1), (70, 4), (98, 2), (245, -1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x6415320 = [(20, 2), (44, -4), (50, -2), (52, 2), (66, 2), (78, -4), (102, 2), (110, 2), (130, 3), (170, -4), (242, -1), (286, 2), (338, -2), (374, 2), (425, 1), (507, 1), (561, -1), (715, -1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x4325320 = [(8, -2), (12, 2), (20, 2), (28, 2), (30, 1), (44, 2), (52, -3), (66, -2), (70, -2), (154, 1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x4216320 = [(12, 2), (20, -2), (28, 2), (42, 1), (50, 2), (66, -4), (68, -2), (70, -2), (110, 4), (170, -1), (242, -2), (275, -1), (363, 1), (374, 2)] := by decide +kernel
private theorem minor_31 : minor tbl 0x5216320 = [(12, 2), (18, -2), (28, -2), (66, -4), (70, 2), (99, 1), (102, 3), (110, 2), (154, 2), (170, -2), (238, -1), (385, -1)] := by decide +kernel

private def tail_32 : List WeightedMinor := []
private theorem value_32 : sumTerms tbl tail_32 = [] := rfl
private def tail_31 : List WeightedMinor := (0x5216320, [(1, -45)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(12, -90), (18, 90), (28, 90), (66, 180), (70, -90), (99, -45), (102, -135), (110, -90), (154, -90), (170, 90), (238, 45), (385, 45)] := by
  change add (mul [(1, -45)] (minor tbl 0x5216320)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x4216320, [(1, 42)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(12, -6), (18, 90), (20, -84), (28, 174), (42, 42), (50, 84), (66, 12), (68, -84), (70, -174), (99, -45), (102, -135), (110, 78), (154, -90), (170, 48), (238, 45), (242, -84), (275, -42), (363, 42), (374, 84), (385, 45)] := by
  change add (mul [(1, 42)] (minor tbl 0x4216320)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x4325320, [(1, 18)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -36), (12, 30), (18, 90), (20, -48), (28, 210), (30, 18), (42, 42), (44, 36), (50, 84), (52, -54), (66, -24), (68, -84), (70, -210), (99, -45), (102, -135), (110, 78), (154, -72), (170, 48), (238, 45), (242, -84), (275, -42), (363, 42), (374, 84), (385, 45)] := by
  change add (mul [(1, 18)] (minor tbl 0x4325320)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x6415320, [(1, 12)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -36), (12, 30), (18, 90), (20, -24), (28, 210), (30, 18), (42, 42), (44, -12), (50, 60), (52, -30), (68, -84), (70, -210), (78, -48), (99, -45), (102, -111), (110, 102), (130, 36), (154, -72), (238, 45), (242, -96), (275, -42), (286, 24), (338, -24), (363, 42), (374, 108), (385, 45), (425, 12), (507, 12), (561, -12), (715, -12)] := by
  change add (mul [(1, 12)] (minor tbl 0x6415320)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x5215320, [(1, -12)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -12), (12, -18), (18, 114), (20, -24), (28, 246), (30, 18), (42, 90), (44, -12), (50, 60), (52, -30), (63, -12), (68, -84), (70, -258), (78, -48), (98, -24), (99, -45), (102, -111), (110, 102), (130, 36), (154, -72), (238, 45), (242, -96), (245, 12), (275, -42), (286, 24), (338, -24), (363, 42), (374, 108), (385, 45), (425, 12), (507, 12), (561, -12), (715, -12)] := by
  change add (mul [(1, -12)] (minor tbl 0x5215320)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x6514320, [(1, -12)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -12), (12, 6), (18, 90), (20, -24), (28, 222), (30, 18), (42, 42), (44, 12), (50, 60), (52, -54), (66, 12), (68, -84), (70, -210), (99, -45), (102, -111), (110, 78), (130, 12), (154, -72), (182, -12), (238, 45), (242, -96), (275, -42), (363, 42), (374, 108), (385, 45), (425, 12), (561, -12)] := by
  change add (mul [(1, -12)] (minor tbl 0x6514320)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5314320, [(1, 45)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 78), (12, 141), (20, -114), (28, 132), (30, 18), (42, 42), (44, 12), (50, 60), (52, -144), (66, -168), (68, -84), (70, -120), (78, 90), (102, -111), (110, 168), (130, -33), (154, 18), (182, -12), (238, 45), (242, -96), (275, -42), (363, 42), (374, 108), (425, 12), (561, -12)] := by
  change add (mul [(1, 45)] (minor tbl 0x5314320)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x4314320, [(1, -42)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, -6), (12, 141), (20, 54), (28, 132), (30, 18), (42, 42), (44, -114), (50, -24), (52, -144), (68, -84), (70, -120), (78, 90), (102, -111), (130, -33), (154, 18), (182, -12), (238, 45), (242, -12), (374, 108), (425, 12), (561, -12)] := by
  change add (mul [(1, -42)] (minor tbl 0x4314320)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x6516510, [(1, -81)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 156), (12, 141), (20, 54), (28, 132), (30, 18), (42, 42), (44, -114), (50, -24), (52, -144), (68, -732), (70, -120), (78, 90), (102, -111), (130, -33), (154, 18), (182, -12), (238, 45), (242, -12), (374, 108), (425, 12), (561, -12), (578, 162)] := by
  change add (mul [(1, -81)] (minor tbl 0x6516510)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5416510, [(1, -51)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 156), (12, 141), (20, 54), (28, -21), (30, 18), (42, 42), (44, -114), (50, -24), (52, -42), (68, -579), (70, -120), (78, 90), (102, -111), (130, -33), (154, 18), (182, -12), (238, 45), (242, -12), (374, 108), (425, 12), (442, -51), (561, -12), (578, 162)] := by
  change add (mul [(1, -51)] (minor tbl 0x5416510)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x5316510, [(1, 3)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 162), (12, 135), (20, 48), (28, -21), (30, 18), (42, 42), (44, -114), (50, -24), (52, -33), (68, -591), (70, -120), (78, 90), (102, -108), (130, -33), (154, 18), (170, 3), (182, -12), (238, 45), (242, -12), (374, 108), (425, 12), (442, -51), (561, -12), (578, 162)] := by
  change add (mul [(1, 3)] (minor tbl 0x5316510)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x5216510, [(1, -72)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 18), (12, 279), (20, 48), (28, 123), (30, 18), (42, 42), (44, -330), (50, -24), (52, -33), (68, -303), (70, -120), (78, 90), (102, -180), (130, -33), (154, 18), (170, 3), (182, -12), (238, -27), (242, -12), (374, 108), (425, 12), (442, -51), (561, -12), (578, 162)] := by
  change add (mul [(1, -72)] (minor tbl 0x5216510)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x6416410, [(1, 54)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, -90), (12, 279), (20, 48), (28, 339), (30, 18), (42, 42), (44, -330), (50, -24), (52, -33), (68, -87), (70, -120), (78, 90), (98, -108), (102, -180), (130, -33), (154, 18), (170, 3), (182, -12), (238, 81), (242, -12), (374, 108), (425, 12), (442, -51), (561, -12), (578, 54)] := by
  change add (mul [(1, 54)] (minor tbl 0x6416410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x5416410, [(1, 51)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, -90), (12, 279), (20, 48), (28, 492), (30, 18), (42, 42), (44, -330), (50, -24), (52, 69), (68, -240), (70, -120), (78, 90), (98, -108), (102, -180), (130, -33), (154, 18), (170, 3), (182, -114), (238, 81), (242, -12), (374, 108), (425, 12), (561, -12), (578, 54)] := by
  change add (mul [(1, 51)] (minor tbl 0x5416410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x5316410, [(1, -54)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, -198), (12, 279), (20, 156), (28, 492), (30, 18), (42, 42), (44, -222), (50, -24), (52, -93), (68, -24), (70, -120), (78, 90), (98, -108), (102, -180), (130, -141), (154, 18), (170, -51), (182, -114), (238, 81), (242, -12), (338, 108), (374, 54), (425, 12), (442, -108), (561, -12), (578, 54), (1105, 54)] := by
  change add (mul [(1, -54)] (minor tbl 0x5316410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x4316410, [(1, 15)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, -168), (12, 279), (20, 126), (28, 462), (30, 18), (42, 42), (44, -252), (50, -24), (52, -48), (68, -54), (70, -135), (78, 90), (98, -108), (102, -180), (130, -141), (154, 48), (170, -21), (182, -114), (238, 81), (242, -12), (338, 108), (374, 39), (425, 12), (442, -108), (561, -12), (578, 54), (1105, 54)] := by
  change add (mul [(1, 15)] (minor tbl 0x4316410)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x4216410, [(1, 69)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, -30), (12, 141), (20, -12), (28, 324), (30, 18), (42, -27), (44, -45), (50, -24), (52, -48), (68, -192), (70, 3), (78, 90), (98, -108), (102, -42), (130, -141), (154, 48), (170, -90), (182, -114), (238, 81), (242, -12), (338, 108), (374, 39), (425, 12), (442, -108), (561, -12), (578, 54), (1105, 54)] := by
  change add (mul [(1, 69)] (minor tbl 0x4216410)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x5415410, [(1, 27)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -30), (12, 141), (20, -12), (28, 324), (30, 18), (42, -27), (44, -45), (50, -24), (52, 114), (68, -192), (70, 3), (78, 90), (98, -108), (102, -42), (130, -141), (154, 48), (170, -90), (182, -114), (238, 81), (242, -12), (338, 54), (374, 39), (425, 12), (442, -108), (561, -12), (578, 54), (1105, 54)] := by
  change add (mul [(1, 27)] (minor tbl 0x5415410)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x6315410, [(1, -15)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, -30), (12, 111), (20, -12), (28, 294), (30, 18), (42, 3), (44, -15), (50, -24), (52, 114), (68, -162), (70, -12), (78, 90), (98, -108), (102, -57), (130, -141), (154, 48), (170, -75), (182, -114), (238, 81), (242, -12), (338, 54), (374, 24), (425, 12), (442, -108), (561, -12), (578, 54), (1105, 54)] := by
  change add (mul [(1, -15)] (minor tbl 0x6315410)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x5315410, [(1, 11)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, -30), (12, 144), (20, -12), (28, 294), (30, 18), (42, 3), (44, -48), (50, -24), (52, 136), (68, -162), (70, -12), (78, 68), (98, -108), (102, -57), (130, -130), (154, 48), (170, -75), (182, -114), (238, 81), (242, -12), (338, 54), (374, 24), (425, 12), (442, -108), (561, -12), (578, 54), (1105, 54)] := by
  change add (mul [(1, 11)] (minor tbl 0x5315410)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x6215410, [(1, -81)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, -30), (12, 144), (20, 150), (28, -30), (30, 18), (42, -78), (44, -48), (50, -24), (52, 136), (70, -12), (78, 68), (98, 54), (102, 24), (130, -130), (154, 48), (170, -156), (182, -114), (242, -12), (338, 54), (374, 24), (425, 12), (442, -108), (561, -12), (578, 54), (1105, 54)] := by
  change add (mul [(1, -81)] (minor tbl 0x6215410)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x5215410, [(1, -57)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, -30), (12, 144), (20, 321), (28, -201), (30, 18), (42, -78), (44, -48), (50, -24), (52, 22), (70, -12), (78, 11), (98, 54), (102, 24), (130, -130), (154, 48), (170, -156), (242, -12), (338, 54), (374, 24), (425, 12), (442, -108), (561, -12), (578, 54), (1105, 54)] := by
  change add (mul [(1, -57)] (minor tbl 0x5215410)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4215410, [(1, 23)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, -30), (12, 144), (20, 252), (28, -132), (30, 18), (42, -78), (44, -48), (50, -24), (52, -24), (70, -12), (78, -12), (98, 54), (102, 24), (130, -84), (154, 48), (170, -156), (242, -12), (338, 54), (374, 24), (425, 12), (442, -108), (561, -12), (578, 54), (1105, 54)] := by
  change add (mul [(1, 23)] (minor tbl 0x4215410)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x6316310, [(1, 27)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, -30), (12, 144), (20, 252), (28, -132), (30, 18), (42, -78), (44, -48), (50, -78), (52, -24), (70, -12), (78, -12), (98, 54), (102, 24), (130, 24), (154, 48), (170, -48), (242, -12), (374, 24), (425, 12), (561, -12)] := by
  change add (mul [(1, 27)] (minor tbl 0x6316310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x4216310, [(1, -12)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, -6), (12, 144), (20, 228), (28, -156), (30, 42), (42, -54), (44, -72), (50, -78), (52, -24), (66, -24), (68, 36), (70, 12), (78, -12), (98, 54), (105, -12), (110, -12), (130, 24), (154, 48), (170, -48), (242, 12), (425, 12)] := by
  change add (mul [(1, -12)] (minor tbl 0x4216310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x5215310, [(1, -12)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 54), (12, 96), (18, -12), (20, 204), (28, -180), (30, 66), (42, -30), (44, -72), (50, -78), (52, -24), (66, -24), (68, 36), (78, -12), (98, 54), (105, -12), (110, -12), (130, 24), (154, 48), (170, -48), (242, 12), (425, 12)] := by
  change add (mul [(1, -12)] (minor tbl 0x5215310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4215310, [(1, 24)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -66), (12, 144), (18, -12), (20, 252), (28, -132), (30, 18), (42, -30), (44, -24), (50, -78), (52, 24), (68, 36), (70, 24), (78, -60), (98, 54), (105, -12), (110, -12), (130, -24), (170, -48), (195, 24), (242, 12), (425, 12)] := by
  change add (mul [(1, 24)] (minor tbl 0x4215310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x4314310, [(1, 6)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -78), (12, 144), (18, -12), (20, 276), (28, -132), (30, 18), (42, -30), (50, -90), (52, 24), (68, 36), (70, 24), (78, -60), (98, 54), (105, -12), (130, -24), (170, -48), (195, 24), (425, 12)] := by
  change add (mul [(1, 6)] (minor tbl 0x4314310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x6214310, [(1, 12)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, -102), (12, 168), (18, -12), (20, 276), (28, -108), (30, -6), (42, -54), (50, -66), (52, 48), (78, -48), (98, 54), (130, -48), (195, 24)] := by
  change add (mul [(1, 12)] (minor tbl 0x6214310)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5214310, [(1, -24)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 18), (12, 72), (18, -36), (20, 180), (28, -108), (30, 90), (42, -54), (50, -90), (98, 54)] := by
  change add (mul [(1, -24)] (minor tbl 0x5214310)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x5215210, [(1, 27)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, -36), (12, 180), (18, -90), (20, 180), (30, 90), (50, -90)] := by
  change add (mul [(1, 27)] (minor tbl 0x5215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -45)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 54)] := by
  change add (mul [(1, -45)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x676991a180440000, scale := 54,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 54) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes064536

#print axioms Core4Spokes064536.all_checked
#print axioms Core4Spokes064536.no_realization

namespace Core4Spokes065534

private abbrev tbl := table 7 7 0x476995a180440000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x3216210 = [(12, 2), (18, -2), (30, 2), (52, -2), (68, 2), (78, -2), (102, 1), (117, 1), (130, 2), (170, -2), (195, -1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x6216210 = [(18, -2), (78, 4), (102, 4), (338, -2), (442, 4), (578, -2), (663, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x3216310 = [(20, -2), (30, -2), (50, 2), (52, 2), (68, -2), (78, -2), (102, 2), (130, 2), (170, -1), (195, 1), (325, -1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x6216310 = [(30, -2), (68, -4), (78, 2), (102, 2), (130, 2), (170, 2), (338, -2), (442, 4), (578, -1), (663, -1), (1105, -1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x6316310 = [(50, -2), (130, 4), (170, 4), (338, -2), (442, 4), (578, -2), (1105, -2)] := by decide +kernel
private theorem minor_14 : minor tbl 0x6215410 = [(20, -2), (28, 4), (42, 1), (44, -2), (66, -1), (98, -2), (110, 2), (170, -1), (238, 1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x6315410 = [(12, 2), (28, 2), (42, -2), (44, -4), (70, 1), (102, 1), (110, -1), (242, 2), (374, -1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_17 : minor tbl 0x4216410 = [(8, 2), (12, -2), (20, -2), (28, -2), (42, -1), (52, 3), (68, -2), (70, 2), (102, 2), (170, -1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x5216410 = [(8, 2), (12, -2), (20, -2), (44, -2), (52, 3), (66, -1), (68, -2), (78, 2), (102, 2), (110, 2), (170, -1), (338, -2), (442, 2), (663, -1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x4316410 = [(8, 2), (20, -2), (28, -2), (44, -2), (52, 3), (68, -2), (70, -1), (154, 2), (170, 2), (374, -1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x5316410 = [(8, 2), (20, -2), (44, -4), (52, 3), (68, -2), (110, -1), (130, 2), (170, 2), (242, 2), (338, -2), (374, -1), (442, 2), (1105, -1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x5216510 = [(8, 2), (12, -2), (28, -2), (44, -2), (52, 3), (66, -1), (68, -2), (102, 2), (154, 2), (238, -1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x4325320 = [(8, -2), (12, 2), (20, 2), (28, 2), (30, 1), (44, 2), (52, -3), (66, -2), (70, -2), (154, 1)] := by decide +kernel

private def tail_23 : List WeightedMinor := []
private theorem value_23 : sumTerms tbl tail_23 = [] := rfl
private def tail_22 : List WeightedMinor := (0x4325320, [(1, -2)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 4), (12, -4), (20, -4), (28, -4), (30, -2), (44, -4), (52, 6), (66, 4), (70, 4), (154, -2)] := by
  change add (mul [(1, -2)] (minor tbl 0x4325320)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x5216510, [(1, -3)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, -2), (12, 2), (20, -4), (28, 2), (30, -2), (44, 2), (52, -3), (66, 7), (68, 6), (70, 4), (102, -6), (154, -8), (238, 3)] := by
  change add (mul [(1, -3)] (minor tbl 0x5216510)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x5316410, [(1, 2)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 2), (12, 2), (20, -8), (28, 2), (30, -2), (44, -6), (52, 3), (66, 7), (68, 2), (70, 4), (102, -6), (110, -2), (130, 4), (154, -8), (170, 4), (238, 3), (242, 4), (338, -4), (374, -2), (442, 4), (1105, -2)] := by
  change add (mul [(1, 2)] (minor tbl 0x5316410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x4316410, [(1, -3)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, -4), (12, 2), (20, -2), (28, 8), (30, -2), (52, -6), (66, 7), (68, 8), (70, 7), (102, -6), (110, -2), (130, 4), (154, -14), (170, -2), (238, 3), (242, 4), (338, -4), (374, 1), (442, 4), (1105, -2)] := by
  change add (mul [(1, -3)] (minor tbl 0x4316410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x5216410, [(1, 2)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(12, -2), (20, -6), (28, 8), (30, -2), (44, -4), (66, 5), (68, 4), (70, 7), (78, 4), (102, -2), (110, 2), (130, 4), (154, -14), (170, -4), (238, 3), (242, 4), (338, -8), (374, 1), (442, 8), (663, -2), (1105, -2)] := by
  change add (mul [(1, 2)] (minor tbl 0x5216410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x4216410, [(1, 4)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 8), (12, -10), (20, -14), (30, -2), (42, -4), (44, -4), (52, 12), (66, 5), (68, -4), (70, 15), (78, 4), (102, 6), (110, 2), (130, 4), (154, -14), (170, -8), (238, 3), (242, 4), (338, -8), (374, 1), (442, 8), (663, -2), (1105, -2)] := by
  change add (mul [(1, 4)] (minor tbl 0x4216410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x5415410, [(1, -2)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 8), (12, -10), (20, -14), (30, -2), (42, -4), (44, -4), (66, 5), (68, -4), (70, 15), (78, 4), (102, 6), (110, 2), (130, 4), (154, -14), (170, -8), (238, 3), (242, 4), (338, -4), (374, 1), (442, 8), (663, -2), (1105, -2)] := by
  change add (mul [(1, -2)] (minor tbl 0x5415410)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x6315410, [(1, 1)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 8), (12, -8), (20, -14), (28, 2), (30, -2), (42, -6), (44, -8), (66, 5), (68, -4), (70, 16), (78, 4), (102, 7), (110, 1), (130, 4), (154, -14), (170, -8), (238, 3), (242, 6), (338, -4), (442, 8), (663, -2), (1105, -2)] := by
  change add (mul [(1, 1)] (minor tbl 0x6315410)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x6215410, [(1, -3)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 8), (12, -8), (20, -8), (28, -10), (30, -2), (42, -9), (44, -2), (66, 8), (68, -4), (70, 16), (78, 4), (98, 6), (102, 7), (110, -5), (130, 4), (154, -14), (170, -5), (242, 6), (338, -4), (442, 8), (663, -2), (1105, -2)] := by
  change add (mul [(1, -3)] (minor tbl 0x6215410)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x6316310, [(1, 1)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 8), (12, -8), (20, -8), (28, -10), (30, -2), (42, -9), (44, -2), (50, -2), (66, 8), (68, -4), (70, 16), (78, 4), (98, 6), (102, 7), (110, -5), (130, 8), (154, -14), (170, -1), (242, 6), (338, -6), (442, 12), (578, -2), (663, -2), (1105, -4)] := by
  change add (mul [(1, 1)] (minor tbl 0x6316310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x6216310, [(1, -4)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 8), (12, -8), (20, -8), (28, -10), (30, 6), (42, -9), (44, -2), (50, -2), (66, 8), (68, 12), (70, 16), (78, -4), (98, 6), (102, -1), (110, -5), (154, -14), (170, -9), (242, 6), (338, 2), (442, -4), (578, 2), (663, 2)] := by
  change add (mul [(1, -4)] (minor tbl 0x6216310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x3216310, [(1, 1)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 8), (12, -8), (20, -10), (28, -10), (30, 4), (42, -9), (44, -2), (52, 2), (66, 8), (68, 10), (70, 16), (78, -6), (98, 6), (102, 1), (110, -5), (130, 2), (154, -14), (170, -10), (195, 1), (242, 6), (325, -1), (338, 2), (442, -4), (578, 2), (663, 2)] := by
  change add (mul [(1, 1)] (minor tbl 0x3216310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4315310, [(1, 1)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 6), (12, -6), (20, -6), (28, -10), (30, 5), (42, -9), (50, -2), (52, 2), (66, 6), (68, 10), (70, 16), (78, -6), (98, 6), (102, 1), (110, -4), (130, -2), (154, -14), (170, -10), (195, 1), (242, 6), (338, 2), (442, -4), (578, 2), (663, 2)] := by
  change add (mul [(1, 1)] (minor tbl 0x4315310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x5215310, [(1, 1)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 1), (12, -2), (18, 1), (20, -4), (28, -8), (30, 3), (42, -11), (50, -2), (52, 2), (66, 6), (68, 10), (70, 17), (78, -6), (98, 6), (102, 1), (110, -4), (130, -2), (154, -14), (170, -10), (195, 1), (242, 6), (338, 2), (442, -4), (578, 2), (663, 2)] := by
  change add (mul [(1, 1)] (minor tbl 0x5215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4215310, [(1, -7)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 36), (12, -16), (18, 1), (20, -18), (28, -22), (30, 17), (42, -11), (44, -14), (50, -2), (52, -12), (66, -1), (68, 10), (70, 10), (78, 8), (98, 6), (102, 1), (110, -4), (130, 12), (170, -10), (195, -6), (242, 6), (338, 2), (442, -4), (578, 2), (663, 2)] := by
  change add (mul [(1, -7)] (minor tbl 0x4215310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x4314310, [(1, 3)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 30), (12, -16), (18, 1), (20, -6), (28, -22), (30, 17), (42, -11), (44, -2), (50, -8), (52, -12), (66, -1), (68, 10), (70, 10), (78, 8), (98, 6), (102, 1), (110, 2), (130, 12), (170, -10), (195, -6), (338, 2), (442, -4), (578, 2), (663, 2)] := by
  change add (mul [(1, 3)] (minor tbl 0x4314310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x5214310, [(1, 1)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 25), (12, -12), (18, 2), (20, -2), (28, -22), (30, 13), (42, -11), (44, -2), (50, -7), (52, -10), (66, -1), (68, 10), (70, 10), (78, 6), (98, 6), (102, 1), (110, 2), (130, 10), (170, -10), (195, -5), (338, 2), (442, -4), (578, 2), (663, 2)] := by
  change add (mul [(1, 1)] (minor tbl 0x5214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4214310, [(1, 1)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 20), (12, -10), (18, 2), (20, 2), (28, -22), (30, 11), (42, -11), (50, -6), (52, -10), (68, 10), (70, 10), (78, 6), (98, 6), (102, 1), (130, 10), (170, -10), (195, -5), (338, 2), (442, -4), (578, 2), (663, 2)] := by
  change add (mul [(1, 1)] (minor tbl 0x4214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x6216210, [(1, 1)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 20), (12, -10), (20, 2), (28, -22), (30, 11), (42, -11), (50, -6), (52, -10), (68, 10), (70, 10), (78, 10), (98, 6), (102, 5), (130, 10), (170, -10), (195, -5)] := by
  change add (mul [(1, 1)] (minor tbl 0x6216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x3216210, [(1, -5)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 20), (12, -20), (18, 10), (20, 2), (28, -22), (30, 1), (42, -11), (50, -6), (70, 10), (78, 20), (98, 6), (117, -5)] := by
  change add (mul [(1, -5)] (minor tbl 0x3216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, 3)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 14), (12, -8), (18, 4), (20, 2), (28, -10), (30, 1), (42, -5), (50, -6), (70, 10), (78, 20), (117, -5)] := by
  change add (mul [(1, 3)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x4215210, [(1, 5)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 4), (12, 12), (18, -6), (20, 12), (30, 6), (50, -6)] := by
  change add (mul [(1, 5)] (minor tbl 0x4215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -3)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 10)] := by
  change add (mul [(1, -3)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x476995a180440000, scale := 10,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 10) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes065534

#print axioms Core4Spokes065534.all_checked
#print axioms Core4Spokes065534.no_realization

namespace Core4Spokes065634

private abbrev tbl := table 7 7 0x477195a180440000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_2 : minor tbl 0x6216210 = [(18, -2), (78, 4), (102, 4), (338, -2), (442, 4), (578, -2), (663, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_10 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_11 : minor tbl 0x6215410 = [(20, -2), (28, 4), (42, 1), (44, -2), (66, -1), (98, -2), (110, 2), (170, -1), (238, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_13 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x6315410 = [(12, 2), (28, 2), (42, -2), (44, -4), (70, 1), (102, 1), (110, -1), (242, 2), (374, -1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_16 : minor tbl 0x4216410 = [(8, 2), (12, -2), (20, -2), (28, -2), (42, -1), (52, 3), (68, -2), (70, 2), (102, 2), (170, -1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x5216410 = [(8, 2), (12, -2), (20, -2), (44, -2), (52, 3), (66, -1), (68, -2), (78, 2), (102, 2), (110, 2), (170, -1), (338, -2), (442, 2), (663, -1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x4316410 = [(8, 2), (20, -2), (28, -2), (44, -2), (68, 1), (70, -1), (154, 2), (170, 2), (374, -1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x5416410 = [(28, 3), (44, -3), (52, 2), (182, -2), (442, 1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x5216510 = [(8, 2), (12, -2), (28, -2), (44, -2), (52, 3), (66, -1), (68, -2), (102, 2), (154, 2), (238, -1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x5316510 = [(8, 2), (12, -2), (20, -2), (44, -2), (66, 2), (68, 1), (102, -1), (110, -1), (170, 2)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5416510 = [(28, 3), (44, -3), (52, -2), (286, 2), (442, -1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x6516510 = [(8, -2), (44, 4), (68, 4), (242, -2), (374, 2), (578, -2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x4314320 = [(8, 2), (20, -4), (44, 3), (50, 2), (66, -4), (110, 4), (242, -2), (275, -1), (363, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5314320 = [(8, 2), (12, 3), (18, -2), (20, -2), (28, -2), (52, -2), (66, -4), (70, 2), (78, 2), (99, 1), (110, 2), (130, -1), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x5414320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, 2), (130, -4), (154, -1), (286, 2), (325, 1), (429, -1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x6414320 = [(20, 2), (42, 2), (44, -2), (50, -2), (52, -2), (66, 2), (68, 2), (70, -4), (102, -2), (130, 2), (154, 2), (170, 1), (175, 1), (231, -1), (286, -1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x6514320 = [(12, -2), (18, 2), (28, 2), (42, 4), (52, -2), (63, -1), (68, 2), (70, -4), (78, -3), (98, -2), (102, -2), (130, 4), (238, 1), (245, 1), (338, 2), (442, -2), (663, 1), (845, -1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x4215320 = [(8, -2), (12, 2), (20, -3), (42, -2), (44, 2), (50, 2), (52, 2), (66, -2), (70, 4), (78, 1), (130, -2), (154, -2), (175, -1), (231, 1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5215320 = [(8, -2), (12, 4), (18, -2), (28, -3), (42, -4), (63, 1), (70, 4), (98, 2), (245, -1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x6415320 = [(20, 2), (44, -2), (50, -2), (52, -2), (66, 4), (68, 2), (78, -2), (102, -2), (110, -4), (130, 4), (170, 1), (242, 2), (275, 1), (286, -1), (338, 2), (363, -1), (442, -2), (663, 1), (845, -1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x6515320 = [(12, -2), (18, 2), (28, 2), (52, -2), (66, 4), (68, 2), (70, -2), (78, -1), (99, -1), (102, -2), (110, -2), (130, 2), (154, -2), (238, 1), (385, 1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x4325320 = [(8, -2), (12, 2), (20, 2), (28, 2), (30, 1), (44, 2), (52, -3), (66, -2), (70, -2), (154, 1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x3216320 = [(8, -2), (12, 2), (20, 2), (52, 2), (68, -1), (78, -2), (102, 1), (130, 1), (170, -2)] := by decide +kernel
private theorem minor_35 : minor tbl 0x6216520 = [(42, 2), (52, 4), (66, -2), (78, -2), (182, -2), (238, -2), (286, -2), (338, 1), (374, 2), (429, 1), (442, -2), (1547, 1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x5416520 = [(20, -2), (28, 4), (42, -2), (44, -2), (66, 2), (78, 2), (98, 1), (110, -1), (170, 2), (182, -2), (238, -2), (286, 2), (429, -1), (442, -2), (1547, 1)] := by decide +kernel

private def tail_37 : List WeightedMinor := []
private theorem value_37 : sumTerms tbl tail_37 = [] := rfl
private def tail_36 : List WeightedMinor := (0x5416520, [(1, 36)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(20, -72), (28, 144), (42, -72), (44, -72), (66, 72), (78, 72), (98, 36), (110, -36), (170, 72), (182, -72), (238, -72), (286, 72), (429, -36), (442, -72), (1547, 36)] := by
  change add (mul [(1, 36)] (minor tbl 0x5416520)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x6216520, [(1, -36)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(20, -72), (28, 144), (42, -144), (44, -72), (52, -144), (66, 144), (78, 144), (98, 36), (110, -36), (170, 72), (286, 144), (338, -36), (374, -72), (429, -72)] := by
  change add (mul [(1, -36)] (minor tbl 0x6216520)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x3216320, [(1, -24)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 48), (12, -48), (20, -120), (28, 144), (42, -144), (44, -72), (52, -192), (66, 144), (68, 24), (78, 192), (98, 36), (102, -24), (110, -36), (130, -24), (170, 120), (286, 144), (338, -36), (374, -72), (429, -72)] := by
  change add (mul [(1, -24)] (minor tbl 0x3216320)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x4325320, [(1, -72)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 192), (12, -192), (20, -264), (30, -72), (42, -144), (44, -216), (52, 24), (66, 288), (68, 24), (70, 144), (78, 192), (98, 36), (102, -24), (110, -36), (130, -24), (154, -72), (170, 120), (286, 144), (338, -36), (374, -72), (429, -72)] := by
  change add (mul [(1, -72)] (minor tbl 0x4325320)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x6515320, [(1, 9)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 192), (12, -210), (18, 18), (20, -264), (28, 18), (30, -72), (42, -144), (44, -216), (52, 6), (66, 324), (68, 42), (70, 126), (78, 183), (98, 36), (99, -9), (102, -42), (110, -54), (130, -6), (154, -90), (170, 120), (238, 9), (286, 144), (338, -36), (374, -72), (385, 9), (429, -72)] := by
  change add (mul [(1, 9)] (minor tbl 0x6515320)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x6415320, [(1, -39)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, 192), (12, -210), (18, 18), (20, -342), (28, 18), (30, -72), (42, -144), (44, -138), (50, 78), (52, 84), (66, 168), (68, -36), (70, 126), (78, 261), (98, 36), (99, -9), (102, 36), (110, 102), (130, -162), (154, -90), (170, 81), (238, 9), (242, -78), (275, -39), (286, 183), (338, -114), (363, 39), (374, -72), (385, 9), (429, -72), (442, 78), (663, -39), (845, 39)] := by
  change add (mul [(1, -39)] (minor tbl 0x6415320)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5215320, [(1, 39)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 114), (12, -54), (18, -60), (20, -342), (28, -99), (30, -72), (42, -300), (44, -138), (50, 78), (52, 84), (63, 39), (66, 168), (68, -36), (70, 282), (78, 261), (98, 114), (99, -9), (102, 36), (110, 102), (130, -162), (154, -90), (170, 81), (238, 9), (242, -78), (245, -39), (275, -39), (286, 183), (338, -114), (363, 39), (374, -72), (385, 9), (429, -72), (442, 78), (663, -39), (845, 39)] := by
  change add (mul [(1, 39)] (minor tbl 0x5215320)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x4215320, [(1, 3)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 108), (12, -48), (18, -60), (20, -351), (28, -99), (30, -72), (42, -306), (44, -132), (50, 84), (52, 90), (63, 39), (66, 162), (68, -36), (70, 294), (78, 264), (98, 114), (99, -9), (102, 36), (110, 102), (130, -168), (154, -96), (170, 81), (175, -3), (231, 3), (238, 9), (242, -78), (245, -39), (275, -39), (286, 183), (338, -114), (363, 39), (374, -72), (385, 9), (429, -72), (442, 78), (663, -39), (845, 39)] := by
  change add (mul [(1, 3)] (minor tbl 0x4215320)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x6514320, [(1, 39)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 108), (12, -126), (18, 18), (20, -351), (28, -21), (30, -72), (42, -150), (44, -132), (50, 84), (52, 12), (66, 162), (68, 42), (70, 138), (78, 147), (98, 36), (99, -9), (102, -42), (110, 102), (130, -12), (154, -96), (170, 81), (175, -3), (231, 3), (238, 48), (242, -78), (275, -39), (286, 183), (338, -36), (363, 39), (374, -72), (385, 9), (429, -72)] := by
  change add (mul [(1, 39)] (minor tbl 0x6514320)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x6414320, [(1, 3)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 108), (12, -126), (18, 18), (20, -345), (28, -21), (30, -72), (42, -144), (44, -138), (50, 78), (52, 6), (66, 168), (68, 48), (70, 126), (78, 147), (98, 36), (99, -9), (102, -48), (110, 102), (130, -6), (154, -90), (170, 84), (238, 48), (242, -78), (275, -39), (286, 180), (338, -36), (363, 39), (374, -72), (385, 9), (429, -72)] := by
  change add (mul [(1, 3)] (minor tbl 0x6414320)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x5414320, [(1, -72)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 108), (12, -270), (18, 162), (20, -489), (28, 123), (30, -144), (42, -144), (44, 6), (50, 222), (52, 6), (66, 24), (68, 48), (70, -18), (78, 3), (98, 36), (99, -9), (102, -48), (110, 102), (130, 282), (154, -18), (170, 84), (238, 48), (242, -78), (275, -39), (286, 36), (325, -72), (338, -36), (363, 39), (374, -72), (385, 9)] := by
  change add (mul [(1, -72)] (minor tbl 0x5414320)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5314320, [(1, 9)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 126), (12, -243), (18, 144), (20, -507), (28, 105), (30, -144), (42, -144), (44, 6), (50, 222), (52, -12), (66, -12), (68, 48), (78, 21), (98, 36), (102, -48), (110, 120), (130, 273), (170, 84), (238, 48), (242, -78), (275, -39), (286, 36), (325, -72), (338, -36), (363, 39), (374, -72)] := by
  change add (mul [(1, 9)] (minor tbl 0x5314320)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x4314320, [(1, -39)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 48), (12, -243), (18, 144), (20, -351), (28, 105), (30, -144), (42, -144), (44, -111), (50, 144), (52, -12), (66, 144), (68, 48), (78, 21), (98, 36), (102, -48), (110, -36), (130, 273), (170, 84), (238, 48), (286, 36), (325, -72), (338, -36), (374, -72)] := by
  change add (mul [(1, -39)] (minor tbl 0x4314320)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x6516510, [(1, 36)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, -24), (12, -243), (18, 144), (20, -351), (28, 105), (30, -144), (42, -144), (44, 33), (50, 144), (52, -12), (66, 144), (68, 192), (78, 21), (98, 36), (102, -48), (110, -36), (130, 273), (170, 84), (238, 48), (242, -72), (286, 36), (325, -72), (338, -36), (578, -72)] := by
  change add (mul [(1, 36)] (minor tbl 0x6516510)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5416510, [(1, -15)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, -24), (12, -243), (18, 144), (20, -351), (28, 60), (30, -144), (42, -144), (44, 78), (50, 144), (52, 18), (66, 144), (68, 192), (78, 21), (98, 36), (102, -48), (110, -36), (130, 273), (170, 84), (238, 48), (242, -72), (286, 6), (325, -72), (338, -36), (442, 15), (578, -72)] := by
  change add (mul [(1, -15)] (minor tbl 0x5416510)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x5316510, [(1, 30)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 36), (12, -303), (18, 144), (20, -411), (28, 60), (30, -144), (42, -144), (44, 18), (50, 144), (52, 18), (66, 204), (68, 222), (78, 21), (98, 36), (102, -78), (110, -66), (130, 273), (170, 144), (238, 48), (242, -72), (286, 6), (325, -72), (338, -36), (442, 15), (578, -72)] := by
  change add (mul [(1, 30)] (minor tbl 0x5316510)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x5216510, [(1, -12)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 12), (12, -279), (18, 144), (20, -411), (28, 84), (30, -144), (42, -144), (44, 42), (50, 144), (52, -18), (66, 216), (68, 246), (78, 21), (98, 36), (102, -102), (110, -66), (130, 273), (154, -24), (170, 144), (238, 60), (242, -72), (286, 6), (325, -72), (338, -36), (442, 15), (578, -72)] := by
  change add (mul [(1, -12)] (minor tbl 0x5216510)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x5416410, [(1, -15)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 12), (12, -279), (18, 144), (20, -411), (28, 39), (30, -144), (42, -144), (44, 87), (50, 144), (52, -48), (66, 216), (68, 246), (78, 21), (98, 36), (102, -102), (110, -66), (130, 273), (154, -24), (170, 144), (182, 30), (238, 60), (242, -72), (286, 6), (325, -72), (338, -36), (578, -72)] := by
  change add (mul [(1, -15)] (minor tbl 0x5416410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x4316410, [(1, -54)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, -96), (12, -279), (18, 144), (20, -303), (28, 147), (30, -144), (42, -144), (44, 195), (50, 144), (52, -48), (66, 216), (68, 192), (70, 54), (78, 21), (98, 36), (102, -102), (110, -66), (130, 273), (154, -132), (170, 36), (182, 30), (238, 60), (242, -72), (286, 6), (325, -72), (338, -36), (374, 54), (578, -72)] := by
  change add (mul [(1, -54)] (minor tbl 0x4316410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x5216410, [(1, 72)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 48), (12, -423), (18, 144), (20, -447), (28, 147), (30, -144), (42, -144), (44, 51), (50, 144), (52, 168), (66, 144), (68, 48), (70, 54), (78, 165), (98, 36), (102, 42), (110, 78), (130, 273), (154, -132), (170, -36), (182, 30), (238, 60), (242, -72), (286, 6), (325, -72), (338, -180), (374, 54), (442, 144), (578, -72), (663, -72)] := by
  change add (mul [(1, 72)] (minor tbl 0x5216410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x4216410, [(1, 24)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 96), (12, -471), (18, 144), (20, -495), (28, 99), (30, -144), (42, -168), (44, 51), (50, 144), (52, 240), (66, 144), (70, 102), (78, 165), (98, 36), (102, 90), (110, 78), (130, 273), (154, -132), (170, -60), (182, 30), (238, 60), (242, -72), (286, 6), (325, -72), (338, -180), (374, 54), (442, 144), (578, -72), (663, -72)] := by
  change add (mul [(1, 24)] (minor tbl 0x4216410)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x5415410, [(1, -54)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 96), (12, -471), (18, 144), (20, -495), (28, 99), (30, -144), (42, -168), (44, 51), (50, 144), (52, -84), (66, 144), (70, 102), (78, 165), (98, 36), (102, 90), (110, 78), (130, 273), (154, -132), (170, -60), (182, 30), (238, 60), (242, -72), (286, 6), (325, -72), (338, -72), (374, 54), (442, 144), (578, -72), (663, -72)] := by
  change add (mul [(1, -54)] (minor tbl 0x5415410)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x6315410, [(1, 54)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 96), (12, -363), (18, 144), (20, -495), (28, 207), (30, -144), (42, -276), (44, -165), (50, 144), (52, -84), (66, 144), (70, 156), (78, 165), (98, 36), (102, 144), (110, 24), (130, 273), (154, -132), (170, -60), (182, 30), (238, 60), (242, 36), (286, 6), (325, -72), (338, -72), (442, 144), (578, -72), (663, -72)] := by
  change add (mul [(1, 54)] (minor tbl 0x6315410)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x5315410, [(1, 20)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 96), (12, -303), (18, 144), (20, -495), (28, 207), (30, -144), (42, -276), (44, -225), (50, 144), (52, -44), (66, 144), (70, 156), (78, 125), (98, 36), (102, 144), (110, 24), (130, 293), (154, -132), (170, -60), (182, 30), (238, 60), (242, 36), (286, 6), (325, -72), (338, -72), (442, 144), (578, -72), (663, -72)] := by
  change add (mul [(1, 20)] (minor tbl 0x5315410)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4315410, [(1, -3)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 96), (12, -312), (18, 144), (20, -495), (28, 207), (30, -144), (42, -276), (44, -216), (50, 144), (52, -38), (66, 144), (70, 156), (78, 125), (98, 36), (102, 144), (110, 24), (130, 296), (154, -132), (170, -60), (182, 30), (238, 60), (242, 36), (325, -72), (338, -72), (442, 144), (578, -72), (663, -72)] := by
  change add (mul [(1, -3)] (minor tbl 0x4315410)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x6215410, [(1, -60)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 96), (12, -312), (18, 144), (20, -375), (28, -33), (30, -144), (42, -336), (44, -96), (50, 144), (52, -38), (66, 204), (70, 156), (78, 125), (98, 156), (102, 144), (110, -96), (130, 296), (154, -132), (182, 30), (242, 36), (325, -72), (338, -72), (442, 144), (578, -72), (663, -72)] := by
  change add (mul [(1, -60)] (minor tbl 0x6215410)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x5215410, [(1, 15)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 96), (12, -312), (18, 144), (20, -420), (28, 12), (30, -144), (42, -336), (44, -96), (50, 144), (52, -8), (66, 204), (70, 156), (78, 140), (98, 156), (102, 144), (110, -96), (130, 296), (154, -132), (242, 36), (325, -72), (338, -72), (442, 144), (578, -72), (663, -72)] := by
  change add (mul [(1, 15)] (minor tbl 0x5215410)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4215410, [(1, -4)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 96), (12, -312), (18, 144), (20, -408), (30, -144), (42, -336), (44, -96), (50, 144), (66, 204), (70, 156), (78, 144), (98, 156), (102, 144), (110, -96), (130, 288), (154, -132), (242, 36), (325, -72), (338, -72), (442, 144), (578, -72), (663, -72)] := by
  change add (mul [(1, -4)] (minor tbl 0x4215410)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4315310, [(1, 72)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, -48), (12, -168), (18, 144), (20, -120), (30, -72), (42, -336), (44, 48), (66, 60), (70, 156), (78, 144), (98, 156), (102, 144), (110, -24), (154, -132), (242, 36), (338, -72), (442, 144), (578, -72), (663, -72)] := by
  change add (mul [(1, 72)] (minor tbl 0x4315310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x5215310, [(1, -90)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 402), (12, -528), (18, 54), (20, -300), (28, -180), (30, 108), (42, -156), (44, 48), (66, 60), (70, 66), (78, 144), (98, 156), (102, 144), (110, -24), (154, -132), (242, 36), (338, -72), (442, 144), (578, -72), (663, -72)] := by
  change add (mul [(1, -90)] (minor tbl 0x5215310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x4215310, [(1, -66)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 732), (12, -660), (18, 54), (20, -432), (28, -312), (30, 240), (42, -156), (44, -84), (52, -132), (66, -6), (78, 276), (98, 156), (102, 144), (110, -24), (130, 132), (195, -66), (242, 36), (338, -72), (442, 144), (578, -72), (663, -72)] := by
  change add (mul [(1, -66)] (minor tbl 0x4215310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4314310, [(1, 18)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 696), (12, -660), (18, 54), (20, -360), (28, -312), (30, 240), (42, -156), (44, -12), (50, -36), (52, -132), (66, -6), (78, 276), (98, 156), (102, 144), (110, 12), (130, 132), (195, -66), (338, -72), (442, 144), (578, -72), (663, -72)] := by
  change add (mul [(1, 18)] (minor tbl 0x4314310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x5214310, [(1, 66)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 366), (12, -396), (18, 120), (20, -96), (28, -312), (30, -24), (42, -156), (44, -12), (50, 30), (66, -6), (78, 144), (98, 156), (102, 144), (110, 12), (338, -72), (442, 144), (578, -72), (663, -72)] := by
  change add (mul [(1, 66)] (minor tbl 0x5214310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x4214310, [(1, 6)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 336), (12, -384), (18, 120), (20, -72), (28, -312), (30, -36), (42, -156), (50, 36), (78, 144), (98, 156), (102, 144), (338, -72), (442, 144), (578, -72), (663, -72)] := by
  change add (mul [(1, 6)] (minor tbl 0x4214310)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x6216210, [(1, -36)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 336), (12, -384), (18, 192), (20, -72), (28, -312), (30, -36), (42, -156), (50, 36), (98, 156)] := by
  change add (mul [(1, -36)] (minor tbl 0x6216210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x5215210, [(1, 78)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 180), (12, -72), (18, 36), (20, -72), (30, -36), (50, 36)] := by
  change add (mul [(1, 78)] (minor tbl 0x5215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 18)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 144)] := by
  change add (mul [(1, 18)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x477195a180440000, scale := 144,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 144) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes065634

#print axioms Core4Spokes065634.all_checked
#print axioms Core4Spokes065634.no_realization

end Erdos132.CoreFourSingleGram
