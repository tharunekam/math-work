import ReflectedGramSoundness
import PatternRestriction

namespace Erdos132.CoreFourSingleGram

open Erdos132.ReflectedSparse Erdos132.ReflectedPattern
open Erdos132.PatternRestriction

set_option maxHeartbeats 0
set_option maxRecDepth 150000

namespace Core4Spokes636544

private abbrev tbl := table 7 7 0x496999a0c0470000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x3216210 = [(12, 1), (18, -1), (28, 2), (30, 1), (42, 1), (68, -2), (70, -2), (78, -4), (102, 3), (117, 1), (153, -1), (170, 2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x4216210 = [(12, 1), (18, -1), (28, -2), (30, 1), (42, 2), (66, -4), (68, 2), (70, 2), (99, 1), (102, 2), (105, -1), (153, -1), (170, -2), (255, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x5216210 = [(12, 1), (18, -1), (28, -2), (42, 3), (66, -4), (68, 2), (98, 2), (99, 1), (102, 2), (147, -1), (153, -1), (238, -2), (357, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x6216210 = [(12, -2), (42, 2), (98, -2), (102, 6), (153, -2), (238, 4), (578, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x6214310 = [(8, -1), (12, 1), (28, -3), (30, -1), (44, 2), (50, 1), (52, 2), (66, -2), (68, -1), (70, 4), (78, 1), (102, 1), (110, -2), (130, -2), (165, 1), (175, -1), (255, -1), (425, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x6215310 = [(8, -1), (12, 1), (28, -3), (30, -1), (44, 2), (52, 2), (66, -2), (68, -1), (70, 3), (78, 1), (98, 2), (102, 1), (110, -2), (165, 1), (182, -2), (245, -1), (255, -1), (595, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x3216310 = [(20, -1), (28, -2), (30, -1), (42, 2), (50, 1), (52, 2), (70, -1), (78, -2), (130, -2), (170, 3), (195, 1), (255, -1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4216310 = [(8, -1), (20, 1), (28, -3), (30, -1), (42, 2), (44, 2), (66, -1), (68, 1), (110, -2), (154, 2), (165, 1), (170, 2), (231, -1), (255, -1), (374, -2), (561, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x6216310 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, 1), (68, -2), (70, 1), (78, 1), (98, -1), (102, 2), (170, 3), (182, 2), (255, -2), (273, -1), (357, 1), (442, -2), (578, 1), (663, 1), (867, -1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4316310 = [(20, 1), (28, -2), (50, -1), (52, 2), (70, 2), (110, -3), (130, 1), (154, 2), (170, 1), (275, 1), (286, -2), (385, -1), (425, -1), (935, 1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x5316310 = [(20, 1), (28, -2), (30, 1), (42, 2), (50, -1), (52, 2), (70, 2), (78, -2), (105, -1), (110, -4), (130, 1), (170, 1), (255, 1), (275, 1), (425, -1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x6316310 = [(20, -2), (70, 2), (98, -2), (130, 2), (170, 4), (182, 4), (338, -2), (425, -2), (455, -2), (595, 2), (1105, 2), (1445, -2)] := by decide +kernel
private theorem minor_17 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x6215410 = [(20, -1), (28, 1), (70, -1), (98, 1), (110, 2), (154, -2), (170, -1), (238, 1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x6315410 = [(12, 1), (42, 1), (44, -1), (66, -2), (102, 1), (154, -1), (242, 2), (374, -1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_23 : minor tbl 0x4216410 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, 2), (44, -2), (66, -1), (68, 4), (70, -1), (102, -1), (110, 2), (170, -1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5216410 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, 2), (44, -2), (66, -1), (68, 4), (70, -1), (78, 1), (102, -1), (110, 2), (170, -1), (182, 2), (273, -1), (442, -2), (663, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x6216410 = [(8, -1), (12, -1), (20, 1), (28, 1), (42, 1), (66, 1), (68, 3), (70, -2), (98, -2), (154, 2), (170, -2), (231, -1), (238, 2), (245, 1), (357, 1), (374, -2), (561, 1), (595, -2), (867, -1), (1445, 1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x5316410 = [(8, 1), (20, -1), (28, -2), (44, -3), (52, 3), (68, 1), (70, 2), (110, -1), (130, 1), (154, -1), (170, -1), (182, 2), (242, 2), (338, -2), (374, -1), (455, -1), (1105, 1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x5416410 = [(52, 1), (182, 1), (286, -2), (442, 1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x6316510 = [(8, -1), (12, 1), (20, -1), (28, 1), (42, -2), (52, 1), (68, 2), (70, 1), (98, -2), (102, -2), (110, 1), (147, 1), (154, 2), (182, 1), (238, 1), (286, -2), (357, -2), (385, -1), (442, 1), (578, -1), (595, 1), (867, 1), (935, 1), (1445, -1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x4314320 = [(8, 2), (20, -4), (44, 3), (50, 2), (66, -4), (110, 4), (242, -2), (275, -1), (363, 1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x6314320 = [(8, 1), (20, -1), (44, -2), (52, 3), (66, 1), (68, -1), (78, -2), (170, 1), (286, -2), (374, 2), (429, 1), (561, -1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x5414320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, 2), (130, -4), (154, -1), (286, 2), (325, 1), (429, -1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x6414320 = [(20, 1), (44, -1), (50, -1), (52, 2), (66, 3), (68, -2), (78, -2), (110, -4), (130, 1), (170, 3), (242, 2), (275, 1), (363, -1), (374, -2), (425, -1), (561, 1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x4215320 = [(8, -2), (12, 2), (20, -3), (42, -2), (44, 2), (50, 2), (52, 2), (66, -2), (70, 4), (78, 1), (130, -2), (154, -2), (175, -1), (231, 1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x4325320 = [(8, -2), (12, 2), (20, 2), (28, 2), (30, 1), (44, 2), (52, -3), (66, -2), (70, -2), (154, 1)] := by decide +kernel

private def tail_35 : List WeightedMinor := []
private theorem value_35 : sumTerms tbl tail_35 = [] := rfl
private def tail_34 : List WeightedMinor := (0x4325320, [(1, -6)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 12), (12, -12), (20, -12), (28, -12), (30, -6), (44, -12), (52, 18), (66, 12), (70, 12), (154, -6)] := by
  change add (mul [(1, -6)] (minor tbl 0x4325320)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x4215320, [(1, 2)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 8), (12, -8), (20, -18), (28, -12), (30, -6), (42, -4), (44, -8), (50, 4), (52, 22), (66, 8), (70, 20), (78, 2), (130, -4), (154, -10), (175, -2), (231, 2)] := by
  change add (mul [(1, 2)] (minor tbl 0x4215320)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x6414320, [(1, -4)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 8), (12, -8), (20, -22), (28, -12), (30, -6), (42, -4), (44, -4), (50, 8), (52, 14), (66, -4), (68, 8), (70, 20), (78, 10), (110, 16), (130, -8), (154, -10), (170, -12), (175, -2), (231, 2), (242, -8), (275, -4), (363, 4), (374, 8), (425, 4), (561, -4)] := by
  change add (mul [(1, -4)] (minor tbl 0x6414320)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x5414320, [(1, -2)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, 8), (12, -12), (18, 4), (20, -26), (28, -8), (30, -8), (42, -4), (50, 12), (52, 14), (66, -8), (68, 8), (70, 16), (78, 6), (110, 16), (154, -8), (170, -12), (175, -2), (231, 2), (242, -8), (275, -4), (286, -4), (325, -2), (363, 4), (374, 8), (425, 4), (429, 2), (561, -4)] := by
  change add (mul [(1, -2)] (minor tbl 0x5414320)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x6314320, [(1, -2)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 6), (12, -12), (18, 4), (20, -24), (28, -8), (30, -8), (42, -4), (44, 4), (50, 12), (52, 8), (66, -10), (68, 10), (70, 16), (78, 10), (110, 16), (154, -8), (170, -14), (175, -2), (231, 2), (242, -8), (275, -4), (325, -2), (363, 4), (374, 4), (425, 4), (561, -2)] := by
  change add (mul [(1, -2)] (minor tbl 0x6314320)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x4314320, [(1, -4)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -2), (12, -12), (18, 4), (20, -8), (28, -8), (30, -8), (42, -4), (44, -8), (50, 4), (52, 8), (66, 6), (68, 10), (70, 16), (78, 10), (154, -8), (170, -14), (175, -2), (231, 2), (325, -2), (374, 4), (425, 4), (561, -2)] := by
  change add (mul [(1, -4)] (minor tbl 0x4314320)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x6316510, [(1, 2)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -4), (12, -10), (18, 4), (20, -10), (28, -6), (30, -8), (42, -8), (44, -8), (50, 4), (52, 10), (66, 6), (68, 14), (70, 18), (78, 10), (98, -4), (102, -4), (110, 2), (147, 2), (154, -4), (170, -14), (175, -2), (182, 2), (231, 2), (238, 2), (286, -4), (325, -2), (357, -4), (374, 4), (385, -2), (425, 4), (442, 2), (561, -2), (578, -2), (595, 2), (867, 2), (935, 2), (1445, -2)] := by
  change add (mul [(1, 2)] (minor tbl 0x6316510)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x5416410, [(1, -2)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -4), (12, -10), (18, 4), (20, -10), (28, -6), (30, -8), (42, -8), (44, -8), (50, 4), (52, 8), (66, 6), (68, 14), (70, 18), (78, 10), (98, -4), (102, -4), (110, 2), (147, 2), (154, -4), (170, -14), (175, -2), (231, 2), (238, 2), (325, -2), (357, -4), (374, 4), (385, -2), (425, 4), (561, -2), (578, -2), (595, 2), (867, 2), (935, 2), (1445, -2)] := by
  change add (mul [(1, -2)] (minor tbl 0x5416410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x5316410, [(1, -2)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -6), (12, -10), (18, 4), (20, -8), (28, -2), (30, -8), (42, -8), (44, -2), (50, 4), (52, 2), (66, 6), (68, 12), (70, 14), (78, 10), (98, -4), (102, -4), (110, 4), (130, -2), (147, 2), (154, -2), (170, -12), (175, -2), (182, -4), (231, 2), (238, 2), (242, -4), (325, -2), (338, 4), (357, -4), (374, 6), (385, -2), (425, 4), (455, 2), (561, -2), (578, -2), (595, 2), (867, 2), (935, 2), (1105, -2), (1445, -2)] := by
  change add (mul [(1, -2)] (minor tbl 0x5316410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x6216410, [(1, 4)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, -10), (12, -14), (18, 4), (20, -4), (28, 2), (30, -8), (42, -4), (44, -2), (50, 4), (52, 2), (66, 10), (68, 24), (70, 6), (78, 10), (98, -12), (102, -4), (110, 4), (130, -2), (147, 2), (154, 6), (170, -20), (175, -2), (182, -4), (231, -2), (238, 10), (242, -4), (245, 4), (325, -2), (338, 4), (374, -2), (385, -2), (425, 4), (455, 2), (561, 2), (578, -2), (595, -6), (867, -2), (935, 2), (1105, -2), (1445, 2)] := by
  change add (mul [(1, 4)] (minor tbl 0x6216410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5216410, [(1, 2)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, -8), (12, -16), (18, 4), (20, -6), (28, -2), (30, -8), (44, -6), (50, 4), (52, 2), (66, 8), (68, 32), (70, 4), (78, 12), (98, -12), (102, -6), (110, 8), (130, -2), (147, 2), (154, 6), (170, -22), (175, -2), (231, -2), (238, 10), (242, -4), (245, 4), (273, -2), (325, -2), (338, 4), (374, -2), (385, -2), (425, 4), (442, -4), (455, 2), (561, 2), (578, -2), (595, -6), (663, 2), (867, -2), (935, 2), (1105, -2), (1445, 2)] := by
  change add (mul [(1, 2)] (minor tbl 0x5216410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x4216410, [(1, -6)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, -14), (12, -10), (18, 4), (28, 10), (30, -8), (42, -12), (44, 6), (50, 4), (52, 2), (66, 14), (68, 8), (70, 10), (78, 12), (98, -12), (110, -4), (130, -2), (147, 2), (154, 6), (170, -16), (175, -2), (231, -2), (238, 10), (242, -4), (245, 4), (273, -2), (325, -2), (338, 4), (374, -2), (385, -2), (425, 4), (442, -4), (455, 2), (561, 2), (578, -2), (595, -6), (663, 2), (867, -2), (935, 2), (1105, -2), (1445, 2)] := by
  change add (mul [(1, -6)] (minor tbl 0x4216410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5415410, [(1, 1)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, -14), (12, -10), (18, 4), (28, 10), (30, -8), (42, -12), (44, 6), (50, 4), (52, 8), (66, 14), (68, 8), (70, 10), (78, 12), (98, -12), (110, -4), (130, -2), (147, 2), (154, 6), (170, -16), (175, -2), (231, -2), (238, 10), (242, -4), (245, 4), (273, -2), (325, -2), (338, 2), (374, -2), (385, -2), (425, 4), (442, -4), (455, 2), (561, 2), (578, -2), (595, -6), (663, 2), (867, -2), (935, 2), (1105, -2), (1445, 2)] := by
  change add (mul [(1, 1)] (minor tbl 0x5415410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x6315410, [(1, 2)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, -14), (12, -8), (18, 4), (28, 10), (30, -8), (42, -10), (44, 4), (50, 4), (52, 8), (66, 10), (68, 8), (70, 10), (78, 12), (98, -12), (102, 2), (110, -4), (130, -2), (147, 2), (154, 4), (170, -16), (175, -2), (231, -2), (238, 10), (245, 4), (273, -2), (325, -2), (338, 2), (374, -4), (385, -2), (425, 4), (442, -4), (455, 2), (561, 2), (578, -2), (595, -6), (663, 2), (867, -2), (935, 2), (1105, -2), (1445, 2)] := by
  change add (mul [(1, 2)] (minor tbl 0x6315410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x5315410, [(1, 2)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, -14), (12, -2), (18, 4), (28, 10), (30, -8), (42, -10), (44, -2), (50, 4), (52, 12), (66, 10), (68, 8), (70, 10), (78, 8), (98, -12), (102, 2), (110, -4), (147, 2), (154, 4), (170, -16), (175, -2), (231, -2), (238, 10), (245, 4), (273, -2), (325, -2), (338, 2), (374, -4), (385, -2), (425, 4), (442, -4), (455, 2), (561, 2), (578, -2), (595, -6), (663, 2), (867, -2), (935, 2), (1105, -2), (1445, 2)] := by
  change add (mul [(1, 2)] (minor tbl 0x5315410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x4315410, [(1, -2)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, -14), (12, -8), (18, 4), (28, 10), (30, -8), (42, -10), (44, 4), (50, 4), (52, 16), (66, 10), (68, 8), (70, 10), (78, 8), (98, -12), (102, 2), (110, -4), (130, 2), (147, 2), (154, 4), (170, -16), (175, -2), (231, -2), (238, 10), (245, 4), (273, -2), (286, -4), (325, -2), (338, 2), (374, -4), (385, -2), (425, 4), (442, -4), (455, 2), (561, 2), (578, -2), (595, -6), (663, 2), (867, -2), (935, 2), (1105, -2), (1445, 2)] := by
  change add (mul [(1, -2)] (minor tbl 0x4315410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x6215410, [(1, 2)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, -14), (12, -8), (18, 4), (20, -2), (28, 12), (30, -8), (42, -10), (44, 4), (50, 4), (52, 16), (66, 10), (68, 8), (70, 8), (78, 8), (98, -10), (102, 2), (130, 2), (147, 2), (170, -18), (175, -2), (231, -2), (238, 12), (245, 4), (273, -2), (286, -4), (325, -2), (338, 2), (374, -4), (385, -2), (425, 4), (442, -4), (455, 2), (561, 2), (578, -2), (595, -6), (663, 2), (867, -2), (935, 2), (1105, -2), (1445, 2)] := by
  change add (mul [(1, 2)] (minor tbl 0x6215410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x5215410, [(1, -4)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, -14), (12, -8), (18, 4), (20, 10), (30, -8), (42, -10), (44, 4), (50, 4), (52, 8), (66, 10), (68, 8), (70, 8), (78, 4), (98, -10), (102, 2), (130, 2), (147, 2), (170, -18), (175, -2), (182, 8), (231, -2), (238, 12), (245, 4), (273, -2), (286, -4), (325, -2), (338, 2), (374, -4), (385, -2), (425, 4), (442, -4), (455, 2), (561, 2), (578, -2), (595, -6), (663, 2), (867, -2), (935, 2), (1105, -2), (1445, 2)] := by
  change add (mul [(1, -4)] (minor tbl 0x5215410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x6316310, [(1, 1)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, -14), (12, -8), (18, 4), (20, 8), (30, -8), (42, -10), (44, 4), (50, 4), (52, 8), (66, 10), (68, 8), (70, 10), (78, 4), (98, -12), (102, 2), (130, 4), (147, 2), (170, -14), (175, -2), (182, 12), (231, -2), (238, 12), (245, 4), (273, -2), (286, -4), (325, -2), (374, -4), (385, -2), (425, 2), (442, -4), (561, 2), (578, -2), (595, -4), (663, 2), (867, -2), (935, 2)] := by
  change add (mul [(1, 1)] (minor tbl 0x6316310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x5316310, [(1, 2)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, -14), (12, -8), (18, 4), (20, 10), (28, -4), (30, -6), (42, -6), (44, 4), (50, 2), (52, 12), (66, 10), (68, 8), (70, 14), (98, -12), (102, 2), (105, -2), (110, -8), (130, 6), (147, 2), (170, -12), (175, -2), (182, 12), (231, -2), (238, 12), (245, 4), (255, 2), (273, -2), (275, 2), (286, -4), (325, -2), (374, -4), (385, -2), (442, -4), (561, 2), (578, -2), (595, -4), (663, 2), (867, -2), (935, 2)] := by
  change add (mul [(1, 2)] (minor tbl 0x5316310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4316310, [(1, -2)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -14), (12, -8), (18, 4), (20, 8), (30, -6), (42, -6), (44, 4), (50, 4), (52, 8), (66, 10), (68, 8), (70, 10), (98, -12), (102, 2), (105, -2), (110, -2), (130, 4), (147, 2), (154, -4), (170, -14), (175, -2), (182, 12), (231, -2), (238, 12), (245, 4), (255, 2), (273, -2), (325, -2), (374, -4), (425, 2), (442, -4), (561, 2), (578, -2), (595, -4), (663, 2), (867, -2)] := by
  change add (mul [(1, -2)] (minor tbl 0x4316310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x6216310, [(1, -2)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, -16), (12, -6), (18, 4), (20, 10), (28, 4), (30, -6), (42, -8), (44, 4), (50, 4), (52, 8), (66, 10), (68, 12), (70, 8), (78, -2), (98, -10), (102, -2), (105, -2), (110, -2), (130, 4), (147, 2), (154, -4), (170, -20), (175, -2), (182, 8), (231, -2), (238, 12), (245, 4), (255, 6), (325, -2), (357, -2), (374, -4), (425, 2), (561, 2), (578, -4), (595, -4)] := by
  change add (mul [(1, -2)] (minor tbl 0x6216310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4216310, [(1, -2)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, -14), (12, -6), (18, 4), (20, 8), (28, 10), (30, -4), (42, -12), (50, 4), (52, 8), (66, 12), (68, 10), (70, 8), (78, -2), (98, -10), (102, -2), (105, -2), (110, 2), (130, 4), (147, 2), (154, -8), (165, -2), (170, -24), (175, -2), (182, 8), (238, 12), (245, 4), (255, 8), (325, -2), (357, -2), (425, 2), (578, -4), (595, -4)] := by
  change add (mul [(1, -2)] (minor tbl 0x4216310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x3216310, [(1, 4)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, -14), (12, -6), (18, 4), (20, 4), (28, 2), (30, -8), (42, -4), (50, 8), (52, 16), (66, 12), (68, 10), (70, 4), (78, -10), (98, -10), (102, -2), (105, -2), (110, 2), (130, -4), (147, 2), (154, -8), (165, -2), (170, -12), (175, -2), (182, 8), (195, 4), (238, 12), (245, 4), (255, 4), (325, -2), (357, -2), (425, 2), (578, -4), (595, -4)] := by
  change add (mul [(1, 4)] (minor tbl 0x3216310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4315310, [(1, 2)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, -18), (12, -2), (18, 4), (20, 12), (28, 2), (30, -6), (42, -4), (44, 4), (50, 4), (52, 16), (66, 8), (68, 10), (70, 4), (78, -10), (98, -10), (102, -2), (105, -2), (110, 4), (130, -12), (147, 2), (154, -8), (165, -2), (170, -12), (175, -2), (182, 8), (195, 4), (238, 12), (245, 4), (255, 4), (357, -2), (425, 2), (578, -4), (595, -4)] := by
  change add (mul [(1, 2)] (minor tbl 0x4315310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x6215310, [(1, 4)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, -22), (12, 2), (18, 4), (20, 12), (28, -10), (30, -10), (42, -4), (44, 12), (50, 4), (52, 24), (68, 6), (70, 16), (78, -6), (98, -2), (102, 2), (105, -2), (110, -4), (130, -12), (147, 2), (154, -8), (165, 2), (170, -12), (175, -2), (195, 4), (238, 12), (357, -2), (425, 2), (578, -4)] := by
  change add (mul [(1, 4)] (minor tbl 0x6215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4215310, [(1, -4)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, -2), (12, -6), (18, 4), (20, 4), (28, -18), (30, -2), (42, -4), (44, 4), (50, 4), (52, 16), (66, -4), (68, 6), (70, 12), (78, 2), (98, -2), (102, 2), (105, -2), (110, -4), (130, -4), (147, 2), (165, 2), (170, -12), (175, -2), (238, 12), (357, -2), (425, 2), (578, -4)] := by
  change add (mul [(1, -4)] (minor tbl 0x4215310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x6214310, [(1, -2)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(12, -8), (18, 4), (20, 4), (28, -12), (42, -4), (50, 2), (52, 12), (68, 8), (70, 4), (98, -2), (105, -2), (147, 2), (170, -12), (238, 12), (255, 2), (357, -2), (578, -4)] := by
  change add (mul [(1, -2)] (minor tbl 0x6214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x6216210, [(1, -2)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(12, -4), (18, 4), (20, 4), (28, -12), (42, -8), (50, 2), (52, 12), (68, 8), (70, 4), (98, 2), (102, -12), (105, -2), (147, 2), (153, 4), (170, -12), (238, 4), (255, 2), (357, -2)] := by
  change add (mul [(1, -2)] (minor tbl 0x6216210)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x5216210, [(1, 2)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(12, -2), (18, 2), (20, 4), (28, -16), (42, -2), (50, 2), (52, 12), (66, -8), (68, 12), (70, 4), (98, 6), (99, 2), (102, -8), (105, -2), (153, 2), (170, -12), (255, 2)] := by
  change add (mul [(1, 2)] (minor tbl 0x5216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x4216210, [(1, -2)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(12, -4), (18, 4), (20, 4), (28, -12), (30, -2), (42, -6), (50, 2), (52, 12), (68, 8), (98, 6), (102, -12), (153, 4), (170, -8)] := by
  change add (mul [(1, -2)] (minor tbl 0x4216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x3216210, [(1, 4)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(20, 4), (28, -4), (30, 2), (42, -2), (50, 2), (52, 12), (70, -8), (78, -16), (98, 6), (117, 4)] := by
  change add (mul [(1, 4)] (minor tbl 0x3216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, 3)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -6), (12, 12), (18, -6), (20, 4), (28, 8), (30, 2), (42, 4), (50, 2), (52, 12), (70, -8), (78, -16), (117, 4)] := by
  change add (mul [(1, 3)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x4215210, [(1, -4)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 2), (12, -4), (18, 2), (20, -4), (30, -2), (50, 2), (52, 12)] := by
  change add (mul [(1, -4)] (minor tbl 0x4215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 1)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(52, 12)] := by
  change add (mul [(1, 1)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x496999a0c0470000, scale := 12,
    factors := [(0, 0), (0, 0), (5, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 12) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes636544

#print axioms Core4Spokes636544.all_checked
#print axioms Core4Spokes636544.no_realization

namespace Core4Spokes636554

private abbrev tbl := table 7 7 0x4b6999a0c0470000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x3216210 = [(12, 1), (18, -1), (28, 2), (30, 1), (42, 1), (68, -2), (70, -2), (78, -4), (102, 3), (117, 1), (153, -1), (170, 2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x6216210 = [(12, -2), (42, 2), (98, -2), (102, 6), (153, -2), (238, 4), (578, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x6214310 = [(8, -1), (12, 1), (28, -3), (30, -1), (50, 1), (52, 4), (68, -1), (70, 4), (78, -1), (102, 1), (130, -4), (175, -1), (195, 1), (255, -1), (425, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x6215310 = [(8, -1), (12, 1), (28, -3), (30, -1), (44, 2), (52, 2), (66, -2), (68, -1), (70, 3), (78, 1), (98, 2), (102, 1), (110, -2), (165, 1), (182, -2), (245, -1), (255, -1), (595, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4216310 = [(8, -1), (20, 1), (28, -3), (30, -1), (42, 2), (52, 2), (66, 1), (68, 1), (78, -2), (130, -2), (154, 2), (170, 2), (195, 1), (231, -1), (255, -1), (374, -2), (561, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x5216310 = [(8, -1), (18, 1), (20, 1), (28, -3), (30, -1), (42, 4), (44, 2), (63, -1), (66, -2), (68, 1), (102, -2), (110, -2), (153, 1), (165, 1), (170, 2), (255, -1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_15 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_16 : minor tbl 0x6215410 = [(20, -1), (28, 1), (44, -2), (52, 2), (66, -1), (70, -1), (78, 1), (98, 1), (110, 2), (170, -1), (182, -2), (238, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x6315410 = [(12, 1), (42, 1), (44, -3), (52, 2), (78, -2), (102, 1), (110, -1), (130, 1), (154, -1), (242, 2), (374, -1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x4316410 = [(8, 1), (20, -1), (28, -2), (44, -1), (52, 1), (68, 1), (70, 2), (130, -1), (154, -1), (170, -1), (286, 2), (374, -1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5416410 = [(44, -3), (52, 4), (182, 1), (338, -2), (442, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x6416410 = [(8, -2), (28, 2), (52, 2), (68, 2), (98, -2), (182, 2), (238, 2), (338, -2), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5216510 = [(8, 1), (12, -1), (28, -3), (42, 2), (44, -2), (66, -1), (68, 4), (98, -1), (102, -1), (154, 2), (238, -1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5316510 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, -1), (44, -2), (52, 3), (66, 2), (68, 1), (70, 2), (102, -1), (110, -1), (170, -1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x5416510 = [(44, -3), (52, 2), (182, -1), (286, 2), (442, -1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x6516510 = [(8, -2), (28, 2), (44, 2), (68, 2), (98, -2), (154, 2), (238, 2), (242, -2), (374, 2), (578, -2)] := by decide +kernel
private theorem minor_28 : minor tbl 0x4314320 = [(8, 2), (20, -4), (44, 3), (50, 2), (66, -4), (110, 4), (242, -2), (275, -1), (363, 1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x5314320 = [(8, 2), (12, 3), (18, -2), (20, -2), (28, -2), (52, -2), (66, -4), (70, 2), (78, 2), (99, 1), (110, 2), (130, -1), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5414320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, 2), (130, -4), (154, -1), (286, 2), (325, 1), (429, -1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x6414320 = [(20, 1), (44, -1), (50, -1), (52, 2), (66, 1), (68, -2), (130, -3), (170, 3), (286, 2), (325, 1), (374, -2), (425, -1), (429, -1), (561, 1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x6514320 = [(12, -1), (18, 1), (28, 1), (52, 2), (68, -2), (70, -1), (78, 1), (102, -2), (117, -1), (130, -1), (153, 1), (170, 2), (182, -1), (238, 1), (338, -2), (442, 2), (455, 1), (507, 1), (595, -1), (663, -1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x4215320 = [(8, -2), (12, 2), (20, -3), (42, -2), (44, 2), (50, 2), (52, 2), (66, -2), (70, 4), (78, 1), (130, -2), (154, -2), (175, -1), (231, 1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x5215320 = [(8, -2), (12, 4), (18, -2), (28, -3), (42, -4), (63, 1), (70, 4), (98, 2), (245, -1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x6215320 = [(8, -1), (12, 1), (42, -1), (44, 2), (52, 2), (66, 1), (68, -4), (70, 1), (78, -2), (102, 1), (110, -2), (170, 2), (182, -2), (238, 2), (273, 1), (357, -1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x5415320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, -4), (117, 1), (130, 2), (154, -1), (182, 2), (455, -1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x6415320 = [(20, 1), (44, -1), (50, -1), (52, 2), (66, 3), (68, -2), (78, -3), (110, -4), (130, 2), (170, 3), (242, 2), (275, 1), (338, -2), (363, -1), (374, -2), (425, -1), (442, 2), (507, 1), (561, 1), (663, -1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x6515320 = [(12, -1), (18, 1), (28, 1), (52, 2), (66, 4), (68, -2), (70, -1), (78, -2), (99, -1), (102, -2), (110, -2), (153, 1), (154, -2), (170, 2), (182, 1), (238, 1), (385, 1), (595, -1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x3216320 = [(8, -1), (12, 1), (20, 1), (28, -3), (52, 2), (68, 1), (78, 1), (102, -1), (130, -2), (170, 2)] := by decide +kernel
private theorem minor_40 : minor tbl 0x5215420 = [(20, -2), (28, 2), (30, 2), (42, -2), (52, 2), (70, -1), (78, -2), (98, 1), (182, -2), (273, 1)] := by decide +kernel
private theorem minor_41 : minor tbl 0x6216520 = [(8, -1), (12, 1), (28, 1), (66, -1), (68, 4), (98, -1), (102, -3), (154, 2), (238, -5), (357, 2), (374, -2), (578, 2)] := by decide +kernel

private def tail_42 : List WeightedMinor := []
private theorem value_42 : sumTerms tbl tail_42 = [] := rfl
private def tail_41 : List WeightedMinor := (0x6216520, [(1, -2)]) :: tail_42
private theorem value_41 : sumTerms tbl tail_41 = [(8, 2), (12, -2), (28, -2), (66, 2), (68, -8), (98, 2), (102, 6), (154, -4), (238, 10), (357, -4), (374, 4), (578, -4)] := by
  change add (mul [(1, -2)] (minor tbl 0x6216520)) (sumTerms tbl tail_42) = _
  rw [minor_41, value_42] <;> decide +kernel
private def tail_40 : List WeightedMinor := (0x5215420, [(1, 4)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(8, 2), (12, -2), (20, -8), (28, 6), (30, 8), (42, -8), (52, 8), (66, 2), (68, -8), (70, -4), (78, -8), (98, 6), (102, 6), (154, -4), (182, -8), (238, 10), (273, 4), (357, -4), (374, 4), (578, -4)] := by
  change add (mul [(1, 4)] (minor tbl 0x5215420)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x3216320, [(1, -32)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(8, 34), (12, -34), (20, -40), (28, 102), (30, 8), (42, -8), (52, -56), (66, 2), (68, -40), (70, -4), (78, -40), (98, 6), (102, 38), (130, 64), (154, -4), (170, -64), (182, -8), (238, 10), (273, 4), (357, -4), (374, 4), (578, -4)] := by
  change add (mul [(1, -32)] (minor tbl 0x3216320)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x6515320, [(1, 49)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, 34), (12, -83), (18, 49), (20, -40), (28, 151), (30, 8), (42, -8), (52, 42), (66, 198), (68, -138), (70, -53), (78, -138), (98, 6), (99, -49), (102, -60), (110, -98), (130, 64), (153, 49), (154, -102), (170, 34), (182, 41), (238, 59), (273, 4), (357, -4), (374, 4), (385, 49), (578, -4), (595, -49)] := by
  change add (mul [(1, 49)] (minor tbl 0x6515320)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x6415320, [(1, -51)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, 34), (12, -83), (18, 49), (20, -91), (28, 151), (30, 8), (42, -8), (44, 51), (50, 51), (52, -60), (66, 45), (68, -36), (70, -53), (78, 15), (98, 6), (99, -49), (102, -60), (110, 106), (130, -38), (153, 49), (154, -102), (170, -119), (182, 41), (238, 59), (242, -102), (273, 4), (275, -51), (338, 102), (357, -4), (363, 51), (374, 106), (385, 49), (425, 51), (442, -102), (507, -51), (561, -51), (578, -4), (595, -49), (663, 51)] := by
  change add (mul [(1, -51)] (minor tbl 0x6415320)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x5415320, [(1, 51)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, 34), (12, 19), (18, -53), (20, 11), (28, 49), (30, 59), (42, -8), (44, -51), (50, -51), (52, -60), (66, 147), (68, -36), (70, 49), (78, -189), (98, 6), (99, -49), (102, -60), (110, 106), (117, 51), (130, 64), (153, 49), (154, -153), (170, -119), (182, 143), (238, 59), (242, -102), (273, 4), (275, -51), (338, 102), (357, -4), (363, 51), (374, 106), (385, 49), (425, 51), (442, -102), (455, -51), (507, -51), (561, -51), (578, -4), (595, -49), (663, 51)] := by
  change add (mul [(1, 51)] (minor tbl 0x5415320)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x6215320, [(1, -4)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, 38), (12, 15), (18, -53), (20, 11), (28, 49), (30, 59), (42, -4), (44, -59), (50, -51), (52, -68), (66, 143), (68, -20), (70, 45), (78, -181), (98, 6), (99, -49), (102, -64), (110, 114), (117, 51), (130, 64), (153, 49), (154, -153), (170, -127), (182, 151), (238, 51), (242, -102), (275, -51), (338, 102), (363, 51), (374, 106), (385, 49), (425, 51), (442, -102), (455, -51), (507, -51), (561, -51), (578, -4), (595, -49), (663, 51)] := by
  change add (mul [(1, -4)] (minor tbl 0x6215320)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x5215320, [(1, -100)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 238), (12, -385), (18, 147), (20, 11), (28, 349), (30, 59), (42, 396), (44, -59), (50, -51), (52, -68), (63, -100), (66, 143), (68, -20), (70, -355), (78, -181), (98, -194), (99, -49), (102, -64), (110, 114), (117, 51), (130, 64), (153, 49), (154, -153), (170, -127), (182, 151), (238, 51), (242, -102), (245, 100), (275, -51), (338, 102), (363, 51), (374, 106), (385, 49), (425, 51), (442, -102), (455, -51), (507, -51), (561, -51), (578, -4), (595, -49), (663, 51)] := by
  change add (mul [(1, -100)] (minor tbl 0x5215320)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x4215320, [(1, 96)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 46), (12, -193), (18, 147), (20, -277), (28, 349), (30, 59), (42, 204), (44, 133), (50, 141), (52, 124), (63, -100), (66, -49), (68, -20), (70, 29), (78, -85), (98, -194), (99, -49), (102, -64), (110, 114), (117, 51), (130, -128), (153, 49), (154, -345), (170, -127), (175, -96), (182, 151), (231, 96), (238, 51), (242, -102), (245, 100), (275, -51), (338, 102), (363, 51), (374, 106), (385, 49), (425, 51), (442, -102), (455, -51), (507, -51), (561, -51), (578, -4), (595, -49), (663, 51)] := by
  change add (mul [(1, 96)] (minor tbl 0x4215320)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x6514320, [(1, 51)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 46), (12, -244), (18, 198), (20, -277), (28, 400), (30, 59), (42, 204), (44, 133), (50, 141), (52, 226), (63, -100), (66, -49), (68, -122), (70, -22), (78, -34), (98, -194), (99, -49), (102, -166), (110, 114), (130, -179), (153, 100), (154, -345), (170, -25), (175, -96), (182, 100), (231, 96), (238, 102), (242, -102), (245, 100), (275, -51), (363, 51), (374, 106), (385, 49), (425, 51), (561, -51), (578, -4), (595, -100)] := by
  change add (mul [(1, 51)] (minor tbl 0x6514320)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x6414320, [(1, -45)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, 46), (12, -244), (18, 198), (20, -322), (28, 400), (30, 59), (42, 204), (44, 178), (50, 186), (52, 136), (63, -100), (66, -94), (68, -32), (70, -22), (78, -34), (98, -194), (99, -49), (102, -166), (110, 114), (130, -44), (153, 100), (154, -345), (170, -160), (175, -96), (182, 100), (231, 96), (238, 102), (242, -102), (245, 100), (275, -51), (286, -90), (325, -45), (363, 51), (374, 196), (385, 49), (425, 96), (429, 45), (561, -96), (578, -4), (595, -100)] := by
  change add (mul [(1, -45)] (minor tbl 0x6414320)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5414320, [(1, 45)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 46), (12, -154), (18, 108), (20, -232), (28, 310), (30, 104), (42, 204), (44, 88), (50, 96), (52, 136), (63, -100), (66, -4), (68, -32), (70, 68), (78, 56), (98, -194), (99, -49), (102, -166), (110, 114), (130, -224), (153, 100), (154, -390), (170, -160), (175, -96), (182, 100), (231, 96), (238, 102), (242, -102), (245, 100), (275, -51), (363, 51), (374, 196), (385, 49), (425, 96), (561, -96), (578, -4), (595, -100)] := by
  change add (mul [(1, 45)] (minor tbl 0x5414320)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x5314320, [(1, 49)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 144), (12, -7), (18, 10), (20, -330), (28, 212), (30, 104), (42, 204), (44, 88), (50, 96), (52, 38), (63, -100), (66, -200), (68, -32), (70, 166), (78, 154), (98, -194), (102, -166), (110, 212), (130, -273), (153, 100), (154, -292), (170, -160), (175, -96), (182, 100), (231, 96), (238, 102), (242, -102), (245, 100), (275, -51), (363, 51), (374, 196), (425, 96), (561, -96), (578, -4), (595, -100)] := by
  change add (mul [(1, 49)] (minor tbl 0x5314320)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x4314320, [(1, -51)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 42), (12, -7), (18, 10), (20, -126), (28, 212), (30, 104), (42, 204), (44, -65), (50, -6), (52, 38), (63, -100), (66, 4), (68, -32), (70, 166), (78, 154), (98, -194), (102, -166), (110, 8), (130, -273), (153, 100), (154, -292), (170, -160), (175, -96), (182, 100), (231, 96), (238, 102), (245, 100), (374, 196), (425, 96), (561, -96), (578, -4), (595, -100)] := by
  change add (mul [(1, -51)] (minor tbl 0x4314320)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x6516510, [(1, -8)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 58), (12, -7), (18, 10), (20, -126), (28, 196), (30, 104), (42, 204), (44, -81), (50, -6), (52, 38), (63, -100), (66, 4), (68, -48), (70, 166), (78, 154), (98, -178), (102, -166), (110, 8), (130, -273), (153, 100), (154, -308), (170, -160), (175, -96), (182, 100), (231, 96), (238, 86), (242, 16), (245, 100), (374, 180), (425, 96), (561, -96), (578, 12), (595, -100)] := by
  change add (mul [(1, -8)] (minor tbl 0x6516510)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x5416510, [(1, 9)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 58), (12, -7), (18, 10), (20, -126), (28, 196), (30, 104), (42, 204), (44, -108), (50, -6), (52, 56), (63, -100), (66, 4), (68, -48), (70, 166), (78, 154), (98, -178), (102, -166), (110, 8), (130, -273), (153, 100), (154, -308), (170, -160), (175, -96), (182, 91), (231, 96), (238, 86), (242, 16), (245, 100), (286, 18), (374, 180), (425, 96), (442, -9), (561, -96), (578, 12), (595, -100)] := by
  change add (mul [(1, 9)] (minor tbl 0x5416510)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5316510, [(1, -30)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 28), (12, 23), (18, 10), (20, -96), (28, 256), (30, 104), (42, 234), (44, -48), (50, -6), (52, -34), (63, -100), (66, -56), (68, -78), (70, 106), (78, 154), (98, -178), (102, -136), (110, 38), (130, -273), (153, 100), (154, -308), (170, -130), (175, -96), (182, 91), (231, 96), (238, 86), (242, 16), (245, 100), (286, 18), (374, 180), (425, 96), (442, -9), (561, -96), (578, 12), (595, -100)] := by
  change add (mul [(1, -30)] (minor tbl 0x5316510)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5216510, [(1, 38)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 66), (12, -15), (18, 10), (20, -96), (28, 142), (30, 104), (42, 310), (44, -124), (50, -6), (52, -34), (63, -100), (66, -94), (68, 74), (70, 106), (78, 154), (98, -216), (102, -174), (110, 38), (130, -273), (153, 100), (154, -232), (170, -130), (175, -96), (182, 91), (231, 96), (238, 48), (242, 16), (245, 100), (286, 18), (374, 180), (425, 96), (442, -9), (561, -96), (578, 12), (595, -100)] := by
  change add (mul [(1, 38)] (minor tbl 0x5216510)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x6416410, [(1, 54)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, -42), (12, -15), (18, 10), (20, -96), (28, 250), (30, 104), (42, 310), (44, -124), (50, -6), (52, 74), (63, -100), (66, -94), (68, 182), (70, 106), (78, 154), (98, -324), (102, -174), (110, 38), (130, -273), (153, 100), (154, -232), (170, -130), (175, -96), (182, 199), (231, 96), (238, 156), (242, 16), (245, 100), (286, 18), (338, -108), (374, 180), (425, 96), (442, 99), (561, -96), (578, -96), (595, -100)] := by
  change add (mul [(1, 54)] (minor tbl 0x6416410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5416410, [(1, -99)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, -42), (12, -15), (18, 10), (20, -96), (28, 250), (30, 104), (42, 310), (44, 173), (50, -6), (52, -322), (63, -100), (66, -94), (68, 182), (70, 106), (78, 154), (98, -324), (102, -174), (110, 38), (130, -273), (153, 100), (154, -232), (170, -130), (175, -96), (182, 100), (231, 96), (238, 156), (242, 16), (245, 100), (286, 18), (338, 90), (374, 180), (425, 96), (561, -96), (578, -96), (595, -100)] := by
  change add (mul [(1, -99)] (minor tbl 0x5416410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x4316410, [(1, 18)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, -24), (12, -15), (18, 10), (20, -114), (28, 214), (30, 104), (42, 310), (44, 155), (50, -6), (52, -304), (63, -100), (66, -94), (68, 200), (70, 142), (78, 154), (98, -324), (102, -174), (110, 38), (130, -291), (153, 100), (154, -250), (170, -148), (175, -96), (182, 100), (231, 96), (238, 156), (242, 16), (245, 100), (286, 54), (338, 90), (374, 162), (425, 96), (561, -96), (578, -96), (595, -100)] := by
  change add (mul [(1, 18)] (minor tbl 0x4316410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x5415410, [(1, 45)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, -24), (12, -15), (18, 10), (20, -114), (28, 214), (30, 104), (42, 310), (44, 155), (50, -6), (52, -34), (63, -100), (66, -94), (68, 200), (70, 142), (78, 154), (98, -324), (102, -174), (110, 38), (130, -291), (153, 100), (154, -250), (170, -148), (175, -96), (182, 100), (231, 96), (238, 156), (242, 16), (245, 100), (286, 54), (374, 162), (425, 96), (561, -96), (578, -96), (595, -100)] := by
  change add (mul [(1, 45)] (minor tbl 0x5415410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x6315410, [(1, -30)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, -24), (12, -45), (18, 10), (20, -114), (28, 214), (30, 104), (42, 280), (44, 245), (50, -6), (52, -94), (63, -100), (66, -94), (68, 200), (70, 142), (78, 214), (98, -324), (102, -204), (110, 68), (130, -321), (153, 100), (154, -220), (170, -148), (175, -96), (182, 100), (231, 96), (238, 156), (242, -44), (245, 100), (286, 54), (374, 192), (425, 96), (561, -96), (578, -96), (595, -100)] := by
  change add (mul [(1, -30)] (minor tbl 0x6315410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x5315410, [(1, 78)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, -24), (12, 189), (18, 10), (20, -114), (28, 214), (30, 104), (42, 280), (44, 11), (50, -6), (52, 62), (63, -100), (66, -94), (68, 200), (70, 142), (78, 58), (98, -324), (102, -204), (110, 68), (130, -243), (153, 100), (154, -220), (170, -148), (175, -96), (182, 100), (231, 96), (238, 156), (242, -44), (245, 100), (286, 54), (374, 192), (425, 96), (561, -96), (578, -96), (595, -100)] := by
  change add (mul [(1, 78)] (minor tbl 0x5315410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x4315410, [(1, -27)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, -24), (12, 108), (18, 10), (20, -114), (28, 214), (30, 104), (42, 280), (44, 92), (50, -6), (52, 116), (63, -100), (66, -94), (68, 200), (70, 142), (78, 58), (98, -324), (102, -204), (110, 68), (130, -216), (153, 100), (154, -220), (170, -148), (175, -96), (182, 100), (231, 96), (238, 156), (242, -44), (245, 100), (374, 192), (425, 96), (561, -96), (578, -96), (595, -100)] := by
  change add (mul [(1, -27)] (minor tbl 0x4315410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x6215410, [(1, 36)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, -24), (12, 108), (18, 10), (20, -150), (28, 250), (30, 104), (42, 280), (44, 20), (50, -6), (52, 188), (63, -100), (66, -130), (68, 200), (70, 106), (78, 94), (98, -288), (102, -204), (110, 140), (130, -216), (153, 100), (154, -220), (170, -184), (175, -96), (182, 28), (231, 96), (238, 192), (242, -44), (245, 100), (374, 192), (425, 96), (561, -96), (578, -96), (595, -100)] := by
  change add (mul [(1, 36)] (minor tbl 0x6215410)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x5215410, [(1, -86)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, -24), (12, 108), (18, 10), (20, 108), (28, -8), (30, 104), (42, 280), (44, 20), (50, -6), (52, 16), (63, -100), (66, -130), (68, 200), (70, 106), (78, 8), (98, -288), (102, -204), (110, 140), (130, -216), (153, 100), (154, -220), (170, -184), (175, -96), (182, 200), (231, 96), (238, 192), (242, -44), (245, 100), (374, 192), (425, 96), (561, -96), (578, -96), (595, -100)] := by
  change add (mul [(1, -86)] (minor tbl 0x5215410)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4215410, [(1, 12)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -24), (12, 108), (18, 10), (20, 72), (28, 28), (30, 104), (42, 280), (44, 20), (50, -6), (52, -8), (63, -100), (66, -130), (68, 200), (70, 106), (78, -4), (98, -288), (102, -204), (110, 140), (130, -192), (153, 100), (154, -220), (170, -184), (175, -96), (182, 200), (231, 96), (238, 192), (242, -44), (245, 100), (374, 192), (425, 96), (561, -96), (578, -96), (595, -100)] := by
  change add (mul [(1, 12)] (minor tbl 0x4215410)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x5216310, [(1, -100)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 76), (12, 108), (18, -90), (20, -28), (28, 328), (30, 204), (42, -120), (44, -180), (50, -6), (52, -8), (66, 70), (68, 100), (70, 106), (78, -4), (98, -288), (102, -4), (110, 340), (130, -192), (154, -220), (165, -100), (170, -384), (175, -96), (182, 200), (231, 96), (238, 192), (242, -44), (245, 100), (255, 100), (374, 192), (425, 96), (561, -96), (578, -96), (595, -100)] := by
  change add (mul [(1, -100)] (minor tbl 0x5216310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4216310, [(1, 96)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, -20), (12, 108), (18, -90), (20, 68), (28, 40), (30, 108), (42, 72), (44, -180), (50, -6), (52, 184), (66, 166), (68, 196), (70, 106), (78, -196), (98, -288), (102, -4), (110, 340), (130, -384), (154, -28), (165, -100), (170, -192), (175, -96), (182, 200), (195, 96), (238, 192), (242, -44), (245, 100), (255, 4), (425, 96), (578, -96), (595, -100)] := by
  change add (mul [(1, 96)] (minor tbl 0x4216310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x6215310, [(1, 100)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, -120), (12, 208), (18, -90), (20, 68), (28, -260), (30, 8), (42, 72), (44, 20), (50, -6), (52, 384), (66, -34), (68, 96), (70, 406), (78, -96), (98, -88), (102, 96), (110, 140), (130, -384), (154, -28), (170, -192), (175, -96), (195, 96), (238, 192), (242, -44), (255, -96), (425, 96), (578, -96)] := by
  change add (mul [(1, 100)] (minor tbl 0x6215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x5215310, [(1, -8)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, -80), (12, 176), (18, -98), (20, 52), (28, -276), (30, 24), (42, 88), (44, 20), (50, -6), (52, 384), (66, -34), (68, 96), (70, 398), (78, -96), (98, -88), (102, 96), (110, 140), (130, -384), (154, -28), (170, -192), (175, -96), (195, 96), (238, 192), (242, -44), (255, -96), (425, 96), (578, -96)] := by
  change add (mul [(1, -8)] (minor tbl 0x5215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4215310, [(1, -14)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, -10), (12, 148), (18, -98), (20, 24), (28, -304), (30, 52), (42, 88), (44, -8), (50, -6), (52, 356), (66, -48), (68, 96), (70, 384), (78, -68), (98, -88), (102, 96), (110, 140), (130, -356), (170, -192), (175, -96), (195, 82), (238, 192), (242, -44), (255, -96), (425, 96), (578, -96)] := by
  change add (mul [(1, -14)] (minor tbl 0x4215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4314310, [(1, -22)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 34), (12, 148), (18, -98), (20, -64), (28, -304), (30, 52), (42, 88), (44, -96), (50, 38), (52, 356), (66, -48), (68, 96), (70, 384), (78, -68), (98, -88), (102, 96), (110, 96), (130, -356), (170, -192), (175, -96), (195, 82), (238, 192), (255, -96), (425, 96), (578, -96)] := by
  change add (mul [(1, -22)] (minor tbl 0x4314310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x6214310, [(1, -96)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 130), (12, 52), (18, -98), (20, -64), (28, -16), (30, 148), (42, 88), (44, -96), (50, -58), (52, -28), (66, -48), (68, 192), (78, 28), (98, -88), (110, 96), (130, 28), (170, -192), (195, -14), (238, 192), (578, -96)] := by
  change add (mul [(1, -96)] (minor tbl 0x6214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x5214310, [(1, 14)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 60), (12, 108), (18, -84), (20, -8), (28, -16), (30, 92), (42, 88), (44, -96), (50, -44), (66, -48), (68, 192), (98, -88), (110, 96), (170, -192), (238, 192), (578, -96)] := by
  change add (mul [(1, 14)] (minor tbl 0x5214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4214310, [(1, 48)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -180), (12, 204), (18, -84), (20, 184), (28, -16), (30, -4), (42, 88), (50, 4), (68, 192), (98, -88), (170, -192), (238, 192), (578, -96)] := by
  change add (mul [(1, 48)] (minor tbl 0x4214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x6216210, [(1, -48)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -180), (12, 300), (18, -84), (20, 184), (28, -16), (30, -4), (42, -8), (50, 4), (68, 192), (98, 8), (102, -288), (153, 96), (170, -192)] := by
  change add (mul [(1, -48)] (minor tbl 0x6216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x3216210, [(1, 96)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, -180), (12, 396), (18, -180), (20, 184), (28, 176), (30, 92), (42, 88), (50, 4), (70, -192), (78, -384), (98, 8), (117, 96)] := by
  change add (mul [(1, 96)] (minor tbl 0x3216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, 4)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -188), (12, 412), (18, -188), (20, 184), (28, 192), (30, 92), (42, 96), (50, 4), (70, -192), (78, -384), (117, 96)] := by
  change add (mul [(1, 4)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x4215210, [(1, -96)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 4), (12, 28), (18, 4), (20, -8), (30, -4), (50, 4)] := by
  change add (mul [(1, -96)] (minor tbl 0x4215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 2)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(12, 36)] := by
  change add (mul [(1, 2)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x4b6999a0c0470000, scale := 36,
    factors := [(0, 0), (0, 0), (1, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 36) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes636554

#print axioms Core4Spokes636554.all_checked
#print axioms Core4Spokes636554.no_realization

namespace Core4Spokes636564

private abbrev tbl := table 7 7 0x4d6999a0c0470000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x3216210 = [(12, 1), (18, -1), (28, 2), (30, 1), (42, 1), (68, -2), (70, -2), (78, -4), (102, 3), (117, 1), (153, -1), (170, 2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x6216210 = [(12, -2), (42, 2), (98, -2), (102, 6), (153, -2), (238, 4), (578, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x6214310 = [(8, -1), (12, 1), (28, -3), (30, -1), (50, 1), (52, 2), (68, 1), (70, 4), (78, 1), (102, -1), (130, -2), (170, -2), (175, -1), (425, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x6215310 = [(8, -1), (12, 1), (28, -3), (30, -1), (44, 2), (52, 2), (66, -2), (68, -1), (70, 3), (78, 1), (98, 2), (102, 1), (110, -2), (165, 1), (182, -2), (245, -1), (255, -1), (595, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4216310 = [(8, -1), (20, 1), (28, -3), (30, -1), (42, 2), (66, 1), (68, 3), (102, -2), (154, 2), (231, -1), (374, -2), (561, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x5216310 = [(8, -1), (18, 1), (20, 1), (28, -3), (30, -1), (42, 4), (44, 2), (63, -1), (66, -2), (68, 1), (102, -2), (110, -2), (153, 1), (165, 1), (170, 2), (255, -1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_15 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_16 : minor tbl 0x6215410 = [(20, -1), (28, 1), (44, -2), (66, -1), (68, 2), (70, -1), (98, 1), (102, 1), (110, 2), (170, -1), (238, -1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x6315410 = [(12, 1), (42, 1), (44, -3), (68, 2), (102, -1), (110, -1), (154, -1), (170, 1), (242, 2), (374, -1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x4216410 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, 2), (68, 2), (70, -1), (102, -2), (170, 1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x5416410 = [(44, -3), (52, 1), (68, 3), (182, 1), (442, -1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x6416410 = [(8, -2), (28, 2), (68, 4), (98, -2), (238, 4), (578, -2)] := by decide +kernel
private theorem minor_23 : minor tbl 0x5216510 = [(8, 1), (12, -1), (28, -3), (42, 2), (44, -2), (66, -1), (68, 4), (98, -1), (102, -1), (154, 2), (238, -1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5316510 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, -1), (44, -2), (52, 3), (66, 2), (68, 1), (70, 2), (102, -1), (110, -1), (170, -1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5416510 = [(44, -3), (52, -1), (68, 3), (182, -1), (286, 2), (442, -1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x4314320 = [(8, 2), (20, -4), (44, 3), (50, 2), (66, -4), (110, 4), (242, -2), (275, -1), (363, 1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x5314320 = [(8, 2), (12, 3), (18, -2), (20, -2), (28, -2), (52, -2), (66, -4), (70, 2), (78, 2), (99, 1), (110, 2), (130, -1), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x6414320 = [(20, 1), (44, -1), (50, -1), (52, 2), (66, 1), (68, -2), (78, -2), (102, 2), (130, 1), (170, -1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x6514320 = [(12, -1), (18, 1), (28, 1), (52, 2), (68, -2), (70, -1), (78, -3), (102, 2), (130, 1), (182, 1), (238, -1), (338, -2), (442, 2), (507, 1), (663, -1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x4215320 = [(8, -2), (12, 2), (20, -3), (42, -2), (44, 2), (50, 2), (52, 2), (66, -2), (70, 4), (78, 1), (130, -2), (154, -2), (175, -1), (231, 1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x5215320 = [(8, -2), (12, 4), (18, -2), (28, -3), (42, -4), (63, 1), (70, 4), (98, 2), (245, -1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x6415320 = [(20, 1), (44, -1), (50, -1), (52, 2), (66, 3), (68, -2), (78, -3), (110, -4), (130, 2), (170, 3), (242, 2), (275, 1), (338, -2), (363, -1), (374, -2), (425, -1), (442, 2), (507, 1), (561, 1), (663, -1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x6515320 = [(12, -1), (18, 1), (28, 1), (52, 2), (66, 4), (68, -2), (70, -1), (78, -2), (99, -1), (102, -2), (110, -2), (153, 1), (154, -2), (170, 2), (182, 1), (238, 1), (385, 1), (595, -1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x3216320 = [(8, -1), (12, 1), (20, 1), (28, -3), (52, 2), (68, 1), (78, 1), (102, -1), (130, -2), (170, 2)] := by decide +kernel
private theorem minor_35 : minor tbl 0x4216320 = [(12, 1), (20, -1), (28, -2), (50, 1), (66, -1), (68, 2), (70, -1), (154, 2), (170, 1), (374, -2)] := by decide +kernel

private def tail_36 : List WeightedMinor := []
private theorem value_36 : sumTerms tbl tail_36 = [] := rfl
private def tail_35 : List WeightedMinor := (0x4216320, [(1, -41)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(12, -41), (20, 41), (28, 82), (50, -41), (66, 41), (68, -82), (70, 41), (154, -82), (170, -41), (374, 82)] := by
  change add (mul [(1, -41)] (minor tbl 0x4216320)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x3216320, [(1, 116)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, -116), (12, 75), (20, 157), (28, -266), (50, -41), (52, 232), (66, 41), (68, 34), (70, 41), (78, 116), (102, -116), (130, -232), (154, -82), (170, 191), (374, 82)] := by
  change add (mul [(1, 116)] (minor tbl 0x3216320)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x6515320, [(1, 86)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, -116), (12, -11), (18, 86), (20, 157), (28, -180), (50, -41), (52, 404), (66, 385), (68, -138), (70, -45), (78, -56), (99, -86), (102, -288), (110, -172), (130, -232), (153, 86), (154, -254), (170, 363), (182, 86), (238, 86), (374, 82), (385, 86), (595, -86)] := by
  change add (mul [(1, 86)] (minor tbl 0x6515320)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x6415320, [(1, -90)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, -116), (12, -11), (18, 86), (20, 67), (28, -180), (44, 90), (50, 49), (52, 224), (66, 115), (68, 42), (70, -45), (78, 214), (99, -86), (102, -288), (110, 188), (130, -412), (153, 86), (154, -254), (170, 93), (182, 86), (238, 86), (242, -180), (275, -90), (338, 180), (363, 90), (374, 262), (385, 86), (425, 90), (442, -180), (507, -90), (561, -90), (595, -86), (663, 90)] := by
  change add (mul [(1, -90)] (minor tbl 0x6415320)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x5215320, [(1, -86)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, 56), (12, -355), (18, 258), (20, 67), (28, 78), (42, 344), (44, 90), (50, 49), (52, 224), (63, -86), (66, 115), (68, 42), (70, -389), (78, 214), (98, -172), (99, -86), (102, -288), (110, 188), (130, -412), (153, 86), (154, -254), (170, 93), (182, 86), (238, 86), (242, -180), (245, 86), (275, -90), (338, 180), (363, 90), (374, 262), (385, 86), (425, 90), (442, -180), (507, -90), (561, -90), (595, -86), (663, 90)] := by
  change add (mul [(1, -86)] (minor tbl 0x5215320)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x4215320, [(1, 90)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, -124), (12, -175), (18, 258), (20, -203), (28, 78), (42, 164), (44, 270), (50, 229), (52, 404), (63, -86), (66, -65), (68, 42), (70, -29), (78, 304), (98, -172), (99, -86), (102, -288), (110, 188), (130, -592), (153, 86), (154, -434), (170, 93), (175, -90), (182, 86), (231, 90), (238, 86), (242, -180), (245, 86), (275, -90), (338, 180), (363, 90), (374, 262), (385, 86), (425, 90), (442, -180), (507, -90), (561, -90), (595, -86), (663, 90)] := by
  change add (mul [(1, 90)] (minor tbl 0x4215320)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x6514320, [(1, 90)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -124), (12, -265), (18, 348), (20, -203), (28, 168), (42, 164), (44, 270), (50, 229), (52, 584), (63, -86), (66, -65), (68, -138), (70, -119), (78, 34), (98, -172), (99, -86), (102, -108), (110, 188), (130, -502), (153, 86), (154, -434), (170, 93), (175, -90), (182, 176), (231, 90), (238, -4), (242, -180), (245, 86), (275, -90), (363, 90), (374, 262), (385, 86), (425, 90), (561, -90), (595, -86)] := by
  change add (mul [(1, 90)] (minor tbl 0x6514320)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x6414320, [(1, -102)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -124), (12, -265), (18, 348), (20, -305), (28, 168), (42, 164), (44, 372), (50, 331), (52, 380), (63, -86), (66, -167), (68, 66), (70, -119), (78, 238), (98, -172), (99, -86), (102, -312), (110, 188), (130, -604), (153, 86), (154, -434), (170, 195), (175, -90), (182, 176), (231, 90), (238, -4), (242, -180), (245, 86), (275, -90), (363, 90), (374, 262), (385, 86), (425, 90), (561, -90), (595, -86)] := by
  change add (mul [(1, -102)] (minor tbl 0x6414320)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x5314320, [(1, 86)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 48), (12, -7), (18, 176), (20, -477), (28, -4), (42, 164), (44, 372), (50, 331), (52, 208), (63, -86), (66, -511), (68, 66), (70, 53), (78, 410), (98, -172), (102, -312), (110, 360), (130, -690), (153, 86), (154, -262), (170, 195), (175, -90), (182, 176), (231, 90), (238, -4), (242, -180), (245, 86), (275, -90), (363, 90), (374, 262), (425, 90), (561, -90), (595, -86)] := by
  change add (mul [(1, 86)] (minor tbl 0x5314320)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x4314320, [(1, -90)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -132), (12, -7), (18, 176), (20, -117), (28, -4), (42, 164), (44, 102), (50, 151), (52, 208), (63, -86), (66, -151), (68, 66), (70, 53), (78, 410), (98, -172), (102, -312), (130, -690), (153, 86), (154, -262), (170, 195), (175, -90), (182, 176), (231, 90), (238, -4), (245, 86), (374, 262), (425, 90), (561, -90), (595, -86)] := by
  change add (mul [(1, -90)] (minor tbl 0x4314320)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5416510, [(1, 102)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, -132), (12, -7), (18, 176), (20, -117), (28, -4), (42, 164), (44, -204), (50, 151), (52, 106), (63, -86), (66, -151), (68, 372), (70, 53), (78, 410), (98, -172), (102, -312), (130, -690), (153, 86), (154, -262), (170, 195), (175, -90), (182, 74), (231, 90), (238, -4), (245, 86), (286, 204), (374, 262), (425, 90), (442, -102), (561, -90), (595, -86)] := by
  change add (mul [(1, 102)] (minor tbl 0x5416510)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5316510, [(1, 68)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, -64), (12, -75), (18, 176), (20, -185), (28, -140), (42, 96), (44, -340), (50, 151), (52, 310), (63, -86), (66, -15), (68, 440), (70, 189), (78, 410), (98, -172), (102, -380), (110, -68), (130, -690), (153, 86), (154, -262), (170, 127), (175, -90), (182, 74), (231, 90), (238, -4), (245, 86), (286, 204), (374, 262), (425, 90), (442, -102), (561, -90), (595, -86)] := by
  change add (mul [(1, 68)] (minor tbl 0x5316510)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x5216510, [(1, -16)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, -80), (12, -59), (18, 176), (20, -185), (28, -92), (42, 64), (44, -308), (50, 151), (52, 310), (63, -86), (66, 1), (68, 376), (70, 189), (78, 410), (98, -156), (102, -364), (110, -68), (130, -690), (153, 86), (154, -294), (170, 127), (175, -90), (182, 74), (231, 90), (238, 12), (245, 86), (286, 204), (374, 262), (425, 90), (442, -102), (561, -90), (595, -86)] := by
  change add (mul [(1, -16)] (minor tbl 0x5216510)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x6416410, [(1, -18)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, -44), (12, -59), (18, 176), (20, -185), (28, -128), (42, 64), (44, -308), (50, 151), (52, 310), (63, -86), (66, 1), (68, 304), (70, 189), (78, 410), (98, -120), (102, -364), (110, -68), (130, -690), (153, 86), (154, -294), (170, 127), (175, -90), (182, 74), (231, 90), (238, -60), (245, 86), (286, 204), (374, 262), (425, 90), (442, -102), (561, -90), (578, 36), (595, -86)] := by
  change add (mul [(1, -18)] (minor tbl 0x6416410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x5416410, [(1, -102)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, -44), (12, -59), (18, 176), (20, -185), (28, -128), (42, 64), (44, -2), (50, 151), (52, 208), (63, -86), (66, 1), (68, -2), (70, 189), (78, 410), (98, -120), (102, -364), (110, -68), (130, -690), (153, 86), (154, -294), (170, 127), (175, -90), (182, -28), (231, 90), (238, -60), (245, 86), (286, 204), (374, 262), (425, 90), (561, -90), (578, 36), (595, -86)] := by
  change add (mul [(1, -102)] (minor tbl 0x5416410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x4216410, [(1, -133)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, -177), (12, 74), (18, 176), (20, -52), (28, 138), (42, -202), (44, -2), (50, 151), (52, 208), (63, -86), (66, 1), (68, -268), (70, 322), (78, 410), (98, -120), (102, -98), (110, -68), (130, -690), (153, 86), (154, -294), (170, -6), (175, -90), (182, -28), (231, 90), (238, -60), (245, 86), (286, 204), (374, 262), (425, 90), (561, -90), (578, 36), (595, -86)] := by
  change add (mul [(1, -133)] (minor tbl 0x4216410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x6315410, [(1, 82)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, -177), (12, 156), (18, 176), (20, -52), (28, 138), (42, -120), (44, -248), (50, 151), (52, 208), (63, -86), (66, 1), (68, -104), (70, 322), (78, 410), (98, -120), (102, -180), (110, -150), (130, -690), (153, 86), (154, -376), (170, 76), (175, -90), (182, -28), (231, 90), (238, -60), (242, 164), (245, 86), (286, 204), (374, 180), (425, 90), (561, -90), (578, 36), (595, -86)] := by
  change add (mul [(1, 82)] (minor tbl 0x6315410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x5315410, [(1, 68)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, -177), (12, 360), (18, 176), (20, -52), (28, 138), (42, -120), (44, -452), (50, 151), (52, 344), (63, -86), (66, 1), (68, -104), (70, 322), (78, 274), (98, -120), (102, -180), (110, -150), (130, -622), (153, 86), (154, -376), (170, 76), (175, -90), (182, -28), (231, 90), (238, -60), (242, 164), (245, 86), (286, 204), (374, 180), (425, 90), (561, -90), (578, 36), (595, -86)] := by
  change add (mul [(1, 68)] (minor tbl 0x5315410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x4315410, [(1, -102)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, -177), (12, 54), (18, 176), (20, -52), (28, 138), (42, -120), (44, -146), (50, 151), (52, 548), (63, -86), (66, 1), (68, -104), (70, 322), (78, 274), (98, -120), (102, -180), (110, -150), (130, -520), (153, 86), (154, -376), (170, 76), (175, -90), (182, -28), (231, 90), (238, -60), (242, 164), (245, 86), (374, 180), (425, 90), (561, -90), (578, 36), (595, -86)] := by
  change add (mul [(1, -102)] (minor tbl 0x4315410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x6215410, [(1, 12)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, -177), (12, 54), (18, 176), (20, -64), (28, 150), (42, -120), (44, -170), (50, 151), (52, 548), (63, -86), (66, -11), (68, -80), (70, 310), (78, 274), (98, -108), (102, -168), (110, -126), (130, -520), (153, 86), (154, -376), (170, 64), (175, -90), (182, -28), (231, 90), (238, -72), (242, 164), (245, 86), (374, 180), (425, 90), (561, -90), (578, 36), (595, -86)] := by
  change add (mul [(1, 12)] (minor tbl 0x6215410)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x5215410, [(1, -100)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, -177), (12, 54), (18, 176), (20, 236), (28, -150), (42, -120), (44, -170), (50, 151), (52, 348), (63, -86), (66, -11), (68, -80), (70, 310), (78, 174), (98, -108), (102, -168), (110, -126), (130, -520), (153, 86), (154, -376), (170, 64), (175, -90), (182, 172), (231, 90), (238, -72), (242, 164), (245, 86), (374, 180), (425, 90), (561, -90), (578, 36), (595, -86)] := by
  change add (mul [(1, -100)] (minor tbl 0x5215410)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4215410, [(1, 170)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -177), (12, 54), (18, 176), (20, -274), (28, 360), (42, -120), (44, -170), (50, 151), (52, 8), (63, -86), (66, -11), (68, -80), (70, 310), (78, 4), (98, -108), (102, -168), (110, -126), (130, -180), (153, 86), (154, -376), (170, 64), (175, -90), (182, 172), (231, 90), (238, -72), (242, 164), (245, 86), (374, 180), (425, 90), (561, -90), (578, 36), (595, -86)] := by
  change add (mul [(1, 170)] (minor tbl 0x4215410)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x5216310, [(1, -86)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, -91), (12, 54), (18, 90), (20, -360), (28, 618), (30, 86), (42, -464), (44, -342), (50, 151), (52, 8), (66, 161), (68, -166), (70, 310), (78, 4), (98, -108), (102, 4), (110, 46), (130, -180), (154, -376), (165, -86), (170, -108), (175, -90), (182, 172), (231, 90), (238, -72), (242, 164), (245, 86), (255, 86), (374, 180), (425, 90), (561, -90), (578, 36), (595, -86)] := by
  change add (mul [(1, -86)] (minor tbl 0x5216310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4216310, [(1, 90)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, -181), (12, 54), (18, 90), (20, -270), (28, 348), (30, -4), (42, -284), (44, -342), (50, 151), (52, 8), (66, 251), (68, 104), (70, 310), (78, 4), (98, -108), (102, -176), (110, 46), (130, -180), (154, -196), (165, -86), (170, -108), (175, -90), (182, 172), (238, -72), (242, 164), (245, 86), (255, 86), (425, 90), (578, 36), (595, -86)] := by
  change add (mul [(1, 90)] (minor tbl 0x4216310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x6215310, [(1, 86)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, -267), (12, 140), (18, 90), (20, -270), (28, 90), (30, -90), (42, -284), (44, -170), (50, 151), (52, 180), (66, 79), (68, 18), (70, 568), (78, 90), (98, 64), (102, -90), (110, -126), (130, -180), (154, -196), (170, -108), (175, -90), (238, -72), (242, 164), (425, 90), (578, 36)] := by
  change add (mul [(1, 86)] (minor tbl 0x6215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x5215310, [(1, -110)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 283), (12, -300), (18, -20), (20, -490), (28, -130), (30, 130), (42, -64), (44, -170), (50, 151), (52, 180), (66, 79), (68, 18), (70, 458), (78, 90), (98, 64), (102, -90), (110, -126), (130, -180), (154, -196), (170, -108), (175, -90), (238, -72), (242, 164), (425, 90), (578, 36)] := by
  change add (mul [(1, -110)] (minor tbl 0x5215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4215310, [(1, -98)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 773), (12, -496), (18, -20), (20, -686), (28, -326), (30, 326), (42, -64), (44, -366), (50, 151), (52, -16), (66, -19), (68, 18), (70, 360), (78, 286), (98, 64), (102, -90), (110, -126), (130, 16), (170, -108), (175, -90), (195, -98), (238, -72), (242, 164), (425, 90), (578, 36)] := by
  change add (mul [(1, -98)] (minor tbl 0x4215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4314310, [(1, 82)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 609), (12, -496), (18, -20), (20, -358), (28, -326), (30, 326), (42, -64), (44, -38), (50, -13), (52, -16), (66, -19), (68, 18), (70, 360), (78, 286), (98, 64), (102, -90), (110, 38), (130, 16), (170, -108), (175, -90), (195, -98), (238, -72), (425, 90), (578, 36)] := by
  change add (mul [(1, 82)] (minor tbl 0x4314310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x6214310, [(1, -90)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 699), (12, -586), (18, -20), (20, -358), (28, -56), (30, 416), (42, -64), (44, -38), (50, -103), (52, -196), (66, -19), (68, -72), (78, 196), (98, 64), (110, 38), (130, 196), (170, 72), (195, -98), (238, -72), (578, 36)] := by
  change add (mul [(1, -90)] (minor tbl 0x6214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x5214310, [(1, 98)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 209), (12, -194), (18, 78), (20, 34), (28, -56), (30, 24), (42, -64), (44, -38), (50, -5), (66, -19), (68, -72), (98, 64), (110, 38), (170, 72), (238, -72), (578, 36)] := by
  change add (mul [(1, 98)] (minor tbl 0x5214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4214310, [(1, 19)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 114), (12, -156), (18, 78), (20, 110), (28, -56), (30, -14), (42, -64), (50, 14), (68, -72), (98, 64), (170, 72), (238, -72), (578, 36)] := by
  change add (mul [(1, 19)] (minor tbl 0x4214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x6216210, [(1, 18)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 114), (12, -192), (18, 78), (20, 110), (28, -56), (30, -14), (42, -28), (50, 14), (68, -72), (98, 28), (102, 108), (153, -36), (170, 72)] := by
  change add (mul [(1, 18)] (minor tbl 0x6216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x3216210, [(1, -36)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 114), (12, -228), (18, 114), (20, 110), (28, -128), (30, -50), (42, -64), (50, 14), (70, 72), (78, 144), (98, 28), (117, -36)] := by
  change add (mul [(1, -36)] (minor tbl 0x3216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, 14)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 86), (12, -172), (18, 86), (20, 110), (28, -72), (30, -50), (42, -36), (50, 14), (70, 72), (78, 144), (117, -36)] := by
  change add (mul [(1, 14)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x4215210, [(1, 36)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 14), (12, -28), (18, 14), (20, 182), (30, -14), (50, 14)] := by
  change add (mul [(1, 36)] (minor tbl 0x4215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 7)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(20, 210)] := by
  change add (mul [(1, 7)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x4d6999a0c0470000, scale := 210,
    factors := [(0, 0), (0, 0), (2, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 210) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes636564

#print axioms Core4Spokes636564.all_checked
#print axioms Core4Spokes636564.no_realization

namespace Core4Spokes650364

private abbrev tbl := table 7 7 0x4d5981a140470000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x6214310 = [(8, -1), (12, 1), (28, 2), (30, -1), (42, 1), (50, 1), (52, -3), (68, 1), (70, -2), (102, -1), (130, 4), (170, -2), (325, -1), (425, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x6215310 = [(8, -1), (12, 1), (28, 2), (30, -1), (42, 1), (44, 2), (52, -3), (66, -2), (68, -1), (70, 1), (98, -2), (102, 1), (110, -2), (130, 2), (165, 1), (182, 2), (255, -1), (455, -1), (595, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4216310 = [(8, 1), (20, 2), (30, -1), (44, -2), (52, -3), (66, 1), (68, 1), (78, 2), (102, -2), (170, -1), (286, 2), (429, -1), (561, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x5216310 = [(8, 1), (12, -2), (18, 1), (20, 2), (30, -1), (44, 2), (52, -3), (66, -2), (68, -1), (78, 4), (110, -2), (117, -1), (153, 1), (165, 1), (170, 1), (255, -1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_11 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_12 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x6315410 = [(12, 1), (44, -3), (68, 2), (78, 1), (102, -1), (110, -1), (170, 1), (242, 2), (286, -1), (374, -1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_15 : minor tbl 0x4216410 = [(8, 4), (12, -1), (20, -1), (52, -2), (68, -1), (78, 2), (102, -2), (130, -1), (170, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x4316410 = [(8, 1), (20, -1), (28, 3), (44, -1), (52, -2), (68, -1), (130, 2), (170, -2), (286, -1), (374, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x5416410 = [(44, -3), (52, 1), (68, 3), (338, 1), (442, -1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x5316510 = [(8, 1), (12, -1), (20, -1), (28, 3), (44, -2), (52, -2), (66, 2), (68, 1), (78, -1), (102, -1), (110, -1), (130, 2), (170, -1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x5416510 = [(44, -3), (52, -1), (68, 3), (286, 2), (338, -1), (442, -1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x4314320 = [(8, 2), (20, -4), (44, 3), (50, 2), (66, -4), (110, 4), (242, -2), (275, -1), (363, 1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x5314320 = [(8, 2), (12, 3), (18, -2), (20, -2), (28, -2), (52, -2), (66, -4), (70, 2), (78, 2), (99, 1), (110, 2), (130, -1), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5414320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, 2), (130, -4), (154, -1), (286, 2), (325, 1), (429, -1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x6414320 = [(8, -2), (20, 3), (28, 2), (42, -2), (44, -2), (50, -1), (66, 1), (70, 1), (102, 2), (170, -3), (374, 1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x6514320 = [(8, -2), (12, -2), (18, 1), (20, 2), (28, 3), (42, -2), (52, 2), (70, -1), (78, -1), (98, 1), (102, 3), (170, -2), (182, -2), (238, -1), (273, 1), (663, -1), (1105, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5415320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, -4), (117, 1), (130, 2), (154, -1), (182, 2), (455, -1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x6415320 = [(8, -2), (20, 3), (28, 2), (42, -2), (44, -2), (50, -1), (52, 2), (66, 3), (70, 1), (78, -1), (110, -4), (170, 1), (182, -2), (242, 2), (273, 1), (275, 1), (363, -1), (374, -1), (425, -1), (561, 1), (663, -1), (1105, 1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x6515320 = [(8, -2), (12, -2), (18, 1), (20, 2), (28, 3), (42, -2), (66, 4), (70, -1), (98, 1), (99, -1), (102, -1), (110, -2), (153, 1), (154, -2), (238, 1), (385, 1), (595, -1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x3216320 = [(8, 1), (12, -1), (20, 2), (28, 2), (42, 1), (52, -3), (68, -1), (70, -2), (102, 1), (170, 1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x4216320 = [(12, -1), (20, 3), (44, -2), (52, -2), (68, 2), (102, 2), (130, -1), (170, -3), (286, 2), (425, 1), (561, -1)] := by decide +kernel

private def tail_30 : List WeightedMinor := []
private theorem value_30 : sumTerms tbl tail_30 = [] := rfl
private def tail_29 : List WeightedMinor := (0x4216320, [(1, 4)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(12, -4), (20, 12), (44, -8), (52, -8), (68, 8), (102, 8), (130, -4), (170, -12), (286, 8), (425, 4), (561, -4)] := by
  change add (mul [(1, 4)] (minor tbl 0x4216320)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x3216320, [(1, 4)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 4), (12, -8), (20, 20), (28, 8), (42, 4), (44, -8), (52, -20), (68, 4), (70, -8), (102, 12), (130, -4), (170, -8), (286, 8), (425, 4), (561, -4)] := by
  change add (mul [(1, 4)] (minor tbl 0x3216320)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x6515320, [(1, -3)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 10), (12, -2), (18, -3), (20, 14), (28, -1), (42, 10), (44, -8), (52, -20), (66, -12), (68, 4), (70, -5), (98, -3), (99, 3), (102, 15), (110, 6), (130, -4), (153, -3), (154, 6), (170, -8), (238, -3), (286, 8), (385, -3), (425, 4), (561, -4), (595, 3)] := by
  change add (mul [(1, -3)] (minor tbl 0x6515320)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x6415320, [(1, 3)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 4), (12, -2), (18, -3), (20, 23), (28, 5), (42, 4), (44, -14), (50, -3), (52, -14), (66, -3), (68, 4), (70, -2), (78, -3), (98, -3), (99, 3), (102, 15), (110, -6), (130, -4), (153, -3), (154, 6), (170, -5), (182, -6), (238, -3), (242, 6), (273, 3), (275, 3), (286, 8), (363, -3), (374, -3), (385, -3), (425, 1), (561, -1), (595, 3), (663, -3), (1105, 3)] := by
  change add (mul [(1, 3)] (minor tbl 0x6415320)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5415320, [(1, 3)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 4), (12, 4), (18, -9), (20, 29), (28, -1), (30, 3), (42, 4), (44, -20), (50, -9), (52, -14), (66, 3), (68, 4), (70, 4), (78, -15), (98, -3), (99, 3), (102, 15), (110, -6), (117, 3), (130, 2), (153, -3), (154, 3), (170, -5), (238, -3), (242, 6), (273, 3), (275, 3), (286, 8), (363, -3), (374, -3), (385, -3), (425, 1), (455, -3), (561, -1), (595, 3), (663, -3), (1105, 3)] := by
  change add (mul [(1, 3)] (minor tbl 0x5415320)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x6514320, [(1, -3)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 10), (12, 10), (18, -12), (20, 23), (28, -10), (30, 3), (42, 10), (44, -20), (50, -9), (52, -20), (66, 3), (68, 4), (70, 7), (78, -12), (98, -6), (99, 3), (102, 6), (110, -6), (117, 3), (130, 2), (153, -3), (154, 3), (170, 1), (182, 6), (242, 6), (275, 3), (286, 8), (363, -3), (374, -3), (385, -3), (425, 1), (455, -3), (561, -1), (595, 3)] := by
  change add (mul [(1, -3)] (minor tbl 0x6514320)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x6414320, [(1, -5)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 20), (12, 10), (18, -12), (20, 8), (28, -20), (30, 3), (42, 20), (44, -10), (50, -4), (52, -20), (66, -2), (68, 4), (70, 2), (78, -12), (98, -6), (99, 3), (102, -4), (110, -6), (117, 3), (130, 2), (153, -3), (154, 3), (170, 16), (182, 6), (242, 6), (275, 3), (286, 8), (363, -3), (374, -8), (385, -3), (425, 1), (455, -3), (561, -1), (595, 3)] := by
  change add (mul [(1, -5)] (minor tbl 0x6414320)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5414320, [(1, -1)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 20), (12, 8), (18, -10), (20, 6), (28, -18), (30, 2), (42, 20), (44, -8), (50, -2), (52, -20), (66, -4), (68, 4), (78, -14), (98, -6), (99, 3), (102, -4), (110, -6), (117, 3), (130, 6), (153, -3), (154, 4), (170, 16), (182, 6), (242, 6), (275, 3), (286, 6), (325, -1), (363, -3), (374, -8), (385, -3), (425, 1), (429, 1), (455, -3), (561, -1), (595, 3)] := by
  change add (mul [(1, -1)] (minor tbl 0x5414320)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x5314320, [(1, -3)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 14), (12, -1), (18, -4), (20, 12), (28, -12), (30, 2), (42, 20), (44, -8), (50, -2), (52, -14), (66, 8), (68, 4), (70, -6), (78, -20), (98, -6), (102, -4), (110, -12), (117, 3), (130, 9), (153, -3), (154, -2), (170, 16), (182, 6), (242, 6), (275, 3), (286, 6), (325, -1), (363, -3), (374, -8), (425, 1), (429, 1), (455, -3), (561, -1), (595, 3)] := by
  change add (mul [(1, -3)] (minor tbl 0x5314320)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x4314320, [(1, 3)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 20), (12, -1), (18, -4), (28, -12), (30, 2), (42, 20), (44, 1), (50, 4), (52, -14), (66, -4), (68, 4), (70, -6), (78, -20), (98, -6), (102, -4), (117, 3), (130, 9), (153, -3), (154, -2), (170, 16), (182, 6), (286, 6), (325, -1), (374, -8), (425, 1), (429, 1), (455, -3), (561, -1), (595, 3)] := by
  change add (mul [(1, 3)] (minor tbl 0x4314320)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x5416510, [(1, -3)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 20), (12, -1), (18, -4), (28, -12), (30, 2), (42, 20), (44, 10), (50, 4), (52, -11), (66, -4), (68, -5), (70, -6), (78, -20), (98, -6), (102, -4), (117, 3), (130, 9), (153, -3), (154, -2), (170, 16), (182, 6), (325, -1), (338, 3), (374, -8), (425, 1), (429, 1), (442, 3), (455, -3), (561, -1), (595, 3)] := by
  change add (mul [(1, -3)] (minor tbl 0x5416510)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x5316510, [(1, 4)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 24), (12, -5), (18, -4), (20, -4), (30, 2), (42, 20), (44, 2), (50, 4), (52, -19), (66, 4), (68, -1), (70, -6), (78, -24), (98, -6), (102, -8), (110, -4), (117, 3), (130, 17), (153, -3), (154, -2), (170, 12), (182, 6), (325, -1), (338, 3), (374, -8), (425, 1), (429, 1), (442, 3), (455, -3), (561, -1), (595, 3)] := by
  change add (mul [(1, 4)] (minor tbl 0x5316510)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x5416410, [(1, 3)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 24), (12, -5), (18, -4), (20, -4), (30, 2), (42, 20), (44, -7), (50, 4), (52, -16), (66, 4), (68, 8), (70, -6), (78, -24), (98, -6), (102, -8), (110, -4), (117, 3), (130, 17), (153, -3), (154, -2), (170, 12), (182, 6), (325, -1), (338, 6), (374, -8), (425, 1), (429, 1), (455, -3), (561, -1), (595, 3)] := by
  change add (mul [(1, 3)] (minor tbl 0x5416410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x4316410, [(1, 4)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 28), (12, -5), (18, -4), (20, -8), (28, 12), (30, 2), (42, 20), (44, -11), (50, 4), (52, -24), (66, 4), (68, 4), (70, -6), (78, -24), (98, -6), (102, -8), (110, -4), (117, 3), (130, 25), (153, -3), (154, -2), (170, 4), (182, 6), (286, -4), (325, -1), (338, 6), (374, -4), (425, 1), (429, 1), (455, -3), (561, -1), (595, 3)] := by
  change add (mul [(1, 4)] (minor tbl 0x4316410)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x4216410, [(1, -4)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 12), (12, -1), (18, -4), (20, -4), (28, 12), (30, 2), (42, 20), (44, -11), (50, 4), (52, -16), (66, 4), (68, 8), (70, -6), (78, -32), (98, -6), (110, -4), (117, 3), (130, 29), (153, -3), (154, -2), (182, 6), (286, -4), (325, -1), (338, 6), (374, -4), (425, 1), (429, 1), (455, -3), (561, -1), (595, 3)] := by
  change add (mul [(1, -4)] (minor tbl 0x4216410)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x5415410, [(1, 3)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 12), (12, -1), (18, -4), (20, -4), (28, 12), (30, 2), (42, 20), (44, -11), (50, 4), (52, 2), (66, 4), (68, 8), (70, -6), (78, -32), (98, -6), (110, -4), (117, 3), (130, 29), (153, -3), (154, -2), (182, 6), (286, -4), (325, -1), (374, -4), (425, 1), (429, 1), (455, -3), (561, -1), (595, 3)] := by
  change add (mul [(1, 3)] (minor tbl 0x5415410)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x6315410, [(1, -4)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 12), (12, -5), (18, -4), (20, -4), (28, 12), (30, 2), (42, 20), (44, 1), (50, 4), (52, 2), (66, 4), (70, -6), (78, -36), (98, -6), (102, 4), (117, 3), (130, 29), (153, -3), (154, -2), (170, -4), (182, 6), (242, -8), (325, -1), (425, 1), (429, 1), (455, -3), (561, -1), (595, 3)] := by
  change add (mul [(1, -4)] (minor tbl 0x6315410)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x5315410, [(1, -8)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 12), (12, -29), (18, -4), (20, -4), (28, 12), (30, 2), (42, 20), (44, 25), (50, 4), (52, -14), (66, 4), (70, -6), (78, -20), (98, -6), (102, 4), (117, 3), (130, 21), (153, -3), (154, -2), (170, -4), (182, 6), (242, -8), (325, -1), (425, 1), (429, 1), (455, -3), (561, -1), (595, 3)] := by
  change add (mul [(1, -8)] (minor tbl 0x5315410)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x4315410, [(1, -1)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 12), (12, -32), (18, -4), (20, -4), (28, 12), (30, 2), (42, 20), (44, 28), (50, 4), (52, -12), (66, 4), (70, -6), (78, -20), (98, -6), (102, 4), (117, 3), (130, 22), (153, -3), (154, -2), (170, -4), (182, 6), (242, -8), (286, -2), (325, -1), (425, 1), (429, 1), (455, -3), (561, -1), (595, 3)] := by
  change add (mul [(1, -1)] (minor tbl 0x4315410)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4215410, [(1, -6)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 12), (12, -32), (18, -4), (20, 14), (28, -6), (30, 2), (42, 20), (44, 28), (50, 4), (66, 4), (70, -6), (78, -14), (98, -6), (102, 4), (117, 3), (130, 10), (153, -3), (154, -2), (170, -4), (182, 6), (242, -8), (286, -2), (325, -1), (425, 1), (429, 1), (455, -3), (561, -1), (595, 3)] := by
  change add (mul [(1, -6)] (minor tbl 0x4215410)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x5216310, [(1, 3)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 15), (12, -38), (18, -1), (20, 20), (28, -6), (30, -1), (42, 20), (44, 34), (50, 4), (52, -9), (66, -2), (68, -3), (70, -6), (78, -2), (98, -6), (102, 4), (110, -6), (130, 10), (154, -2), (165, 3), (170, -1), (182, 6), (242, -8), (255, -3), (286, -2), (325, -1), (425, 1), (429, 1), (455, -3), (561, -1), (595, 3)] := by
  change add (mul [(1, 3)] (minor tbl 0x5216310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4216310, [(1, 1)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 16), (12, -38), (18, -1), (20, 22), (28, -6), (30, -2), (42, 20), (44, 32), (50, 4), (52, -12), (66, -1), (68, -2), (70, -6), (98, -6), (102, 2), (110, -6), (130, 10), (154, -2), (165, 3), (170, -2), (182, 6), (242, -8), (255, -3), (325, -1), (425, 1), (455, -3), (595, 3)] := by
  change add (mul [(1, 1)] (minor tbl 0x4216310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x6215310, [(1, -3)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 19), (12, -41), (18, -1), (20, 22), (28, -12), (30, 1), (42, 17), (44, 26), (50, 4), (52, -3), (66, 5), (68, 1), (70, -9), (102, -1), (130, 4), (154, -2), (170, -2), (242, -8), (325, -1), (425, 1)] := by
  change add (mul [(1, -3)] (minor tbl 0x6215310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x5215310, [(1, 8)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, -21), (12, -9), (18, 7), (20, 38), (28, 4), (30, -15), (42, 1), (44, 26), (50, 4), (52, -3), (66, 5), (68, 1), (70, -1), (102, -1), (130, 4), (154, -2), (170, -2), (242, -8), (325, -1), (425, 1)] := by
  change add (mul [(1, 8)] (minor tbl 0x5215310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4215310, [(1, -1)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -16), (12, -11), (18, 7), (20, 36), (28, 2), (30, -13), (42, 1), (44, 24), (50, 4), (52, -5), (66, 4), (68, 1), (70, -2), (78, 2), (102, -1), (130, 6), (170, -2), (195, -1), (242, -8), (325, -1), (425, 1)] := by
  change add (mul [(1, -1)] (minor tbl 0x4215310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x4314310, [(1, -4)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -8), (12, -11), (18, 7), (20, 20), (28, 2), (30, -13), (42, 1), (44, 8), (50, 12), (52, -5), (66, 4), (68, 1), (70, -2), (78, 2), (102, -1), (110, -8), (130, 6), (170, -2), (195, -1), (325, -1), (425, 1)] := by
  change add (mul [(1, -4)] (minor tbl 0x4314310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x6214310, [(1, -1)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, -7), (12, -12), (18, 7), (20, 20), (30, -12), (44, 8), (50, 11), (52, -2), (66, 4), (78, 2), (110, -8), (130, 2), (195, -1)] := by
  change add (mul [(1, -1)] (minor tbl 0x6214310)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5214310, [(1, 1)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -12), (12, -8), (18, 8), (20, 24), (30, -16), (44, 8), (50, 12), (66, 4), (110, -8)] := by
  change add (mul [(1, 1)] (minor tbl 0x5214310)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x4214310, [(1, -4)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 8), (12, -16), (18, 8), (20, 8), (30, -8), (50, 8)] := by
  change add (mul [(1, -4)] (minor tbl 0x4214310)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 4)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(20, 24)] := by
  change add (mul [(1, 4)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x4d5981a140470000, scale := 24,
    factors := [(0, 0), (0, 0), (2, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 24) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes650364

#print axioms Core4Spokes650364.all_checked
#print axioms Core4Spokes650364.no_realization

namespace Core4Spokes650634

private abbrev tbl := table 7 7 0x477181a140470000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_2 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x6214310 = [(8, -1), (12, 1), (28, 2), (30, -1), (42, -2), (50, 1), (52, -3), (68, 1), (70, -2), (102, 2), (105, 1), (130, 4), (170, -2), (255, -1), (325, -1), (425, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x6215310 = [(8, -1), (12, 1), (30, -1), (44, 2), (52, -3), (66, -2), (68, 1), (70, 1), (102, 2), (110, -2), (130, 2), (165, 1), (182, 2), (238, -2), (255, -1), (455, -1), (595, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x3216310 = [(20, 3), (30, -1), (52, -2), (68, 2), (78, 2), (102, -2), (130, -1), (170, -3), (425, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4216310 = [(8, 1), (20, 2), (28, 2), (30, -1), (42, -2), (44, -2), (52, -3), (66, 1), (68, -1), (70, -2), (78, 2), (105, 1), (170, 1), (255, -1), (286, 2), (429, -1), (561, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x5216310 = [(8, 1), (12, -2), (18, 1), (20, 2), (30, -1), (44, 2), (52, -3), (66, -2), (68, -1), (78, 4), (110, -2), (117, -1), (153, 1), (165, 1), (170, 1), (255, -1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x6316310 = [(20, -2), (130, 2), (170, 6), (338, -2), (425, -2), (442, 4), (578, -2)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_14 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_15 : minor tbl 0x6215410 = [(20, -1), (28, 3), (42, 1), (44, -2), (66, -1), (98, -2), (110, 2), (130, -1), (170, -1), (182, 1), (238, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_17 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x6315410 = [(12, 1), (28, 2), (42, -2), (44, -3), (70, 1), (78, 1), (102, 1), (110, -1), (242, 2), (286, -1), (374, -1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x4216410 = [(8, 4), (12, -1), (20, -1), (28, -2), (42, -1), (52, -2), (68, 1), (70, 2), (78, 2), (102, -1), (130, -1), (170, -1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x4316410 = [(8, 1), (20, -1), (28, -2), (44, -1), (52, -2), (68, 4), (70, -1), (130, 2), (154, 2), (170, -1), (286, -1), (374, -1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5416410 = [(28, 3), (44, -3), (52, 1), (182, -2), (338, 1), (442, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x6416410 = [(8, -2), (28, 2), (52, 2), (68, 2), (98, -2), (182, 2), (238, 2), (338, -2), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5216510 = [(8, 4), (12, -1), (28, -1), (44, -2), (52, -2), (66, -1), (68, 1), (78, 2), (102, -1), (154, 2), (182, -1), (238, -1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5316510 = [(8, 1), (12, -1), (20, -1), (44, -2), (52, -2), (66, 2), (68, 4), (78, -1), (102, -1), (110, -1), (130, 2), (170, -1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x5416510 = [(28, 3), (44, -3), (52, -1), (286, 2), (338, -1), (442, -1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x6516510 = [(8, -2), (44, 2), (52, 2), (68, 2), (242, -2), (286, 2), (338, -2), (374, 2), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_28 : minor tbl 0x4314320 = [(8, 2), (20, -4), (44, 3), (50, 2), (66, -4), (110, 4), (242, -2), (275, -1), (363, 1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x5314320 = [(8, 2), (12, 3), (18, -2), (20, -2), (28, -2), (52, -2), (66, -4), (70, 2), (78, 2), (99, 1), (110, 2), (130, -1), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5414320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, 2), (130, -4), (154, -1), (286, 2), (325, 1), (429, -1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x6414320 = [(8, -2), (20, 3), (42, 2), (44, -2), (50, -1), (66, 1), (68, 2), (70, -4), (102, -2), (154, 2), (170, 2), (175, 1), (231, -1), (374, -1), (425, -1), (561, 1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x6514320 = [(8, -2), (12, -2), (18, 1), (20, 2), (28, 1), (42, 4), (52, 2), (63, -1), (68, 2), (70, -3), (78, -1), (98, -2), (102, -3), (153, 1), (238, 2), (245, 1), (442, -2), (595, -1), (1105, 1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x4215320 = [(8, -2), (12, 2), (20, -3), (42, -2), (44, 2), (50, 2), (52, 2), (66, -2), (70, 4), (78, 1), (130, -2), (154, -2), (175, -1), (231, 1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x5215320 = [(8, -2), (12, 4), (18, -2), (28, -3), (42, -4), (63, 1), (70, 4), (98, 2), (245, -1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x5415320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, -4), (117, 1), (130, 2), (154, -1), (182, 2), (455, -1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x6415320 = [(8, -2), (20, 3), (44, -2), (50, -1), (52, 2), (66, 3), (68, 2), (78, -1), (102, -2), (110, -4), (170, 2), (242, 2), (275, 1), (363, -1), (374, -1), (425, -1), (442, -2), (561, 1), (1105, 1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x6515320 = [(8, -2), (12, -2), (18, 1), (20, 2), (28, 1), (66, 4), (68, 2), (70, -1), (99, -1), (102, -3), (110, -2), (153, 1), (154, -2), (238, 2), (385, 1), (595, -1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x4325320 = [(8, -2), (12, 2), (20, 2), (28, 2), (30, 1), (44, 2), (52, -3), (66, -2), (70, -2), (154, 1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x3216320 = [(8, 1), (12, -1), (20, 2), (52, -3), (68, 1), (102, 2), (170, -1)] := by decide +kernel
private theorem minor_40 : minor tbl 0x5216320 = [(12, -3), (20, 2), (28, 1), (44, 2), (52, -2), (66, 1), (78, 2), (102, 1), (110, -2), (153, -1), (182, -1), (238, -1), (595, 1)] := by decide +kernel

private def tail_41 : List WeightedMinor := []
private theorem value_41 : sumTerms tbl tail_41 = [] := rfl
private def tail_40 : List WeightedMinor := (0x5216320, [(1, -24)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(12, 72), (20, -48), (28, -24), (44, -48), (52, 48), (66, -24), (78, -48), (102, -24), (110, 48), (153, 24), (182, 24), (238, 24), (595, -24)] := by
  change add (mul [(1, -24)] (minor tbl 0x5216320)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x3216320, [(1, 108)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(8, 108), (12, -36), (20, 168), (28, -24), (44, -48), (52, -276), (66, -24), (68, 108), (78, -48), (102, 192), (110, 48), (153, 24), (170, -108), (182, 24), (238, 24), (595, -24)] := by
  change add (mul [(1, 108)] (minor tbl 0x3216320)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x4325320, [(1, -120)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, 348), (12, -276), (20, -72), (28, -264), (30, -120), (44, -288), (52, 84), (66, 216), (68, 108), (70, 240), (78, -48), (102, 192), (110, 48), (153, 24), (154, -120), (170, -108), (182, 24), (238, 24), (595, -24)] := by
  change add (mul [(1, -120)] (minor tbl 0x4325320)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x6515320, [(1, 93)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, 162), (12, -462), (18, 93), (20, 114), (28, -171), (30, -120), (44, -288), (52, 84), (66, 588), (68, 294), (70, 147), (78, -48), (99, -93), (102, -87), (110, -138), (153, 117), (154, -306), (170, -108), (182, 24), (238, 210), (385, 93), (595, -117)] := by
  change add (mul [(1, 93)] (minor tbl 0x6515320)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x6415320, [(1, -111)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, 384), (12, -462), (18, 93), (20, -219), (28, -171), (30, -120), (44, -66), (50, 111), (52, -138), (66, 255), (68, 72), (70, 147), (78, 63), (99, -93), (102, 135), (110, 306), (153, 117), (154, -306), (170, -330), (182, 24), (238, 210), (242, -222), (275, -111), (363, 111), (374, 111), (385, 93), (425, 111), (442, 222), (561, -111), (595, -117), (1105, -111)] := by
  change add (mul [(1, -111)] (minor tbl 0x6415320)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x5415320, [(1, -228)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, 384), (12, -918), (18, 549), (20, -675), (28, 285), (30, -348), (44, 390), (50, 567), (52, -138), (66, -201), (68, 72), (70, -309), (78, 975), (99, -93), (102, 135), (110, 306), (117, -228), (130, -456), (153, 117), (154, -78), (170, -330), (182, -432), (238, 210), (242, -222), (275, -111), (363, 111), (374, 111), (385, 93), (425, 111), (442, 222), (455, 228), (561, -111), (595, -117), (1105, -111)] := by
  change add (mul [(1, -228)] (minor tbl 0x5415320)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x5215320, [(1, 111)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 162), (12, -474), (18, 327), (20, -675), (28, -48), (30, -348), (42, -444), (44, 390), (50, 567), (52, -138), (63, 111), (66, -201), (68, 72), (70, 135), (78, 975), (98, 222), (99, -93), (102, 135), (110, 306), (117, -228), (130, -456), (153, 117), (154, -78), (170, -330), (182, -432), (238, 210), (242, -222), (245, -111), (275, -111), (363, 111), (374, 111), (385, 93), (425, 111), (442, 222), (455, 228), (561, -111), (595, -117), (1105, -111)] := by
  change add (mul [(1, 111)] (minor tbl 0x5215320)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x4215320, [(1, -177)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 516), (12, -828), (18, 327), (20, -144), (28, -48), (30, -348), (42, -90), (44, 36), (50, 213), (52, -492), (63, 111), (66, 153), (68, 72), (70, -573), (78, 798), (98, 222), (99, -93), (102, 135), (110, 306), (117, -228), (130, -102), (153, 117), (154, 276), (170, -330), (175, 177), (182, -432), (231, -177), (238, 210), (242, -222), (245, -111), (275, -111), (363, 111), (374, 111), (385, 93), (425, 111), (442, 222), (455, 228), (561, -111), (595, -117), (1105, -111)] := by
  change add (mul [(1, -177)] (minor tbl 0x4215320)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x6514320, [(1, 111)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 294), (12, -1050), (18, 438), (20, 78), (28, 63), (30, -348), (42, 354), (44, 36), (50, 213), (52, -270), (66, 153), (68, 294), (70, -906), (78, 687), (99, -93), (102, -198), (110, 306), (117, -228), (130, -102), (153, 228), (154, 276), (170, -330), (175, 177), (182, -432), (231, -177), (238, 432), (242, -222), (275, -111), (363, 111), (374, 111), (385, 93), (425, 111), (455, 228), (561, -111), (595, -228)] := by
  change add (mul [(1, 111)] (minor tbl 0x6514320)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x6414320, [(1, -177)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, 648), (12, -1050), (18, 438), (20, -453), (28, 63), (30, -348), (44, 390), (50, 390), (52, -270), (66, -24), (68, -60), (70, -198), (78, 687), (99, -93), (102, 156), (110, 306), (117, -228), (130, -102), (153, 228), (154, -78), (170, -684), (182, -432), (238, 432), (242, -222), (275, -111), (363, 111), (374, 288), (385, 93), (425, 288), (455, 228), (561, -288), (595, -228)] := by
  change add (mul [(1, -177)] (minor tbl 0x6414320)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5414320, [(1, -288)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 648), (12, -1626), (18, 1014), (20, -1029), (28, 639), (30, -636), (44, 966), (50, 966), (52, -270), (66, -600), (68, -60), (70, -774), (78, 111), (99, -93), (102, 156), (110, 306), (117, -228), (130, 1050), (153, 228), (154, 210), (170, -684), (182, -432), (238, 432), (242, -222), (275, -111), (286, -576), (325, -288), (363, 111), (374, 288), (385, 93), (425, 288), (429, 288), (455, 228), (561, -288), (595, -228)] := by
  change add (mul [(1, -288)] (minor tbl 0x5414320)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x5314320, [(1, 93)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 834), (12, -1347), (18, 828), (20, -1215), (28, 453), (30, -636), (44, 966), (50, 966), (52, -456), (66, -972), (68, -60), (70, -588), (78, 297), (102, 156), (110, 492), (117, -228), (130, 957), (153, 228), (154, 396), (170, -684), (182, -432), (238, 432), (242, -222), (275, -111), (286, -576), (325, -288), (363, 111), (374, 288), (425, 288), (429, 288), (455, 228), (561, -288), (595, -228)] := by
  change add (mul [(1, 93)] (minor tbl 0x5314320)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x4314320, [(1, -111)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 612), (12, -1347), (18, 828), (20, -771), (28, 453), (30, -636), (44, 633), (50, 744), (52, -456), (66, -528), (68, -60), (70, -588), (78, 297), (102, 156), (110, 48), (117, -228), (130, 957), (153, 228), (154, 396), (170, -684), (182, -432), (238, 432), (286, -576), (325, -288), (374, 288), (425, 288), (429, 288), (455, 228), (561, -288), (595, -228)] := by
  change add (mul [(1, -111)] (minor tbl 0x4314320)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x6516510, [(1, -90)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 792), (12, -1347), (18, 828), (20, -771), (28, 453), (30, -636), (44, 453), (50, 744), (52, -636), (66, -528), (68, -240), (70, -588), (78, 297), (102, 156), (110, 48), (117, -228), (130, 957), (153, 228), (154, 396), (170, -684), (182, -432), (238, 432), (242, 180), (286, -756), (325, -288), (338, 180), (374, 108), (425, 288), (429, 288), (442, -180), (455, 228), (561, -288), (578, 180), (595, -228)] := by
  change add (mul [(1, -90)] (minor tbl 0x6516510)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x5416510, [(1, 111)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 792), (12, -1347), (18, 828), (20, -771), (28, 786), (30, -636), (44, 120), (50, 744), (52, -747), (66, -528), (68, -240), (70, -588), (78, 297), (102, 156), (110, 48), (117, -228), (130, 957), (153, 228), (154, 396), (170, -684), (182, -432), (238, 432), (242, 180), (286, -534), (325, -288), (338, 69), (374, 108), (425, 288), (429, 288), (442, -291), (455, 228), (561, -288), (578, 180), (595, -228)] := by
  change add (mul [(1, 111)] (minor tbl 0x5416510)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5316510, [(1, -138)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 654), (12, -1209), (18, 828), (20, -633), (28, 786), (30, -636), (44, 396), (50, 744), (52, -471), (66, -804), (68, -792), (70, -588), (78, 435), (102, 294), (110, 186), (117, -228), (130, 681), (153, 228), (154, 396), (170, -546), (182, -432), (238, 432), (242, 180), (286, -534), (325, -288), (338, 69), (374, 108), (425, 288), (429, 288), (442, -291), (455, 228), (561, -288), (578, 180), (595, -228)] := by
  change add (mul [(1, -138)] (minor tbl 0x5316510)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5216510, [(1, -102)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 246), (12, -1107), (18, 828), (20, -633), (28, 888), (30, -636), (44, 600), (50, 744), (52, -267), (66, -702), (68, -894), (70, -588), (78, 231), (102, 396), (110, 186), (117, -228), (130, 681), (153, 228), (154, 192), (170, -546), (182, -330), (238, 534), (242, 180), (286, -534), (325, -288), (338, 69), (374, 108), (425, 288), (429, 288), (442, -291), (455, 228), (561, -288), (578, 180), (595, -228)] := by
  change add (mul [(1, -102)] (minor tbl 0x5216510)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x6416410, [(1, 72)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 102), (12, -1107), (18, 828), (20, -633), (28, 1032), (30, -636), (44, 600), (50, 744), (52, -123), (66, -702), (68, -750), (70, -588), (78, 231), (98, -144), (102, 396), (110, 186), (117, -228), (130, 681), (153, 228), (154, 192), (170, -546), (182, -186), (238, 678), (242, 180), (286, -534), (325, -288), (338, -75), (374, 108), (425, 288), (429, 288), (442, -147), (455, 228), (561, -288), (578, 36), (595, -228)] := by
  change add (mul [(1, 72)] (minor tbl 0x6416410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5416410, [(1, 75)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 102), (12, -1107), (18, 828), (20, -633), (28, 1257), (30, -636), (44, 375), (50, 744), (52, -48), (66, -702), (68, -750), (70, -588), (78, 231), (98, -144), (102, 396), (110, 186), (117, -228), (130, 681), (153, 228), (154, 192), (170, -546), (182, -336), (238, 678), (242, 180), (286, -534), (325, -288), (374, 108), (425, 288), (429, 288), (442, -72), (455, 228), (561, -288), (578, 36), (595, -228)] := by
  change add (mul [(1, 75)] (minor tbl 0x5416410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x4316410, [(1, 162)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 264), (12, -1107), (18, 828), (20, -795), (28, 933), (30, -636), (44, 213), (50, 744), (52, -372), (66, -702), (68, -102), (70, -750), (78, 231), (98, -144), (102, 396), (110, 186), (117, -228), (130, 1005), (153, 228), (154, 516), (170, -708), (182, -336), (238, 678), (242, 180), (286, -696), (325, -288), (374, -54), (425, 288), (429, 288), (442, -72), (455, 228), (561, -288), (578, 36), (595, -228)] := by
  change add (mul [(1, 162)] (minor tbl 0x4316410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x4216410, [(1, 150)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 864), (12, -1257), (18, 828), (20, -945), (28, 633), (30, -636), (42, -150), (44, 213), (50, 744), (52, -672), (66, -702), (68, 48), (70, -450), (78, 531), (98, -144), (102, 246), (110, 186), (117, -228), (130, 855), (153, 228), (154, 516), (170, -858), (182, -336), (238, 678), (242, 180), (286, -696), (325, -288), (374, -54), (425, 288), (429, 288), (442, -72), (455, 228), (561, -288), (578, 36), (595, -228)] := by
  change add (mul [(1, 150)] (minor tbl 0x4216410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x5415410, [(1, -18)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 864), (12, -1257), (18, 828), (20, -945), (28, 633), (30, -636), (42, -150), (44, 213), (50, 744), (52, -780), (66, -702), (68, 48), (70, -450), (78, 531), (98, -144), (102, 246), (110, 186), (117, -228), (130, 855), (153, 228), (154, 516), (170, -858), (182, -336), (238, 678), (242, 180), (286, -696), (325, -288), (338, 36), (374, -54), (425, 288), (429, 288), (442, -72), (455, 228), (561, -288), (578, 36), (595, -228)] := by
  change add (mul [(1, -18)] (minor tbl 0x5415410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x6315410, [(1, -54)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 864), (12, -1311), (18, 828), (20, -945), (28, 525), (30, -636), (42, -42), (44, 375), (50, 744), (52, -780), (66, -702), (68, 48), (70, -504), (78, 477), (98, -144), (102, 192), (110, 240), (117, -228), (130, 855), (153, 228), (154, 516), (170, -858), (182, -336), (238, 678), (242, 72), (286, -642), (325, -288), (338, 36), (425, 288), (429, 288), (442, -72), (455, 228), (561, -288), (578, 36), (595, -228)] := by
  change add (mul [(1, -54)] (minor tbl 0x6315410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x5315410, [(1, 224)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 864), (12, -639), (18, 828), (20, -945), (28, 525), (30, -636), (42, -42), (44, -297), (50, 744), (52, -332), (66, -702), (68, 48), (70, -504), (78, 29), (98, -144), (102, 192), (110, 240), (117, -228), (130, 1079), (153, 228), (154, 516), (170, -858), (182, -336), (238, 678), (242, 72), (286, -642), (325, -288), (338, 36), (425, 288), (429, 288), (442, -72), (455, 228), (561, -288), (578, 36), (595, -228)] := by
  change add (mul [(1, 224)] (minor tbl 0x5315410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x4315410, [(1, 33)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 864), (12, -540), (18, 828), (20, -945), (28, 525), (30, -636), (42, -42), (44, -396), (50, 744), (52, -398), (66, -702), (68, 48), (70, -504), (78, 29), (98, -144), (102, 192), (110, 240), (117, -228), (130, 1046), (153, 228), (154, 516), (170, -858), (182, -336), (238, 678), (242, 72), (286, -576), (325, -288), (338, 36), (425, 288), (429, 288), (442, -72), (455, 228), (561, -288), (578, 36), (595, -228)] := by
  change add (mul [(1, 33)] (minor tbl 0x4315410)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x6215410, [(1, -222)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 864), (12, -540), (18, 828), (20, -723), (28, -141), (30, -636), (42, -264), (44, 48), (50, 744), (52, -398), (66, -480), (68, 48), (70, -504), (78, 29), (98, 300), (102, 192), (110, -204), (117, -228), (130, 1268), (153, 228), (154, 516), (170, -636), (182, -558), (238, 456), (242, 72), (286, -576), (325, -288), (338, 36), (425, 288), (429, 288), (442, -72), (455, 228), (561, -288), (578, 36), (595, -228)] := by
  change add (mul [(1, -222)] (minor tbl 0x6215410)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x5215410, [(1, -51)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 864), (12, -540), (18, 828), (20, -570), (28, -294), (30, -636), (42, -264), (44, 48), (50, 744), (52, -500), (66, -480), (68, 48), (70, -504), (78, -22), (98, 300), (102, 192), (110, -204), (117, -228), (130, 1268), (153, 228), (154, 516), (170, -636), (182, -456), (238, 456), (242, 72), (286, -576), (325, -288), (338, 36), (425, 288), (429, 288), (442, -72), (455, 228), (561, -288), (578, 36), (595, -228)] := by
  change add (mul [(1, -51)] (minor tbl 0x5215410)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4215410, [(1, -286)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 864), (12, -540), (18, 828), (20, 288), (28, -1152), (30, -636), (42, -264), (44, 48), (50, 744), (52, 72), (66, -480), (68, 48), (70, -504), (78, 264), (98, 300), (102, 192), (110, -204), (117, -228), (130, 696), (153, 228), (154, 516), (170, -636), (182, -456), (238, 456), (242, 72), (286, -576), (325, -288), (338, 36), (425, 288), (429, 288), (442, -72), (455, 228), (561, -288), (578, 36), (595, -228)] := by
  change add (mul [(1, -286)] (minor tbl 0x4215410)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x6316310, [(1, 18)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 864), (12, -540), (18, 828), (20, 252), (28, -1152), (30, -636), (42, -264), (44, 48), (50, 744), (52, 72), (66, -480), (68, 48), (70, -504), (78, 264), (98, 300), (102, 192), (110, -204), (117, -228), (130, 732), (153, 228), (154, 516), (170, -528), (182, -456), (238, 456), (242, 72), (286, -576), (325, -288), (425, 252), (429, 288), (455, 228), (561, -288), (595, -228)] := by
  change add (mul [(1, 18)] (minor tbl 0x6316310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x5216310, [(1, -228)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 636), (12, -84), (18, 600), (20, -204), (28, -1152), (30, -408), (42, -264), (44, -408), (50, 744), (52, 756), (66, -24), (68, 276), (70, -504), (78, -648), (98, 300), (102, 192), (110, 252), (130, 732), (154, 516), (165, -228), (170, -756), (182, -456), (238, 456), (242, 72), (255, 228), (286, -576), (325, -288), (425, 252), (429, 288), (455, 228), (561, -288), (595, -228)] := by
  change add (mul [(1, -228)] (minor tbl 0x5216310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4216310, [(1, 288)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 924), (12, -84), (18, 600), (20, 372), (28, -576), (30, -696), (42, -840), (44, -984), (50, 744), (52, -108), (66, 264), (68, -12), (70, -1080), (78, -72), (98, 300), (102, 192), (105, 288), (110, 252), (130, 732), (154, 516), (165, -228), (170, -468), (182, -456), (238, 456), (242, 72), (255, -60), (325, -288), (425, 252), (455, 228), (595, -228)] := by
  change add (mul [(1, 288)] (minor tbl 0x4216310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x3216310, [(1, 36)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 924), (12, -84), (18, 600), (20, 480), (28, -576), (30, -732), (42, -840), (44, -984), (50, 744), (52, -180), (66, 264), (68, 60), (70, -1080), (98, 300), (102, 120), (105, 288), (110, 252), (130, 696), (154, 516), (165, -228), (170, -576), (182, -456), (238, 456), (242, 72), (255, -60), (325, -288), (425, 288), (455, 228), (595, -228)] := by
  change add (mul [(1, 36)] (minor tbl 0x3216310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x6215310, [(1, 228)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 696), (12, 144), (18, 600), (20, 480), (28, -576), (30, -960), (42, -840), (44, -528), (50, 744), (52, -864), (66, -192), (68, 288), (70, -852), (98, 300), (102, 576), (105, 288), (110, -204), (130, 1152), (154, 516), (170, -576), (242, 72), (255, -288), (325, -288), (425, 288)] := by
  change add (mul [(1, 228)] (minor tbl 0x6215310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x5215310, [(1, 18)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 606), (12, 216), (18, 618), (20, 516), (28, -540), (30, -996), (42, -876), (44, -528), (50, 744), (52, -864), (66, -192), (68, 288), (70, -834), (98, 300), (102, 576), (105, 288), (110, -204), (130, 1152), (154, 516), (170, -576), (242, 72), (255, -288), (325, -288), (425, 288)] := by
  change add (mul [(1, 18)] (minor tbl 0x5215310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x4215310, [(1, 258)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, -684), (12, 732), (18, 618), (20, 1032), (28, -24), (30, -1512), (42, -876), (44, -12), (50, 744), (52, -348), (66, 66), (68, 288), (70, -576), (78, -516), (98, 300), (102, 576), (105, 288), (110, -204), (130, 636), (170, -576), (195, 258), (242, 72), (255, -288), (325, -288), (425, 288)] := by
  change add (mul [(1, 258)] (minor tbl 0x4215310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4314310, [(1, 36)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -756), (12, 732), (18, 618), (20, 1176), (28, -24), (30, -1512), (42, -876), (44, 132), (50, 672), (52, -348), (66, 66), (68, 288), (70, -576), (78, -516), (98, 300), (102, 576), (105, 288), (110, -132), (130, 636), (170, -576), (195, 258), (255, -288), (325, -288), (425, 288)] := by
  change add (mul [(1, 36)] (minor tbl 0x4314310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x6214310, [(1, -288)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -468), (12, 444), (18, 618), (20, 1176), (28, -600), (30, -1224), (42, -300), (44, 132), (50, 384), (52, 516), (66, 66), (78, -516), (98, 300), (110, -132), (130, -516), (195, 258)] := by
  change add (mul [(1, -288)] (minor tbl 0x6214310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x5214310, [(1, -258)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 822), (12, -588), (18, 360), (20, 144), (28, -600), (30, -192), (42, -300), (44, 132), (50, 126), (66, 66), (98, 300), (110, -132)] := by
  change add (mul [(1, -258)] (minor tbl 0x5214310)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x4214310, [(1, -66)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 1152), (12, -720), (18, 360), (20, -120), (28, -600), (30, -60), (42, -300), (50, 60), (98, 300)] := by
  change add (mul [(1, -66)] (minor tbl 0x4214310)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x5215210, [(1, 150)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 852), (12, -120), (18, 60), (20, -120), (30, -60), (50, 60)] := by
  change add (mul [(1, 150)] (minor tbl 0x5215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 30)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 792)] := by
  change add (mul [(1, 30)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x477181a140470000, scale := 792,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 792) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes650634

#print axioms Core4Spokes650634.all_checked
#print axioms Core4Spokes650634.no_realization

namespace Core4Spokes651364

private abbrev tbl := table 7 7 0x4d5985a140470000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3215210 = [(8, 2), (12, 3), (18, -6), (20, -2), (27, 1), (28, -2), (30, 2), (42, 2), (70, 2), (105, -1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x6216210 = [(12, -2), (78, 6), (102, 4), (117, -2), (338, -2), (663, 2), (867, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x6214310 = [(8, -1), (12, 1), (28, 2), (30, -1), (42, 1), (50, 1), (52, -3), (68, 1), (70, -2), (102, -1), (130, 4), (170, -2), (325, -1), (425, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x6215310 = [(8, -1), (12, 1), (28, 2), (30, -1), (42, 1), (44, 2), (52, -3), (66, -2), (68, -1), (70, 1), (98, -2), (102, 1), (110, -2), (130, 2), (165, 1), (182, 2), (255, -1), (455, -1), (595, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4216310 = [(8, -1), (12, 2), (20, 1), (52, -3), (66, -1), (68, 1), (78, 2), (102, -2), (170, -1), (286, 2), (429, -1), (561, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x5216310 = [(8, -1), (12, 2), (18, -1), (20, 1), (44, 2), (52, -3), (66, -2), (68, -1), (78, 4), (110, -2), (117, -1), (153, 1), (165, 1), (170, 1), (255, -1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4316310 = [(20, 1), (28, 2), (50, -1), (52, -2), (70, 1), (110, 1), (130, 2), (154, -2), (170, -3), (286, 2), (715, -1), (935, 1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_16 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_17 : minor tbl 0x6215410 = [(20, -1), (28, 1), (44, -2), (66, -1), (68, 2), (102, 1), (110, 2), (130, -1), (170, -1), (182, 1), (238, -1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x4216410 = [(8, 1), (12, 2), (20, -1), (52, -2), (68, -1), (78, 2), (102, -2), (130, -1), (170, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5216410 = [(8, 1), (12, 2), (20, -1), (44, -2), (52, -2), (66, -1), (68, 1), (78, 1), (102, -1), (110, 2), (130, -1), (170, -1), (338, 2), (507, -1), (663, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x6216410 = [(8, -1), (20, 1), (52, 1), (68, 2), (78, 2), (130, -2), (170, -2), (338, -2), (442, 3), (578, -1), (845, 1), (1105, -2), (1445, 1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x4316410 = [(8, 1), (20, -1), (28, 3), (44, -1), (52, -2), (68, -1), (130, 2), (170, -2), (286, -1), (374, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5316410 = [(8, 1), (20, -1), (28, 3), (44, -3), (52, -2), (68, 1), (110, -1), (130, 3), (170, -1), (182, -2), (242, 2), (286, -1), (338, 2), (374, -1), (845, -1), (1105, 1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x5416410 = [(44, -3), (52, 1), (68, 3), (338, 1), (442, -1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x6416410 = [(8, -2), (52, 2), (68, 4), (338, -2), (442, 4), (578, -2)] := by decide +kernel
private theorem minor_28 : minor tbl 0x5216510 = [(8, 1), (12, 2), (28, -1), (44, -2), (52, -2), (66, -1), (68, 1), (78, 2), (102, -1), (154, 2), (182, -1), (238, -1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x5316510 = [(8, 1), (12, -1), (20, -1), (28, 3), (44, -2), (52, -2), (66, 2), (68, 1), (78, -1), (102, -1), (110, -1), (130, 2), (170, -1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x6316510 = [(8, -1), (12, 1), (20, -1), (28, 1), (52, 1), (68, 2), (78, -2), (102, -2), (110, 1), (130, 1), (154, -2), (182, 1), (238, 1), (286, 2), (338, -2), (442, 1), (507, 1), (578, -1), (663, -2), (715, -1), (867, 1), (935, 1), (1105, 1), (1445, -1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x5416510 = [(44, -3), (52, -1), (68, 3), (286, 2), (338, -1), (442, -1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x6516510 = [(8, -2), (44, 2), (52, 2), (68, 2), (242, -2), (286, 2), (338, -2), (374, 2), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_33 : minor tbl 0x4314320 = [(8, 2), (20, -4), (44, 3), (50, 2), (66, -4), (110, 4), (242, -2), (275, -1), (363, 1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x5314320 = [(8, 2), (12, 3), (18, -2), (20, -2), (28, -2), (52, -2), (66, -4), (70, 2), (78, 2), (99, 1), (110, 2), (130, -1), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x5414320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, 2), (130, -4), (154, -1), (286, 2), (325, 1), (429, -1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x6414320 = [(12, -2), (20, 1), (28, 2), (30, 2), (42, -2), (44, -1), (50, -1), (70, 1), (102, 2), (170, -3), (374, 1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x6514320 = [(12, -3), (28, 3), (30, 2), (42, -2), (70, -1), (78, 1), (98, 1), (102, 3), (130, 1), (170, -2), (182, -2), (195, -1), (238, -1), (273, 1), (663, -1), (1105, 1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x5415320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, -4), (117, 1), (130, 2), (154, -1), (182, 2), (455, -1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x6415320 = [(12, -2), (20, 1), (28, 2), (30, 2), (42, -2), (44, -1), (50, -1), (66, 2), (70, 1), (78, 1), (110, -4), (130, 1), (170, 1), (182, -2), (195, -1), (242, 2), (273, 1), (275, 1), (363, -1), (374, -1), (425, -1), (561, 1), (663, -1), (1105, 1)] := by decide +kernel
private theorem minor_40 : minor tbl 0x6515320 = [(12, -3), (28, 3), (30, 2), (42, -2), (66, 4), (70, -1), (98, 1), (99, -1), (102, -1), (110, -2), (153, 1), (154, -2), (238, 1), (385, 1), (595, -1)] := by decide +kernel
private theorem minor_41 : minor tbl 0x3216320 = [(8, -1), (12, 3), (18, -2), (20, 1), (28, 2), (30, 1), (42, 1), (52, -3), (68, -1), (70, -2), (102, 1), (170, 1)] := by decide +kernel
private theorem minor_42 : minor tbl 0x5216320 = [(12, 1), (18, -5), (27, 1), (28, -1), (30, 2), (42, 2), (44, 2), (52, -2), (66, 1), (70, 1), (78, 2), (102, 1), (105, -1), (110, -2), (153, -1), (182, -1), (238, -1), (595, 1)] := by decide +kernel

private def tail_43 : List WeightedMinor := []
private theorem value_43 : sumTerms tbl tail_43 = [] := rfl
private def tail_42 : List WeightedMinor := (0x5216320, [(1, -88)]) :: tail_43
private theorem value_42 : sumTerms tbl tail_42 = [(12, -88), (18, 440), (27, -88), (28, 88), (30, -176), (42, -176), (44, -176), (52, 176), (66, -88), (70, -88), (78, -176), (102, -88), (105, 88), (110, 176), (153, 88), (182, 88), (238, 88), (595, -88)] := by
  change add (mul [(1, -88)] (minor tbl 0x5216320)) (sumTerms tbl tail_43) = _
  rw [minor_42, value_43] <;> decide +kernel
private def tail_41 : List WeightedMinor := (0x3216320, [(1, 132)]) :: tail_42
private theorem value_41 : sumTerms tbl tail_41 = [(8, -132), (12, 308), (18, 176), (20, 132), (27, -88), (28, 352), (30, -44), (42, -44), (44, -176), (52, -220), (66, -88), (68, -132), (70, -352), (78, -176), (102, 44), (105, 88), (110, 176), (153, 88), (170, 132), (182, 88), (238, 88), (595, -88)] := by
  change add (mul [(1, 132)] (minor tbl 0x3216320)) (sumTerms tbl tail_42) = _
  rw [minor_41, value_42] <;> decide +kernel
private def tail_40 : List WeightedMinor := (0x6515320, [(1, 19)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(8, -132), (12, 251), (18, 176), (20, 132), (27, -88), (28, 409), (30, -6), (42, -82), (44, -176), (52, -220), (66, -12), (68, -132), (70, -371), (78, -176), (98, 19), (99, -19), (102, 25), (105, 88), (110, 138), (153, 107), (154, -38), (170, 132), (182, 88), (238, 107), (385, 19), (595, -107)] := by
  change add (mul [(1, 19)] (minor tbl 0x6515320)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x6415320, [(1, -3)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(8, -132), (12, 257), (18, 176), (20, 129), (27, -88), (28, 403), (30, -12), (42, -76), (44, -173), (50, 3), (52, -220), (66, -18), (68, -132), (70, -374), (78, -179), (98, 19), (99, -19), (102, 25), (105, 88), (110, 150), (130, -3), (153, 107), (154, -38), (170, 129), (182, 94), (195, 3), (238, 107), (242, -6), (273, -3), (275, -3), (363, 3), (374, 3), (385, 19), (425, 3), (561, -3), (595, -107), (663, 3), (1105, -3)] := by
  change add (mul [(1, -3)] (minor tbl 0x6415320)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x5415320, [(1, -107)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, -132), (12, 43), (18, 390), (20, -85), (27, -88), (28, 617), (30, -119), (42, -76), (44, 41), (50, 217), (52, -220), (66, -232), (68, -132), (70, -588), (78, 249), (98, 19), (99, -19), (102, 25), (105, 88), (110, 150), (117, -107), (130, -217), (153, 107), (154, 69), (170, 129), (182, -120), (195, 3), (238, 107), (242, -6), (273, -3), (275, -3), (363, 3), (374, 3), (385, 19), (425, 3), (455, 107), (561, -3), (595, -107), (663, 3), (1105, -3)] := by
  change add (mul [(1, -107)] (minor tbl 0x5415320)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x6514320, [(1, 3)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, -132), (12, 34), (18, 390), (20, -85), (27, -88), (28, 626), (30, -113), (42, -82), (44, 41), (50, 217), (52, -220), (66, -232), (68, -132), (70, -591), (78, 252), (98, 22), (99, -19), (102, 34), (105, 88), (110, 150), (117, -107), (130, -214), (153, 107), (154, 69), (170, 123), (182, -126), (238, 104), (242, -6), (275, -3), (363, 3), (374, 3), (385, 19), (425, 3), (455, 107), (561, -3), (595, -107)] := by
  change add (mul [(1, 3)] (minor tbl 0x6514320)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x6414320, [(1, -171)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, -132), (12, 376), (18, 390), (20, -256), (27, -88), (28, 284), (30, -455), (42, 260), (44, 212), (50, 388), (52, -220), (66, -232), (68, -132), (70, -762), (78, 252), (98, 22), (99, -19), (102, -308), (105, 88), (110, 150), (117, -107), (130, -214), (153, 107), (154, 69), (170, 636), (182, -126), (238, 104), (242, -6), (275, -3), (363, 3), (374, -168), (385, 19), (425, 3), (455, 107), (561, -3), (595, -107)] := by
  change add (mul [(1, -171)] (minor tbl 0x6414320)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x5414320, [(1, -3)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, -132), (12, 370), (18, 396), (20, -262), (27, -88), (28, 290), (30, -458), (42, 260), (44, 218), (50, 394), (52, -220), (66, -238), (68, -132), (70, -768), (78, 246), (98, 22), (99, -19), (102, -308), (105, 88), (110, 150), (117, -107), (130, -202), (153, 107), (154, 72), (170, 636), (182, -126), (238, 104), (242, -6), (275, -3), (286, -6), (325, -3), (363, 3), (374, -168), (385, 19), (425, 3), (429, 3), (455, 107), (561, -3), (595, -107)] := by
  change add (mul [(1, -3)] (minor tbl 0x5414320)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x5314320, [(1, 19)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, -94), (12, 427), (18, 358), (20, -300), (27, -88), (28, 252), (30, -458), (42, 260), (44, 218), (50, 394), (52, -258), (66, -314), (68, -132), (70, -730), (78, 284), (98, 22), (102, -308), (105, 88), (110, 188), (117, -107), (130, -221), (153, 107), (154, 110), (170, 636), (182, -126), (238, 104), (242, -6), (275, -3), (286, -6), (325, -3), (363, 3), (374, -168), (425, 3), (429, 3), (455, 107), (561, -3), (595, -107)] := by
  change add (mul [(1, 19)] (minor tbl 0x5314320)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x4314320, [(1, -3)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, -100), (12, 427), (18, 358), (20, -288), (27, -88), (28, 252), (30, -458), (42, 260), (44, 209), (50, 388), (52, -258), (66, -302), (68, -132), (70, -730), (78, 284), (98, 22), (102, -308), (105, 88), (110, 176), (117, -107), (130, -221), (153, 107), (154, 110), (170, 636), (182, -126), (238, 104), (286, -6), (325, -3), (374, -168), (425, 3), (429, 3), (455, 107), (561, -3), (595, -107)] := by
  change add (mul [(1, -3)] (minor tbl 0x4314320)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x6516510, [(1, 12)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, -124), (12, 427), (18, 358), (20, -288), (27, -88), (28, 252), (30, -458), (42, 260), (44, 233), (50, 388), (52, -234), (66, -302), (68, -108), (70, -730), (78, 284), (98, 22), (102, -308), (105, 88), (110, 176), (117, -107), (130, -221), (153, 107), (154, 110), (170, 636), (182, -126), (238, 104), (242, -24), (286, 18), (325, -3), (338, -24), (374, -144), (425, 3), (429, 3), (442, 24), (455, 107), (561, -3), (578, -24), (595, -107)] := by
  change add (mul [(1, 12)] (minor tbl 0x6516510)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x5416510, [(1, -81)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -124), (12, 427), (18, 358), (20, -288), (27, -88), (28, 252), (30, -458), (42, 260), (44, 476), (50, 388), (52, -153), (66, -302), (68, -351), (70, -730), (78, 284), (98, 22), (102, -308), (105, 88), (110, 176), (117, -107), (130, -221), (153, 107), (154, 110), (170, 636), (182, -126), (238, 104), (242, -24), (286, -144), (325, -3), (338, 57), (374, -144), (425, 3), (429, 3), (442, 105), (455, 107), (561, -3), (578, -24), (595, -107)] := by
  change add (mul [(1, -81)] (minor tbl 0x5416510)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x6316510, [(1, -24)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, -100), (12, 403), (18, 358), (20, -264), (27, -88), (28, 228), (30, -458), (42, 260), (44, 476), (50, 388), (52, -177), (66, -302), (68, -399), (70, -730), (78, 332), (98, 22), (102, -260), (105, 88), (110, 152), (117, -107), (130, -245), (153, 107), (154, 158), (170, 636), (182, -150), (238, 80), (242, -24), (286, -192), (325, -3), (338, 105), (374, -144), (425, 3), (429, 3), (442, 81), (455, 107), (507, -24), (561, -3), (595, -107), (663, 48), (715, 24), (867, -24), (935, -24), (1105, -24), (1445, 24)] := by
  change add (mul [(1, -24)] (minor tbl 0x6316510)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x5316510, [(1, 124)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 24), (12, 279), (18, 358), (20, -388), (27, -88), (28, 600), (30, -458), (42, 260), (44, 228), (50, 388), (52, -425), (66, -54), (68, -275), (70, -730), (78, 208), (98, 22), (102, -384), (105, 88), (110, 28), (117, -107), (130, 3), (153, 107), (154, 158), (170, 512), (182, -150), (238, 80), (242, -24), (286, -192), (325, -3), (338, 105), (374, -144), (425, 3), (429, 3), (442, 81), (455, 107), (507, -24), (561, -3), (595, -107), (663, 48), (715, 24), (867, -24), (935, -24), (1105, -24), (1445, 24)] := by
  change add (mul [(1, 124)] (minor tbl 0x5316510)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x5216510, [(1, 152)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 176), (12, 583), (18, 358), (20, -388), (27, -88), (28, 448), (30, -458), (42, 260), (44, -76), (50, 388), (52, -729), (66, -206), (68, -123), (70, -730), (78, 512), (98, 22), (102, -536), (105, 88), (110, 28), (117, -107), (130, 3), (153, 107), (154, 462), (170, 512), (182, -302), (238, -72), (242, -24), (286, -192), (325, -3), (338, 105), (374, -144), (425, 3), (429, 3), (442, 81), (455, 107), (507, -24), (561, -3), (595, -107), (663, 48), (715, 24), (867, -24), (935, -24), (1105, -24), (1445, 24)] := by
  change add (mul [(1, 152)] (minor tbl 0x5216510)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x6416410, [(1, 12)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 152), (12, 583), (18, 358), (20, -388), (27, -88), (28, 448), (30, -458), (42, 260), (44, -76), (50, 388), (52, -705), (66, -206), (68, -75), (70, -730), (78, 512), (98, 22), (102, -536), (105, 88), (110, 28), (117, -107), (130, 3), (153, 107), (154, 462), (170, 512), (182, -302), (238, -72), (242, -24), (286, -192), (325, -3), (338, 81), (374, -144), (425, 3), (429, 3), (442, 129), (455, 107), (507, -24), (561, -3), (578, -24), (595, -107), (663, 48), (715, 24), (867, -24), (935, -24), (1105, -24), (1445, 24)] := by
  change add (mul [(1, 12)] (minor tbl 0x6416410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x5416410, [(1, 57)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 152), (12, 583), (18, 358), (20, -388), (27, -88), (28, 448), (30, -458), (42, 260), (44, -247), (50, 388), (52, -648), (66, -206), (68, 96), (70, -730), (78, 512), (98, 22), (102, -536), (105, 88), (110, 28), (117, -107), (130, 3), (153, 107), (154, 462), (170, 512), (182, -302), (238, -72), (242, -24), (286, -192), (325, -3), (338, 138), (374, -144), (425, 3), (429, 3), (442, 72), (455, 107), (507, -24), (561, -3), (578, -24), (595, -107), (663, 48), (715, 24), (867, -24), (935, -24), (1105, -24), (1445, 24)] := by
  change add (mul [(1, 57)] (minor tbl 0x5416410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5316410, [(1, -24)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 128), (12, 583), (18, 358), (20, -364), (27, -88), (28, 376), (30, -458), (42, 260), (44, -175), (50, 388), (52, -600), (66, -206), (68, 72), (70, -730), (78, 512), (98, 22), (102, -536), (105, 88), (110, 52), (117, -107), (130, -69), (153, 107), (154, 462), (170, 536), (182, -254), (238, -72), (242, -72), (286, -168), (325, -3), (338, 90), (374, -120), (425, 3), (429, 3), (442, 72), (455, 107), (507, -24), (561, -3), (578, -24), (595, -107), (663, 48), (715, 24), (845, 24), (867, -24), (935, -24), (1105, -48), (1445, 24)] := by
  change add (mul [(1, -24)] (minor tbl 0x5316410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x4316410, [(1, 120)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 248), (12, 583), (18, 358), (20, -484), (27, -88), (28, 736), (30, -458), (42, 260), (44, -295), (50, 388), (52, -840), (66, -206), (68, -48), (70, -730), (78, 512), (98, 22), (102, -536), (105, 88), (110, 52), (117, -107), (130, 171), (153, 107), (154, 462), (170, 296), (182, -254), (238, -72), (242, -72), (286, -288), (325, -3), (338, 90), (425, 3), (429, 3), (442, 72), (455, 107), (507, -24), (561, -3), (578, -24), (595, -107), (663, 48), (715, 24), (845, 24), (867, -24), (935, -24), (1105, -48), (1445, 24)] := by
  change add (mul [(1, 120)] (minor tbl 0x4316410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x6216410, [(1, -24)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 272), (12, 583), (18, 358), (20, -508), (27, -88), (28, 736), (30, -458), (42, 260), (44, -295), (50, 388), (52, -864), (66, -206), (68, -96), (70, -730), (78, 464), (98, 22), (102, -536), (105, 88), (110, 52), (117, -107), (130, 219), (153, 107), (154, 462), (170, 344), (182, -254), (238, -72), (242, -72), (286, -288), (325, -3), (338, 138), (425, 3), (429, 3), (455, 107), (507, -24), (561, -3), (595, -107), (663, 48), (715, 24), (867, -24), (935, -24)] := by
  change add (mul [(1, -24)] (minor tbl 0x6216410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5216410, [(1, -24)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 248), (12, 535), (18, 358), (20, -484), (27, -88), (28, 736), (30, -458), (42, 260), (44, -247), (50, 388), (52, -816), (66, -182), (68, -120), (70, -730), (78, 440), (98, 22), (102, -512), (105, 88), (110, 4), (117, -107), (130, 243), (153, 107), (154, 462), (170, 368), (182, -254), (238, -72), (242, -72), (286, -288), (325, -3), (338, 90), (425, 3), (429, 3), (455, 107), (561, -3), (595, -107), (663, 24), (715, 24), (867, -24), (935, -24)] := by
  change add (mul [(1, -24)] (minor tbl 0x5216410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x4216410, [(1, -264)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, -16), (12, 7), (18, 358), (20, -220), (27, -88), (28, 736), (30, -458), (42, 260), (44, -247), (50, 388), (52, -288), (66, -182), (68, 144), (70, -730), (78, -88), (98, 22), (102, 16), (105, 88), (110, 4), (117, -107), (130, 507), (153, 107), (154, 462), (170, 104), (182, -254), (238, -72), (242, -72), (286, -288), (325, -3), (338, 90), (425, 3), (429, 3), (455, 107), (561, -3), (595, -107), (663, 24), (715, 24), (867, -24), (935, -24)] := by
  change add (mul [(1, -264)] (minor tbl 0x4216410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x5415410, [(1, 57)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, -16), (12, 7), (18, 358), (20, -220), (27, -88), (28, 736), (30, -458), (42, 260), (44, -247), (50, 388), (52, 54), (66, -182), (68, 144), (70, -730), (78, -88), (98, 22), (102, 16), (105, 88), (110, 4), (117, -107), (130, 507), (153, 107), (154, 462), (170, 104), (182, -254), (238, -72), (242, -72), (286, -288), (325, -3), (338, -24), (425, 3), (429, 3), (455, 107), (561, -3), (595, -107), (663, 24), (715, 24), (867, -24), (935, -24)] := by
  change add (mul [(1, 57)] (minor tbl 0x5415410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x5315410, [(1, -124)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, -16), (12, -365), (18, 358), (20, -220), (27, -88), (28, 736), (30, -458), (42, 260), (44, 125), (50, 388), (52, -194), (66, -182), (68, 144), (70, -730), (78, 160), (98, 22), (102, 16), (105, 88), (110, 4), (117, -107), (130, 383), (153, 107), (154, 462), (170, 104), (182, -254), (238, -72), (242, -72), (286, -288), (325, -3), (338, -24), (425, 3), (429, 3), (455, 107), (561, -3), (595, -107), (663, 24), (715, 24), (867, -24), (935, -24)] := by
  change add (mul [(1, -124)] (minor tbl 0x5315410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x4315410, [(1, 117)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, -16), (12, -14), (18, 358), (20, -220), (27, -88), (28, 736), (30, -458), (42, 260), (44, -226), (50, 388), (52, -428), (66, -182), (68, 144), (70, -730), (78, 160), (98, 22), (102, 16), (105, 88), (110, 4), (117, -107), (130, 266), (153, 107), (154, 462), (170, 104), (182, -254), (238, -72), (242, -72), (286, -54), (325, -3), (338, -24), (425, 3), (429, 3), (455, 107), (561, -3), (595, -107), (663, 24), (715, 24), (867, -24), (935, -24)] := by
  change add (mul [(1, 117)] (minor tbl 0x4315410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x6215410, [(1, -72)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, -16), (12, -14), (18, 358), (20, -148), (27, -88), (28, 664), (30, -458), (42, 260), (44, -82), (50, 388), (52, -428), (66, -110), (70, -730), (78, 160), (98, 22), (102, -56), (105, 88), (110, -140), (117, -107), (130, 338), (153, 107), (154, 462), (170, 176), (182, -326), (242, -72), (286, -54), (325, -3), (338, -24), (425, 3), (429, 3), (455, 107), (561, -3), (595, -107), (663, 24), (715, 24), (867, -24), (935, -24)] := by
  change add (mul [(1, -72)] (minor tbl 0x6215410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x5215410, [(1, -56)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, -16), (12, -14), (18, 358), (20, 20), (27, -88), (28, 496), (30, -458), (42, 260), (44, -82), (50, 388), (52, -540), (66, -110), (70, -730), (78, 104), (98, 22), (102, -56), (105, 88), (110, -140), (117, -107), (130, 338), (153, 107), (154, 462), (170, 176), (182, -214), (242, -72), (286, -54), (325, -3), (338, -24), (425, 3), (429, 3), (455, 107), (561, -3), (595, -107), (663, 24), (715, 24), (867, -24), (935, -24)] := by
  change add (mul [(1, -56)] (minor tbl 0x5215410)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x4215410, [(1, -294)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, -16), (12, -14), (18, 358), (20, 902), (27, -88), (28, -386), (30, -458), (42, 260), (44, -82), (50, 388), (52, 48), (66, -110), (70, -730), (78, 398), (98, 22), (102, -56), (105, 88), (110, -140), (117, -107), (130, -250), (153, 107), (154, 462), (170, 176), (182, -214), (242, -72), (286, -54), (325, -3), (338, -24), (425, 3), (429, 3), (455, 107), (561, -3), (595, -107), (663, 24), (715, 24), (867, -24), (935, -24)] := by
  change add (mul [(1, -294)] (minor tbl 0x4215410)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4316310, [(1, 24)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -16), (12, -14), (18, 358), (20, 926), (27, -88), (28, -338), (30, -458), (42, 260), (44, -82), (50, 364), (66, -110), (70, -706), (78, 398), (98, 22), (102, -56), (105, 88), (110, -116), (117, -107), (130, -202), (153, 107), (154, 414), (170, 104), (182, -214), (242, -72), (286, -6), (325, -3), (338, -24), (425, 3), (429, 3), (455, 107), (561, -3), (595, -107), (663, 24), (867, -24)] := by
  change add (mul [(1, 24)] (minor tbl 0x4316310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x5216310, [(1, -107)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 91), (12, -228), (18, 465), (20, 819), (27, -88), (28, -338), (30, -458), (42, 260), (44, -296), (50, 364), (52, 321), (66, 104), (68, 107), (70, -706), (78, -30), (98, 22), (102, -56), (105, 88), (110, 98), (130, -202), (154, 414), (165, -107), (170, -3), (182, -214), (242, -72), (255, 107), (286, -6), (325, -3), (338, -24), (425, 3), (429, 3), (455, 107), (561, -3), (595, -107), (663, 24), (867, -24)] := by
  change add (mul [(1, -107)] (minor tbl 0x5216310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4216310, [(1, 3)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 88), (12, -222), (18, 465), (20, 822), (27, -88), (28, -338), (30, -458), (42, 260), (44, -296), (50, 364), (52, 312), (66, 101), (68, 110), (70, -706), (78, -24), (98, 22), (102, -62), (105, 88), (110, 98), (130, -202), (154, 414), (165, -107), (170, -6), (182, -214), (242, -72), (255, 107), (325, -3), (338, -24), (425, 3), (455, 107), (595, -107), (663, 24), (867, -24)] := by
  change add (mul [(1, 3)] (minor tbl 0x4216310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x6215310, [(1, 107)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, -19), (12, -115), (18, 465), (20, 822), (27, -88), (28, -124), (30, -565), (42, 367), (44, -82), (50, 364), (52, -9), (66, -113), (68, 3), (70, -599), (78, -24), (98, -192), (102, 45), (105, 88), (110, -116), (130, 12), (154, 414), (170, -6), (242, -72), (325, -3), (338, -24), (425, 3), (663, 24), (867, -24)] := by
  change add (mul [(1, 107)] (minor tbl 0x6215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x5215310, [(1, 162)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, -829), (12, 533), (18, 627), (20, 1146), (27, -88), (28, 200), (30, -889), (42, 43), (44, -82), (50, 364), (52, -9), (66, -113), (68, 3), (70, -437), (78, -24), (98, -192), (102, 45), (105, 88), (110, -116), (130, 12), (154, 414), (170, -6), (242, -72), (325, -3), (338, -24), (425, 3), (663, 24), (867, -24)] := by
  change add (mul [(1, 162)] (minor tbl 0x5215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4215310, [(1, 207)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, -1864), (12, 947), (18, 627), (20, 1560), (27, -88), (28, 614), (30, -1303), (42, 43), (44, 332), (50, 364), (52, 405), (66, 94), (68, 3), (70, -230), (78, -438), (98, -192), (102, 45), (105, 88), (110, -116), (130, -402), (170, -6), (195, 207), (242, -72), (325, -3), (338, -24), (425, 3), (663, 24), (867, -24)] := by
  change add (mul [(1, 207)] (minor tbl 0x4215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4314310, [(1, -36)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, -1792), (12, 947), (18, 627), (20, 1416), (27, -88), (28, 614), (30, -1303), (42, 43), (44, 188), (50, 436), (52, 405), (66, 94), (68, 3), (70, -230), (78, -438), (98, -192), (102, 45), (105, 88), (110, -188), (130, -402), (170, -6), (195, 207), (325, -3), (338, -24), (425, 3), (663, 24), (867, -24)] := by
  change add (mul [(1, -36)] (minor tbl 0x4314310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x6214310, [(1, -3)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, -1789), (12, 944), (18, 627), (20, 1416), (27, -88), (28, 608), (30, -1300), (42, 40), (44, 188), (50, 433), (52, 414), (66, 94), (70, -224), (78, -438), (98, -192), (102, 48), (105, 88), (110, -188), (130, -414), (195, 207), (338, -24), (663, 24), (867, -24)] := by
  change add (mul [(1, -3)] (minor tbl 0x6214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x5214310, [(1, -207)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, -754), (12, 116), (18, 420), (20, 588), (27, -88), (28, 608), (30, -472), (42, 40), (44, 188), (50, 226), (66, 94), (70, -224), (78, -24), (98, -192), (102, 48), (105, 88), (110, -188), (338, -24), (663, 24), (867, -24)] := by
  change add (mul [(1, -207)] (minor tbl 0x5214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4214310, [(1, -94)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -284), (12, -72), (18, 420), (20, 212), (27, -88), (28, 608), (30, -284), (42, 40), (50, 132), (70, -224), (78, -24), (98, -192), (102, 48), (105, 88), (338, -24), (663, 24), (867, -24)] := by
  change add (mul [(1, -94)] (minor tbl 0x4214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x6216210, [(1, -12)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -284), (12, -48), (18, 420), (20, 212), (27, -88), (28, 608), (30, -284), (42, 40), (50, 132), (70, -224), (78, -96), (98, -192), (105, 88), (117, 24)] := by
  change add (mul [(1, -12)] (minor tbl 0x6216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x5215210, [(1, -96)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, -92), (12, -432), (18, 612), (20, 212), (27, -88), (28, 224), (30, -284), (42, -152), (50, 132), (70, -224), (78, -96), (105, 88), (117, 24)] := by
  change add (mul [(1, -96)] (minor tbl 0x5215210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x4215210, [(1, -24)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -44), (12, -528), (18, 660), (20, 164), (27, -88), (28, 176), (30, -308), (42, -176), (50, 132), (70, -176), (105, 88)] := by
  change add (mul [(1, -24)] (minor tbl 0x4215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3215210, [(1, 88)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 132), (12, -264), (18, 132), (20, -12), (30, -132), (50, 132)] := by
  change add (mul [(1, 88)] (minor tbl 0x3215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 66)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(20, 252)] := by
  change add (mul [(1, 66)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x4d5985a140470000, scale := 252,
    factors := [(0, 0), (0, 0), (2, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 252) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes651364

#print axioms Core4Spokes651364.all_checked
#print axioms Core4Spokes651364.no_realization

namespace Core4Spokes651634

private abbrev tbl := table 7 7 0x477185a140470000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(8, 2), (12, 3), (18, -2), (20, -4), (30, 4), (50, 2), (66, -4), (75, -1), (99, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x3216210 = [(12, -1), (18, 1), (30, 3), (45, -1), (52, 2), (78, 1), (102, -3), (130, -2), (255, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x5216210 = [(12, 3), (42, -1), (52, -2), (66, -4), (78, 2), (99, 1), (102, 1), (153, -1), (182, 2), (273, -1), (357, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x6216210 = [(12, -2), (78, 6), (102, 4), (117, -2), (338, -2), (663, 2), (867, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_8 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x6214310 = [(8, -1), (12, 1), (28, 2), (30, -1), (42, -2), (50, 1), (52, -3), (68, 1), (70, -2), (102, 2), (105, 1), (130, 4), (170, -2), (255, -1), (325, -1), (425, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_11 : minor tbl 0x3215310 = [(8, -2), (12, 4), (18, -2), (20, -3), (30, -4), (45, 1), (50, 2), (70, 4), (175, -1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x6215310 = [(8, -1), (12, 1), (30, -1), (44, 2), (52, -3), (66, -2), (68, 1), (70, 1), (102, 2), (110, -2), (130, 2), (165, 1), (182, 2), (238, -2), (255, -1), (455, -1), (595, 1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x3216310 = [(20, -1), (30, 3), (50, 1), (52, -2), (68, 2), (75, -1), (78, 2), (102, -2), (130, -1), (170, -3), (425, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x4216310 = [(8, -1), (12, 2), (20, 1), (28, 2), (42, -2), (52, -3), (66, -1), (68, -1), (70, -2), (78, 2), (105, 1), (170, 1), (255, -1), (286, 2), (429, -1), (561, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x5216310 = [(8, -1), (12, 2), (18, -1), (20, 1), (44, 2), (52, -3), (66, -2), (68, -1), (78, 4), (110, -2), (117, -1), (153, 1), (165, 1), (170, 1), (255, -1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x6216310 = [(8, 1), (12, -1), (20, -1), (30, 1), (52, -2), (68, -2), (78, 3), (102, 1), (130, 1), (170, 2), (195, -1), (255, -1), (338, -1), (578, 1), (1105, 1), (1445, -1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x4316310 = [(20, 1), (50, -1), (52, -2), (68, 2), (70, -4), (110, 1), (130, 2), (170, 2), (175, 1), (286, 2), (374, -2), (425, -1), (715, -1), (935, 1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x6316310 = [(20, -2), (130, 2), (170, 6), (338, -2), (425, -2), (442, 4), (578, -2)] := by decide +kernel
private theorem minor_22 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_23 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x6215410 = [(20, -1), (28, 3), (42, 1), (44, -2), (66, -1), (98, -2), (110, 2), (130, -1), (170, -1), (182, 1), (238, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_26 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x6315410 = [(12, 1), (28, 2), (42, -2), (44, -3), (70, 1), (78, 1), (102, 1), (110, -1), (242, 2), (286, -1), (374, -1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_29 : minor tbl 0x4216410 = [(8, 1), (12, 2), (20, -1), (28, -2), (42, -1), (52, -2), (68, 1), (70, 2), (78, 2), (102, -1), (130, -1), (170, -1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5216410 = [(8, 1), (12, 2), (20, -1), (44, -2), (52, -2), (66, -1), (68, 1), (78, 1), (102, -1), (110, 2), (130, -1), (170, -1), (338, 2), (507, -1), (663, 1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x6216410 = [(8, -1), (20, 1), (42, -1), (52, 1), (68, 2), (78, 2), (102, 1), (130, -2), (170, -2), (182, 2), (273, -1), (338, -2), (357, 1), (442, 1), (578, -1), (663, 1), (845, 1), (867, -1), (1105, -2), (1445, 1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x4316410 = [(8, 1), (20, -1), (28, -2), (44, -1), (52, -2), (68, 4), (70, -1), (130, 2), (154, 2), (170, -1), (286, -1), (374, -1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x5316410 = [(8, 1), (20, -1), (44, -3), (52, -2), (68, 4), (110, -1), (130, 3), (170, -1), (242, 2), (286, -1), (338, 2), (374, -1), (442, -2), (845, -1), (1105, 1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x5416410 = [(28, 3), (44, -3), (52, 1), (182, -2), (338, 1), (442, 1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x6416410 = [(8, -2), (28, 2), (52, 2), (68, 2), (98, -2), (182, 2), (238, 2), (338, -2), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_36 : minor tbl 0x5216510 = [(8, 1), (12, 2), (28, -1), (44, -2), (52, -2), (66, -1), (68, 1), (78, 2), (102, -1), (154, 2), (182, -1), (238, -1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x5316510 = [(8, 1), (12, -1), (20, -1), (44, -2), (52, -2), (66, 2), (68, 4), (78, -1), (102, -1), (110, -1), (130, 2), (170, -1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x6316510 = [(8, -1), (12, 1), (20, -1), (52, 1), (68, 3), (78, -2), (102, -2), (110, 1), (130, 1), (286, 2), (338, -2), (374, -2), (442, 2), (507, 1), (663, -2), (715, -1), (867, 1), (935, 1), (1105, 1), (1445, -1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x5416510 = [(28, 3), (44, -3), (52, -1), (286, 2), (338, -1), (442, -1)] := by decide +kernel
private theorem minor_40 : minor tbl 0x6516510 = [(8, -2), (44, 2), (52, 2), (68, 2), (242, -2), (286, 2), (338, -2), (374, 2), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_41 : minor tbl 0x4314320 = [(8, 2), (20, -4), (44, 3), (50, 2), (66, -4), (110, 4), (242, -2), (275, -1), (363, 1)] := by decide +kernel
private theorem minor_42 : minor tbl 0x5314320 = [(8, 2), (12, 3), (18, -2), (20, -2), (28, -2), (52, -2), (66, -4), (70, 2), (78, 2), (99, 1), (110, 2), (130, -1), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_43 : minor tbl 0x5414320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, 2), (130, -4), (154, -1), (286, 2), (325, 1), (429, -1)] := by decide +kernel
private theorem minor_44 : minor tbl 0x6414320 = [(12, -2), (20, 1), (30, 2), (42, 2), (44, -1), (50, -1), (68, 2), (70, -4), (102, -2), (154, 2), (170, 2), (175, 1), (231, -1), (374, -1), (425, -1), (561, 1)] := by decide +kernel
private theorem minor_45 : minor tbl 0x6514320 = [(12, -3), (28, 1), (30, 2), (42, 4), (63, -1), (68, 2), (70, -3), (78, 1), (98, -2), (102, -3), (130, 1), (153, 1), (195, -1), (238, 2), (245, 1), (442, -2), (595, -1), (1105, 1)] := by decide +kernel
private theorem minor_46 : minor tbl 0x4215320 = [(8, -2), (12, 2), (20, -3), (42, -2), (44, 2), (50, 2), (52, 2), (66, -2), (70, 4), (78, 1), (130, -2), (154, -2), (175, -1), (231, 1)] := by decide +kernel
private theorem minor_47 : minor tbl 0x5215320 = [(8, -2), (12, 4), (18, -2), (28, -3), (42, -4), (63, 1), (70, 4), (98, 2), (245, -1)] := by decide +kernel
private theorem minor_48 : minor tbl 0x6215320 = [(8, -1), (12, -2), (30, 2), (42, 1), (44, 2), (66, 1), (68, 1), (70, 1), (102, -1), (105, -1), (110, -2), (238, -2), (595, 1)] := by decide +kernel
private theorem minor_49 : minor tbl 0x5415320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, -4), (117, 1), (130, 2), (154, -1), (182, 2), (455, -1)] := by decide +kernel
private theorem minor_50 : minor tbl 0x6415320 = [(12, -2), (20, 1), (30, 2), (44, -1), (50, -1), (66, 2), (68, 2), (78, 1), (102, -2), (110, -4), (130, 1), (170, 2), (195, -1), (242, 2), (275, 1), (363, -1), (374, -1), (425, -1), (442, -2), (561, 1), (1105, 1)] := by decide +kernel
private theorem minor_51 : minor tbl 0x6515320 = [(12, -3), (28, 1), (30, 2), (66, 4), (68, 2), (70, -1), (99, -1), (102, -3), (110, -2), (153, 1), (154, -2), (238, 2), (385, 1), (595, -1)] := by decide +kernel
private theorem minor_52 : minor tbl 0x4325320 = [(8, -2), (12, 2), (20, 2), (28, 2), (30, 1), (44, 2), (52, -3), (66, -2), (70, -2), (154, 1)] := by decide +kernel
private theorem minor_53 : minor tbl 0x3216320 = [(8, -1), (12, 3), (18, -2), (20, 1), (30, 1), (52, -3), (68, 1), (102, 2), (170, -1)] := by decide +kernel

private def tail_54 : List WeightedMinor := []
private theorem value_54 : sumTerms tbl tail_54 = [] := rfl
private def tail_53 : List WeightedMinor := (0x3216320, [(1, -100)]) :: tail_54
private theorem value_53 : sumTerms tbl tail_53 = [(8, 100), (12, -300), (18, 200), (20, -100), (30, -100), (52, 300), (68, -100), (102, -200), (170, 100)] := by
  change add (mul [(1, -100)] (minor tbl 0x3216320)) (sumTerms tbl tail_54) = _
  rw [minor_53, value_54] <;> decide +kernel
private def tail_52 : List WeightedMinor := (0x4325320, [(1, 404)]) :: tail_53
private theorem value_52 : sumTerms tbl tail_52 = [(8, -708), (12, 508), (18, 200), (20, 708), (28, 808), (30, 304), (44, 808), (52, -912), (66, -808), (68, -100), (70, -808), (102, -200), (154, 404), (170, 100)] := by
  change add (mul [(1, 404)] (minor tbl 0x4325320)) (sumTerms tbl tail_53) = _
  rw [minor_52, value_53] <;> decide +kernel
private def tail_51 : List WeightedMinor := (0x6515320, [(1, -240)]) :: tail_52
private theorem value_51 : sumTerms tbl tail_51 = [(8, -708), (12, 1228), (18, 200), (20, 708), (28, 568), (30, -176), (44, 808), (52, -912), (66, -1768), (68, -580), (70, -568), (99, 240), (102, 520), (110, 480), (153, -240), (154, 884), (170, 100), (238, -480), (385, -240), (595, 240)] := by
  change add (mul [(1, -240)] (minor tbl 0x6515320)) (sumTerms tbl tail_52) = _
  rw [minor_51, value_52] <;> decide +kernel
private def tail_50 : List WeightedMinor := (0x6415320, [(1, 24)]) :: tail_51
private theorem value_50 : sumTerms tbl tail_50 = [(8, -708), (12, 1180), (18, 200), (20, 732), (28, 568), (30, -128), (44, 784), (50, -24), (52, -912), (66, -1720), (68, -532), (70, -568), (78, 24), (99, 240), (102, 472), (110, 384), (130, 24), (153, -240), (154, 884), (170, 148), (195, -24), (238, -480), (242, 48), (275, 24), (363, -24), (374, -24), (385, -240), (425, -24), (442, -48), (561, 24), (595, 240), (1105, 24)] := by
  change add (mul [(1, 24)] (minor tbl 0x6415320)) (sumTerms tbl tail_51) = _
  rw [minor_50, value_51] <;> decide +kernel
private def tail_49 : List WeightedMinor := (0x5415320, [(1, 186)]) :: tail_50
private theorem value_49 : sumTerms tbl tail_49 = [(8, -708), (12, 1552), (18, -172), (20, 1104), (28, 196), (30, 58), (44, 412), (50, -396), (52, -912), (66, -1348), (68, -532), (70, -196), (78, -720), (99, 240), (102, 472), (110, 384), (117, 186), (130, 396), (153, -240), (154, 698), (170, 148), (182, 372), (195, -24), (238, -480), (242, 48), (275, 24), (363, -24), (374, -24), (385, -240), (425, -24), (442, -48), (455, -186), (561, 24), (595, 240), (1105, 24)] := by
  change add (mul [(1, 186)] (minor tbl 0x5415320)) (sumTerms tbl tail_50) = _
  rw [minor_49, value_50] <;> decide +kernel
private def tail_48 : List WeightedMinor := (0x6215320, [(1, -78)]) :: tail_49
private theorem value_48 : sumTerms tbl tail_48 = [(8, -630), (12, 1708), (18, -172), (20, 1104), (28, 196), (30, -98), (42, -78), (44, 256), (50, -396), (52, -912), (66, -1426), (68, -610), (70, -274), (78, -720), (99, 240), (102, 550), (105, 78), (110, 540), (117, 186), (130, 396), (153, -240), (154, 698), (170, 148), (182, 372), (195, -24), (238, -324), (242, 48), (275, 24), (363, -24), (374, -24), (385, -240), (425, -24), (442, -48), (455, -186), (561, 24), (595, 162), (1105, 24)] := by
  change add (mul [(1, -78)] (minor tbl 0x6215320)) (sumTerms tbl tail_49) = _
  rw [minor_48, value_49] <;> decide +kernel
private def tail_47 : List WeightedMinor := (0x5215320, [(1, -24)]) :: tail_48
private theorem value_47 : sumTerms tbl tail_47 = [(8, -582), (12, 1612), (18, -124), (20, 1104), (28, 268), (30, -98), (42, 18), (44, 256), (50, -396), (52, -912), (63, -24), (66, -1426), (68, -610), (70, -370), (78, -720), (98, -48), (99, 240), (102, 550), (105, 78), (110, 540), (117, 186), (130, 396), (153, -240), (154, 698), (170, 148), (182, 372), (195, -24), (238, -324), (242, 48), (245, 24), (275, 24), (363, -24), (374, -24), (385, -240), (425, -24), (442, -48), (455, -186), (561, 24), (595, 162), (1105, 24)] := by
  change add (mul [(1, -24)] (minor tbl 0x5215320)) (sumTerms tbl tail_48) = _
  rw [minor_47, value_48] <;> decide +kernel
private def tail_46 : List WeightedMinor := (0x4215320, [(1, 180)]) :: tail_47
private theorem value_46 : sumTerms tbl tail_46 = [(8, -942), (12, 1972), (18, -124), (20, 564), (28, 268), (30, -98), (42, -342), (44, 616), (50, -36), (52, -552), (63, -24), (66, -1786), (68, -610), (70, 350), (78, -540), (98, -48), (99, 240), (102, 550), (105, 78), (110, 540), (117, 186), (130, 36), (153, -240), (154, 338), (170, 148), (175, -180), (182, 372), (195, -24), (231, 180), (238, -324), (242, 48), (245, 24), (275, 24), (363, -24), (374, -24), (385, -240), (425, -24), (442, -48), (455, -186), (561, 24), (595, 162), (1105, 24)] := by
  change add (mul [(1, 180)] (minor tbl 0x4215320)) (sumTerms tbl tail_47) = _
  rw [minor_46, value_47] <;> decide +kernel
private def tail_45 : List WeightedMinor := (0x6514320, [(1, -24)]) :: tail_46
private theorem value_45 : sumTerms tbl tail_45 = [(8, -942), (12, 2044), (18, -124), (20, 564), (28, 244), (30, -146), (42, -438), (44, 616), (50, -36), (52, -552), (66, -1786), (68, -658), (70, 422), (78, -564), (99, 240), (102, 622), (105, 78), (110, 540), (117, 186), (130, 12), (153, -264), (154, 338), (170, 148), (175, -180), (182, 372), (231, 180), (238, -372), (242, 48), (275, 24), (363, -24), (374, -24), (385, -240), (425, -24), (455, -186), (561, 24), (595, 186)] := by
  change add (mul [(1, -24)] (minor tbl 0x6514320)) (sumTerms tbl tail_46) = _
  rw [minor_45, value_46] <;> decide +kernel
private def tail_44 : List WeightedMinor := (0x6414320, [(1, 180)]) :: tail_45
private theorem value_44 : sumTerms tbl tail_44 = [(8, -942), (12, 1684), (18, -124), (20, 744), (28, 244), (30, 214), (42, -78), (44, 436), (50, -216), (52, -552), (66, -1786), (68, -298), (70, -298), (78, -564), (99, 240), (102, 262), (105, 78), (110, 540), (117, 186), (130, 12), (153, -264), (154, 698), (170, 508), (182, 372), (238, -372), (242, 48), (275, 24), (363, -24), (374, -204), (385, -240), (425, -204), (455, -186), (561, 204), (595, 186)] := by
  change add (mul [(1, 180)] (minor tbl 0x6414320)) (sumTerms tbl tail_45) = _
  rw [minor_44, value_45] <;> decide +kernel
private def tail_43 : List WeightedMinor := (0x5414320, [(1, 204)]) :: tail_44
private theorem value_43 : sumTerms tbl tail_43 = [(8, -942), (12, 2092), (18, -532), (20, 1152), (28, -164), (30, 418), (42, -78), (44, 28), (50, -624), (52, -552), (66, -1378), (68, -298), (70, 110), (78, -156), (99, 240), (102, 262), (105, 78), (110, 540), (117, 186), (130, -804), (153, -264), (154, 494), (170, 508), (182, 372), (238, -372), (242, 48), (275, 24), (286, 408), (325, 204), (363, -24), (374, -204), (385, -240), (425, -204), (429, -204), (455, -186), (561, 204), (595, 186)] := by
  change add (mul [(1, 204)] (minor tbl 0x5414320)) (sumTerms tbl tail_44) = _
  rw [minor_43, value_44] <;> decide +kernel
private def tail_42 : List WeightedMinor := (0x5314320, [(1, -240)]) :: tail_43
private theorem value_42 : sumTerms tbl tail_42 = [(8, -1422), (12, 1372), (18, -52), (20, 1632), (28, 316), (30, 418), (42, -78), (44, 28), (50, -624), (52, -72), (66, -418), (68, -298), (70, -370), (78, -636), (102, 262), (105, 78), (110, 60), (117, 186), (130, -564), (153, -264), (154, 14), (170, 508), (182, 372), (238, -372), (242, 48), (275, 24), (286, 408), (325, 204), (363, -24), (374, -204), (425, -204), (429, -204), (455, -186), (561, 204), (595, 186)] := by
  change add (mul [(1, -240)] (minor tbl 0x5314320)) (sumTerms tbl tail_43) = _
  rw [minor_42, value_43] <;> decide +kernel
private def tail_41 : List WeightedMinor := (0x4314320, [(1, 24)]) :: tail_42
private theorem value_41 : sumTerms tbl tail_41 = [(8, -1374), (12, 1372), (18, -52), (20, 1536), (28, 316), (30, 418), (42, -78), (44, 100), (50, -576), (52, -72), (66, -514), (68, -298), (70, -370), (78, -636), (102, 262), (105, 78), (110, 156), (117, 186), (130, -564), (153, -264), (154, 14), (170, 508), (182, 372), (238, -372), (286, 408), (325, 204), (374, -204), (425, -204), (429, -204), (455, -186), (561, 204), (595, 186)] := by
  change add (mul [(1, 24)] (minor tbl 0x4314320)) (sumTerms tbl tail_42) = _
  rw [minor_41, value_42] <;> decide +kernel
private def tail_40 : List WeightedMinor := (0x6516510, [(1, 81)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(8, -1536), (12, 1372), (18, -52), (20, 1536), (28, 316), (30, 418), (42, -78), (44, 262), (50, -576), (52, 90), (66, -514), (68, -136), (70, -370), (78, -636), (102, 262), (105, 78), (110, 156), (117, 186), (130, -564), (153, -264), (154, 14), (170, 508), (182, 372), (238, -372), (242, -162), (286, 570), (325, 204), (338, -162), (374, -42), (425, -204), (429, -204), (442, 162), (455, -186), (561, 204), (578, -162), (595, 186)] := by
  change add (mul [(1, 81)] (minor tbl 0x6516510)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x5416510, [(1, -147)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(8, -1536), (12, 1372), (18, -52), (20, 1536), (28, -125), (30, 418), (42, -78), (44, 703), (50, -576), (52, 237), (66, -514), (68, -136), (70, -370), (78, -636), (102, 262), (105, 78), (110, 156), (117, 186), (130, -564), (153, -264), (154, 14), (170, 508), (182, 372), (238, -372), (242, -162), (286, 276), (325, 204), (338, -15), (374, -42), (425, -204), (429, -204), (442, 309), (455, -186), (561, 204), (578, -162), (595, 186)] := by
  change add (mul [(1, -147)] (minor tbl 0x5416510)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x6316510, [(1, -36)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, -1500), (12, 1336), (18, -52), (20, 1572), (28, -125), (30, 418), (42, -78), (44, 703), (50, -576), (52, 201), (66, -514), (68, -244), (70, -370), (78, -564), (102, 334), (105, 78), (110, 120), (117, 186), (130, -600), (153, -264), (154, 14), (170, 508), (182, 372), (238, -372), (242, -162), (286, 204), (325, 204), (338, 57), (374, 30), (425, -204), (429, -204), (442, 237), (455, -186), (507, -36), (561, 204), (578, -162), (595, 186), (663, 72), (715, 36), (867, -36), (935, -36), (1105, -36), (1445, 36)] := by
  change add (mul [(1, -36)] (minor tbl 0x6316510)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x5316510, [(1, 204)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, -1296), (12, 1132), (18, -52), (20, 1368), (28, -125), (30, 418), (42, -78), (44, 295), (50, -576), (52, -207), (66, -106), (68, 572), (70, -370), (78, -768), (102, 130), (105, 78), (110, -84), (117, 186), (130, -192), (153, -264), (154, 14), (170, 304), (182, 372), (238, -372), (242, -162), (286, 204), (325, 204), (338, 57), (374, 30), (425, -204), (429, -204), (442, 237), (455, -186), (507, -36), (561, 204), (578, -162), (595, 186), (663, 72), (715, 36), (867, -36), (935, -36), (1105, -36), (1445, 36)] := by
  change add (mul [(1, 204)] (minor tbl 0x5316510)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x5216510, [(1, -105)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, -1401), (12, 922), (18, -52), (20, 1368), (28, -20), (30, 418), (42, -78), (44, 505), (50, -576), (52, 3), (66, -1), (68, 467), (70, -370), (78, -978), (102, 235), (105, 78), (110, -84), (117, 186), (130, -192), (153, -264), (154, -196), (170, 304), (182, 477), (238, -267), (242, -162), (286, 204), (325, 204), (338, 57), (374, 30), (425, -204), (429, -204), (442, 237), (455, -186), (507, -36), (561, 204), (578, -162), (595, 186), (663, 72), (715, 36), (867, -36), (935, -36), (1105, -36), (1445, 36)] := by
  change add (mul [(1, -105)] (minor tbl 0x5216510)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x6416410, [(1, 33)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, -1467), (12, 922), (18, -52), (20, 1368), (28, 46), (30, 418), (42, -78), (44, 505), (50, -576), (52, 69), (66, -1), (68, 533), (70, -370), (78, -978), (98, -66), (102, 235), (105, 78), (110, -84), (117, 186), (130, -192), (153, -264), (154, -196), (170, 304), (182, 543), (238, -201), (242, -162), (286, 204), (325, 204), (338, -9), (374, 30), (425, -204), (429, -204), (442, 303), (455, -186), (507, -36), (561, 204), (578, -228), (595, 186), (663, 72), (715, 36), (867, -36), (935, -36), (1105, -36), (1445, 36)] := by
  change add (mul [(1, 33)] (minor tbl 0x6416410)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x5416410, [(1, 159)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, -1467), (12, 922), (18, -52), (20, 1368), (28, 523), (30, 418), (42, -78), (44, 28), (50, -576), (52, 228), (66, -1), (68, 533), (70, -370), (78, -978), (98, -66), (102, 235), (105, 78), (110, -84), (117, 186), (130, -192), (153, -264), (154, -196), (170, 304), (182, 225), (238, -201), (242, -162), (286, 204), (325, 204), (338, 150), (374, 30), (425, -204), (429, -204), (442, 462), (455, -186), (507, -36), (561, 204), (578, -228), (595, 186), (663, 72), (715, 36), (867, -36), (935, -36), (1105, -36), (1445, 36)] := by
  change add (mul [(1, 159)] (minor tbl 0x5416410)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x5316410, [(1, 78)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, -1389), (12, 922), (18, -52), (20, 1290), (28, 523), (30, 418), (42, -78), (44, -206), (50, -576), (52, 72), (66, -1), (68, 845), (70, -370), (78, -978), (98, -66), (102, 235), (105, 78), (110, -162), (117, 186), (130, 42), (153, -264), (154, -196), (170, 226), (182, 225), (238, -201), (242, -6), (286, 126), (325, 204), (338, 306), (374, -48), (425, -204), (429, -204), (442, 306), (455, -186), (507, -36), (561, 204), (578, -228), (595, 186), (663, 72), (715, 36), (845, -78), (867, -36), (935, -36), (1105, 42), (1445, 36)] := by
  change add (mul [(1, 78)] (minor tbl 0x5316410)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x4316410, [(1, -192)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, -1581), (12, 922), (18, -52), (20, 1482), (28, 907), (30, 418), (42, -78), (44, -14), (50, -576), (52, 456), (66, -1), (68, 77), (70, -178), (78, -978), (98, -66), (102, 235), (105, 78), (110, -162), (117, 186), (130, -342), (153, -264), (154, -580), (170, 418), (182, 225), (238, -201), (242, -6), (286, 318), (325, 204), (338, 306), (374, 144), (425, -204), (429, -204), (442, 306), (455, -186), (507, -36), (561, 204), (578, -228), (595, 186), (663, 72), (715, 36), (845, -78), (867, -36), (935, -36), (1105, 42), (1445, 36)] := by
  change add (mul [(1, -192)] (minor tbl 0x4316410)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x6216410, [(1, 78)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -1659), (12, 922), (18, -52), (20, 1560), (28, 907), (30, 418), (42, -156), (44, -14), (50, -576), (52, 534), (66, -1), (68, 233), (70, -178), (78, -822), (98, -66), (102, 313), (105, 78), (110, -162), (117, 186), (130, -498), (153, -264), (154, -580), (170, 262), (182, 381), (238, -201), (242, -6), (273, -78), (286, 318), (325, 204), (338, 150), (357, 78), (374, 144), (425, -204), (429, -204), (442, 384), (455, -186), (507, -36), (561, 204), (578, -306), (595, 186), (663, 150), (715, 36), (867, -114), (935, -36), (1105, -114), (1445, 114)] := by
  change add (mul [(1, 78)] (minor tbl 0x6216410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5216410, [(1, -36)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, -1695), (12, 850), (18, -52), (20, 1596), (28, 907), (30, 418), (42, -156), (44, 58), (50, -576), (52, 606), (66, 35), (68, 197), (70, -178), (78, -858), (98, -66), (102, 349), (105, 78), (110, -234), (117, 186), (130, -462), (153, -264), (154, -580), (170, 298), (182, 381), (238, -201), (242, -6), (273, -78), (286, 318), (325, 204), (338, 78), (357, 78), (374, 144), (425, -204), (429, -204), (442, 384), (455, -186), (561, 204), (578, -306), (595, 186), (663, 114), (715, 36), (867, -114), (935, -36), (1105, -114), (1445, 114)] := by
  change add (mul [(1, -36)] (minor tbl 0x5216410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x4216410, [(1, 157)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -1538), (12, 1164), (18, -52), (20, 1439), (28, 593), (30, 418), (42, -313), (44, 58), (50, -576), (52, 292), (66, 35), (68, 354), (70, 136), (78, -544), (98, -66), (102, 192), (105, 78), (110, -234), (117, 186), (130, -619), (153, -264), (154, -580), (170, 141), (182, 381), (238, -201), (242, -6), (273, -78), (286, 318), (325, 204), (338, 78), (357, 78), (374, 144), (425, -204), (429, -204), (442, 384), (455, -186), (561, 204), (578, -306), (595, 186), (663, 114), (715, 36), (867, -114), (935, -36), (1105, -114), (1445, 114)] := by
  change add (mul [(1, 157)] (minor tbl 0x4216410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x5415410, [(1, 135)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -1538), (12, 1164), (18, -52), (20, 1439), (28, 593), (30, 418), (42, -313), (44, 58), (50, -576), (52, 1102), (66, 35), (68, 354), (70, 136), (78, -544), (98, -66), (102, 192), (105, 78), (110, -234), (117, 186), (130, -619), (153, -264), (154, -580), (170, 141), (182, 381), (238, -201), (242, -6), (273, -78), (286, 318), (325, 204), (338, -192), (357, 78), (374, 144), (425, -204), (429, -204), (442, 384), (455, -186), (561, 204), (578, -306), (595, 186), (663, 114), (715, 36), (867, -114), (935, -36), (1105, -114), (1445, 114)] := by
  change add (mul [(1, 135)] (minor tbl 0x5415410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x6315410, [(1, 72)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -1538), (12, 1236), (18, -52), (20, 1439), (28, 737), (30, 418), (42, -457), (44, -158), (50, -576), (52, 1102), (66, 35), (68, 354), (70, 208), (78, -472), (98, -66), (102, 264), (105, 78), (110, -306), (117, 186), (130, -619), (153, -264), (154, -580), (170, 141), (182, 381), (238, -201), (242, 138), (273, -78), (286, 246), (325, 204), (338, -192), (357, 78), (374, 72), (425, -204), (429, -204), (442, 384), (455, -186), (561, 204), (578, -306), (595, 186), (663, 114), (715, 36), (867, -114), (935, -36), (1105, -114), (1445, 114)] := by
  change add (mul [(1, 72)] (minor tbl 0x6315410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x5315410, [(1, -321)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -1538), (12, 273), (18, -52), (20, 1439), (28, 737), (30, 418), (42, -457), (44, 805), (50, -576), (52, 460), (66, 35), (68, 354), (70, 208), (78, 170), (98, -66), (102, 264), (105, 78), (110, -306), (117, 186), (130, -940), (153, -264), (154, -580), (170, 141), (182, 381), (238, -201), (242, 138), (273, -78), (286, 246), (325, 204), (338, -192), (357, 78), (374, 72), (425, -204), (429, -204), (442, 384), (455, -186), (561, 204), (578, -306), (595, 186), (663, 114), (715, 36), (867, -114), (935, -36), (1105, -114), (1445, 114)] := by
  change add (mul [(1, -321)] (minor tbl 0x5315410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x4315410, [(1, 45)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, -1538), (12, 408), (18, -52), (20, 1439), (28, 737), (30, 418), (42, -457), (44, 670), (50, -576), (52, 370), (66, 35), (68, 354), (70, 208), (78, 170), (98, -66), (102, 264), (105, 78), (110, -306), (117, 186), (130, -985), (153, -264), (154, -580), (170, 141), (182, 381), (238, -201), (242, 138), (273, -78), (286, 336), (325, 204), (338, -192), (357, 78), (374, 72), (425, -204), (429, -204), (442, 384), (455, -186), (561, 204), (578, -306), (595, 186), (663, 114), (715, 36), (867, -114), (935, -36), (1105, -114), (1445, 114)] := by
  change add (mul [(1, 45)] (minor tbl 0x4315410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x6215410, [(1, -171)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, -1538), (12, 408), (18, -52), (20, 1610), (28, 224), (30, 418), (42, -628), (44, 1012), (50, -576), (52, 370), (66, 206), (68, 354), (70, 208), (78, 170), (98, 276), (102, 264), (105, 78), (110, -648), (117, 186), (130, -814), (153, -264), (154, -580), (170, 312), (182, 210), (238, -372), (242, 138), (273, -78), (286, 336), (325, 204), (338, -192), (357, 78), (374, 72), (425, -204), (429, -204), (442, 384), (455, -186), (561, 204), (578, -306), (595, 186), (663, 114), (715, 36), (867, -114), (935, -36), (1105, -114), (1445, 114)] := by
  change add (mul [(1, -171)] (minor tbl 0x6215410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x5215410, [(1, -159)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, -1538), (12, 408), (18, -52), (20, 2087), (28, -253), (30, 418), (42, -628), (44, 1012), (50, -576), (52, 52), (66, 206), (68, 354), (70, 208), (78, 11), (98, 276), (102, 264), (105, 78), (110, -648), (117, 186), (130, -814), (153, -264), (154, -580), (170, 312), (182, 528), (238, -372), (242, 138), (273, -78), (286, 336), (325, 204), (338, -192), (357, 78), (374, 72), (425, -204), (429, -204), (442, 384), (455, -186), (561, 204), (578, -306), (595, 186), (663, 114), (715, 36), (867, -114), (935, -36), (1105, -114), (1445, 114)] := by
  change add (mul [(1, -159)] (minor tbl 0x5215410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x4215410, [(1, 299)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, -1538), (12, 408), (18, -52), (20, 1190), (28, 644), (30, 418), (42, -628), (44, 1012), (50, -576), (52, -546), (66, 206), (68, 354), (70, 208), (78, -288), (98, 276), (102, 264), (105, 78), (110, -648), (117, 186), (130, -216), (153, -264), (154, -580), (170, 312), (182, 528), (238, -372), (242, 138), (273, -78), (286, 336), (325, 204), (338, -192), (357, 78), (374, 72), (425, -204), (429, -204), (442, 384), (455, -186), (561, 204), (578, -306), (595, 186), (663, 114), (715, 36), (867, -114), (935, -36), (1105, -114), (1445, 114)] := by
  change add (mul [(1, 299)] (minor tbl 0x4215410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x6316310, [(1, -96)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, -1538), (12, 408), (18, -52), (20, 1382), (28, 644), (30, 418), (42, -628), (44, 1012), (50, -576), (52, -546), (66, 206), (68, 354), (70, 208), (78, -288), (98, 276), (102, 264), (105, 78), (110, -648), (117, 186), (130, -408), (153, -264), (154, -580), (170, -264), (182, 528), (238, -372), (242, 138), (273, -78), (286, 336), (325, 204), (357, 78), (374, 72), (425, -12), (429, -204), (455, -186), (561, 204), (578, -114), (595, 186), (663, 114), (715, 36), (867, -114), (935, -36), (1105, -114), (1445, 114)] := by
  change add (mul [(1, -96)] (minor tbl 0x6316310)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x4316310, [(1, 36)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, -1538), (12, 408), (18, -52), (20, 1418), (28, 644), (30, 418), (42, -628), (44, 1012), (50, -612), (52, -618), (66, 206), (68, 426), (70, 64), (78, -288), (98, 276), (102, 264), (105, 78), (110, -612), (117, 186), (130, -336), (153, -264), (154, -580), (170, -192), (175, 36), (182, 528), (238, -372), (242, 138), (273, -78), (286, 408), (325, 204), (357, 78), (425, -48), (429, -204), (455, -186), (561, 204), (578, -114), (595, 186), (663, 114), (867, -114), (1105, -114), (1445, 114)] := by
  change add (mul [(1, 36)] (minor tbl 0x4316310)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x6216310, [(1, 114)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, -1424), (12, 294), (18, -52), (20, 1304), (28, 644), (30, 532), (42, -628), (44, 1012), (50, -612), (52, -846), (66, 206), (68, 198), (70, 64), (78, 54), (98, 276), (102, 378), (105, 78), (110, -612), (117, 186), (130, -222), (153, -264), (154, -580), (170, 36), (175, 36), (182, 528), (195, -114), (238, -372), (242, 138), (255, -114), (273, -78), (286, 408), (325, 204), (338, -114), (357, 78), (425, -48), (429, -204), (455, -186), (561, 204), (595, 186), (663, 114), (867, -114)] := by
  change add (mul [(1, 114)] (minor tbl 0x6216310)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x5216310, [(1, 186)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, -1610), (12, 666), (18, -238), (20, 1490), (28, 644), (30, 532), (42, -628), (44, 1384), (50, -612), (52, -1404), (66, -166), (68, 12), (70, 64), (78, 798), (98, 276), (102, 378), (105, 78), (110, -984), (130, -222), (153, -78), (154, -580), (165, 186), (170, 222), (175, 36), (182, 528), (195, -114), (238, -372), (242, 138), (255, -300), (273, -78), (286, 408), (325, 204), (338, -114), (357, 78), (425, -48), (429, -204), (455, -186), (561, 204), (595, 186), (663, 114), (867, -114)] := by
  change add (mul [(1, 186)] (minor tbl 0x5216310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x4216310, [(1, -204)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, -1406), (12, 258), (18, -238), (20, 1286), (28, 236), (30, 532), (42, -220), (44, 1384), (50, -612), (52, -792), (66, 38), (68, 216), (70, 472), (78, 390), (98, 276), (102, 378), (105, -126), (110, -984), (130, -222), (153, -78), (154, -580), (165, 186), (170, 18), (175, 36), (182, 528), (195, -114), (238, -372), (242, 138), (255, -96), (273, -78), (325, 204), (338, -114), (357, 78), (425, -48), (455, -186), (595, 186), (663, 114), (867, -114)] := by
  change add (mul [(1, -204)] (minor tbl 0x4216310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x3216310, [(1, -78)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, -1406), (12, 258), (18, -238), (20, 1364), (28, 236), (30, 298), (42, -220), (44, 1384), (50, -690), (52, -636), (66, 38), (68, 60), (70, 472), (75, 78), (78, 234), (98, 276), (102, 534), (105, -126), (110, -984), (130, -144), (153, -78), (154, -580), (165, 186), (170, 252), (175, 36), (182, 528), (195, -114), (238, -372), (242, 138), (255, -96), (273, -78), (325, 204), (338, -114), (357, 78), (425, -126), (455, -186), (595, 186), (663, 114), (867, -114)] := by
  change add (mul [(1, -78)] (minor tbl 0x3216310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x4315310, [(1, -78)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, -1250), (12, 102), (18, -238), (20, 1052), (28, 236), (30, 220), (42, -220), (44, 1228), (50, -534), (52, -636), (66, 194), (68, 60), (70, 472), (75, 78), (78, 234), (98, 276), (102, 534), (105, -126), (110, -1062), (130, 168), (153, -78), (154, -580), (165, 186), (170, 252), (175, 36), (182, 528), (195, -114), (238, -372), (242, 138), (255, -96), (273, -78), (325, 126), (338, -114), (357, 78), (425, -126), (455, -186), (595, 186), (663, 114), (867, -114)] := by
  change add (mul [(1, -78)] (minor tbl 0x4315310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x6215310, [(1, -186)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -1064), (12, -84), (18, -238), (20, 1052), (28, 236), (30, 406), (42, -220), (44, 856), (50, -534), (52, -78), (66, 566), (68, -126), (70, 286), (75, 78), (78, 234), (98, 276), (102, 162), (105, -126), (110, -690), (130, -204), (153, -78), (154, -580), (170, 252), (175, 36), (182, 156), (195, -114), (242, 138), (255, 90), (273, -78), (325, 126), (338, -114), (357, 78), (425, -126), (663, 114), (867, -114)] := by
  change add (mul [(1, -186)] (minor tbl 0x6215310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x5215310, [(1, -116)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, -484), (12, -548), (18, -354), (20, 820), (28, 4), (30, 638), (42, 12), (44, 856), (50, -534), (52, -78), (66, 566), (68, -126), (70, 170), (75, 78), (78, 234), (98, 276), (102, 162), (105, -126), (110, -690), (130, -204), (153, -78), (154, -580), (170, 252), (175, 36), (182, 156), (195, -114), (242, 138), (255, 90), (273, -78), (325, 126), (338, -114), (357, 78), (425, -126), (663, 114), (867, -114)] := by
  change add (mul [(1, -116)] (minor tbl 0x5215310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4215310, [(1, -290)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 966), (12, -1128), (18, -354), (20, 240), (28, -576), (30, 1218), (42, 12), (44, 276), (50, -534), (52, -658), (66, 276), (68, -126), (70, -120), (75, 78), (78, 814), (98, 276), (102, 162), (105, -126), (110, -690), (130, 376), (153, -78), (170, 252), (175, 36), (182, 156), (195, -404), (242, 138), (255, 90), (273, -78), (325, 126), (338, -114), (357, 78), (425, -126), (663, 114), (867, -114)] := by
  change add (mul [(1, -290)] (minor tbl 0x4215310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x3215310, [(1, 36)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 894), (12, -984), (18, -426), (20, 132), (28, -576), (30, 1074), (42, 12), (44, 276), (45, 36), (50, -462), (52, -658), (66, 276), (68, -126), (70, 24), (75, 78), (78, 814), (98, 276), (102, 162), (105, -126), (110, -690), (130, 376), (153, -78), (170, 252), (182, 156), (195, -404), (242, 138), (255, 90), (273, -78), (325, 126), (338, -114), (357, 78), (425, -126), (663, 114), (867, -114)] := by
  change add (mul [(1, 36)] (minor tbl 0x3215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4314310, [(1, 69)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 756), (12, -984), (18, -426), (20, 408), (28, -576), (30, 1074), (42, 12), (44, 552), (45, 36), (50, -600), (52, -658), (66, 276), (68, -126), (70, 24), (75, 78), (78, 814), (98, 276), (102, 162), (105, -126), (110, -552), (130, 376), (153, -78), (170, 252), (182, 156), (195, -404), (255, 90), (273, -78), (325, 126), (338, -114), (357, 78), (425, -126), (663, 114), (867, -114)] := by
  change add (mul [(1, 69)] (minor tbl 0x4314310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x6214310, [(1, 126)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 630), (12, -858), (18, -426), (20, 408), (28, -324), (30, 948), (42, -240), (44, 552), (45, 36), (50, -474), (52, -1036), (66, 276), (70, -228), (75, 78), (78, 814), (98, 276), (102, 414), (110, -552), (130, 880), (153, -78), (182, 156), (195, -404), (255, -36), (273, -78), (338, -114), (357, 78), (663, 114), (867, -114)] := by
  change add (mul [(1, 126)] (minor tbl 0x6214310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x5214310, [(1, 404)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, -1390), (12, 758), (18, -22), (20, 2024), (28, -324), (30, -668), (42, -240), (44, 552), (45, 36), (50, -70), (52, -228), (66, 276), (70, -228), (75, 78), (78, 6), (98, 276), (102, 414), (110, -552), (130, 72), (153, -78), (182, 156), (255, -36), (273, -78), (338, -114), (357, 78), (663, 114), (867, -114)] := by
  change add (mul [(1, 404)] (minor tbl 0x5214310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x4214310, [(1, -276)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, -10), (12, 206), (18, -22), (20, 920), (28, -324), (30, -116), (42, -240), (45, 36), (50, -346), (52, -228), (70, -228), (75, 78), (78, 6), (98, 276), (102, 414), (130, 72), (153, -78), (182, 156), (255, -36), (273, -78), (338, -114), (357, 78), (663, 114), (867, -114)] := by
  change add (mul [(1, -276)] (minor tbl 0x4214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x6216210, [(1, -57)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, -10), (12, 320), (18, -22), (20, 920), (28, -324), (30, -116), (42, -240), (45, 36), (50, -346), (52, -228), (70, -228), (75, 78), (78, -336), (98, 276), (102, 186), (117, 114), (130, 72), (153, -78), (182, 156), (255, -36), (273, -78), (357, 78)] := by
  change add (mul [(1, -57)] (minor tbl 0x6216210)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x5216210, [(1, -78)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -10), (12, 86), (18, -22), (20, 920), (28, -324), (30, -116), (42, -162), (45, 36), (50, -346), (52, -72), (66, 312), (70, -228), (75, 78), (78, -492), (98, 276), (99, -78), (102, 108), (117, 114), (130, 72), (255, -36)] := by
  change add (mul [(1, -78)] (minor tbl 0x5216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x3216210, [(1, 36)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -10), (12, 50), (18, 14), (20, 920), (28, -324), (30, -8), (42, -162), (50, -346), (66, 312), (70, -228), (75, 78), (78, -456), (98, 276), (99, -78), (117, 114)] := by
  change add (mul [(1, 36)] (minor tbl 0x3216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x5215210, [(1, 138)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, -286), (12, 602), (18, -262), (20, 920), (28, 228), (30, -8), (42, 114), (50, -346), (66, 312), (70, -228), (75, 78), (78, -456), (99, -78), (117, 114)] := by
  change add (mul [(1, 138)] (minor tbl 0x5215210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x4215210, [(1, -114)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -58), (12, 146), (18, -34), (20, 692), (30, -122), (50, -346), (66, 312), (75, 78), (99, -78)] := by
  change add (mul [(1, -114)] (minor tbl 0x4215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, 78)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 98), (12, 380), (18, -190), (20, 380), (30, 190), (50, -190)] := by
  change add (mul [(1, 78)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -95)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 288)] := by
  change add (mul [(1, -95)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x477185a140470000, scale := 288,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 288) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes651634

#print axioms Core4Spokes651634.all_checked
#print axioms Core4Spokes651634.no_realization

namespace Core4Spokes652364

private abbrev tbl := table 7 7 0x4d5989a140470000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x4216210 = [(12, 1), (18, -1), (20, 2), (30, 2), (50, -2), (52, -2), (78, 2), (102, -3), (130, 2), (195, -1), (255, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x6216210 = [(12, -2), (30, 2), (50, -2), (78, 2), (102, 4), (130, 4), (153, -2), (195, -2), (255, 2), (338, -2), (663, 2), (867, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x3214310 = [(8, -2), (12, 2), (20, -3), (30, -2), (44, 2), (50, 6), (66, -2), (110, -2), (125, -1), (165, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x6214310 = [(8, -1), (12, 1), (28, 2), (30, -1), (42, 1), (50, 1), (52, -3), (68, 1), (70, -2), (102, -1), (130, 4), (170, -2), (325, -1), (425, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_10 : minor tbl 0x3215310 = [(8, -2), (12, 4), (18, -2), (20, -3), (30, -4), (45, 1), (50, 2), (70, 4), (175, -1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x6215310 = [(8, -1), (12, 1), (28, 2), (30, -1), (42, 1), (44, 2), (52, -3), (66, -2), (68, -1), (70, 1), (98, -2), (102, 1), (110, -2), (130, 2), (165, 1), (182, 2), (255, -1), (455, -1), (595, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x4216310 = [(8, -1), (20, 3), (30, -1), (50, 1), (52, -3), (66, 1), (68, 1), (78, 2), (102, -2), (110, -2), (170, -1), (286, 2), (429, -1), (561, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x5216310 = [(8, -1), (18, 1), (20, 3), (30, -3), (44, 2), (50, 1), (52, -3), (66, -2), (68, -1), (78, 4), (110, -2), (117, -1), (153, 1), (165, 1), (170, 1), (255, -1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x4316310 = [(20, 1), (28, 2), (50, -1), (52, -2), (70, 1), (110, 1), (130, 2), (154, -2), (170, -3), (286, 2), (715, -1), (935, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x6316310 = [(20, -2), (70, 2), (98, -2), (130, 2), (170, 4), (182, 4), (338, -2), (425, -2), (455, -2), (595, 2), (1105, 2), (1445, -2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x6215410 = [(20, -1), (28, 1), (44, -2), (66, -1), (68, 2), (102, 1), (110, 2), (130, -1), (170, -1), (182, 1), (238, -1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_23 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x6315410 = [(12, 1), (44, -3), (68, 2), (78, 1), (102, -1), (110, -1), (170, 1), (242, 2), (286, -1), (374, -1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_26 : minor tbl 0x4216410 = [(8, 1), (12, -1), (20, 2), (52, -2), (68, -1), (78, 2), (102, -2), (130, -1), (170, 1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x5216410 = [(8, 1), (12, -1), (20, 2), (44, -2), (52, -2), (66, -1), (68, 1), (78, 3), (102, -1), (110, 2), (130, -3), (170, -1), (338, 2), (507, -1), (663, 1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x6216410 = [(8, -1), (12, -1), (20, 2), (52, 1), (68, 2), (78, 1), (102, 1), (130, -1), (170, -3), (338, -2), (442, 3), (578, -1), (845, 1), (1105, -2), (1445, 1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x4316410 = [(8, 1), (20, -1), (28, 3), (44, -1), (52, -2), (68, -1), (130, 2), (170, -2), (286, -1), (374, 1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5316410 = [(8, 1), (20, -1), (28, 3), (44, -3), (52, -2), (68, 1), (110, -1), (130, 3), (170, -1), (182, -2), (242, 2), (286, -1), (338, 2), (374, -1), (845, -1), (1105, 1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x5416410 = [(44, -3), (52, 1), (68, 3), (338, 1), (442, -1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x5216510 = [(8, 1), (12, -1), (20, 3), (28, -1), (44, -2), (52, -2), (66, -1), (68, 1), (78, 2), (102, -1), (154, 2), (182, -1), (238, -1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x5316510 = [(8, 1), (12, -1), (20, -1), (28, 3), (44, -2), (52, -2), (66, 2), (68, 1), (78, -1), (102, -1), (110, -1), (130, 2), (170, -1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x6316510 = [(8, -1), (12, 1), (20, -1), (28, 1), (52, 1), (68, 2), (78, -2), (102, -2), (110, 1), (130, 1), (154, -2), (182, 1), (238, 1), (286, 2), (338, -2), (442, 1), (507, 1), (578, -1), (663, -2), (715, -1), (867, 1), (935, 1), (1105, 1), (1445, -1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x5416510 = [(44, -3), (52, -1), (68, 3), (286, 2), (338, -1), (442, -1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x6516510 = [(8, -2), (44, 2), (52, 2), (68, 2), (242, -2), (286, 2), (338, -2), (374, 2), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_37 : minor tbl 0x4314320 = [(8, 2), (20, -4), (44, 3), (50, 2), (66, -4), (110, 4), (242, -2), (275, -1), (363, 1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x5314320 = [(8, 2), (12, 3), (18, -2), (20, -2), (28, -2), (52, -2), (66, -4), (70, 2), (78, 2), (99, 1), (110, 2), (130, -1), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x5414320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, 2), (130, -4), (154, -1), (286, 2), (325, 1), (429, -1)] := by decide +kernel
private theorem minor_40 : minor tbl 0x6414320 = [(20, -1), (28, 2), (42, -2), (44, -1), (50, 1), (66, 1), (70, 1), (102, 2), (110, -1), (170, -3), (374, 1)] := by decide +kernel
private theorem minor_41 : minor tbl 0x6514320 = [(12, -1), (18, 1), (20, -2), (28, 3), (30, -1), (42, -2), (50, 2), (70, -1), (78, -1), (98, 1), (102, 3), (130, 3), (170, -2), (182, -2), (238, -1), (273, 1), (325, -1), (663, -1), (1105, 1)] := by decide +kernel
private theorem minor_42 : minor tbl 0x5415320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, -4), (117, 1), (130, 2), (154, -1), (182, 2), (455, -1)] := by decide +kernel
private theorem minor_43 : minor tbl 0x6415320 = [(20, -1), (28, 2), (42, -2), (44, -1), (50, 1), (66, 3), (70, 1), (78, -1), (110, -5), (130, 3), (170, 1), (182, -2), (242, 2), (273, 1), (275, 1), (325, -1), (363, -1), (374, -1), (425, -1), (561, 1), (663, -1), (1105, 1)] := by decide +kernel
private theorem minor_44 : minor tbl 0x6515320 = [(12, -1), (18, 1), (20, -2), (28, 3), (30, -1), (42, -2), (50, 2), (66, 4), (70, -1), (98, 1), (99, -1), (102, -1), (110, -2), (153, 1), (154, -2), (238, 1), (385, 1), (595, -1)] := by decide +kernel
private theorem minor_45 : minor tbl 0x3216320 = [(8, -1), (12, 1), (20, 3), (28, 2), (30, -2), (42, 1), (50, 1), (52, -3), (68, -1), (70, -2), (102, 1), (170, 1)] := by decide +kernel
private theorem minor_46 : minor tbl 0x4216320 = [(12, 1), (20, -1), (30, -2), (50, 5), (52, -2), (66, -1), (68, 2), (102, 2), (110, -2), (125, -1), (130, -1), (165, 1), (170, -3), (286, 2), (425, 1), (561, -1)] := by decide +kernel
private theorem minor_47 : minor tbl 0x5216320 = [(12, 1), (18, -1), (28, -1), (30, -4), (44, 2), (45, 1), (50, 2), (52, -2), (66, 1), (70, 3), (78, 2), (102, 1), (110, -2), (153, -1), (175, -1), (182, -1), (238, -1), (595, 1)] := by decide +kernel

private def tail_48 : List WeightedMinor := []
private theorem value_48 : sumTerms tbl tail_48 = [] := rfl
private def tail_47 : List WeightedMinor := (0x5216320, [(1, -111)]) :: tail_48
private theorem value_47 : sumTerms tbl tail_47 = [(12, -111), (18, 111), (28, 111), (30, 444), (44, -222), (45, -111), (50, -222), (52, 222), (66, -111), (70, -333), (78, -222), (102, -111), (110, 222), (153, 111), (175, 111), (182, 111), (238, 111), (595, -111)] := by
  change add (mul [(1, -111)] (minor tbl 0x5216320)) (sumTerms tbl tail_48) = _
  rw [minor_47, value_48] <;> decide +kernel
private def tail_46 : List WeightedMinor := (0x4216320, [(1, 2431)]) :: tail_47
private theorem value_46 : sumTerms tbl tail_46 = [(12, 2320), (18, 111), (20, -2431), (28, 111), (30, -4418), (44, -222), (45, -111), (50, 11933), (52, -4640), (66, -2542), (68, 4862), (70, -333), (78, -222), (102, 4751), (110, -4640), (125, -2431), (130, -2431), (153, 111), (165, 2431), (170, -7293), (175, 111), (182, 111), (238, 111), (286, 4862), (425, 2431), (561, -2431), (595, -111)] := by
  change add (mul [(1, 2431)] (minor tbl 0x4216320)) (sumTerms tbl tail_47) = _
  rw [minor_46, value_47] <;> decide +kernel
private def tail_45 : List WeightedMinor := (0x3216320, [(1, 13160)]) :: tail_46
private theorem value_45 : sumTerms tbl tail_45 = [(8, -13160), (12, 15480), (18, 111), (20, 37049), (28, 26431), (30, -30738), (42, 13160), (44, -222), (45, -111), (50, 25093), (52, -44120), (66, -2542), (68, -8298), (70, -26653), (78, -222), (102, 17911), (110, -4640), (125, -2431), (130, -2431), (153, 111), (165, 2431), (170, 5867), (175, 111), (182, 111), (238, 111), (286, 4862), (425, 2431), (561, -2431), (595, -111)] := by
  change add (mul [(1, 13160)] (minor tbl 0x3216320)) (sumTerms tbl tail_46) = _
  rw [minor_45, value_46] <;> decide +kernel
private def tail_44 : List WeightedMinor := (0x6515320, [(1, 5290)]) :: tail_45
private theorem value_44 : sumTerms tbl tail_44 = [(8, -13160), (12, 10190), (18, 5401), (20, 26469), (28, 42301), (30, -36028), (42, 2580), (44, -222), (45, -111), (50, 35673), (52, -44120), (66, 18618), (68, -8298), (70, -31943), (78, -222), (98, 5290), (99, -5290), (102, 12621), (110, -15220), (125, -2431), (130, -2431), (153, 5401), (154, -10580), (165, 2431), (170, 5867), (175, 111), (182, 111), (238, 5401), (286, 4862), (385, 5290), (425, 2431), (561, -2431), (595, -5401)] := by
  change add (mul [(1, 5290)] (minor tbl 0x6515320)) (sumTerms tbl tail_45) = _
  rw [minor_44, value_45] <;> decide +kernel
private def tail_43 : List WeightedMinor := (0x6415320, [(1, 4480)]) :: tail_44
private theorem value_43 : sumTerms tbl tail_43 = [(8, -13160), (12, 10190), (18, 5401), (20, 21989), (28, 51261), (30, -36028), (42, -6380), (44, -4702), (45, -111), (50, 40153), (52, -44120), (66, 32058), (68, -8298), (70, -27463), (78, -4702), (98, 5290), (99, -5290), (102, 12621), (110, -37620), (125, -2431), (130, 11009), (153, 5401), (154, -10580), (165, 2431), (170, 10347), (175, 111), (182, -8849), (238, 5401), (242, 8960), (273, 4480), (275, 4480), (286, 4862), (325, -4480), (363, -4480), (374, -4480), (385, 5290), (425, -2049), (561, 2049), (595, -5401), (663, -4480), (1105, 4480)] := by
  change add (mul [(1, 4480)] (minor tbl 0x6415320)) (sumTerms tbl tail_44) = _
  rw [minor_43, value_44] <;> decide +kernel
private def tail_42 : List WeightedMinor := (0x5415320, [(1, -5401)]) :: tail_43
private theorem value_42 : sumTerms tbl tail_42 = [(8, -13160), (12, -612), (18, 16203), (20, 11187), (28, 62063), (30, -41429), (42, -6380), (44, 6100), (45, -111), (50, 50955), (52, -44120), (66, 21256), (68, -8298), (70, -38265), (78, 16902), (98, 5290), (99, -5290), (102, 12621), (110, -37620), (117, -5401), (125, -2431), (130, 207), (153, 5401), (154, -5179), (165, 2431), (170, 10347), (175, 111), (182, -19651), (238, 5401), (242, 8960), (273, 4480), (275, 4480), (286, 4862), (325, -4480), (363, -4480), (374, -4480), (385, 5290), (425, -2049), (455, 5401), (561, 2049), (595, -5401), (663, -4480), (1105, 4480)] := by
  change add (mul [(1, -5401)] (minor tbl 0x5415320)) (sumTerms tbl tail_43) = _
  rw [minor_42, value_43] <;> decide +kernel
private def tail_41 : List WeightedMinor := (0x6514320, [(1, -4480)]) :: tail_42
private theorem value_41 : sumTerms tbl tail_41 = [(8, -13160), (12, 3868), (18, 11723), (20, 20147), (28, 48623), (30, -36949), (42, 2580), (44, 6100), (45, -111), (50, 41995), (52, -44120), (66, 21256), (68, -8298), (70, -33785), (78, 21382), (98, 810), (99, -5290), (102, -819), (110, -37620), (117, -5401), (125, -2431), (130, -13233), (153, 5401), (154, -5179), (165, 2431), (170, 19307), (175, 111), (182, -10691), (238, 9881), (242, 8960), (275, 4480), (286, 4862), (363, -4480), (374, -4480), (385, 5290), (425, -2049), (455, 5401), (561, 2049), (595, -5401)] := by
  change add (mul [(1, -4480)] (minor tbl 0x6514320)) (sumTerms tbl tail_42) = _
  rw [minor_41, value_42] <;> decide +kernel
private def tail_40 : List WeightedMinor := (0x6414320, [(1, -23030)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(8, -13160), (12, 3868), (18, 11723), (20, 43177), (28, 2563), (30, -36949), (42, 48640), (44, 29130), (45, -111), (50, 18965), (52, -44120), (66, -1774), (68, -8298), (70, -56815), (78, 21382), (98, 810), (99, -5290), (102, -46879), (110, -14590), (117, -5401), (125, -2431), (130, -13233), (153, 5401), (154, -5179), (165, 2431), (170, 88397), (175, 111), (182, -10691), (238, 9881), (242, 8960), (275, 4480), (286, 4862), (363, -4480), (374, -27510), (385, 5290), (425, -2049), (455, 5401), (561, 2049), (595, -5401)] := by
  change add (mul [(1, -23030)] (minor tbl 0x6414320)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x5414320, [(1, 2049)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(8, -13160), (12, 7966), (18, 7625), (20, 47275), (28, -1535), (30, -34900), (42, 48640), (44, 25032), (45, -111), (50, 14867), (52, -44120), (66, 2324), (68, -8298), (70, -52717), (78, 25480), (98, 810), (99, -5290), (102, -46879), (110, -14590), (117, -5401), (125, -2431), (130, -21429), (153, 5401), (154, -7228), (165, 2431), (170, 88397), (175, 111), (182, -10691), (238, 9881), (242, 8960), (275, 4480), (286, 8960), (325, 2049), (363, -4480), (374, -27510), (385, 5290), (425, -2049), (429, -2049), (455, 5401), (561, 2049), (595, -5401)] := by
  change add (mul [(1, 2049)] (minor tbl 0x5414320)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x5314320, [(1, 5290)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, -2580), (12, 23836), (18, -2955), (20, 36695), (28, -12115), (30, -34900), (42, 48640), (44, 25032), (45, -111), (50, 14867), (52, -54700), (66, -18836), (68, -8298), (70, -42137), (78, 36060), (98, 810), (102, -46879), (110, -4010), (117, -5401), (125, -2431), (130, -26719), (153, 5401), (154, 3352), (165, 2431), (170, 88397), (175, 111), (182, -10691), (238, 9881), (242, 8960), (275, 4480), (286, 8960), (325, 2049), (363, -4480), (374, -27510), (425, -2049), (429, -2049), (455, 5401), (561, 2049), (595, -5401)] := by
  change add (mul [(1, 5290)] (minor tbl 0x5314320)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x4314320, [(1, 4480)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, 6380), (12, 23836), (18, -2955), (20, 18775), (28, -12115), (30, -34900), (42, 48640), (44, 38472), (45, -111), (50, 23827), (52, -54700), (66, -36756), (68, -8298), (70, -42137), (78, 36060), (98, 810), (102, -46879), (110, 13910), (117, -5401), (125, -2431), (130, -26719), (153, 5401), (154, 3352), (165, 2431), (170, 88397), (175, 111), (182, -10691), (238, 9881), (286, 8960), (325, 2049), (374, -27510), (425, -2049), (429, -2049), (455, 5401), (561, 2049), (595, -5401)] := by
  change add (mul [(1, 4480)] (minor tbl 0x4314320)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x6516510, [(1, 459)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, 5462), (12, 23836), (18, -2955), (20, 18775), (28, -12115), (30, -34900), (42, 48640), (44, 39390), (45, -111), (50, 23827), (52, -53782), (66, -36756), (68, -7380), (70, -42137), (78, 36060), (98, 810), (102, -46879), (110, 13910), (117, -5401), (125, -2431), (130, -26719), (153, 5401), (154, 3352), (165, 2431), (170, 88397), (175, 111), (182, -10691), (238, 9881), (242, -918), (286, 9878), (325, 2049), (338, -918), (374, -26592), (425, -2049), (429, -2049), (442, 918), (455, 5401), (561, 2049), (578, -918), (595, -5401)] := by
  change add (mul [(1, 459)] (minor tbl 0x6516510)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x5416510, [(1, -9870)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, 5462), (12, 23836), (18, -2955), (20, 18775), (28, -12115), (30, -34900), (42, 48640), (44, 69000), (45, -111), (50, 23827), (52, -43912), (66, -36756), (68, -36990), (70, -42137), (78, 36060), (98, 810), (102, -46879), (110, 13910), (117, -5401), (125, -2431), (130, -26719), (153, 5401), (154, 3352), (165, 2431), (170, 88397), (175, 111), (182, -10691), (238, 9881), (242, -918), (286, -9862), (325, 2049), (338, 8952), (374, -26592), (425, -2049), (429, -2049), (442, 10788), (455, 5401), (561, 2049), (578, -918), (595, -5401)] := by
  change add (mul [(1, -9870)] (minor tbl 0x5416510)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x6316510, [(1, -306)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 5768), (12, 23530), (18, -2955), (20, 19081), (28, -12421), (30, -34900), (42, 48640), (44, 69000), (45, -111), (50, 23827), (52, -44218), (66, -36756), (68, -37602), (70, -42137), (78, 36672), (98, 810), (102, -46267), (110, 13604), (117, -5401), (125, -2431), (130, -27025), (153, 5401), (154, 3964), (165, 2431), (170, 88397), (175, 111), (182, -10997), (238, 9575), (242, -918), (286, -10474), (325, 2049), (338, 9564), (374, -26592), (425, -2049), (429, -2049), (442, 10482), (455, 5401), (507, -306), (561, 2049), (578, -612), (595, -5401), (663, 612), (715, 306), (867, -306), (935, -306), (1105, -306), (1445, 306)] := by
  change add (mul [(1, -306)] (minor tbl 0x6316510)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x5316510, [(1, 19235)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 25003), (12, 4295), (18, -2955), (20, -154), (28, 45284), (30, -34900), (42, 48640), (44, 30530), (45, -111), (50, 23827), (52, -82688), (66, 1714), (68, -18367), (70, -42137), (78, 17437), (98, 810), (102, -65502), (110, -5631), (117, -5401), (125, -2431), (130, 11445), (153, 5401), (154, 3964), (165, 2431), (170, 69162), (175, 111), (182, -10997), (238, 9575), (242, -918), (286, -10474), (325, 2049), (338, 9564), (374, -26592), (425, -2049), (429, -2049), (442, 10482), (455, 5401), (507, -306), (561, 2049), (578, -612), (595, -5401), (663, 612), (715, 306), (867, -306), (935, -306), (1105, -306), (1445, 306)] := by
  change add (mul [(1, 19235)] (minor tbl 0x5316510)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x5216510, [(1, 14441)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 39444), (12, -10146), (18, -2955), (20, 43169), (28, 30843), (30, -34900), (42, 48640), (44, 1648), (45, -111), (50, 23827), (52, -111570), (66, -12727), (68, -3926), (70, -42137), (78, 46319), (98, 810), (102, -79943), (110, -5631), (117, -5401), (125, -2431), (130, 11445), (153, 5401), (154, 32846), (165, 2431), (170, 69162), (175, 111), (182, -25438), (238, -4866), (242, -918), (286, -10474), (325, 2049), (338, 9564), (374, -26592), (425, -2049), (429, -2049), (442, 10482), (455, 5401), (507, -306), (561, 2049), (578, -612), (595, -5401), (663, 612), (715, 306), (867, -306), (935, -306), (1105, -306), (1445, 306)] := by
  change add (mul [(1, 14441)] (minor tbl 0x5216510)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x5416410, [(1, 8646)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, 39444), (12, -10146), (18, -2955), (20, 43169), (28, 30843), (30, -34900), (42, 48640), (44, -24290), (45, -111), (50, 23827), (52, -102924), (66, -12727), (68, 22012), (70, -42137), (78, 46319), (98, 810), (102, -79943), (110, -5631), (117, -5401), (125, -2431), (130, 11445), (153, 5401), (154, 32846), (165, 2431), (170, 69162), (175, 111), (182, -25438), (238, -4866), (242, -918), (286, -10474), (325, 2049), (338, 18210), (374, -26592), (425, -2049), (429, -2049), (442, 1836), (455, 5401), (507, -306), (561, 2049), (578, -612), (595, -5401), (663, 612), (715, 306), (867, -306), (935, -306), (1105, -306), (1445, 306)] := by
  change add (mul [(1, 8646)] (minor tbl 0x5416410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5316410, [(1, -612)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 38832), (12, -10146), (18, -2955), (20, 43781), (28, 29007), (30, -34900), (42, 48640), (44, -22454), (45, -111), (50, 23827), (52, -101700), (66, -12727), (68, 21400), (70, -42137), (78, 46319), (98, 810), (102, -79943), (110, -5019), (117, -5401), (125, -2431), (130, 9609), (153, 5401), (154, 32846), (165, 2431), (170, 69774), (175, 111), (182, -24214), (238, -4866), (242, -2142), (286, -9862), (325, 2049), (338, 16986), (374, -25980), (425, -2049), (429, -2049), (442, 1836), (455, 5401), (507, -306), (561, 2049), (578, -612), (595, -5401), (663, 612), (715, 306), (845, 612), (867, -306), (935, -306), (1105, -918), (1445, 306)] := by
  change add (mul [(1, -612)] (minor tbl 0x5316410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x4316410, [(1, 10551)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 49383), (12, -10146), (18, -2955), (20, 33230), (28, 60660), (30, -34900), (42, 48640), (44, -33005), (45, -111), (50, 23827), (52, -122802), (66, -12727), (68, 10849), (70, -42137), (78, 46319), (98, 810), (102, -79943), (110, -5019), (117, -5401), (125, -2431), (130, 30711), (153, 5401), (154, 32846), (165, 2431), (170, 48672), (175, 111), (182, -24214), (238, -4866), (242, -2142), (286, -20413), (325, 2049), (338, 16986), (374, -15429), (425, -2049), (429, -2049), (442, 1836), (455, 5401), (507, -306), (561, 2049), (578, -612), (595, -5401), (663, 612), (715, 306), (845, 612), (867, -306), (935, -306), (1105, -918), (1445, 306)] := by
  change add (mul [(1, 10551)] (minor tbl 0x4316410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x6216410, [(1, -612)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 49995), (12, -9534), (18, -2955), (20, 32006), (28, 60660), (30, -34900), (42, 48640), (44, -33005), (45, -111), (50, 23827), (52, -123414), (66, -12727), (68, 9625), (70, -42137), (78, 45707), (98, 810), (102, -80555), (110, -5019), (117, -5401), (125, -2431), (130, 31323), (153, 5401), (154, 32846), (165, 2431), (170, 50508), (175, 111), (182, -24214), (238, -4866), (242, -2142), (286, -20413), (325, 2049), (338, 18210), (374, -15429), (425, -2049), (429, -2049), (455, 5401), (507, -306), (561, 2049), (595, -5401), (663, 612), (715, 306), (867, -306), (935, -306), (1105, 306), (1445, -306)] := by
  change add (mul [(1, -612)] (minor tbl 0x6216410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x5216410, [(1, -306)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 49689), (12, -9228), (18, -2955), (20, 31394), (28, 60660), (30, -34900), (42, 48640), (44, -32393), (45, -111), (50, 23827), (52, -122802), (66, -12421), (68, 9319), (70, -42137), (78, 44789), (98, 810), (102, -80249), (110, -5631), (117, -5401), (125, -2431), (130, 32241), (153, 5401), (154, 32846), (165, 2431), (170, 50814), (175, 111), (182, -24214), (238, -4866), (242, -2142), (286, -20413), (325, 2049), (338, 17598), (374, -15429), (425, -2049), (429, -2049), (455, 5401), (561, 2049), (595, -5401), (663, 306), (715, 306), (867, -306), (935, -306), (1105, 306), (1445, -306)] := by
  change add (mul [(1, -306)] (minor tbl 0x5216410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x4216410, [(1, -31577)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 18112), (12, 22349), (18, -2955), (20, -31760), (28, 60660), (30, -34900), (42, 48640), (44, -32393), (45, -111), (50, 23827), (52, -59648), (66, -12421), (68, 40896), (70, -42137), (78, -18365), (98, 810), (102, -17095), (110, -5631), (117, -5401), (125, -2431), (130, 63818), (153, 5401), (154, 32846), (165, 2431), (170, 19237), (175, 111), (182, -24214), (238, -4866), (242, -2142), (286, -20413), (325, 2049), (338, 17598), (374, -15429), (425, -2049), (429, -2049), (455, 5401), (561, 2049), (595, -5401), (663, 306), (715, 306), (867, -306), (935, -306), (1105, 306), (1445, -306)] := by
  change add (mul [(1, -31577)] (minor tbl 0x4216410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5415410, [(1, 9105)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 18112), (12, 22349), (18, -2955), (20, -31760), (28, 60660), (30, -34900), (42, 48640), (44, -32393), (45, -111), (50, 23827), (52, -5018), (66, -12421), (68, 40896), (70, -42137), (78, -18365), (98, 810), (102, -17095), (110, -5631), (117, -5401), (125, -2431), (130, 63818), (153, 5401), (154, 32846), (165, 2431), (170, 19237), (175, 111), (182, -24214), (238, -4866), (242, -2142), (286, -20413), (325, 2049), (338, -612), (374, -15429), (425, -2049), (429, -2049), (455, 5401), (561, 2049), (595, -5401), (663, 306), (715, 306), (867, -306), (935, -306), (1105, 306), (1445, -306)] := by
  change add (mul [(1, 9105)] (minor tbl 0x5415410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x6315410, [(1, -15429)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 18112), (12, 6920), (18, -2955), (20, -31760), (28, 60660), (30, -34900), (42, 48640), (44, 13894), (45, -111), (50, 23827), (52, -5018), (66, -12421), (68, 10038), (70, -42137), (78, -33794), (98, 810), (102, -1666), (110, 9798), (117, -5401), (125, -2431), (130, 63818), (153, 5401), (154, 32846), (165, 2431), (170, 3808), (175, 111), (182, -24214), (238, -4866), (242, -33000), (286, -4984), (325, 2049), (338, -612), (425, -2049), (429, -2049), (455, 5401), (561, 2049), (595, -5401), (663, 306), (715, 306), (867, -306), (935, -306), (1105, 306), (1445, -306)] := by
  change add (mul [(1, -15429)] (minor tbl 0x6315410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x5315410, [(1, -17431)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 18112), (12, -45373), (18, -2955), (20, -31760), (28, 60660), (30, -34900), (42, 48640), (44, 66187), (45, -111), (50, 23827), (52, -39880), (66, -12421), (68, 10038), (70, -42137), (78, 1068), (98, 810), (102, -1666), (110, 9798), (117, -5401), (125, -2431), (130, 46387), (153, 5401), (154, 32846), (165, 2431), (170, 3808), (175, 111), (182, -24214), (238, -4866), (242, -33000), (286, -4984), (325, 2049), (338, -612), (425, -2049), (429, -2049), (455, 5401), (561, 2049), (595, -5401), (663, 306), (715, 306), (867, -306), (935, -306), (1105, 306), (1445, -306)] := by
  change add (mul [(1, -17431)] (minor tbl 0x5315410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x4315410, [(1, 4235)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 18112), (12, -32668), (18, -2955), (20, -31760), (28, 60660), (30, -34900), (42, 48640), (44, 53482), (45, -111), (50, 23827), (52, -48350), (66, -12421), (68, 10038), (70, -42137), (78, 1068), (98, 810), (102, -1666), (110, 9798), (117, -5401), (125, -2431), (130, 42152), (153, 5401), (154, 32846), (165, 2431), (170, 3808), (175, 111), (182, -24214), (238, -4866), (242, -33000), (286, 3486), (325, 2049), (338, -612), (425, -2049), (429, -2049), (455, 5401), (561, 2049), (595, -5401), (663, 306), (715, 306), (867, -306), (935, -306), (1105, 306), (1445, -306)] := by
  change add (mul [(1, 4235)] (minor tbl 0x4315410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x6215410, [(1, -4866)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 18112), (12, -32668), (18, -2955), (20, -26894), (28, 55794), (30, -34900), (42, 48640), (44, 63214), (45, -111), (50, 23827), (52, -48350), (66, -7555), (68, 306), (70, -42137), (78, 1068), (98, 810), (102, -6532), (110, 66), (117, -5401), (125, -2431), (130, 47018), (153, 5401), (154, 32846), (165, 2431), (170, 8674), (175, 111), (182, -29080), (242, -33000), (286, 3486), (325, 2049), (338, -612), (425, -2049), (429, -2049), (455, 5401), (561, 2049), (595, -5401), (663, 306), (715, 306), (867, -306), (935, -306), (1105, 306), (1445, -306)] := by
  change add (mul [(1, -4866)] (minor tbl 0x6215410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x5215410, [(1, -9139)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 18112), (12, -32668), (18, -2955), (20, 523), (28, 28377), (30, -34900), (42, 48640), (44, 63214), (45, -111), (50, 23827), (52, -66628), (66, -7555), (68, 306), (70, -42137), (78, -8071), (98, 810), (102, -6532), (110, 66), (117, -5401), (125, -2431), (130, 47018), (153, 5401), (154, 32846), (165, 2431), (170, 8674), (175, 111), (182, -10802), (242, -33000), (286, 3486), (325, 2049), (338, -612), (425, -2049), (429, -2049), (455, 5401), (561, 2049), (595, -5401), (663, 306), (715, 306), (867, -306), (935, -306), (1105, 306), (1445, -306)] := by
  change add (mul [(1, -9139)] (minor tbl 0x5215410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x4215410, [(1, -33467)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 18112), (12, -32668), (18, -2955), (20, 100924), (28, -72024), (30, -34900), (42, 48640), (44, 63214), (45, -111), (50, 23827), (52, 306), (66, -7555), (68, 306), (70, -42137), (78, 25396), (98, 810), (102, -6532), (110, 66), (117, -5401), (125, -2431), (130, -19916), (153, 5401), (154, 32846), (165, 2431), (170, 8674), (175, 111), (182, -10802), (242, -33000), (286, 3486), (325, 2049), (338, -612), (425, -2049), (429, -2049), (455, 5401), (561, 2049), (595, -5401), (663, 306), (715, 306), (867, -306), (935, -306), (1105, 306), (1445, -306)] := by
  change add (mul [(1, -33467)] (minor tbl 0x4215410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x6316310, [(1, -153)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 18112), (12, -32668), (18, -2955), (20, 101230), (28, -72024), (30, -34900), (42, 48640), (44, 63214), (45, -111), (50, 23827), (52, 306), (66, -7555), (68, 306), (70, -42443), (78, 25396), (98, 1116), (102, -6532), (110, 66), (117, -5401), (125, -2431), (130, -20222), (153, 5401), (154, 32846), (165, 2431), (170, 8062), (175, 111), (182, -11414), (242, -33000), (286, 3486), (325, 2049), (338, -306), (425, -1743), (429, -2049), (455, 5707), (561, 2049), (595, -5707), (663, 306), (715, 306), (867, -306), (935, -306)] := by
  change add (mul [(1, -153)] (minor tbl 0x6316310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x4316310, [(1, 306)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 18112), (12, -32668), (18, -2955), (20, 101536), (28, -71412), (30, -34900), (42, 48640), (44, 63214), (45, -111), (50, 23521), (52, -306), (66, -7555), (68, 306), (70, -42137), (78, 25396), (98, 1116), (102, -6532), (110, 372), (117, -5401), (125, -2431), (130, -19610), (153, 5401), (154, 32234), (165, 2431), (170, 7144), (175, 111), (182, -11414), (242, -33000), (286, 4098), (325, 2049), (338, -306), (425, -1743), (429, -2049), (455, 5707), (561, 2049), (595, -5707), (663, 306), (867, -306)] := by
  change add (mul [(1, 306)] (minor tbl 0x4316310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x5216310, [(1, -5707)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 23819), (12, -32668), (18, -8662), (20, 84415), (28, -71412), (30, -17779), (42, 48640), (44, 51800), (45, -111), (50, 17814), (52, 16815), (66, 3859), (68, 6013), (70, -42137), (78, 2568), (98, 1116), (102, -6532), (110, 11786), (117, 306), (125, -2431), (130, -19610), (153, -306), (154, 32234), (165, -3276), (170, 1437), (175, 111), (182, -11414), (242, -33000), (255, 5707), (286, 4098), (325, 2049), (338, -306), (425, -1743), (429, -2049), (455, 5707), (561, 2049), (595, -5707), (663, 306), (867, -306)] := by
  change add (mul [(1, -5707)] (minor tbl 0x5216310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x4216310, [(1, -2049)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 25868), (12, -32668), (18, -8662), (20, 78268), (28, -71412), (30, -15730), (42, 48640), (44, 51800), (45, -111), (50, 15765), (52, 22962), (66, 1810), (68, 3964), (70, -42137), (78, -1530), (98, 1116), (102, -2434), (110, 15884), (117, 306), (125, -2431), (130, -19610), (153, -306), (154, 32234), (165, -3276), (170, 3486), (175, 111), (182, -11414), (242, -33000), (255, 5707), (325, 2049), (338, -306), (425, -1743), (455, 5707), (595, -5707), (663, 306), (867, -306)] := by
  change add (mul [(1, -2049)] (minor tbl 0x4216310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4315310, [(1, -306)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 26480), (12, -33280), (18, -8662), (20, 77044), (28, -71412), (30, -16036), (42, 48640), (44, 51188), (45, -111), (50, 16377), (52, 22962), (66, 2422), (68, 3964), (70, -42137), (78, -1530), (98, 1116), (102, -2434), (110, 15578), (117, 306), (125, -2431), (130, -18386), (153, -306), (154, 32234), (165, -3276), (170, 3486), (175, 111), (182, -11414), (242, -33000), (255, 5707), (325, 1743), (338, -306), (425, -1743), (455, 5707), (595, -5707), (663, 306), (867, -306)] := by
  change add (mul [(1, -306)] (minor tbl 0x4315310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x6215310, [(1, 5707)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 20773), (12, -27573), (18, -8662), (20, 77044), (28, -59998), (30, -21743), (42, 54347), (44, 62602), (45, -111), (50, 16377), (52, 5841), (66, -8992), (68, -1743), (70, -36430), (78, -1530), (98, -10298), (102, 3273), (110, 4164), (117, 306), (125, -2431), (130, -6972), (153, -306), (154, 32234), (165, 2431), (170, 3486), (175, 111), (242, -33000), (325, 1743), (338, -306), (425, -1743), (663, 306), (867, -306)] := by
  change add (mul [(1, 5707)] (minor tbl 0x6215310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x5215310, [(1, 22743)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, -92942), (12, 63399), (18, 14081), (20, 122530), (28, -14512), (30, -67229), (42, 8861), (44, 62602), (45, -111), (50, 16377), (52, 5841), (66, -8992), (68, -1743), (70, -13687), (78, -1530), (98, -10298), (102, 3273), (110, 4164), (117, 306), (125, -2431), (130, -6972), (153, -306), (154, 32234), (165, 2431), (170, 3486), (175, 111), (242, -33000), (325, 1743), (338, -306), (425, -1743), (663, 306), (867, -306)] := by
  change add (mul [(1, 22743)] (minor tbl 0x5215310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x4215310, [(1, 16117)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, -173527), (12, 95633), (18, 14081), (20, 154764), (28, 17722), (30, -99463), (42, 8861), (44, 94836), (45, -111), (50, 16377), (52, 38075), (66, 7125), (68, -1743), (70, 2430), (78, -33764), (98, -10298), (102, 3273), (110, 4164), (117, 306), (125, -2431), (130, -39206), (153, -306), (165, 2431), (170, 3486), (175, 111), (195, 16117), (242, -33000), (325, 1743), (338, -306), (425, -1743), (663, 306), (867, -306)] := by
  change add (mul [(1, 16117)] (minor tbl 0x4215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x3215310, [(1, 111)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, -173749), (12, 96077), (18, 13859), (20, 154431), (28, 17722), (30, -99907), (42, 8861), (44, 94836), (50, 16599), (52, 38075), (66, 7125), (68, -1743), (70, 2874), (78, -33764), (98, -10298), (102, 3273), (110, 4164), (117, 306), (125, -2431), (130, -39206), (153, -306), (165, 2431), (170, 3486), (195, 16117), (242, -33000), (325, 1743), (338, -306), (425, -1743), (663, 306), (867, -306)] := by
  change add (mul [(1, 111)] (minor tbl 0x3215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4314310, [(1, -16500)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, -140749), (12, 96077), (18, 13859), (20, 88431), (28, 17722), (30, -99907), (42, 8861), (44, 28836), (50, 49599), (52, 38075), (66, 7125), (68, -1743), (70, 2874), (78, -33764), (98, -10298), (102, 3273), (110, -28836), (117, 306), (125, -2431), (130, -39206), (153, -306), (165, 2431), (170, 3486), (195, 16117), (325, 1743), (338, -306), (425, -1743), (663, 306), (867, -306)] := by
  change add (mul [(1, -16500)] (minor tbl 0x4314310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x6214310, [(1, 1743)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, -142492), (12, 97820), (18, 13859), (20, 88431), (28, 21208), (30, -101650), (42, 10604), (44, 28836), (50, 51342), (52, 32846), (66, 7125), (70, -612), (78, -33764), (98, -10298), (102, 1530), (110, -28836), (117, 306), (125, -2431), (130, -32234), (153, -306), (165, 2431), (195, 16117), (338, -306), (663, 306), (867, -306)] := by
  change add (mul [(1, 1743)] (minor tbl 0x6214310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x5214310, [(1, -16117)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, -61907), (12, 33352), (18, -2258), (20, 23963), (28, 21208), (30, -37182), (42, 10604), (44, 28836), (50, 35225), (52, 612), (66, 7125), (70, -612), (78, -1530), (98, -10298), (102, 1530), (110, -28836), (117, 306), (125, -2431), (153, -306), (165, 2431), (338, -306), (663, 306), (867, -306)] := by
  change add (mul [(1, -16117)] (minor tbl 0x5214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x4214310, [(1, -11987)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, -1972), (12, 9378), (18, -2258), (20, -23985), (28, 21208), (30, -13208), (42, 10604), (44, 4862), (50, 23238), (52, 612), (66, -4862), (70, -612), (78, -1530), (98, -10298), (102, 1530), (110, -4862), (117, 306), (125, -2431), (153, -306), (165, 2431), (338, -306), (663, 306), (867, -306)] := by
  change add (mul [(1, -11987)] (minor tbl 0x4214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x3214310, [(1, -2431)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 2890), (12, 4516), (18, -2258), (20, -16692), (28, 21208), (30, -8346), (42, 10604), (50, 8652), (52, 612), (70, -612), (78, -1530), (98, -10298), (102, 1530), (117, 306), (153, -306), (338, -306), (663, 306), (867, -306)] := by
  change add (mul [(1, -2431)] (minor tbl 0x3214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x6216210, [(1, -153)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 2890), (12, 4822), (18, -2258), (20, -16692), (28, 21208), (30, -8652), (42, 10604), (50, 8958), (52, 612), (70, -612), (78, -1836), (98, -10298), (102, 918), (117, 306), (130, -612), (195, 306), (255, -306)] := by
  change add (mul [(1, -153)] (minor tbl 0x6216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x4216210, [(1, 306)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 2890), (12, 5128), (18, -2564), (20, -16080), (28, 21208), (30, -8040), (42, 10604), (50, 8346), (70, -612), (78, -1224), (98, -10298), (117, 306)] := by
  change add (mul [(1, 306)] (minor tbl 0x4216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, -5149)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 13188), (12, -15468), (18, 7734), (20, -16080), (28, 612), (30, -8040), (42, 306), (50, 8346), (70, -612), (78, -1224), (117, 306)] := by
  change add (mul [(1, -5149)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x4215210, [(1, -306)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 13800), (12, -16692), (18, 8346), (20, -16692), (30, -8346), (50, 8346)] := by
  change add (mul [(1, -306)] (minor tbl 0x4215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 4173)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 5454)] := by
  change add (mul [(1, 4173)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x4d5989a140470000, scale := 5454,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 5454) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes652364

#print axioms Core4Spokes652364.all_checked
#print axioms Core4Spokes652364.no_realization

namespace Core4Spokes652634

private abbrev tbl := table 7 7 0x477189a140470000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(8, 2), (12, 3), (18, -2), (20, -4), (30, 4), (50, 2), (66, -4), (75, -1), (99, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x3216210 = [(12, 1), (18, -1), (20, -2), (30, 3), (50, 2), (52, 2), (75, -1), (78, 1), (102, -3), (130, -2), (255, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x5216210 = [(12, 1), (18, -1), (20, 2), (30, 1), (42, 1), (52, -2), (66, -4), (70, -2), (78, 2), (99, 1), (102, 1), (153, -1), (182, 2), (273, -1), (357, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x6216210 = [(12, -2), (30, 2), (50, -2), (78, 2), (102, 4), (130, 4), (153, -2), (195, -2), (255, 2), (338, -2), (663, 2), (867, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x3214310 = [(8, -2), (12, 2), (20, -3), (30, -2), (44, 2), (50, 6), (66, -2), (110, -2), (125, -1), (165, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_9 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x6214310 = [(8, -1), (12, 1), (28, 2), (30, -1), (42, -2), (50, 1), (52, -3), (68, 1), (70, -2), (102, 2), (105, 1), (130, 4), (170, -2), (255, -1), (325, -1), (425, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_12 : minor tbl 0x3215310 = [(8, -2), (12, 4), (18, -2), (20, -3), (30, -4), (45, 1), (50, 2), (70, 4), (175, -1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x6215310 = [(8, -1), (12, 1), (30, -1), (44, 2), (52, -3), (66, -2), (68, 1), (70, 1), (102, 2), (110, -2), (130, 2), (165, 1), (182, 2), (238, -2), (255, -1), (455, -1), (595, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x3216310 = [(20, -1), (30, -1), (50, 5), (52, -2), (68, 2), (78, 2), (102, -2), (125, -1), (130, -1), (170, -3), (425, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x4216310 = [(8, -1), (20, 3), (28, 2), (30, -1), (42, -2), (50, 1), (52, -3), (66, 1), (68, -1), (70, -2), (78, 2), (105, 1), (110, -2), (170, 1), (255, -1), (286, 2), (429, -1), (561, 1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x5216310 = [(8, -1), (18, 1), (20, 3), (30, -3), (44, 2), (50, 1), (52, -3), (66, -2), (68, -1), (78, 4), (110, -2), (117, -1), (153, 1), (165, 1), (170, 1), (255, -1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x6216310 = [(8, 1), (12, -1), (20, -1), (50, 1), (52, -2), (68, -2), (78, 1), (102, 3), (130, 3), (255, -2), (325, -1), (338, -1), (425, 1), (578, 1), (1105, 1), (1445, -1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x4316310 = [(20, 1), (50, -1), (52, -2), (68, 2), (70, -4), (110, 1), (130, 2), (170, 2), (175, 1), (286, 2), (374, -2), (425, -1), (715, -1), (935, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x6316310 = [(20, -2), (130, 2), (170, 6), (338, -2), (425, -2), (442, 4), (578, -2)] := by decide +kernel
private theorem minor_23 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_25 : minor tbl 0x6215410 = [(20, -1), (28, 3), (42, 1), (44, -2), (66, -1), (98, -2), (110, 2), (130, -1), (170, -1), (182, 1), (238, 1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_27 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x6315410 = [(12, 1), (28, 2), (42, -2), (44, -3), (70, 1), (78, 1), (102, 1), (110, -1), (242, 2), (286, -1), (374, -1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_30 : minor tbl 0x4216410 = [(8, 1), (12, -1), (20, 2), (28, -2), (42, -1), (52, -2), (68, 1), (70, 2), (78, 2), (102, -1), (130, -1), (170, -1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x5216410 = [(8, 1), (12, -1), (20, 2), (44, -2), (52, -2), (66, -1), (68, 1), (78, 3), (102, -1), (110, 2), (130, -3), (170, -1), (338, 2), (507, -1), (663, 1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x6216410 = [(8, -1), (12, -1), (20, 2), (42, 1), (52, 1), (68, 2), (70, -2), (78, 1), (130, -1), (170, -1), (182, 2), (273, -1), (338, -2), (357, 1), (442, 1), (578, -1), (663, 1), (845, 1), (867, -1), (1105, -2), (1445, 1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x4316410 = [(8, 1), (20, -1), (28, -2), (44, -1), (52, -2), (68, 4), (70, -1), (130, 2), (154, 2), (170, -1), (286, -1), (374, -1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x5316410 = [(8, 1), (20, -1), (44, -3), (52, -2), (68, 4), (110, -1), (130, 3), (170, -1), (242, 2), (286, -1), (338, 2), (374, -1), (442, -2), (845, -1), (1105, 1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x5416410 = [(28, 3), (44, -3), (52, 1), (182, -2), (338, 1), (442, 1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x6416410 = [(8, -2), (28, 2), (52, 2), (68, 2), (98, -2), (182, 2), (238, 2), (338, -2), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_37 : minor tbl 0x5216510 = [(8, 1), (12, -1), (20, 3), (28, -1), (44, -2), (52, -2), (66, -1), (68, 1), (78, 2), (102, -1), (154, 2), (182, -1), (238, -1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x5316510 = [(8, 1), (12, -1), (20, -1), (44, -2), (52, -2), (66, 2), (68, 4), (78, -1), (102, -1), (110, -1), (130, 2), (170, -1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x6316510 = [(8, -1), (12, 1), (20, -1), (52, 1), (68, 3), (78, -2), (102, -2), (110, 1), (130, 1), (286, 2), (338, -2), (374, -2), (442, 2), (507, 1), (663, -2), (715, -1), (867, 1), (935, 1), (1105, 1), (1445, -1)] := by decide +kernel
private theorem minor_40 : minor tbl 0x5416510 = [(28, 3), (44, -3), (52, -1), (286, 2), (338, -1), (442, -1)] := by decide +kernel
private theorem minor_41 : minor tbl 0x6516510 = [(8, -2), (44, 2), (52, 2), (68, 2), (242, -2), (286, 2), (338, -2), (374, 2), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_42 : minor tbl 0x4314320 = [(8, 2), (20, -4), (44, 3), (50, 2), (66, -4), (110, 4), (242, -2), (275, -1), (363, 1)] := by decide +kernel
private theorem minor_43 : minor tbl 0x5314320 = [(8, 2), (12, 3), (18, -2), (20, -2), (28, -2), (52, -2), (66, -4), (70, 2), (78, 2), (99, 1), (110, 2), (130, -1), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_44 : minor tbl 0x5414320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, 2), (130, -4), (154, -1), (286, 2), (325, 1), (429, -1)] := by decide +kernel
private theorem minor_45 : minor tbl 0x6414320 = [(20, -1), (42, 2), (44, -1), (50, 1), (66, 1), (68, 2), (70, -4), (102, -2), (110, -1), (154, 2), (170, 2), (175, 1), (231, -1), (374, -1), (425, -1), (561, 1)] := by decide +kernel
private theorem minor_46 : minor tbl 0x6514320 = [(12, -1), (18, 1), (20, -2), (28, 1), (30, -1), (42, 4), (50, 2), (63, -1), (68, 2), (70, -3), (78, -1), (98, -2), (102, -3), (130, 3), (153, 1), (238, 2), (245, 1), (325, -1), (442, -2), (595, -1), (1105, 1)] := by decide +kernel
private theorem minor_47 : minor tbl 0x4215320 = [(8, -2), (12, 2), (20, -3), (42, -2), (44, 2), (50, 2), (52, 2), (66, -2), (70, 4), (78, 1), (130, -2), (154, -2), (175, -1), (231, 1)] := by decide +kernel
private theorem minor_48 : minor tbl 0x5215320 = [(8, -2), (12, 4), (18, -2), (28, -3), (42, -4), (63, 1), (70, 4), (98, 2), (245, -1)] := by decide +kernel
private theorem minor_49 : minor tbl 0x6215320 = [(8, -1), (12, 1), (20, -3), (42, -1), (44, 2), (50, 2), (66, 1), (68, 1), (70, 3), (102, -1), (110, -2), (175, -1), (238, -2), (595, 1)] := by decide +kernel
private theorem minor_50 : minor tbl 0x5415320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, -4), (117, 1), (130, 2), (154, -1), (182, 2), (455, -1)] := by decide +kernel
private theorem minor_51 : minor tbl 0x6415320 = [(20, -1), (44, -1), (50, 1), (66, 3), (68, 2), (78, -1), (102, -2), (110, -5), (130, 3), (170, 2), (242, 2), (275, 1), (325, -1), (363, -1), (374, -1), (425, -1), (442, -2), (561, 1), (1105, 1)] := by decide +kernel
private theorem minor_52 : minor tbl 0x6515320 = [(12, -1), (18, 1), (20, -2), (28, 1), (30, -1), (50, 2), (66, 4), (68, 2), (70, -1), (99, -1), (102, -3), (110, -2), (153, 1), (154, -2), (238, 2), (385, 1), (595, -1)] := by decide +kernel
private theorem minor_53 : minor tbl 0x4325320 = [(8, -2), (12, 2), (20, 2), (28, 2), (30, 1), (44, 2), (52, -3), (66, -2), (70, -2), (154, 1)] := by decide +kernel
private theorem minor_54 : minor tbl 0x3216320 = [(8, -1), (12, 1), (20, 3), (30, -2), (50, 1), (52, -3), (68, 1), (102, 2), (170, -1)] := by decide +kernel
private theorem minor_55 : minor tbl 0x5216320 = [(12, 1), (18, -1), (28, -1), (30, -4), (44, 2), (45, 1), (50, 2), (52, -2), (66, 1), (70, 3), (78, 2), (102, 1), (110, -2), (153, -1), (175, -1), (182, -1), (238, -1), (595, 1)] := by decide +kernel

private def tail_56 : List WeightedMinor := []
private theorem value_56 : sumTerms tbl tail_56 = [] := rfl
private def tail_55 : List WeightedMinor := (0x5216320, [(1, -630)]) :: tail_56
private theorem value_55 : sumTerms tbl tail_55 = [(12, -630), (18, 630), (28, 630), (30, 2520), (44, -1260), (45, -630), (50, -1260), (52, 1260), (66, -630), (70, -1890), (78, -1260), (102, -630), (110, 1260), (153, 630), (175, 630), (182, 630), (238, 630), (595, -630)] := by
  change add (mul [(1, -630)] (minor tbl 0x5216320)) (sumTerms tbl tail_56) = _
  rw [minor_55, value_56] <;> decide +kernel
private def tail_54 : List WeightedMinor := (0x3216320, [(1, 426)]) :: tail_55
private theorem value_54 : sumTerms tbl tail_54 = [(8, -426), (12, -204), (18, 630), (20, 1278), (28, 630), (30, 1668), (44, -1260), (45, -630), (50, -834), (52, -18), (66, -630), (68, 426), (70, -1890), (78, -1260), (102, 222), (110, 1260), (153, 630), (170, -426), (175, 630), (182, 630), (238, 630), (595, -630)] := by
  change add (mul [(1, 426)] (minor tbl 0x3216320)) (sumTerms tbl tail_55) = _
  rw [minor_54, value_55] <;> decide +kernel
private def tail_53 : List WeightedMinor := (0x4325320, [(1, -42)]) :: tail_54
private theorem value_53 : sumTerms tbl tail_53 = [(8, -342), (12, -288), (18, 630), (20, 1194), (28, 546), (30, 1626), (44, -1344), (45, -630), (50, -834), (52, 108), (66, -546), (68, 426), (70, -1806), (78, -1260), (102, 222), (110, 1260), (153, 630), (154, -42), (170, -426), (175, 630), (182, 630), (238, 630), (595, -630)] := by
  change add (mul [(1, -42)] (minor tbl 0x4325320)) (sumTerms tbl tail_54) = _
  rw [minor_53, value_54] <;> decide +kernel
private def tail_52 : List WeightedMinor := (0x6515320, [(1, 1101)]) :: tail_53
private theorem value_52 : sumTerms tbl tail_52 = [(8, -342), (12, -1389), (18, 1731), (20, -1008), (28, 1647), (30, 525), (44, -1344), (45, -630), (50, 1368), (52, 108), (66, 3858), (68, 2628), (70, -2907), (78, -1260), (99, -1101), (102, -3081), (110, -942), (153, 1731), (154, -2244), (170, -426), (175, 630), (182, 630), (238, 2832), (385, 1101), (595, -1731)] := by
  change add (mul [(1, 1101)] (minor tbl 0x6515320)) (sumTerms tbl tail_53) = _
  rw [minor_52, value_53] <;> decide +kernel
private def tail_51 : List WeightedMinor := (0x6415320, [(1, 1581)]) :: tail_52
private theorem value_51 : sumTerms tbl tail_51 = [(8, -342), (12, -1389), (18, 1731), (20, -2589), (28, 1647), (30, 525), (44, -2925), (45, -630), (50, 2949), (52, 108), (66, 8601), (68, 5790), (70, -2907), (78, -2841), (99, -1101), (102, -6243), (110, -8847), (130, 4743), (153, 1731), (154, -2244), (170, 2736), (175, 630), (182, 630), (238, 2832), (242, 3162), (275, 1581), (325, -1581), (363, -1581), (374, -1581), (385, 1101), (425, -1581), (442, -3162), (561, 1581), (595, -1731), (1105, 1581)] := by
  change add (mul [(1, 1581)] (minor tbl 0x6415320)) (sumTerms tbl tail_52) = _
  rw [minor_51, value_52] <;> decide +kernel
private def tail_50 : List WeightedMinor := (0x5415320, [(1, -6)]) :: tail_51
private theorem value_50 : sumTerms tbl tail_50 = [(8, -342), (12, -1401), (18, 1743), (20, -2601), (28, 1659), (30, 519), (44, -2913), (45, -630), (50, 2961), (52, 108), (66, 8589), (68, 5790), (70, -2919), (78, -2817), (99, -1101), (102, -6243), (110, -8847), (117, -6), (130, 4731), (153, 1731), (154, -2238), (170, 2736), (175, 630), (182, 618), (238, 2832), (242, 3162), (275, 1581), (325, -1581), (363, -1581), (374, -1581), (385, 1101), (425, -1581), (442, -3162), (455, 6), (561, 1581), (595, -1731), (1105, 1581)] := by
  change add (mul [(1, -6)] (minor tbl 0x5415320)) (sumTerms tbl tail_51) = _
  rw [minor_50, value_51] <;> decide +kernel
private def tail_49 : List WeightedMinor := (0x6215320, [(1, 144)]) :: tail_50
private theorem value_49 : sumTerms tbl tail_49 = [(8, -486), (12, -1257), (18, 1743), (20, -3033), (28, 1659), (30, 519), (42, -144), (44, -2625), (45, -630), (50, 3249), (52, 108), (66, 8733), (68, 5934), (70, -2487), (78, -2817), (99, -1101), (102, -6387), (110, -9135), (117, -6), (130, 4731), (153, 1731), (154, -2238), (170, 2736), (175, 486), (182, 618), (238, 2544), (242, 3162), (275, 1581), (325, -1581), (363, -1581), (374, -1581), (385, 1101), (425, -1581), (442, -3162), (455, 6), (561, 1581), (595, -1587), (1105, 1581)] := by
  change add (mul [(1, 144)] (minor tbl 0x6215320)) (sumTerms tbl tail_50) = _
  rw [minor_49, value_50] <;> decide +kernel
private def tail_48 : List WeightedMinor := (0x5215320, [(1, -1581)]) :: tail_49
private theorem value_48 : sumTerms tbl tail_48 = [(8, 2676), (12, -7581), (18, 4905), (20, -3033), (28, 6402), (30, 519), (42, 6180), (44, -2625), (45, -630), (50, 3249), (52, 108), (63, -1581), (66, 8733), (68, 5934), (70, -8811), (78, -2817), (98, -3162), (99, -1101), (102, -6387), (110, -9135), (117, -6), (130, 4731), (153, 1731), (154, -2238), (170, 2736), (175, 486), (182, 618), (238, 2544), (242, 3162), (245, 1581), (275, 1581), (325, -1581), (363, -1581), (374, -1581), (385, 1101), (425, -1581), (442, -3162), (455, 6), (561, 1581), (595, -1587), (1105, 1581)] := by
  change add (mul [(1, -1581)] (minor tbl 0x5215320)) (sumTerms tbl tail_49) = _
  rw [minor_48, value_49] <;> decide +kernel
private def tail_47 : List WeightedMinor := (0x4215320, [(1, -741)]) :: tail_48
private theorem value_47 : sumTerms tbl tail_47 = [(8, 4158), (12, -9063), (18, 4905), (20, -810), (28, 6402), (30, 519), (42, 7662), (44, -4107), (45, -630), (50, 1767), (52, -1374), (63, -1581), (66, 10215), (68, 5934), (70, -11775), (78, -3558), (98, -3162), (99, -1101), (102, -6387), (110, -9135), (117, -6), (130, 6213), (153, 1731), (154, -756), (170, 2736), (175, 1227), (182, 618), (231, -741), (238, 2544), (242, 3162), (245, 1581), (275, 1581), (325, -1581), (363, -1581), (374, -1581), (385, 1101), (425, -1581), (442, -3162), (455, 6), (561, 1581), (595, -1587), (1105, 1581)] := by
  change add (mul [(1, -741)] (minor tbl 0x4215320)) (sumTerms tbl tail_48) = _
  rw [minor_47, value_48] <;> decide +kernel
private def tail_46 : List WeightedMinor := (0x6514320, [(1, -1581)]) :: tail_47
private theorem value_46 : sumTerms tbl tail_46 = [(8, 4158), (12, -7482), (18, 3324), (20, 2352), (28, 4821), (30, 2100), (42, 1338), (44, -4107), (45, -630), (50, -1395), (52, -1374), (66, 10215), (68, 2772), (70, -7032), (78, -1977), (99, -1101), (102, -1644), (110, -9135), (117, -6), (130, 1470), (153, 150), (154, -756), (170, 2736), (175, 1227), (182, 618), (231, -741), (238, -618), (242, 3162), (275, 1581), (363, -1581), (374, -1581), (385, 1101), (425, -1581), (455, 6), (561, 1581), (595, -6)] := by
  change add (mul [(1, -1581)] (minor tbl 0x6514320)) (sumTerms tbl tail_47) = _
  rw [minor_46, value_47] <;> decide +kernel
private def tail_45 : List WeightedMinor := (0x6414320, [(1, -741)]) :: tail_46
private theorem value_45 : sumTerms tbl tail_45 = [(8, 4158), (12, -7482), (18, 3324), (20, 3093), (28, 4821), (30, 2100), (42, -144), (44, -3366), (45, -630), (50, -2136), (52, -1374), (66, 9474), (68, 1290), (70, -4068), (78, -1977), (99, -1101), (102, -162), (110, -8394), (117, -6), (130, 1470), (153, 150), (154, -2238), (170, 1254), (175, 486), (182, 618), (238, -618), (242, 3162), (275, 1581), (363, -1581), (374, -840), (385, 1101), (425, -840), (455, 6), (561, 840), (595, -6)] := by
  change add (mul [(1, -741)] (minor tbl 0x6414320)) (sumTerms tbl tail_46) = _
  rw [minor_45, value_46] <;> decide +kernel
private def tail_44 : List WeightedMinor := (0x5414320, [(1, 840)]) :: tail_45
private theorem value_44 : sumTerms tbl tail_44 = [(8, 4158), (12, -5802), (18, 1644), (20, 4773), (28, 3141), (30, 2940), (42, -144), (44, -5046), (45, -630), (50, -3816), (52, -1374), (66, 11154), (68, 1290), (70, -2388), (78, -297), (99, -1101), (102, -162), (110, -8394), (117, -6), (130, -1890), (153, 150), (154, -3078), (170, 1254), (175, 486), (182, 618), (238, -618), (242, 3162), (275, 1581), (286, 1680), (325, 840), (363, -1581), (374, -840), (385, 1101), (425, -840), (429, -840), (455, 6), (561, 840), (595, -6)] := by
  change add (mul [(1, 840)] (minor tbl 0x5414320)) (sumTerms tbl tail_45) = _
  rw [minor_44, value_45] <;> decide +kernel
private def tail_43 : List WeightedMinor := (0x5314320, [(1, 1101)]) :: tail_44
private theorem value_43 : sumTerms tbl tail_43 = [(8, 6360), (12, -2499), (18, -558), (20, 2571), (28, 939), (30, 2940), (42, -144), (44, -5046), (45, -630), (50, -3816), (52, -3576), (66, 6750), (68, 1290), (70, -186), (78, 1905), (102, -162), (110, -6192), (117, -6), (130, -2991), (153, 150), (154, -876), (170, 1254), (175, 486), (182, 618), (238, -618), (242, 3162), (275, 1581), (286, 1680), (325, 840), (363, -1581), (374, -840), (425, -840), (429, -840), (455, 6), (561, 840), (595, -6)] := by
  change add (mul [(1, 1101)] (minor tbl 0x5314320)) (sumTerms tbl tail_44) = _
  rw [minor_43, value_44] <;> decide +kernel
private def tail_42 : List WeightedMinor := (0x4314320, [(1, 1581)]) :: tail_43
private theorem value_42 : sumTerms tbl tail_42 = [(8, 9522), (12, -2499), (18, -558), (20, -3753), (28, 939), (30, 2940), (42, -144), (44, -303), (45, -630), (50, -654), (52, -3576), (66, 426), (68, 1290), (70, -186), (78, 1905), (102, -162), (110, 132), (117, -6), (130, -2991), (153, 150), (154, -876), (170, 1254), (175, 486), (182, 618), (238, -618), (286, 1680), (325, 840), (374, -840), (425, -840), (429, -840), (455, 6), (561, 840), (595, -6)] := by
  change add (mul [(1, 1581)] (minor tbl 0x4314320)) (sumTerms tbl tail_43) = _
  rw [minor_42, value_43] <;> decide +kernel
private def tail_41 : List WeightedMinor := (0x6516510, [(1, -684)]) :: tail_42
private theorem value_41 : sumTerms tbl tail_41 = [(8, 10890), (12, -2499), (18, -558), (20, -3753), (28, 939), (30, 2940), (42, -144), (44, -1671), (45, -630), (50, -654), (52, -4944), (66, 426), (68, -78), (70, -186), (78, 1905), (102, -162), (110, 132), (117, -6), (130, -2991), (153, 150), (154, -876), (170, 1254), (175, 486), (182, 618), (238, -618), (242, 1368), (286, 312), (325, 840), (338, 1368), (374, -2208), (425, -840), (429, -840), (442, -1368), (455, 6), (561, 840), (578, 1368), (595, -6)] := by
  change add (mul [(1, -684)] (minor tbl 0x6516510)) (sumTerms tbl tail_42) = _
  rw [minor_41, value_42] <;> decide +kernel
private def tail_40 : List WeightedMinor := (0x5416510, [(1, -1227)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(8, 10890), (12, -2499), (18, -558), (20, -3753), (28, -2742), (30, 2940), (42, -144), (44, 2010), (45, -630), (50, -654), (52, -3717), (66, 426), (68, -78), (70, -186), (78, 1905), (102, -162), (110, 132), (117, -6), (130, -2991), (153, 150), (154, -876), (170, 1254), (175, 486), (182, 618), (238, -618), (242, 1368), (286, -2142), (325, 840), (338, 2595), (374, -2208), (425, -840), (429, -840), (442, -141), (455, 6), (561, 840), (578, 1368), (595, -6)] := by
  change add (mul [(1, -1227)] (minor tbl 0x5416510)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x6316510, [(1, -144)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(8, 11034), (12, -2643), (18, -558), (20, -3609), (28, -2742), (30, 2940), (42, -144), (44, 2010), (45, -630), (50, -654), (52, -3861), (66, 426), (68, -510), (70, -186), (78, 2193), (102, 126), (110, -12), (117, -6), (130, -3135), (153, 150), (154, -876), (170, 1254), (175, 486), (182, 618), (238, -618), (242, 1368), (286, -2430), (325, 840), (338, 2883), (374, -1920), (425, -840), (429, -840), (442, -429), (455, 6), (507, -144), (561, 840), (578, 1368), (595, -6), (663, 288), (715, 144), (867, -144), (935, -144), (1105, -144), (1445, 144)] := by
  change add (mul [(1, -144)] (minor tbl 0x6316510)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x5316510, [(1, 870)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, 11904), (12, -3513), (18, -558), (20, -4479), (28, -2742), (30, 2940), (42, -144), (44, 270), (45, -630), (50, -654), (52, -5601), (66, 2166), (68, 2970), (70, -186), (78, 1323), (102, -744), (110, -882), (117, -6), (130, -1395), (153, 150), (154, -876), (170, 384), (175, 486), (182, 618), (238, -618), (242, 1368), (286, -2430), (325, 840), (338, 2883), (374, -1920), (425, -840), (429, -840), (442, -429), (455, 6), (507, -144), (561, 840), (578, 1368), (595, -6), (663, 288), (715, 144), (867, -144), (935, -144), (1105, -144), (1445, 144)] := by
  change add (mul [(1, 870)] (minor tbl 0x5316510)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x5216510, [(1, 2406)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, 14310), (12, -5919), (18, -558), (20, 2739), (28, -5148), (30, 2940), (42, -144), (44, -4542), (45, -630), (50, -654), (52, -10413), (66, -240), (68, 5376), (70, -186), (78, 6135), (102, -3150), (110, -882), (117, -6), (130, -1395), (153, 150), (154, 3936), (170, 384), (175, 486), (182, -1788), (238, -3024), (242, 1368), (286, -2430), (325, 840), (338, 2883), (374, -1920), (425, -840), (429, -840), (442, -429), (455, 6), (507, -144), (561, 840), (578, 1368), (595, -6), (663, 288), (715, 144), (867, -144), (935, -144), (1105, -144), (1445, 144)] := by
  change add (mul [(1, 2406)] (minor tbl 0x5216510)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x6416410, [(1, 864)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, 12582), (12, -5919), (18, -558), (20, 2739), (28, -3420), (30, 2940), (42, -144), (44, -4542), (45, -630), (50, -654), (52, -8685), (66, -240), (68, 7104), (70, -186), (78, 6135), (98, -1728), (102, -3150), (110, -882), (117, -6), (130, -1395), (153, 150), (154, 3936), (170, 384), (175, 486), (182, -60), (238, -1296), (242, 1368), (286, -2430), (325, 840), (338, 1155), (374, -1920), (425, -840), (429, -840), (442, 1299), (455, 6), (507, -144), (561, 840), (578, -360), (595, -6), (663, 288), (715, 144), (867, -144), (935, -144), (1105, -144), (1445, 144)] := by
  change add (mul [(1, 864)] (minor tbl 0x6416410)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x5416410, [(1, -939)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, 12582), (12, -5919), (18, -558), (20, 2739), (28, -6237), (30, 2940), (42, -144), (44, -1725), (45, -630), (50, -654), (52, -9624), (66, -240), (68, 7104), (70, -186), (78, 6135), (98, -1728), (102, -3150), (110, -882), (117, -6), (130, -1395), (153, 150), (154, 3936), (170, 384), (175, 486), (182, 1818), (238, -1296), (242, 1368), (286, -2430), (325, 840), (338, 216), (374, -1920), (425, -840), (429, -840), (442, 360), (455, 6), (507, -144), (561, 840), (578, -360), (595, -6), (663, 288), (715, 144), (867, -144), (935, -144), (1105, -144), (1445, 144)] := by
  change add (mul [(1, -939)] (minor tbl 0x5416410)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x5316410, [(1, -72)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 12510), (12, -5919), (18, -558), (20, 2811), (28, -6237), (30, 2940), (42, -144), (44, -1509), (45, -630), (50, -654), (52, -9480), (66, -240), (68, 6816), (70, -186), (78, 6135), (98, -1728), (102, -3150), (110, -810), (117, -6), (130, -1611), (153, 150), (154, 3936), (170, 456), (175, 486), (182, 1818), (238, -1296), (242, 1224), (286, -2358), (325, 840), (338, 72), (374, -1848), (425, -840), (429, -840), (442, 504), (455, 6), (507, -144), (561, 840), (578, -360), (595, -6), (663, 288), (715, 144), (845, 72), (867, -144), (935, -144), (1105, -216), (1445, 144)] := by
  change add (mul [(1, -72)] (minor tbl 0x5316410)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x4316410, [(1, -1662)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 10848), (12, -5919), (18, -558), (20, 4473), (28, -2913), (30, 2940), (42, -144), (44, 153), (45, -630), (50, -654), (52, -6156), (66, -240), (68, 168), (70, 1476), (78, 6135), (98, -1728), (102, -3150), (110, -810), (117, -6), (130, -4935), (153, 150), (154, 612), (170, 2118), (175, 486), (182, 1818), (238, -1296), (242, 1224), (286, -696), (325, 840), (338, 72), (374, -186), (425, -840), (429, -840), (442, 504), (455, 6), (507, -144), (561, 840), (578, -360), (595, -6), (663, 288), (715, 144), (845, 72), (867, -144), (935, -144), (1105, -216), (1445, 144)] := by
  change add (mul [(1, -1662)] (minor tbl 0x4316410)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x6216410, [(1, -72)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 10920), (12, -5847), (18, -558), (20, 4329), (28, -2913), (30, 2940), (42, -216), (44, 153), (45, -630), (50, -654), (52, -6228), (66, -240), (68, 24), (70, 1620), (78, 6063), (98, -1728), (102, -3150), (110, -810), (117, -6), (130, -4863), (153, 150), (154, 612), (170, 2190), (175, 486), (182, 1674), (238, -1296), (242, 1224), (273, 72), (286, -696), (325, 840), (338, 216), (357, -72), (374, -186), (425, -840), (429, -840), (442, 432), (455, 6), (507, -144), (561, 840), (578, -288), (595, -6), (663, 216), (715, 144), (867, -72), (935, -144), (1105, -72), (1445, 72)] := by
  change add (mul [(1, -72)] (minor tbl 0x6216410)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x5216410, [(1, -144)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, 10776), (12, -5703), (18, -558), (20, 4041), (28, -2913), (30, 2940), (42, -216), (44, 441), (45, -630), (50, -654), (52, -5940), (66, -96), (68, -120), (70, 1620), (78, 5631), (98, -1728), (102, -3006), (110, -1098), (117, -6), (130, -4431), (153, 150), (154, 612), (170, 2334), (175, 486), (182, 1674), (238, -1296), (242, 1224), (273, 72), (286, -696), (325, 840), (338, -72), (357, -72), (374, -186), (425, -840), (429, -840), (442, 432), (455, 6), (561, 840), (578, -288), (595, -6), (663, 72), (715, 144), (867, -72), (935, -144), (1105, -72), (1445, 72)] := by
  change add (mul [(1, -144)] (minor tbl 0x5216410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x4216410, [(1, -1572)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 9204), (12, -4131), (18, -558), (20, 897), (28, 231), (30, 2940), (42, 1356), (44, 441), (45, -630), (50, -654), (52, -2796), (66, -96), (68, -1692), (70, -1524), (78, 2487), (98, -1728), (102, -1434), (110, -1098), (117, -6), (130, -2859), (153, 150), (154, 612), (170, 3906), (175, 486), (182, 1674), (238, -1296), (242, 1224), (273, 72), (286, -696), (325, 840), (338, -72), (357, -72), (374, -186), (425, -840), (429, -840), (442, 432), (455, 6), (561, 840), (578, -288), (595, -6), (663, 72), (715, 144), (867, -72), (935, -144), (1105, -72), (1445, 72)] := by
  change add (mul [(1, -1572)] (minor tbl 0x4216410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x5415410, [(1, 72)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 9204), (12, -4131), (18, -558), (20, 897), (28, 231), (30, 2940), (42, 1356), (44, 441), (45, -630), (50, -654), (52, -2364), (66, -96), (68, -1692), (70, -1524), (78, 2487), (98, -1728), (102, -1434), (110, -1098), (117, -6), (130, -2859), (153, 150), (154, 612), (170, 3906), (175, 486), (182, 1674), (238, -1296), (242, 1224), (273, 72), (286, -696), (325, 840), (338, -216), (357, -72), (374, -186), (425, -840), (429, -840), (442, 432), (455, 6), (561, 840), (578, -288), (595, -6), (663, 72), (715, 144), (867, -72), (935, -144), (1105, -72), (1445, 72)] := by
  change add (mul [(1, 72)] (minor tbl 0x5415410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x6315410, [(1, -474)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 9204), (12, -4605), (18, -558), (20, 897), (28, -717), (30, 2940), (42, 2304), (44, 1863), (45, -630), (50, -654), (52, -2364), (66, -96), (68, -1692), (70, -1998), (78, 2013), (98, -1728), (102, -1908), (110, -624), (117, -6), (130, -2859), (153, 150), (154, 612), (170, 3906), (175, 486), (182, 1674), (238, -1296), (242, 276), (273, 72), (286, -222), (325, 840), (338, -216), (357, -72), (374, 288), (425, -840), (429, -840), (442, 432), (455, 6), (561, 840), (578, -288), (595, -6), (663, 72), (715, 144), (867, -72), (935, -144), (1105, -72), (1445, 72)] := by
  change add (mul [(1, -474)] (minor tbl 0x6315410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x5315410, [(1, 766)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 9204), (12, -2307), (18, -558), (20, 897), (28, -717), (30, 2940), (42, 2304), (44, -435), (45, -630), (50, -654), (52, -832), (66, -96), (68, -1692), (70, -1998), (78, 481), (98, -1728), (102, -1908), (110, -624), (117, -6), (130, -2093), (153, 150), (154, 612), (170, 3906), (175, 486), (182, 1674), (238, -1296), (242, 276), (273, 72), (286, -222), (325, 840), (338, -216), (357, -72), (374, 288), (425, -840), (429, -840), (442, 432), (455, 6), (561, 840), (578, -288), (595, -6), (663, 72), (715, 144), (867, -72), (935, -144), (1105, -72), (1445, 72)] := by
  change add (mul [(1, 766)] (minor tbl 0x5315410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x4315410, [(1, 807)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 9204), (12, 114), (18, -558), (20, 897), (28, -717), (30, 2940), (42, 2304), (44, -2856), (45, -630), (50, -654), (52, -2446), (66, -96), (68, -1692), (70, -1998), (78, 481), (98, -1728), (102, -1908), (110, -624), (117, -6), (130, -2900), (153, 150), (154, 612), (170, 3906), (175, 486), (182, 1674), (238, -1296), (242, 276), (273, 72), (286, 1392), (325, 840), (338, -216), (357, -72), (374, 288), (425, -840), (429, -840), (442, 432), (455, 6), (561, 840), (578, -288), (595, -6), (663, 72), (715, 144), (867, -72), (935, -144), (1105, -72), (1445, 72)] := by
  change add (mul [(1, 807)] (minor tbl 0x4315410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x6215410, [(1, 1308)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 9204), (12, 114), (18, -558), (20, -411), (28, 3207), (30, 2940), (42, 3612), (44, -5472), (45, -630), (50, -654), (52, -2446), (66, -1404), (68, -1692), (70, -1998), (78, 481), (98, -4344), (102, -1908), (110, 1992), (117, -6), (130, -4208), (153, 150), (154, 612), (170, 2598), (175, 486), (182, 2982), (238, 12), (242, 276), (273, 72), (286, 1392), (325, 840), (338, -216), (357, -72), (374, 288), (425, -840), (429, -840), (442, 432), (455, 6), (561, 840), (578, -288), (595, -6), (663, 72), (715, 144), (867, -72), (935, -144), (1105, -72), (1445, 72)] := by
  change add (mul [(1, 1308)] (minor tbl 0x6215410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5215410, [(1, 1569)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 9204), (12, 114), (18, -558), (20, -5118), (28, 7914), (30, 2940), (42, 3612), (44, -5472), (45, -630), (50, -654), (52, 692), (66, -1404), (68, -1692), (70, -1998), (78, 2050), (98, -4344), (102, -1908), (110, 1992), (117, -6), (130, -4208), (153, 150), (154, 612), (170, 2598), (175, 486), (182, -156), (238, 12), (242, 276), (273, 72), (286, 1392), (325, 840), (338, -216), (357, -72), (374, 288), (425, -840), (429, -840), (442, 432), (455, 6), (561, 840), (578, -288), (595, -6), (663, 72), (715, 144), (867, -72), (935, -144), (1105, -72), (1445, 72)] := by
  change add (mul [(1, 1569)] (minor tbl 0x5215410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x4215410, [(1, 418)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 9204), (12, 114), (18, -558), (20, -6372), (28, 9168), (30, 2940), (42, 3612), (44, -5472), (45, -630), (50, -654), (52, -144), (66, -1404), (68, -1692), (70, -1998), (78, 1632), (98, -4344), (102, -1908), (110, 1992), (117, -6), (130, -3372), (153, 150), (154, 612), (170, 2598), (175, 486), (182, -156), (238, 12), (242, 276), (273, 72), (286, 1392), (325, 840), (338, -216), (357, -72), (374, 288), (425, -840), (429, -840), (442, 432), (455, 6), (561, 840), (578, -288), (595, -6), (663, 72), (715, 144), (867, -72), (935, -144), (1105, -72), (1445, 72)] := by
  change add (mul [(1, 418)] (minor tbl 0x4215410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x6316310, [(1, -108)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 9204), (12, 114), (18, -558), (20, -6156), (28, 9168), (30, 2940), (42, 3612), (44, -5472), (45, -630), (50, -654), (52, -144), (66, -1404), (68, -1692), (70, -1998), (78, 1632), (98, -4344), (102, -1908), (110, 1992), (117, -6), (130, -3588), (153, 150), (154, 612), (170, 1950), (175, 486), (182, -156), (238, 12), (242, 276), (273, 72), (286, 1392), (325, 840), (357, -72), (374, 288), (425, -624), (429, -840), (455, 6), (561, 840), (578, -72), (595, -6), (663, 72), (715, 144), (867, -72), (935, -144), (1105, -72), (1445, 72)] := by
  change add (mul [(1, -108)] (minor tbl 0x6316310)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x4316310, [(1, 144)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 9204), (12, 114), (18, -558), (20, -6012), (28, 9168), (30, 2940), (42, 3612), (44, -5472), (45, -630), (50, -798), (52, -432), (66, -1404), (68, -1404), (70, -2574), (78, 1632), (98, -4344), (102, -1908), (110, 2136), (117, -6), (130, -3300), (153, 150), (154, 612), (170, 2238), (175, 630), (182, -156), (238, 12), (242, 276), (273, 72), (286, 1680), (325, 840), (357, -72), (425, -768), (429, -840), (455, 6), (561, 840), (578, -72), (595, -6), (663, 72), (867, -72), (1105, -72), (1445, 72)] := by
  change add (mul [(1, 144)] (minor tbl 0x4316310)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x6216310, [(1, 72)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 9276), (12, 42), (18, -558), (20, -6084), (28, 9168), (30, 2940), (42, 3612), (44, -5472), (45, -630), (50, -726), (52, -576), (66, -1404), (68, -1548), (70, -2574), (78, 1704), (98, -4344), (102, -1692), (110, 2136), (117, -6), (130, -3084), (153, 150), (154, 612), (170, 2238), (175, 630), (182, -156), (238, 12), (242, 276), (255, -144), (273, 72), (286, 1680), (325, 768), (338, -72), (357, -72), (425, -696), (429, -840), (455, 6), (561, 840), (595, -6), (663, 72), (867, -72)] := by
  change add (mul [(1, 72)] (minor tbl 0x6216310)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x5216310, [(1, -150)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 9426), (12, 42), (18, -708), (20, -6534), (28, 9168), (30, 3390), (42, 3612), (44, -5772), (45, -630), (50, -876), (52, -126), (66, -1104), (68, -1398), (70, -2574), (78, 1104), (98, -4344), (102, -1692), (110, 2436), (117, 144), (130, -3084), (154, 612), (165, -150), (170, 2088), (175, 630), (182, -156), (238, 12), (242, 276), (255, 6), (273, 72), (286, 1680), (325, 768), (338, -72), (357, -72), (425, -696), (429, -840), (455, 6), (561, 840), (595, -6), (663, 72), (867, -72)] := by
  change add (mul [(1, -150)] (minor tbl 0x5216310)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x4216310, [(1, -840)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 10266), (12, 42), (18, -708), (20, -9054), (28, 7488), (30, 4230), (42, 5292), (44, -5772), (45, -630), (50, -1716), (52, 2394), (66, -1944), (68, -558), (70, -894), (78, -576), (98, -4344), (102, -1692), (105, -840), (110, 4116), (117, 144), (130, -3084), (154, 612), (165, -150), (170, 1248), (175, 630), (182, -156), (238, 12), (242, 276), (255, 846), (273, 72), (325, 768), (338, -72), (357, -72), (425, -696), (455, 6), (595, -6), (663, 72), (867, -72)] := by
  change add (mul [(1, -840)] (minor tbl 0x4216310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x3216310, [(1, -144)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 10266), (12, 42), (18, -708), (20, -8910), (28, 7488), (30, 4374), (42, 5292), (44, -5772), (45, -630), (50, -2436), (52, 2682), (66, -1944), (68, -846), (70, -894), (78, -864), (98, -4344), (102, -1404), (105, -840), (110, 4116), (117, 144), (125, 144), (130, -2940), (154, 612), (165, -150), (170, 1680), (175, 630), (182, -156), (238, 12), (242, 276), (255, 846), (273, 72), (325, 768), (338, -72), (357, -72), (425, -840), (455, 6), (595, -6), (663, 72), (867, -72)] := by
  change add (mul [(1, -144)] (minor tbl 0x3216310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x4315310, [(1, 72)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 10122), (12, 186), (18, -708), (20, -8622), (28, 7488), (30, 4446), (42, 5292), (44, -5628), (45, -630), (50, -2580), (52, 2682), (66, -2088), (68, -846), (70, -894), (78, -864), (98, -4344), (102, -1404), (105, -840), (110, 4188), (117, 144), (125, 144), (130, -3228), (154, 612), (165, -150), (170, 1680), (175, 630), (182, -156), (238, 12), (242, 276), (255, 846), (273, 72), (325, 840), (338, -72), (357, -72), (425, -840), (455, 6), (595, -6), (663, 72), (867, -72)] := by
  change add (mul [(1, 72)] (minor tbl 0x4315310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x6215310, [(1, 6)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 10116), (12, 192), (18, -708), (20, -8622), (28, 7488), (30, 4440), (42, 5292), (44, -5616), (45, -630), (50, -2580), (52, 2664), (66, -2100), (68, -840), (70, -888), (78, -864), (98, -4344), (102, -1392), (105, -840), (110, 4176), (117, 144), (125, 144), (130, -3216), (154, 612), (165, -144), (170, 1680), (175, 630), (182, -144), (242, 276), (255, 840), (273, 72), (325, 840), (338, -72), (357, -72), (425, -840), (663, 72), (867, -72)] := by
  change add (mul [(1, 6)] (minor tbl 0x6215310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x5215310, [(1, -402)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 12126), (12, -1416), (18, -1110), (20, -9426), (28, 6684), (30, 5244), (42, 6096), (44, -5616), (45, -630), (50, -2580), (52, 2664), (66, -2100), (68, -840), (70, -1290), (78, -864), (98, -4344), (102, -1392), (105, -840), (110, 4176), (117, 144), (125, 144), (130, -3216), (154, 612), (165, -144), (170, 1680), (175, 630), (182, -144), (242, 276), (255, 840), (273, 72), (325, 840), (338, -72), (357, -72), (425, -840), (663, 72), (867, -72)] := by
  change add (mul [(1, -402)] (minor tbl 0x5215310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4215310, [(1, 306)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 10596), (12, -804), (18, -1110), (20, -8814), (28, 7296), (30, 4632), (42, 6096), (44, -5004), (45, -630), (50, -2580), (52, 3276), (66, -1794), (68, -840), (70, -984), (78, -1476), (98, -4344), (102, -1392), (105, -840), (110, 4176), (117, 144), (125, 144), (130, -3828), (165, -144), (170, 1680), (175, 630), (182, -144), (195, 306), (242, 276), (255, 840), (273, 72), (325, 840), (338, -72), (357, -72), (425, -840), (663, 72), (867, -72)] := by
  change add (mul [(1, 306)] (minor tbl 0x4215310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x3215310, [(1, 630)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 9336), (12, 1716), (18, -2370), (20, -10704), (28, 7296), (30, 2112), (42, 6096), (44, -5004), (50, -1320), (52, 3276), (66, -1794), (68, -840), (70, 1536), (78, -1476), (98, -4344), (102, -1392), (105, -840), (110, 4176), (117, 144), (125, 144), (130, -3828), (165, -144), (170, 1680), (182, -144), (195, 306), (242, 276), (255, 840), (273, 72), (325, 840), (338, -72), (357, -72), (425, -840), (663, 72), (867, -72)] := by
  change add (mul [(1, 630)] (minor tbl 0x3215310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x4314310, [(1, 138)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 9060), (12, 1716), (18, -2370), (20, -10152), (28, 7296), (30, 2112), (42, 6096), (44, -4452), (50, -1596), (52, 3276), (66, -1794), (68, -840), (70, 1536), (78, -1476), (98, -4344), (102, -1392), (105, -840), (110, 4452), (117, 144), (125, 144), (130, -3828), (165, -144), (170, 1680), (182, -144), (195, 306), (255, 840), (273, 72), (325, 840), (338, -72), (357, -72), (425, -840), (663, 72), (867, -72)] := by
  change add (mul [(1, 138)] (minor tbl 0x4314310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x6214310, [(1, 840)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 8220), (12, 2556), (18, -2370), (20, -10152), (28, 8976), (30, 1272), (42, 4416), (44, -4452), (50, -756), (52, 756), (66, -1794), (70, -144), (78, -1476), (98, -4344), (102, 288), (110, 4452), (117, 144), (125, 144), (130, -468), (165, -144), (182, -144), (195, 306), (273, 72), (338, -72), (357, -72), (663, 72), (867, -72)] := by
  change add (mul [(1, 840)] (minor tbl 0x6214310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x5214310, [(1, -378)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 10110), (12, 1044), (18, -2748), (20, -11664), (28, 8976), (30, 2784), (42, 4416), (44, -4452), (50, -1134), (66, -1794), (70, -144), (78, -720), (98, -4344), (102, 288), (110, 4452), (117, 144), (125, 144), (130, 288), (165, -144), (182, -144), (195, -72), (273, 72), (338, -72), (357, -72), (663, 72), (867, -72)] := by
  change add (mul [(1, -378)] (minor tbl 0x5214310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4214310, [(1, 2082)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, -300), (12, 5208), (18, -2748), (20, -3336), (28, 8976), (30, -1380), (42, 4416), (44, -288), (50, 948), (66, 288), (70, -144), (78, -720), (98, -4344), (102, 288), (110, 288), (117, 144), (125, 144), (130, 288), (165, -144), (182, -144), (195, -72), (273, 72), (338, -72), (357, -72), (663, 72), (867, -72)] := by
  change add (mul [(1, 2082)] (minor tbl 0x4214310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x3214310, [(1, 144)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, -588), (12, 5496), (18, -2748), (20, -3768), (28, 8976), (30, -1668), (42, 4416), (50, 1812), (70, -144), (78, -720), (98, -4344), (102, 288), (117, 144), (130, 288), (182, -144), (195, -72), (273, 72), (338, -72), (357, -72), (663, 72), (867, -72)] := by
  change add (mul [(1, 144)] (minor tbl 0x3214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x6216210, [(1, -36)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, -588), (12, 5568), (18, -2748), (20, -3768), (28, 8976), (30, -1740), (42, 4416), (50, 1884), (70, -144), (78, -792), (98, -4344), (102, 144), (117, 144), (130, 144), (153, 72), (182, -144), (255, -72), (273, 72), (357, -72)] := by
  change add (mul [(1, -36)] (minor tbl 0x6216210)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x5216210, [(1, 72)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -588), (12, 5640), (18, -2820), (20, -3624), (28, 8976), (30, -1668), (42, 4488), (50, 1884), (52, -144), (66, -288), (70, -288), (78, -648), (98, -4344), (99, 72), (102, 216), (117, 144), (130, 144), (255, -72)] := by
  change add (mul [(1, 72)] (minor tbl 0x5216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x3216210, [(1, 72)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -588), (12, 5712), (18, -2892), (20, -3768), (28, 8976), (30, -1452), (42, 4488), (50, 2028), (66, -288), (70, -288), (75, -72), (78, -576), (98, -4344), (99, 72), (117, 144)] := by
  change add (mul [(1, 72)] (minor tbl 0x3216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x5215210, [(1, -2172)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 3756), (12, -2976), (18, 1452), (20, -3768), (28, 288), (30, -1452), (42, 144), (50, 2028), (66, -288), (70, -288), (75, -72), (78, -576), (99, 72), (117, 144)] := by
  change add (mul [(1, -2172)] (minor tbl 0x5215210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x4215210, [(1, -144)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 4044), (12, -3552), (18, 1740), (20, -4056), (30, -1596), (50, 2028), (66, -288), (75, -72), (99, 72)] := by
  change add (mul [(1, -144)] (minor tbl 0x4215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, -72)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 3900), (12, -3768), (18, 1884), (20, -3768), (30, -1884), (50, 1884)] := by
  change add (mul [(1, -72)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 942)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 2016)] := by
  change add (mul [(1, 942)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x477189a140470000, scale := 2016,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 2016) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes652634

#print axioms Core4Spokes652634.all_checked
#print axioms Core4Spokes652634.no_realization

namespace Core4Spokes653364

private abbrev tbl := table 7 7 0x4d598da140470000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x4216210 = [(12, 1), (18, -1), (28, 2), (30, 1), (42, 1), (52, -2), (70, -2), (78, 2), (102, -3), (130, 2), (195, -1), (255, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x6216210 = [(12, -2), (42, 2), (78, 2), (98, -2), (102, 4), (153, -2), (182, 4), (273, -2), (338, -2), (357, 2), (663, 2), (867, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x6214310 = [(8, -1), (12, 1), (28, 2), (30, -1), (42, 1), (50, 1), (52, -3), (68, 1), (70, -2), (102, -1), (130, 4), (170, -2), (325, -1), (425, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x6215310 = [(8, -1), (12, 1), (28, 2), (30, -1), (42, 1), (44, 2), (52, -3), (66, -2), (68, -1), (70, 1), (98, -2), (102, 1), (110, -2), (130, 2), (165, 1), (182, 2), (255, -1), (455, -1), (595, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4216310 = [(8, -1), (20, 1), (28, 2), (30, -1), (52, -3), (66, 1), (68, 1), (70, 1), (78, 2), (102, -2), (154, -2), (170, -1), (286, 2), (429, -1), (561, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x5216310 = [(8, -1), (18, 1), (20, 1), (28, 2), (30, -1), (42, -2), (44, 2), (52, -3), (66, -2), (68, -1), (70, 1), (78, 4), (110, -2), (117, -1), (153, 1), (165, 1), (170, 1), (255, -1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x6216310 = [(8, 1), (12, -1), (20, -1), (42, 1), (52, -2), (68, -2), (70, 1), (78, 1), (98, -2), (102, 2), (130, 1), (170, 2), (182, 4), (255, -2), (273, -1), (338, -1), (357, 1), (442, -2), (455, -1), (578, 1), (595, 1), (663, 1), (867, -1), (1105, 1), (1445, -1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x6316310 = [(20, -2), (70, 2), (98, -2), (130, 2), (170, 4), (182, 4), (338, -2), (425, -2), (455, -2), (595, 2), (1105, 2), (1445, -2)] := by decide +kernel
private theorem minor_17 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x6215410 = [(20, -1), (28, 1), (44, -2), (66, -1), (68, 2), (102, 1), (110, 2), (130, -1), (170, -1), (182, 1), (238, -1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x6315410 = [(12, 1), (44, -3), (68, 2), (78, 1), (102, -1), (110, -1), (170, 1), (242, 2), (286, -1), (374, -1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x4216410 = [(8, 1), (12, -1), (20, -1), (28, 3), (52, -2), (68, -1), (78, 2), (102, -2), (130, -1), (170, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x6216410 = [(8, -1), (12, -1), (20, 1), (28, 1), (52, 1), (68, 2), (78, 1), (102, 1), (130, -2), (170, -2), (182, 1), (238, -1), (338, -2), (442, 3), (578, -1), (845, 1), (1105, -2), (1445, 1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x4316410 = [(8, 1), (20, -1), (28, 3), (44, -1), (52, -2), (68, -1), (130, 2), (170, -2), (286, -1), (374, 1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x5316410 = [(8, 1), (20, -1), (28, 3), (44, -3), (52, -2), (68, 1), (110, -1), (130, 3), (170, -1), (182, -2), (242, 2), (286, -1), (338, 2), (374, -1), (845, -1), (1105, 1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x5416410 = [(44, -3), (52, 1), (68, 3), (338, 1), (442, -1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x5216510 = [(8, 1), (12, -1), (28, 2), (44, -2), (52, -2), (66, -1), (68, 1), (78, 2), (102, -1), (154, 2), (182, -1), (238, -1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5316510 = [(8, 1), (12, -1), (20, -1), (28, 3), (44, -2), (52, -2), (66, 2), (68, 1), (78, -1), (102, -1), (110, -1), (130, 2), (170, -1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x5416510 = [(44, -3), (52, -1), (68, 3), (286, 2), (338, -1), (442, -1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x6516510 = [(8, -2), (44, 2), (52, 2), (68, 2), (242, -2), (286, 2), (338, -2), (374, 2), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_33 : minor tbl 0x4314320 = [(8, 2), (20, -4), (44, 3), (50, 2), (66, -4), (110, 4), (242, -2), (275, -1), (363, 1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x5314320 = [(8, 2), (12, 3), (18, -2), (20, -2), (28, -2), (52, -2), (66, -4), (70, 2), (78, 2), (99, 1), (110, 2), (130, -1), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x5414320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, 2), (130, -4), (154, -1), (286, 2), (325, 1), (429, -1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x6414320 = [(20, 1), (42, -2), (44, -1), (50, -1), (66, 1), (70, 3), (102, 2), (154, -1), (170, -3), (374, 1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x6514320 = [(12, -1), (18, 1), (28, 1), (42, -3), (70, 1), (78, -1), (98, 1), (102, 3), (130, 1), (170, -2), (238, -1), (273, 1), (455, -1), (663, -1), (1105, 1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x4215320 = [(8, -2), (12, 2), (20, -3), (42, -2), (44, 2), (50, 2), (52, 2), (66, -2), (70, 4), (78, 1), (130, -2), (154, -2), (175, -1), (231, 1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x5215320 = [(8, -2), (12, 4), (18, -2), (28, -3), (42, -4), (63, 1), (70, 4), (98, 2), (245, -1)] := by decide +kernel
private theorem minor_40 : minor tbl 0x5415320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, -4), (117, 1), (130, 2), (154, -1), (182, 2), (455, -1)] := by decide +kernel
private theorem minor_41 : minor tbl 0x6415320 = [(20, 1), (42, -2), (44, -1), (50, -1), (66, 3), (70, 3), (78, -1), (110, -4), (130, 1), (154, -1), (170, 1), (242, 2), (273, 1), (275, 1), (363, -1), (374, -1), (425, -1), (455, -1), (561, 1), (663, -1), (1105, 1)] := by decide +kernel
private theorem minor_42 : minor tbl 0x6515320 = [(12, -1), (18, 1), (28, 1), (42, -3), (66, 4), (70, 1), (98, 1), (99, -1), (102, -1), (110, -2), (153, 1), (154, -2), (238, 1), (385, 1), (595, -1)] := by decide +kernel
private theorem minor_43 : minor tbl 0x3216320 = [(8, -1), (12, 1), (20, 1), (28, 4), (42, -1), (52, -3), (68, -1), (70, -1), (102, 1), (170, 1)] := by decide +kernel
private theorem minor_44 : minor tbl 0x4216320 = [(12, 1), (20, -1), (42, -2), (50, 1), (52, -2), (66, -1), (68, 2), (70, 4), (102, 2), (130, -1), (154, -2), (170, -3), (175, -1), (231, 1), (286, 2), (425, 1), (561, -1)] := by decide +kernel
private theorem minor_45 : minor tbl 0x5216320 = [(12, 1), (18, -1), (28, -1), (42, -4), (44, 2), (52, -2), (63, 1), (66, 1), (70, 3), (78, 2), (98, 2), (102, 1), (110, -2), (153, -1), (182, -1), (238, -1), (245, -1), (595, 1)] := by decide +kernel

private def tail_46 : List WeightedMinor := []
private theorem value_46 : sumTerms tbl tail_46 = [] := rfl
private def tail_45 : List WeightedMinor := (0x5216320, [(1, 21984)]) :: tail_46
private theorem value_45 : sumTerms tbl tail_45 = [(12, 21984), (18, -21984), (28, -21984), (42, -87936), (44, 43968), (52, -43968), (63, 21984), (66, 21984), (70, 65952), (78, 43968), (98, 43968), (102, 21984), (110, -43968), (153, -21984), (182, -21984), (238, -21984), (245, -21984), (595, 21984)] := by
  change add (mul [(1, 21984)] (minor tbl 0x5216320)) (sumTerms tbl tail_46) = _
  rw [minor_45, value_46] <;> decide +kernel
private def tail_44 : List WeightedMinor := (0x4216320, [(1, 40588)]) :: tail_45
private theorem value_44 : sumTerms tbl tail_44 = [(12, 62572), (18, -21984), (20, -40588), (28, -21984), (42, -169112), (44, 43968), (50, 40588), (52, -125144), (63, 21984), (66, -18604), (68, 81176), (70, 228304), (78, 43968), (98, 43968), (102, 103160), (110, -43968), (130, -40588), (153, -21984), (154, -81176), (170, -121764), (175, -40588), (182, -21984), (231, 40588), (238, -21984), (245, -21984), (286, 81176), (425, 40588), (561, -40588), (595, 21984)] := by
  change add (mul [(1, 40588)] (minor tbl 0x4216320)) (sumTerms tbl tail_45) = _
  rw [minor_44, value_45] <;> decide +kernel
private def tail_43 : List WeightedMinor := (0x3216320, [(1, 17396)]) :: tail_44
private theorem value_43 : sumTerms tbl tail_43 = [(8, -17396), (12, 79968), (18, -21984), (20, -23192), (28, 47600), (42, -186508), (44, 43968), (50, 40588), (52, -177332), (63, 21984), (66, -18604), (68, 63780), (70, 210908), (78, 43968), (98, 43968), (102, 120556), (110, -43968), (130, -40588), (153, -21984), (154, -81176), (170, -104368), (175, -40588), (182, -21984), (231, 40588), (238, -21984), (245, -21984), (286, 81176), (425, 40588), (561, -40588), (595, 21984)] := by
  change add (mul [(1, 17396)] (minor tbl 0x3216320)) (sumTerms tbl tail_44) = _
  rw [minor_43, value_44] <;> decide +kernel
private def tail_42 : List WeightedMinor := (0x6515320, [(1, 56719)]) :: tail_43
private theorem value_42 : sumTerms tbl tail_42 = [(8, -17396), (12, 23249), (18, 34735), (20, -23192), (28, 104319), (42, -356665), (44, 43968), (50, 40588), (52, -177332), (63, 21984), (66, 208272), (68, 63780), (70, 267627), (78, 43968), (98, 100687), (99, -56719), (102, 63837), (110, -157406), (130, -40588), (153, 34735), (154, -194614), (170, -104368), (175, -40588), (182, -21984), (231, 40588), (238, 34735), (245, -21984), (286, 81176), (385, 56719), (425, 40588), (561, -40588), (595, -34735)] := by
  change add (mul [(1, 56719)] (minor tbl 0x6515320)) (sumTerms tbl tail_43) = _
  rw [minor_42, value_43] <;> decide +kernel
private def tail_41 : List WeightedMinor := (0x6415320, [(1, -24719)]) :: tail_42
private theorem value_41 : sumTerms tbl tail_41 = [(8, -17396), (12, 23249), (18, 34735), (20, -47911), (28, 104319), (42, -307227), (44, 68687), (50, 65307), (52, -177332), (63, 21984), (66, 134115), (68, 63780), (70, 193470), (78, 68687), (98, 100687), (99, -56719), (102, 63837), (110, -58530), (130, -65307), (153, 34735), (154, -169895), (170, -129087), (175, -40588), (182, -21984), (231, 40588), (238, 34735), (242, -49438), (245, -21984), (273, -24719), (275, -24719), (286, 81176), (363, 24719), (374, 24719), (385, 56719), (425, 65307), (455, 24719), (561, -65307), (595, -34735), (663, 24719), (1105, -24719)] := by
  change add (mul [(1, -24719)] (minor tbl 0x6415320)) (sumTerms tbl tail_42) = _
  rw [minor_41, value_42] <;> decide +kernel
private def tail_40 : List WeightedMinor := (0x5415320, [(1, -34735)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(8, -17396), (12, -46221), (18, 104205), (20, -117381), (28, 173789), (30, -34735), (42, -307227), (44, 138157), (50, 134777), (52, -177332), (63, 21984), (66, 64645), (68, 63780), (70, 124000), (78, 207627), (98, 100687), (99, -56719), (102, 63837), (110, -58530), (117, -34735), (130, -134777), (153, 34735), (154, -135160), (170, -129087), (175, -40588), (182, -91454), (231, 40588), (238, 34735), (242, -49438), (245, -21984), (273, -24719), (275, -24719), (286, 81176), (363, 24719), (374, 24719), (385, 56719), (425, 65307), (455, 59454), (561, -65307), (595, -34735), (663, 24719), (1105, -24719)] := by
  change add (mul [(1, -34735)] (minor tbl 0x5415320)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x5215320, [(1, -21984)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(8, 26572), (12, -134157), (18, 148173), (20, -117381), (28, 239741), (30, -34735), (42, -219291), (44, 138157), (50, 134777), (52, -177332), (66, 64645), (68, 63780), (70, 36064), (78, 207627), (98, 56719), (99, -56719), (102, 63837), (110, -58530), (117, -34735), (130, -134777), (153, 34735), (154, -135160), (170, -129087), (175, -40588), (182, -91454), (231, 40588), (238, 34735), (242, -49438), (273, -24719), (275, -24719), (286, 81176), (363, 24719), (374, 24719), (385, 56719), (425, 65307), (455, 59454), (561, -65307), (595, -34735), (663, 24719), (1105, -24719)] := by
  change add (mul [(1, -21984)] (minor tbl 0x5215320)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x4215320, [(1, -40588)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, 107748), (12, -215333), (18, 148173), (20, 4383), (28, 239741), (30, -34735), (42, -138115), (44, 56981), (50, 53601), (52, -258508), (66, 145821), (68, 63780), (70, -126288), (78, 167039), (98, 56719), (99, -56719), (102, 63837), (110, -58530), (117, -34735), (130, -53601), (153, 34735), (154, -53984), (170, -129087), (182, -91454), (238, 34735), (242, -49438), (273, -24719), (275, -24719), (286, 81176), (363, 24719), (374, 24719), (385, 56719), (425, 65307), (455, 59454), (561, -65307), (595, -34735), (663, 24719), (1105, -24719)] := by
  change add (mul [(1, -40588)] (minor tbl 0x4215320)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x6514320, [(1, 24719)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, 107748), (12, -240052), (18, 172892), (20, 4383), (28, 264460), (30, -34735), (42, -212272), (44, 56981), (50, 53601), (52, -258508), (66, 145821), (68, 63780), (70, -101569), (78, 142320), (98, 81438), (99, -56719), (102, 137994), (110, -58530), (117, -34735), (130, -28882), (153, 34735), (154, -53984), (170, -178525), (182, -91454), (238, 10016), (242, -49438), (275, -24719), (286, 81176), (363, 24719), (374, 24719), (385, 56719), (425, 65307), (455, 34735), (561, -65307), (595, -34735)] := by
  change add (mul [(1, 24719)] (minor tbl 0x6514320)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x6414320, [(1, -5807)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, 107748), (12, -240052), (18, 172892), (20, -1424), (28, 264460), (30, -34735), (42, -200658), (44, 62788), (50, 59408), (52, -258508), (66, 140014), (68, 63780), (70, -118990), (78, 142320), (98, 81438), (99, -56719), (102, 126380), (110, -58530), (117, -34735), (130, -28882), (153, 34735), (154, -48177), (170, -161104), (182, -91454), (238, 10016), (242, -49438), (275, -24719), (286, 81176), (363, 24719), (374, 18912), (385, 56719), (425, 65307), (455, 34735), (561, -65307), (595, -34735)] := by
  change add (mul [(1, -5807)] (minor tbl 0x6414320)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x5414320, [(1, -65307)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, 107748), (12, -370666), (18, 303506), (20, -132038), (28, 395074), (30, -100042), (42, -200658), (44, 193402), (50, 190022), (52, -258508), (66, 9400), (68, 63780), (70, -249604), (78, 11706), (98, 81438), (99, -56719), (102, 126380), (110, -58530), (117, -34735), (130, 232346), (153, 34735), (154, 17130), (170, -161104), (182, -91454), (238, 10016), (242, -49438), (275, -24719), (286, -49438), (325, -65307), (363, 24719), (374, 18912), (385, 56719), (425, 65307), (429, 65307), (455, 34735), (561, -65307), (595, -34735)] := by
  change add (mul [(1, -65307)] (minor tbl 0x5414320)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x5314320, [(1, 56719)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 221186), (12, -200509), (18, 190068), (20, -245476), (28, 281636), (30, -100042), (42, -200658), (44, 193402), (50, 190022), (52, -371946), (66, -217476), (68, 63780), (70, -136166), (78, 125144), (98, 81438), (102, 126380), (110, 54908), (117, -34735), (130, 175627), (153, 34735), (154, 130568), (170, -161104), (182, -91454), (238, 10016), (242, -49438), (275, -24719), (286, -49438), (325, -65307), (363, 24719), (374, 18912), (425, 65307), (429, 65307), (455, 34735), (561, -65307), (595, -34735)] := by
  change add (mul [(1, 56719)] (minor tbl 0x5314320)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x4314320, [(1, -24719)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 171748), (12, -200509), (18, 190068), (20, -146600), (28, 281636), (30, -100042), (42, -200658), (44, 119245), (50, 140584), (52, -371946), (66, -118600), (68, 63780), (70, -136166), (78, 125144), (98, 81438), (102, 126380), (110, -43968), (117, -34735), (130, 175627), (153, 34735), (154, 130568), (170, -161104), (182, -91454), (238, 10016), (286, -49438), (325, -65307), (374, 18912), (425, 65307), (429, 65307), (455, 34735), (561, -65307), (595, -34735)] := by
  change add (mul [(1, -24719)] (minor tbl 0x4314320)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x6516510, [(1, 20232)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 131284), (12, -200509), (18, 190068), (20, -146600), (28, 281636), (30, -100042), (42, -200658), (44, 159709), (50, 140584), (52, -331482), (66, -118600), (68, 104244), (70, -136166), (78, 125144), (98, 81438), (102, 126380), (110, -43968), (117, -34735), (130, 175627), (153, 34735), (154, 130568), (170, -161104), (182, -91454), (238, 10016), (242, -40464), (286, -8974), (325, -65307), (338, -40464), (374, 59376), (425, 65307), (429, 65307), (442, 40464), (455, 34735), (561, -65307), (578, -40464), (595, -34735)] := by
  change add (mul [(1, 20232)] (minor tbl 0x6516510)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x5416510, [(1, -7989)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, 131284), (12, -200509), (18, 190068), (20, -146600), (28, 281636), (30, -100042), (42, -200658), (44, 183676), (50, 140584), (52, -323493), (66, -118600), (68, 80277), (70, -136166), (78, 125144), (98, 81438), (102, 126380), (110, -43968), (117, -34735), (130, 175627), (153, 34735), (154, 130568), (170, -161104), (182, -91454), (238, 10016), (242, -40464), (286, -24952), (325, -65307), (338, -32475), (374, 59376), (425, 65307), (429, 65307), (442, 48453), (455, 34735), (561, -65307), (578, -40464), (595, -34735)] := by
  change add (mul [(1, -7989)] (minor tbl 0x5416510)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5316510, [(1, 10976)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 142260), (12, -211485), (18, 190068), (20, -157576), (28, 314564), (30, -100042), (42, -200658), (44, 161724), (50, 140584), (52, -345445), (66, -96648), (68, 91253), (70, -136166), (78, 114168), (98, 81438), (102, 115404), (110, -54944), (117, -34735), (130, 197579), (153, 34735), (154, 130568), (170, -172080), (182, -91454), (238, 10016), (242, -40464), (286, -24952), (325, -65307), (338, -32475), (374, 59376), (425, 65307), (429, 65307), (442, 48453), (455, 34735), (561, -65307), (578, -40464), (595, -34735)] := by
  change add (mul [(1, 10976)] (minor tbl 0x5316510)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x5216510, [(1, -15184)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 127076), (12, -196301), (18, 190068), (20, -157576), (28, 284196), (30, -100042), (42, -200658), (44, 192092), (50, 140584), (52, -315077), (66, -81464), (68, 76069), (70, -136166), (78, 83800), (98, 81438), (102, 130588), (110, -54944), (117, -34735), (130, 197579), (153, 34735), (154, 100200), (170, -172080), (182, -76270), (238, 25200), (242, -40464), (286, -24952), (325, -65307), (338, -32475), (374, 59376), (425, 65307), (429, 65307), (442, 48453), (455, 34735), (561, -65307), (578, -40464), (595, -34735)] := by
  change add (mul [(1, -15184)] (minor tbl 0x5216510)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x5416410, [(1, -52707)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 127076), (12, -196301), (18, 190068), (20, -157576), (28, 284196), (30, -100042), (42, -200658), (44, 350213), (50, 140584), (52, -367784), (66, -81464), (68, -82052), (70, -136166), (78, 83800), (98, 81438), (102, 130588), (110, -54944), (117, -34735), (130, 197579), (153, 34735), (154, 100200), (170, -172080), (182, -76270), (238, 25200), (242, -40464), (286, -24952), (325, -65307), (338, -85182), (374, 59376), (425, 65307), (429, 65307), (442, 101160), (455, 34735), (561, -65307), (578, -40464), (595, -34735)] := by
  change add (mul [(1, -52707)] (minor tbl 0x5416410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x5316410, [(1, -20232)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 106844), (12, -196301), (18, 190068), (20, -137344), (28, 223500), (30, -100042), (42, -200658), (44, 410909), (50, 140584), (52, -327320), (66, -81464), (68, -102284), (70, -136166), (78, 83800), (98, 81438), (102, 130588), (110, -34712), (117, -34735), (130, 136883), (153, 34735), (154, 100200), (170, -151848), (182, -35806), (238, 25200), (242, -80928), (286, -4720), (325, -65307), (338, -125646), (374, 79608), (425, 65307), (429, 65307), (442, 101160), (455, 34735), (561, -65307), (578, -40464), (595, -34735), (845, 20232), (1105, -20232)] := by
  change add (mul [(1, -20232)] (minor tbl 0x5316410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x4316410, [(1, -22632)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 84212), (12, -196301), (18, 190068), (20, -114712), (28, 155604), (30, -100042), (42, -200658), (44, 433541), (50, 140584), (52, -282056), (66, -81464), (68, -79652), (70, -136166), (78, 83800), (98, 81438), (102, 130588), (110, -34712), (117, -34735), (130, 91619), (153, 34735), (154, 100200), (170, -106584), (182, -35806), (238, 25200), (242, -80928), (286, 17912), (325, -65307), (338, -125646), (374, 56976), (425, 65307), (429, 65307), (442, 101160), (455, 34735), (561, -65307), (578, -40464), (595, -34735), (845, 20232), (1105, -20232)] := by
  change add (mul [(1, -22632)] (minor tbl 0x4316410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x6216410, [(1, -20232)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 104444), (12, -176069), (18, 190068), (20, -134944), (28, 135372), (30, -100042), (42, -200658), (44, 433541), (50, 140584), (52, -302288), (66, -81464), (68, -120116), (70, -136166), (78, 63568), (98, 81438), (102, 110356), (110, -34712), (117, -34735), (130, 132083), (153, 34735), (154, 100200), (170, -66120), (182, -56038), (238, 45432), (242, -80928), (286, 17912), (325, -65307), (338, -85182), (374, 56976), (425, 65307), (429, 65307), (442, 40464), (455, 34735), (561, -65307), (578, -20232), (595, -34735), (1105, 20232), (1445, -20232)] := by
  change add (mul [(1, -20232)] (minor tbl 0x6216410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x4216410, [(1, 3772)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 108216), (12, -179841), (18, 190068), (20, -138716), (28, 146688), (30, -100042), (42, -200658), (44, 433541), (50, 140584), (52, -309832), (66, -81464), (68, -123888), (70, -136166), (78, 71112), (98, 81438), (102, 102812), (110, -34712), (117, -34735), (130, 128311), (153, 34735), (154, 100200), (170, -62348), (182, -56038), (238, 45432), (242, -80928), (286, 17912), (325, -65307), (338, -85182), (374, 56976), (425, 65307), (429, 65307), (442, 40464), (455, 34735), (561, -65307), (578, -20232), (595, -34735), (1105, 20232), (1445, -20232)] := by
  change add (mul [(1, 3772)] (minor tbl 0x4216410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x5415410, [(1, -22359)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 108216), (12, -179841), (18, 190068), (20, -138716), (28, 146688), (30, -100042), (42, -200658), (44, 433541), (50, 140584), (52, -443986), (66, -81464), (68, -123888), (70, -136166), (78, 71112), (98, 81438), (102, 102812), (110, -34712), (117, -34735), (130, 128311), (153, 34735), (154, 100200), (170, -62348), (182, -56038), (238, 45432), (242, -80928), (286, 17912), (325, -65307), (338, -40464), (374, 56976), (425, 65307), (429, 65307), (442, 40464), (455, 34735), (561, -65307), (578, -20232), (595, -34735), (1105, 20232), (1445, -20232)] := by
  change add (mul [(1, -22359)] (minor tbl 0x5415410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x6315410, [(1, 56976)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 108216), (12, -122865), (18, 190068), (20, -138716), (28, 146688), (30, -100042), (42, -200658), (44, 262613), (50, 140584), (52, -443986), (66, -81464), (68, -9936), (70, -136166), (78, 128088), (98, 81438), (102, 45836), (110, -91688), (117, -34735), (130, 128311), (153, 34735), (154, 100200), (170, -5372), (182, -56038), (238, 45432), (242, 33024), (286, -39064), (325, -65307), (338, -40464), (425, 65307), (429, 65307), (442, 40464), (455, 34735), (561, -65307), (578, -20232), (595, -34735), (1105, 20232), (1445, -20232)] := by
  change add (mul [(1, 56976)] (minor tbl 0x6315410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x5315410, [(1, 85172)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 108216), (12, 132651), (18, 190068), (20, -138716), (28, 146688), (30, -100042), (42, -200658), (44, 7097), (50, 140584), (52, -273642), (66, -81464), (68, -9936), (70, -136166), (78, -42256), (98, 81438), (102, 45836), (110, -91688), (117, -34735), (130, 213483), (153, 34735), (154, 100200), (170, -5372), (182, -56038), (238, 45432), (242, 33024), (286, -39064), (325, -65307), (338, -40464), (425, 65307), (429, 65307), (442, 40464), (455, 34735), (561, -65307), (578, -20232), (595, -34735), (1105, 20232), (1445, -20232)] := by
  change add (mul [(1, 85172)] (minor tbl 0x5315410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x4315410, [(1, -45775)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 108216), (12, -4674), (18, 190068), (20, -138716), (28, 146688), (30, -100042), (42, -200658), (44, 144422), (50, 140584), (52, -182092), (66, -81464), (68, -9936), (70, -136166), (78, -42256), (98, 81438), (102, 45836), (110, -91688), (117, -34735), (130, 259258), (153, 34735), (154, 100200), (170, -5372), (182, -56038), (238, 45432), (242, 33024), (286, -130614), (325, -65307), (338, -40464), (425, 65307), (429, 65307), (442, 40464), (455, 34735), (561, -65307), (578, -20232), (595, -34735), (1105, 20232), (1445, -20232)] := by
  change add (mul [(1, -45775)] (minor tbl 0x4315410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x6215410, [(1, 45432)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 108216), (12, -4674), (18, 190068), (20, -184148), (28, 192120), (30, -100042), (42, -200658), (44, 53558), (50, 140584), (52, -182092), (66, -126896), (68, 80928), (70, -136166), (78, -42256), (98, 81438), (102, 91268), (110, -824), (117, -34735), (130, 213826), (153, 34735), (154, 100200), (170, -50804), (182, -10606), (242, 33024), (286, -130614), (325, -65307), (338, -40464), (425, 65307), (429, 65307), (442, 40464), (455, 34735), (561, -65307), (578, -20232), (595, -34735), (1105, 20232), (1445, -20232)] := by
  change add (mul [(1, 45432)] (minor tbl 0x6215410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x5215410, [(1, 29432)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 108216), (12, -4674), (18, 190068), (20, -272444), (28, 280416), (30, -100042), (42, -200658), (44, 53558), (50, 140584), (52, -123228), (66, -126896), (68, 80928), (70, -136166), (78, -12824), (98, 81438), (102, 91268), (110, -824), (117, -34735), (130, 213826), (153, 34735), (154, 100200), (170, -50804), (182, -69470), (242, 33024), (286, -130614), (325, -65307), (338, -40464), (425, 65307), (429, 65307), (442, 40464), (455, 34735), (561, -65307), (578, -20232), (595, -34735), (1105, 20232), (1445, -20232)] := by
  change add (mul [(1, 29432)] (minor tbl 0x5215410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x4215410, [(1, -21150)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 108216), (12, -4674), (18, 190068), (20, -208994), (28, 216966), (30, -100042), (42, -200658), (44, 53558), (50, 140584), (52, -80928), (66, -126896), (68, 80928), (70, -136166), (78, 8326), (98, 81438), (102, 91268), (110, -824), (117, -34735), (130, 171526), (153, 34735), (154, 100200), (170, -50804), (182, -69470), (242, 33024), (286, -130614), (325, -65307), (338, -40464), (425, 65307), (429, 65307), (442, 40464), (455, 34735), (561, -65307), (578, -20232), (595, -34735), (1105, 20232), (1445, -20232)] := by
  change add (mul [(1, -21150)] (minor tbl 0x4215410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x6316310, [(1, -20232)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 108216), (12, -4674), (18, 190068), (20, -168530), (28, 216966), (30, -100042), (42, -200658), (44, 53558), (50, 140584), (52, -80928), (66, -126896), (68, 80928), (70, -176630), (78, 8326), (98, 121902), (102, 91268), (110, -824), (117, -34735), (130, 131062), (153, 34735), (154, 100200), (170, -131732), (182, -150398), (242, 33024), (286, -130614), (325, -65307), (425, 105771), (429, 65307), (442, 40464), (455, 75199), (561, -65307), (578, -20232), (595, -75199), (1105, -20232), (1445, 20232)] := by
  change add (mul [(1, -20232)] (minor tbl 0x6316310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x6216310, [(1, 20232)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 128448), (12, -24906), (18, 190068), (20, -188762), (28, 216966), (30, -100042), (42, -180426), (44, 53558), (50, 140584), (52, -121392), (66, -126896), (68, 40464), (70, -156398), (78, 28558), (98, 81438), (102, 131732), (110, -824), (117, -34735), (130, 151294), (153, 34735), (154, 100200), (170, -91268), (182, -69470), (242, 33024), (255, -40464), (273, -20232), (286, -130614), (325, -65307), (338, -20232), (357, 20232), (425, 105771), (429, 65307), (455, 54967), (561, -65307), (595, -54967), (663, 20232), (867, -20232)] := by
  change add (mul [(1, 20232)] (minor tbl 0x6216310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x5216310, [(1, -54967)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 183415), (12, -24906), (18, 135101), (20, -243729), (28, 107032), (30, -45075), (42, -70492), (44, -56376), (50, 140584), (52, 43509), (66, -16962), (68, 95431), (70, -211365), (78, -191310), (98, 81438), (102, 131732), (110, 109110), (117, 20232), (130, 151294), (153, -20232), (154, 100200), (165, -54967), (170, -146235), (182, -69470), (242, 33024), (255, 14503), (273, -20232), (286, -130614), (325, -65307), (338, -20232), (357, 20232), (425, 105771), (429, 65307), (455, 54967), (561, -65307), (595, -54967), (663, 20232), (867, -20232)] := by
  change add (mul [(1, -54967)] (minor tbl 0x5216310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4216310, [(1, 65307)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 118108), (12, -24906), (18, 135101), (20, -178422), (28, 237646), (30, -110382), (42, -70492), (44, -56376), (50, 140584), (52, -152412), (66, 48345), (68, 160738), (70, -146058), (78, -60696), (98, 81438), (102, 1118), (110, 109110), (117, 20232), (130, 151294), (153, -20232), (154, -30414), (165, -54967), (170, -211542), (182, -69470), (242, 33024), (255, 14503), (273, -20232), (325, -65307), (338, -20232), (357, 20232), (425, 105771), (455, 54967), (595, -54967), (663, 20232), (867, -20232)] := by
  change add (mul [(1, 65307)] (minor tbl 0x4216310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4315310, [(1, -40464)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 199036), (12, -105834), (18, 135101), (20, -340278), (28, 237646), (30, -150846), (42, -70492), (44, -137304), (50, 221512), (52, -152412), (66, 129273), (68, 160738), (70, -146058), (78, -60696), (98, 81438), (102, 1118), (110, 68646), (117, 20232), (130, 313150), (153, -20232), (154, -30414), (165, -54967), (170, -211542), (182, -69470), (242, 33024), (255, 14503), (273, -20232), (325, -105771), (338, -20232), (357, 20232), (425, 105771), (455, 54967), (595, -54967), (663, 20232), (867, -20232)] := by
  change add (mul [(1, -40464)] (minor tbl 0x4315310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x6215310, [(1, 54967)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 144069), (12, -50867), (18, 135101), (20, -340278), (28, 347580), (30, -205813), (42, -15525), (44, -27370), (50, 221512), (52, -317313), (66, 19339), (68, 105771), (70, -91091), (78, -60696), (98, -28496), (102, 56085), (110, -41288), (117, 20232), (130, 423084), (153, -20232), (154, -30414), (170, -211542), (182, 40464), (242, 33024), (255, -40464), (273, -20232), (325, -105771), (338, -20232), (357, 20232), (425, 105771), (663, 20232), (867, -20232)] := by
  change add (mul [(1, 54967)] (minor tbl 0x6215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x5215310, [(1, -64780)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 467969), (12, -309987), (18, 70321), (20, -469838), (28, 218020), (30, -76253), (42, 114035), (44, -27370), (50, 221512), (52, -317313), (66, 19339), (68, 105771), (70, -155871), (78, -60696), (98, -28496), (102, 56085), (110, -41288), (117, 20232), (130, 423084), (153, -20232), (154, -30414), (170, -211542), (182, 40464), (242, 33024), (255, -40464), (273, -20232), (325, -105771), (338, -20232), (357, 20232), (425, 105771), (663, 20232), (867, -20232)] := by
  change add (mul [(1, -64780)] (minor tbl 0x5215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4215310, [(1, -15207)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 544004), (12, -340401), (18, 70321), (20, -500252), (28, 187606), (30, -45839), (42, 114035), (44, -57784), (50, 221512), (52, -347727), (66, 4132), (68, 105771), (70, -171078), (78, -30282), (98, -28496), (102, 56085), (110, -41288), (117, 20232), (130, 453498), (153, -20232), (170, -211542), (182, 40464), (195, -15207), (242, 33024), (255, -40464), (273, -20232), (325, -105771), (338, -20232), (357, 20232), (425, 105771), (663, 20232), (867, -20232)] := by
  change add (mul [(1, -15207)] (minor tbl 0x4215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4314310, [(1, 16512)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 510980), (12, -340401), (18, 70321), (20, -434204), (28, 187606), (30, -45839), (42, 114035), (44, 8264), (50, 188488), (52, -347727), (66, 4132), (68, 105771), (70, -171078), (78, -30282), (98, -28496), (102, 56085), (110, -8264), (117, 20232), (130, 453498), (153, -20232), (170, -211542), (182, 40464), (195, -15207), (255, -40464), (273, -20232), (325, -105771), (338, -20232), (357, 20232), (425, 105771), (663, 20232), (867, -20232)] := by
  change add (mul [(1, 16512)] (minor tbl 0x4314310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x6214310, [(1, -105771)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 616751), (12, -446172), (18, 70321), (20, -434204), (28, -23936), (30, 59932), (42, 8264), (44, 8264), (50, 82717), (52, -30414), (66, 4132), (70, 40464), (78, -30282), (98, -28496), (102, 161856), (110, -8264), (117, 20232), (130, 30414), (153, -20232), (182, 40464), (195, -15207), (255, -40464), (273, -20232), (338, -20232), (357, 20232), (663, 20232), (867, -20232)] := by
  change add (mul [(1, -105771)] (minor tbl 0x6214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x5214310, [(1, 55671)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 338396), (12, -223488), (18, 125992), (20, -211520), (28, -23936), (30, -162752), (42, 8264), (44, 8264), (50, 138388), (52, 80928), (66, 4132), (70, 40464), (78, -141624), (98, -28496), (102, 161856), (110, -8264), (117, 20232), (130, -80928), (153, -20232), (182, 40464), (195, 40464), (255, -40464), (273, -20232), (338, -20232), (357, 20232), (663, 20232), (867, -20232)] := by
  change add (mul [(1, 55671)] (minor tbl 0x5214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4214310, [(1, -4132)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 359056), (12, -231752), (18, 125992), (20, -228048), (28, -23936), (30, -154488), (42, 8264), (50, 134256), (52, 80928), (70, 40464), (78, -141624), (98, -28496), (102, 161856), (117, 20232), (130, -80928), (153, -20232), (182, 40464), (195, 40464), (255, -40464), (273, -20232), (338, -20232), (357, 20232), (663, 20232), (867, -20232)] := by
  change add (mul [(1, -4132)] (minor tbl 0x4214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x6216210, [(1, -10116)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 359056), (12, -211520), (18, 125992), (20, -228048), (28, -23936), (30, -154488), (42, -11968), (50, 134256), (52, 80928), (70, 40464), (78, -161856), (98, -8264), (102, 121392), (117, 20232), (130, -80928), (195, 40464), (255, -40464)] := by
  change add (mul [(1, -10116)] (minor tbl 0x6216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x4216210, [(1, 40464)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 359056), (12, -171056), (18, 85528), (20, -228048), (28, 56992), (30, -114024), (42, 28496), (50, 134256), (70, -40464), (78, -80928), (98, -8264), (117, 20232)] := by
  change add (mul [(1, 40464)] (minor tbl 0x4216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, -4132)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 367320), (12, -187584), (18, 93792), (20, -228048), (28, 40464), (30, -114024), (42, 20232), (50, 134256), (70, -40464), (78, -80928), (117, 20232)] := by
  change add (mul [(1, -4132)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x4215210, [(1, -20232)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 407784), (12, -268512), (18, 134256), (20, -268512), (30, -134256), (50, 134256)] := by
  change add (mul [(1, -20232)] (minor tbl 0x4215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 67128)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 273528)] := by
  change add (mul [(1, 67128)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x4d598da140470000, scale := 273528,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 273528) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes653364

#print axioms Core4Spokes653364.all_checked
#print axioms Core4Spokes653364.no_realization

namespace Core4Spokes653634

private abbrev tbl := table 7 7 0x47718da140470000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_2 : minor tbl 0x3216210 = [(12, 1), (18, -1), (28, -2), (30, 1), (42, 2), (52, 2), (70, 2), (78, 1), (102, -3), (105, -1), (130, -2), (255, 1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x6215310 = [(8, -1), (12, 1), (30, -1), (44, 2), (52, -3), (66, -2), (68, 1), (70, 1), (102, 2), (110, -2), (130, 2), (165, 1), (182, 2), (238, -2), (255, -1), (455, -1), (595, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4216310 = [(8, -1), (20, 1), (28, 4), (30, -1), (42, -2), (52, -3), (66, 1), (68, -1), (70, -1), (78, 2), (105, 1), (154, -2), (170, 1), (255, -1), (286, 2), (429, -1), (561, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x5216310 = [(8, -1), (18, 1), (20, 1), (28, 2), (30, -1), (42, -2), (44, 2), (52, -3), (66, -2), (68, -1), (70, 1), (78, 4), (110, -2), (117, -1), (153, 1), (165, 1), (170, 1), (255, -1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x6316310 = [(20, -2), (130, 2), (170, 6), (338, -2), (425, -2), (442, 4), (578, -2)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_14 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_15 : minor tbl 0x6215410 = [(20, -1), (28, 3), (42, 1), (44, -2), (66, -1), (98, -2), (110, 2), (130, -1), (170, -1), (182, 1), (238, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_17 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x6315410 = [(12, 1), (28, 2), (42, -2), (44, -3), (70, 1), (78, 1), (102, 1), (110, -1), (242, 2), (286, -1), (374, -1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x4216410 = [(8, 1), (12, -1), (20, -1), (28, 1), (42, -1), (52, -2), (68, 1), (70, 2), (78, 2), (102, -1), (130, -1), (170, -1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x4316410 = [(8, 1), (20, -1), (28, -2), (44, -1), (52, -2), (68, 4), (70, -1), (130, 2), (154, 2), (170, -1), (286, -1), (374, -1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5416410 = [(28, 3), (44, -3), (52, 1), (182, -2), (338, 1), (442, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x6416410 = [(8, -2), (28, 2), (52, 2), (68, 2), (98, -2), (182, 2), (238, 2), (338, -2), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5216510 = [(8, 1), (12, -1), (28, 2), (44, -2), (52, -2), (66, -1), (68, 1), (78, 2), (102, -1), (154, 2), (182, -1), (238, -1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5316510 = [(8, 1), (12, -1), (20, -1), (44, -2), (52, -2), (66, 2), (68, 4), (78, -1), (102, -1), (110, -1), (130, 2), (170, -1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x5416510 = [(28, 3), (44, -3), (52, -1), (286, 2), (338, -1), (442, -1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x6516510 = [(8, -2), (44, 2), (52, 2), (68, 2), (242, -2), (286, 2), (338, -2), (374, 2), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_28 : minor tbl 0x4314320 = [(8, 2), (20, -4), (44, 3), (50, 2), (66, -4), (110, 4), (242, -2), (275, -1), (363, 1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x5314320 = [(8, 2), (12, 3), (18, -2), (20, -2), (28, -2), (52, -2), (66, -4), (70, 2), (78, 2), (99, 1), (110, 2), (130, -1), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5414320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, 2), (130, -4), (154, -1), (286, 2), (325, 1), (429, -1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x6414320 = [(20, 1), (28, -2), (42, 2), (44, -1), (50, -1), (66, 1), (68, 2), (70, -2), (102, -2), (154, 1), (170, 2), (175, 1), (231, -1), (374, -1), (425, -1), (561, 1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x6514320 = [(12, -1), (18, 1), (28, -1), (42, 3), (63, -1), (68, 2), (70, -1), (78, -1), (98, -2), (102, -3), (130, 1), (153, 1), (182, 2), (238, 2), (245, 1), (442, -2), (455, -1), (595, -1), (1105, 1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x4215320 = [(8, -2), (12, 2), (20, -3), (42, -2), (44, 2), (50, 2), (52, 2), (66, -2), (70, 4), (78, 1), (130, -2), (154, -2), (175, -1), (231, 1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x5215320 = [(8, -2), (12, 4), (18, -2), (28, -3), (42, -4), (63, 1), (70, 4), (98, 2), (245, -1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x5415320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, -4), (117, 1), (130, 2), (154, -1), (182, 2), (455, -1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x6415320 = [(20, 1), (28, -2), (44, -1), (50, -1), (66, 3), (68, 2), (70, 2), (78, -1), (102, -2), (110, -4), (130, 1), (154, -1), (170, 2), (182, 2), (242, 2), (275, 1), (363, -1), (374, -1), (425, -1), (442, -2), (455, -1), (561, 1), (1105, 1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x6515320 = [(12, -1), (18, 1), (28, -1), (42, -1), (66, 4), (68, 2), (70, 1), (99, -1), (102, -3), (110, -2), (153, 1), (154, -2), (238, 2), (385, 1), (595, -1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x4325320 = [(8, -2), (12, 2), (20, 2), (28, 2), (30, 1), (44, 2), (52, -3), (66, -2), (70, -2), (154, 1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x3216320 = [(8, -1), (12, 1), (20, 1), (28, 2), (42, -2), (52, -3), (68, 1), (70, 1), (102, 2), (170, -1)] := by decide +kernel
private theorem minor_40 : minor tbl 0x5216320 = [(12, 1), (18, -1), (28, -1), (42, -4), (44, 2), (52, -2), (63, 1), (66, 1), (70, 3), (78, 2), (98, 2), (102, 1), (110, -2), (153, -1), (182, -1), (238, -1), (245, -1), (595, 1)] := by decide +kernel

private def tail_41 : List WeightedMinor := []
private theorem value_41 : sumTerms tbl tail_41 = [] := rfl
private def tail_40 : List WeightedMinor := (0x5216320, [(1, 30)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(12, 30), (18, -30), (28, -30), (42, -120), (44, 60), (52, -60), (63, 30), (66, 30), (70, 90), (78, 60), (98, 60), (102, 30), (110, -60), (153, -30), (182, -30), (238, -30), (245, -30), (595, 30)] := by
  change add (mul [(1, 30)] (minor tbl 0x5216320)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x3216320, [(1, -102)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(8, 102), (12, -72), (18, -30), (20, -102), (28, -234), (42, 84), (44, 60), (52, 246), (63, 30), (66, 30), (68, -102), (70, -12), (78, 60), (98, 60), (102, -174), (110, -60), (153, -30), (170, 102), (182, -30), (238, -30), (245, -30), (595, 30)] := by
  change add (mul [(1, -102)] (minor tbl 0x3216320)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x4325320, [(1, 150)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, -198), (12, 228), (18, -30), (20, 198), (28, 66), (30, 150), (42, 84), (44, 360), (52, -204), (63, 30), (66, -270), (68, -102), (70, -312), (78, 60), (98, 60), (102, -174), (110, -60), (153, -30), (154, 150), (170, 102), (182, -30), (238, -30), (245, -30), (595, 30)] := by
  change add (mul [(1, 150)] (minor tbl 0x4325320)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x6515320, [(1, -87)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, -198), (12, 315), (18, -117), (20, 198), (28, 153), (30, 150), (42, 171), (44, 360), (52, -204), (63, 30), (66, -618), (68, -276), (70, -399), (78, 60), (98, 60), (99, 87), (102, 87), (110, 114), (153, -117), (154, 324), (170, 102), (182, -30), (238, -204), (245, -30), (385, -87), (595, 117)] := by
  change add (mul [(1, -87)] (minor tbl 0x6515320)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x6415320, [(1, -87)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, -198), (12, 315), (18, -117), (20, 111), (28, 327), (30, 150), (42, 171), (44, 447), (50, 87), (52, -204), (63, 30), (66, -879), (68, -450), (70, -573), (78, 147), (98, 60), (99, 87), (102, 261), (110, 462), (130, -87), (153, -117), (154, 411), (170, -72), (182, -204), (238, -204), (242, -174), (245, -30), (275, -87), (363, 87), (374, 87), (385, -87), (425, 87), (442, 174), (455, 87), (561, -87), (595, 117), (1105, -87)] := by
  change add (mul [(1, -87)] (minor tbl 0x6415320)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x5415320, [(1, 30)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, -198), (12, 375), (18, -177), (20, 171), (28, 267), (30, 180), (42, 171), (44, 387), (50, 27), (52, -204), (63, 30), (66, -819), (68, -450), (70, -513), (78, 27), (98, 60), (99, 87), (102, 261), (110, 462), (117, 30), (130, -27), (153, -117), (154, 381), (170, -72), (182, -144), (238, -204), (242, -174), (245, -30), (275, -87), (363, 87), (374, 87), (385, -87), (425, 87), (442, 174), (455, 57), (561, -87), (595, 117), (1105, -87)] := by
  change add (mul [(1, 30)] (minor tbl 0x5415320)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x5215320, [(1, 57)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, -312), (12, 603), (18, -291), (20, 171), (28, 96), (30, 180), (42, -57), (44, 387), (50, 27), (52, -204), (63, 87), (66, -819), (68, -450), (70, -285), (78, 27), (98, 174), (99, 87), (102, 261), (110, 462), (117, 30), (130, -27), (153, -117), (154, 381), (170, -72), (182, -144), (238, -204), (242, -174), (245, -87), (275, -87), (363, 87), (374, 87), (385, -87), (425, 87), (442, 174), (455, 57), (561, -87), (595, 117), (1105, -87)] := by
  change add (mul [(1, 57)] (minor tbl 0x5215320)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x4215320, [(1, 123)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, -558), (12, 849), (18, -291), (20, -198), (28, 96), (30, 180), (42, -303), (44, 633), (50, 273), (52, 42), (63, 87), (66, -1065), (68, -450), (70, 207), (78, 150), (98, 174), (99, 87), (102, 261), (110, 462), (117, 30), (130, -273), (153, -117), (154, 135), (170, -72), (175, -123), (182, -144), (231, 123), (238, -204), (242, -174), (245, -87), (275, -87), (363, 87), (374, 87), (385, -87), (425, 87), (442, 174), (455, 57), (561, -87), (595, 117), (1105, -87)] := by
  change add (mul [(1, 123)] (minor tbl 0x4215320)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x6514320, [(1, 87)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, -558), (12, 762), (18, -204), (20, -198), (28, 9), (30, 180), (42, -42), (44, 633), (50, 273), (52, 42), (66, -1065), (68, -276), (70, 120), (78, 63), (99, 87), (110, 462), (117, 30), (130, -186), (153, -30), (154, 135), (170, -72), (175, -123), (182, 30), (231, 123), (238, -30), (242, -174), (275, -87), (363, 87), (374, 87), (385, -87), (425, 87), (455, -30), (561, -87), (595, 30)] := by
  change add (mul [(1, 87)] (minor tbl 0x6514320)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x6414320, [(1, 123)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -558), (12, 762), (18, -204), (20, -75), (28, -237), (30, 180), (42, 204), (44, 510), (50, 150), (52, 42), (66, -942), (68, -30), (70, -126), (78, 63), (99, 87), (102, -246), (110, 462), (117, 30), (130, -186), (153, -30), (154, 258), (170, 174), (182, 30), (238, -30), (242, -174), (275, -87), (363, 87), (374, -36), (385, -87), (425, -36), (455, -30), (561, 36), (595, 30)] := by
  change add (mul [(1, 123)] (minor tbl 0x6414320)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5414320, [(1, 36)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, -558), (12, 834), (18, -276), (20, -3), (28, -309), (30, 216), (42, 204), (44, 438), (50, 78), (52, 42), (66, -870), (68, -30), (70, -54), (78, 135), (99, 87), (102, -246), (110, 462), (117, 30), (130, -330), (153, -30), (154, 222), (170, 174), (182, 30), (238, -30), (242, -174), (275, -87), (286, 72), (325, 36), (363, 87), (374, -36), (385, -87), (425, -36), (429, -36), (455, -30), (561, 36), (595, 30)] := by
  change add (mul [(1, 36)] (minor tbl 0x5414320)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x5314320, [(1, -87)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -732), (12, 573), (18, -102), (20, 171), (28, -135), (30, 216), (42, 204), (44, 438), (50, 78), (52, 216), (66, -522), (68, -30), (70, -228), (78, -39), (102, -246), (110, 288), (117, 30), (130, -243), (153, -30), (154, 48), (170, 174), (182, 30), (238, -30), (242, -174), (275, -87), (286, 72), (325, 36), (363, 87), (374, -36), (425, -36), (429, -36), (455, -30), (561, 36), (595, 30)] := by
  change add (mul [(1, -87)] (minor tbl 0x5314320)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x4314320, [(1, -87)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -906), (12, 573), (18, -102), (20, 519), (28, -135), (30, 216), (42, 204), (44, 177), (50, -96), (52, 216), (66, -174), (68, -30), (70, -228), (78, -39), (102, -246), (110, -60), (117, 30), (130, -243), (153, -30), (154, 48), (170, 174), (182, 30), (238, -30), (286, 72), (325, 36), (374, -36), (425, -36), (429, -36), (455, -30), (561, 36), (595, 30)] := by
  change add (mul [(1, -87)] (minor tbl 0x4314320)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x6516510, [(1, 90)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -1086), (12, 573), (18, -102), (20, 519), (28, -135), (30, 216), (42, 204), (44, 357), (50, -96), (52, 396), (66, -174), (68, 150), (70, -228), (78, -39), (102, -246), (110, -60), (117, 30), (130, -243), (153, -30), (154, 48), (170, 174), (182, 30), (238, -30), (242, -180), (286, 252), (325, 36), (338, -180), (374, 144), (425, -36), (429, -36), (442, 180), (455, -30), (561, 36), (578, -180), (595, 30)] := by
  change add (mul [(1, 90)] (minor tbl 0x6516510)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x5416510, [(1, 33)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -1086), (12, 573), (18, -102), (20, 519), (28, -36), (30, 216), (42, 204), (44, 258), (50, -96), (52, 363), (66, -174), (68, 150), (70, -228), (78, -39), (102, -246), (110, -60), (117, 30), (130, -243), (153, -30), (154, 48), (170, 174), (182, 30), (238, -30), (242, -180), (286, 318), (325, 36), (338, -213), (374, 144), (425, -36), (429, -36), (442, 147), (455, -30), (561, 36), (578, -180), (595, 30)] := by
  change add (mul [(1, 33)] (minor tbl 0x5416510)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5316510, [(1, 132)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, -954), (12, 441), (18, -102), (20, 387), (28, -36), (30, 216), (42, 204), (44, -6), (50, -96), (52, 99), (66, 90), (68, 678), (70, -228), (78, -171), (102, -378), (110, -192), (117, 30), (130, 21), (153, -30), (154, 48), (170, 42), (182, 30), (238, -30), (242, -180), (286, 318), (325, 36), (338, -213), (374, 144), (425, -36), (429, -36), (442, 147), (455, -30), (561, 36), (578, -180), (595, 30)] := by
  change add (mul [(1, 132)] (minor tbl 0x5316510)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5216510, [(1, -234)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, -1188), (12, 675), (18, -102), (20, 387), (28, -504), (30, 216), (42, 204), (44, 462), (50, -96), (52, 567), (66, 324), (68, 444), (70, -228), (78, -639), (102, -144), (110, -192), (117, 30), (130, 21), (153, -30), (154, -420), (170, 42), (182, 264), (238, 204), (242, -180), (286, 318), (325, 36), (338, -213), (374, 144), (425, -36), (429, -36), (442, 147), (455, -30), (561, 36), (578, -180), (595, 30)] := by
  change add (mul [(1, -234)] (minor tbl 0x5216510)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x6416410, [(1, -72)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, -1044), (12, 675), (18, -102), (20, 387), (28, -648), (30, 216), (42, 204), (44, 462), (50, -96), (52, 423), (66, 324), (68, 300), (70, -228), (78, -639), (98, 144), (102, -144), (110, -192), (117, 30), (130, 21), (153, -30), (154, -420), (170, 42), (182, 120), (238, 60), (242, -180), (286, 318), (325, 36), (338, -69), (374, 144), (425, -36), (429, -36), (442, 3), (455, -30), (561, 36), (578, -36), (595, 30)] := by
  change add (mul [(1, -72)] (minor tbl 0x6416410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5416410, [(1, 69)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, -1044), (12, 675), (18, -102), (20, 387), (28, -441), (30, 216), (42, 204), (44, 255), (50, -96), (52, 492), (66, 324), (68, 300), (70, -228), (78, -639), (98, 144), (102, -144), (110, -192), (117, 30), (130, 21), (153, -30), (154, -420), (170, 42), (182, -18), (238, 60), (242, -180), (286, 318), (325, 36), (374, 144), (425, -36), (429, -36), (442, 72), (455, -30), (561, 36), (578, -36), (595, 30)] := by
  change add (mul [(1, 69)] (minor tbl 0x5416410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x4316410, [(1, -108)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, -1152), (12, 675), (18, -102), (20, 495), (28, -225), (30, 216), (42, 204), (44, 363), (50, -96), (52, 708), (66, 324), (68, -132), (70, -120), (78, -639), (98, 144), (102, -144), (110, -192), (117, 30), (130, -195), (153, -30), (154, -636), (170, 150), (182, -18), (238, 60), (242, -180), (286, 426), (325, 36), (374, 252), (425, -36), (429, -36), (442, 72), (455, -30), (561, 36), (578, -36), (595, 30)] := by
  change add (mul [(1, -108)] (minor tbl 0x4316410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x4216410, [(1, 156)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, -996), (12, 519), (18, -102), (20, 339), (28, -69), (30, 216), (42, 48), (44, 363), (50, -96), (52, 396), (66, 324), (68, 24), (70, 192), (78, -327), (98, 144), (102, -300), (110, -192), (117, 30), (130, -351), (153, -30), (154, -636), (170, -6), (182, -18), (238, 60), (242, -180), (286, 426), (325, 36), (374, 252), (425, -36), (429, -36), (442, 72), (455, -30), (561, 36), (578, -36), (595, 30)] := by
  change add (mul [(1, 156)] (minor tbl 0x4216410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x5415410, [(1, 18)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, -996), (12, 519), (18, -102), (20, 339), (28, -69), (30, 216), (42, 48), (44, 363), (50, -96), (52, 504), (66, 324), (68, 24), (70, 192), (78, -327), (98, 144), (102, -300), (110, -192), (117, 30), (130, -351), (153, -30), (154, -636), (170, -6), (182, -18), (238, 60), (242, -180), (286, 426), (325, 36), (338, -36), (374, 252), (425, -36), (429, -36), (442, 72), (455, -30), (561, 36), (578, -36), (595, 30)] := by
  change add (mul [(1, 18)] (minor tbl 0x5415410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x6315410, [(1, 252)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, -996), (12, 771), (18, -102), (20, 339), (28, 435), (30, 216), (42, -456), (44, -393), (50, -96), (52, 504), (66, 324), (68, 24), (70, 444), (78, -75), (98, 144), (102, -48), (110, -444), (117, 30), (130, -351), (153, -30), (154, -636), (170, -6), (182, -18), (238, 60), (242, 324), (286, 174), (325, 36), (338, -36), (425, -36), (429, -36), (442, 72), (455, -30), (561, 36), (578, -36), (595, 30)] := by
  change add (mul [(1, 252)] (minor tbl 0x6315410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x5315410, [(1, -128)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, -996), (12, 387), (18, -102), (20, 339), (28, 435), (30, 216), (42, -456), (44, -9), (50, -96), (52, 248), (66, 324), (68, 24), (70, 444), (78, 181), (98, 144), (102, -48), (110, -444), (117, 30), (130, -479), (153, -30), (154, -636), (170, -6), (182, -18), (238, 60), (242, 324), (286, 174), (325, 36), (338, -36), (425, -36), (429, -36), (442, 72), (455, -30), (561, 36), (578, -36), (595, 30)] := by
  change add (mul [(1, -128)] (minor tbl 0x5315410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x4315410, [(1, -51)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, -996), (12, 234), (18, -102), (20, 339), (28, 435), (30, 216), (42, -456), (44, 144), (50, -96), (52, 350), (66, 324), (68, 24), (70, 444), (78, 181), (98, 144), (102, -48), (110, -444), (117, 30), (130, -428), (153, -30), (154, -636), (170, -6), (182, -18), (238, 60), (242, 324), (286, 72), (325, 36), (338, -36), (425, -36), (429, -36), (442, 72), (455, -30), (561, 36), (578, -36), (595, 30)] := by
  change add (mul [(1, -51)] (minor tbl 0x4315410)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x6215410, [(1, -120)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, -996), (12, 234), (18, -102), (20, 459), (28, 75), (30, 216), (42, -576), (44, 384), (50, -96), (52, 350), (66, 444), (68, 24), (70, 444), (78, 181), (98, 384), (102, -48), (110, -684), (117, 30), (130, -308), (153, -30), (154, -636), (170, 114), (182, -138), (238, -60), (242, 324), (286, 72), (325, 36), (338, -36), (425, -36), (429, -36), (442, 72), (455, -30), (561, 36), (578, -36), (595, 30)] := by
  change add (mul [(1, -120)] (minor tbl 0x6215410)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x5215410, [(1, -99)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -996), (12, 234), (18, -102), (20, 756), (28, -222), (30, 216), (42, -576), (44, 384), (50, -96), (52, 152), (66, 444), (68, 24), (70, 444), (78, 82), (98, 384), (102, -48), (110, -684), (117, 30), (130, -308), (153, -30), (154, -636), (170, 114), (182, 60), (238, -60), (242, 324), (286, 72), (325, 36), (338, -36), (425, -36), (429, -36), (442, 72), (455, -30), (561, 36), (578, -36), (595, 30)] := by
  change add (mul [(1, -99)] (minor tbl 0x5215410)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4215410, [(1, 94)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, -996), (12, 234), (18, -102), (20, 474), (28, 60), (30, 216), (42, -576), (44, 384), (50, -96), (52, -36), (66, 444), (68, 24), (70, 444), (78, -12), (98, 384), (102, -48), (110, -684), (117, 30), (130, -120), (153, -30), (154, -636), (170, 114), (182, 60), (238, -60), (242, 324), (286, 72), (325, 36), (338, -36), (425, -36), (429, -36), (442, 72), (455, -30), (561, 36), (578, -36), (595, 30)] := by
  change add (mul [(1, 94)] (minor tbl 0x4215410)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x6316310, [(1, -18)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, -996), (12, 234), (18, -102), (20, 510), (28, 60), (30, 216), (42, -576), (44, 384), (50, -96), (52, -36), (66, 444), (68, 24), (70, 444), (78, -12), (98, 384), (102, -48), (110, -684), (117, 30), (130, -156), (153, -30), (154, -636), (170, 6), (182, 60), (238, -60), (242, 324), (286, 72), (325, 36), (429, -36), (455, -30), (561, 36), (595, 30)] := by
  change add (mul [(1, -18)] (minor tbl 0x6316310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x5216310, [(1, 30)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, -1026), (12, 234), (18, -72), (20, 540), (28, 120), (30, 186), (42, -636), (44, 444), (50, -96), (52, -126), (66, 384), (68, -6), (70, 474), (78, 108), (98, 384), (102, -48), (110, -744), (130, -156), (154, -636), (165, 30), (170, 36), (182, 60), (238, -60), (242, 324), (255, -30), (286, 72), (325, 36), (429, -36), (455, -30), (561, 36), (595, 30)] := by
  change add (mul [(1, 30)] (minor tbl 0x5216310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4216310, [(1, -36)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, -990), (12, 234), (18, -72), (20, 504), (28, -24), (30, 222), (42, -564), (44, 444), (50, -96), (52, -18), (66, 348), (68, 30), (70, 510), (78, 36), (98, 384), (102, -48), (105, -36), (110, -744), (130, -156), (154, -564), (165, 30), (182, 60), (238, -60), (242, 324), (255, 6), (325, 36), (455, -30), (595, 30)] := by
  change add (mul [(1, -36)] (minor tbl 0x4216310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4315310, [(1, -36)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, -918), (12, 162), (18, -72), (20, 360), (28, -24), (30, 186), (42, -564), (44, 372), (50, -24), (52, -18), (66, 420), (68, 30), (70, 510), (78, 36), (98, 384), (102, -48), (105, -36), (110, -780), (130, -12), (154, -564), (165, 30), (182, 60), (238, -60), (242, 324), (255, 6), (455, -30), (595, 30)] := by
  change add (mul [(1, -36)] (minor tbl 0x4315310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x6215310, [(1, -30)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, -888), (12, 132), (18, -72), (20, 360), (28, -24), (30, 216), (42, -564), (44, 312), (50, -24), (52, 72), (66, 480), (70, 480), (78, 36), (98, 384), (102, -108), (105, -36), (110, -720), (130, -72), (154, -564), (242, 324), (255, 36)] := by
  change add (mul [(1, -30)] (minor tbl 0x6215310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x5215310, [(1, -126)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, -258), (12, -372), (18, -198), (20, 108), (28, -276), (30, 468), (42, -312), (44, 312), (50, -24), (52, 72), (66, 480), (70, 354), (78, 36), (98, 384), (102, -108), (105, -36), (110, -720), (130, -72), (154, -564), (242, 324), (255, 36)] := by
  change add (mul [(1, -126)] (minor tbl 0x5215310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x4215310, [(1, -282)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 1152), (12, -936), (18, -198), (20, -456), (28, -840), (30, 1032), (42, -312), (44, -252), (50, -24), (52, -492), (66, 198), (70, 72), (78, 600), (98, 384), (102, -108), (105, -36), (110, -720), (130, 492), (195, -282), (242, 324), (255, 36)] := by
  change add (mul [(1, -282)] (minor tbl 0x4215310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4314310, [(1, 162)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 828), (12, -936), (18, -198), (20, 192), (28, -840), (30, 1032), (42, -312), (44, 396), (50, -348), (52, -492), (66, 198), (70, 72), (78, 600), (98, 384), (102, -108), (105, -36), (110, -396), (130, 492), (195, -282), (255, 36)] := by
  change add (mul [(1, 162)] (minor tbl 0x4314310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x5214310, [(1, 282)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -582), (12, 192), (18, 84), (20, 1320), (28, -840), (30, -96), (42, -312), (44, 396), (50, -66), (52, 72), (66, 198), (70, 72), (78, 36), (98, 384), (102, -108), (105, -36), (110, -396), (130, -72), (255, 36)] := by
  change add (mul [(1, 282)] (minor tbl 0x5214310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x4214310, [(1, -198)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 408), (12, -204), (18, 84), (20, 528), (28, -840), (30, 300), (42, -312), (50, -264), (52, 72), (70, 72), (78, 36), (98, 384), (102, -108), (105, -36), (130, -72), (255, 36)] := by
  change add (mul [(1, -198)] (minor tbl 0x4214310)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x3216210, [(1, -36)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 408), (12, -240), (18, 120), (20, 528), (28, -768), (30, 264), (42, -384), (50, -264), (98, 384)] := by
  change add (mul [(1, -36)] (minor tbl 0x3216210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x5215210, [(1, 192)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 24), (12, 528), (18, -264), (20, 528), (30, 264), (50, -264)] := by
  change add (mul [(1, 192)] (minor tbl 0x5215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -132)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 288)] := by
  change add (mul [(1, -132)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x47718da140470000, scale := 288,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 288) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes653634

#print axioms Core4Spokes653634.all_checked
#print axioms Core4Spokes653634.no_realization

namespace Core4Spokes654300

private abbrev tbl := table 7 7 0x15991a140470000

private theorem minor_0 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_1 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5216210 = [(12, -3), (42, 1), (44, 2), (52, -2), (66, 1), (78, 2), (102, 1), (153, -1), (154, -2), (182, 2), (273, -1), (357, 1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x6216210 = [(12, -2), (66, 2), (78, 2), (102, 4), (153, -2), (242, -2), (286, 4), (338, -2), (429, -2), (561, 2), (663, 2), (867, -2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x6214310 = [(8, 1), (12, -1), (20, -2), (28, 2), (42, 1), (50, 1), (52, -3), (68, -1), (70, -2), (102, 1), (130, 4), (255, -1), (325, -1), (425, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x6215310 = [(8, 1), (12, -1), (20, -2), (28, 2), (42, 1), (52, -3), (68, -1), (70, 1), (98, -2), (102, 1), (130, 2), (182, 2), (255, -1), (455, -1), (595, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4216310 = [(8, 1), (12, -2), (20, -1), (44, 2), (52, -3), (66, 1), (68, -1), (78, 2), (110, 1), (170, 1), (242, -2), (255, -1), (286, 2), (429, -1), (561, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x5216310 = [(8, 1), (12, -2), (18, 1), (20, -1), (44, 2), (52, -3), (66, -2), (68, -1), (78, 4), (110, 1), (117, -1), (153, 1), (170, 1), (255, -1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x6216310 = [(8, 1), (12, -1), (20, -1), (42, 1), (52, -2), (68, -2), (78, 1), (102, 2), (110, 1), (130, 1), (154, -2), (170, 2), (182, 2), (255, -2), (273, -1), (286, 2), (338, -1), (357, 1), (442, -2), (578, 1), (663, 1), (715, -1), (867, -1), (935, 1), (1105, 1), (1445, -1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4316310 = [(20, -3), (28, 2), (52, -2), (70, 1), (110, 1), (130, 2), (154, -2), (170, 1), (286, 2), (425, -1), (715, -1), (935, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_15 : minor tbl 0x6215410 = [(20, 1), (28, -1), (130, -1), (170, -1), (182, 1), (238, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_17 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x4216410 = [(8, -1), (12, -2), (20, 1), (44, 3), (52, -2), (68, 1), (78, 2), (102, -1), (130, -1), (170, -1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x5216410 = [(8, -1), (12, -2), (20, 1), (44, 3), (52, -2), (68, 1), (78, 3), (102, -1), (130, -1), (170, -1), (286, -2), (338, 2), (507, -1), (663, 1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x6216410 = [(8, -1), (20, 1), (44, -1), (52, 3), (68, 2), (102, 1), (130, -2), (170, -2), (286, 1), (338, -2), (374, 1), (442, 1), (578, -1), (663, 1), (845, 1), (867, -1), (1105, -2), (1445, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5316410 = [(8, -1), (20, -2), (28, 3), (44, 1), (52, -2), (68, 1), (130, 3), (170, -1), (182, -2), (286, -1), (338, 2), (374, -1), (845, -1), (1105, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x5414320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, 2), (130, -4), (154, -1), (286, 2), (325, 1), (429, -1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x6414320 = [(12, 2), (20, -3), (28, 2), (42, -2), (44, -1), (70, 1), (110, 2), (170, 1), (242, -1), (374, -1), (425, -1), (561, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x6514320 = [(12, 3), (20, -2), (28, 1), (42, -2), (44, -2), (66, -1), (78, -1), (98, 1), (102, -1), (110, 2), (130, 1), (153, 1), (182, -2), (238, 1), (273, 1), (286, 2), (595, -1), (663, -1), (715, -1), (1105, 1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x6415320 = [(12, 2), (20, -3), (28, 2), (42, -2), (44, -1), (70, 1), (78, -1), (110, 2), (130, 1), (170, 1), (182, -2), (242, -1), (273, 1), (286, 2), (374, -1), (425, -1), (561, 1), (663, -1), (715, -1), (1105, 1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x4325320 = [(8, -2), (12, 2), (20, 2), (28, 2), (30, 1), (44, 2), (52, -3), (66, -2), (70, -2), (154, 1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x5416320 = [(12, -2), (20, -2), (28, 2), (30, 1), (44, 2), (78, 2), (130, 2), (153, -1), (154, -1), (182, -2), (195, -1), (255, 1), (286, -2), (425, -1), (561, 1), (595, 1), (1001, 1), (1309, -1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x6416320 = [(20, -1), (28, -2), (44, 3), (70, 1), (102, -3), (130, 1), (170, 5), (182, 2), (242, -1), (286, -3), (357, -1), (374, -2), (425, -2), (455, -1), (561, 2), (595, 1), (867, 1), (935, 1), (1105, 1), (1445, -2), (1573, 1), (2057, -1), (2431, -1), (3179, 1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x6516320 = [(12, 1), (28, -3), (44, 2), (66, -1), (78, -1), (98, 1), (102, -5), (153, 2), (170, 3), (182, 3), (238, 2), (286, -2), (357, -1), (429, 1), (561, -1), (595, -2), (637, -1), (663, -1), (833, 1), (867, 2), (935, 1), (1445, -1), (1547, 1), (2023, -1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x5215420 = [(20, -2), (28, 2), (30, 2), (42, -2), (52, 2), (70, -1), (78, -2), (98, 1), (182, -2), (273, 1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x5415420 = [(52, 4), (78, -4), (130, 1), (182, 1), (338, -2), (507, 1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x5216520 = [(8, -2), (12, 2), (28, 3), (44, 2), (66, -2), (98, -1), (154, 1), (182, -4), (238, 1), (357, 1), (637, 1), (833, -1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x6216520 = [(8, -1), (28, 1), (52, 2), (68, 2), (102, -3), (154, -1), (182, -1), (238, -2), (242, 1), (286, -2), (357, 2), (374, 2), (561, -1), (578, -1), (867, 1), (1001, 1), (1309, -1), (1547, -1), (2023, 1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x4315430 = [(12, 2), (30, -2), (44, -2), (52, -2), (66, 1), (110, 2), (130, 2), (242, -1), (286, 2), (715, -1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x4316430 = [(8, -2), (20, 2), (28, 2), (44, 3), (70, -2), (154, 1), (242, -1), (286, -4), (374, 1), (935, 1), (1573, 1), (2057, -1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x6316430 = [(8, -1), (44, 1), (52, 2), (68, 2), (98, 1), (154, -1), (170, -3), (182, -2), (238, 2), (286, -1), (374, -2), (578, -1), (595, -1), (935, 2), (1001, 1), (1309, -1), (1445, 1), (2431, -1), (3179, 1)] := by decide +kernel

private def tail_38 : List WeightedMinor := []
private theorem value_38 : sumTerms tbl tail_38 = [] := rfl
private def tail_37 : List WeightedMinor := (0x6316430, [(1, -1)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, 1), (44, -1), (52, -2), (68, -2), (98, -1), (154, 1), (170, 3), (182, 2), (238, -2), (286, 1), (374, 2), (578, 1), (595, 1), (935, -2), (1001, -1), (1309, 1), (1445, -1), (2431, 1), (3179, -1)] := by
  change add (mul [(1, -1)] (minor tbl 0x6316430)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x4316430, [(1, -1)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, 3), (20, -2), (28, -2), (44, -4), (52, -2), (68, -2), (70, 2), (98, -1), (170, 3), (182, 2), (238, -2), (242, 1), (286, 5), (374, 1), (578, 1), (595, 1), (935, -3), (1001, -1), (1309, 1), (1445, -1), (1573, -1), (2057, 1), (2431, 1), (3179, -1)] := by
  change add (mul [(1, -1)] (minor tbl 0x4316430)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x4315430, [(1, -4)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, 3), (12, -8), (20, -2), (28, -2), (30, 8), (44, 4), (52, 6), (66, -4), (68, -2), (70, 2), (98, -1), (110, -8), (130, -8), (170, 3), (182, 2), (238, -2), (242, 5), (286, -3), (374, 1), (578, 1), (595, 1), (715, 4), (935, -3), (1001, -1), (1309, 1), (1445, -1), (1573, -1), (2057, 1), (2431, 1), (3179, -1)] := by
  change add (mul [(1, -4)] (minor tbl 0x4315430)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x6216520, [(1, -1)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 4), (12, -8), (20, -2), (28, -3), (30, 8), (44, 4), (52, 4), (66, -4), (68, -4), (70, 2), (98, -1), (102, 3), (110, -8), (130, -8), (154, 1), (170, 3), (182, 3), (242, 4), (286, -1), (357, -2), (374, -1), (561, 1), (578, 2), (595, 1), (715, 4), (867, -1), (935, -3), (1001, -2), (1309, 2), (1445, -1), (1547, 1), (1573, -1), (2023, -1), (2057, 1), (2431, 1), (3179, -1)] := by
  change add (mul [(1, -1)] (minor tbl 0x6216520)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x5216520, [(1, -1)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 6), (12, -10), (20, -2), (28, -6), (30, 8), (44, 2), (52, 4), (66, -2), (68, -4), (70, 2), (102, 3), (110, -8), (130, -8), (170, 3), (182, 7), (238, -1), (242, 4), (286, -1), (357, -3), (374, -1), (561, 1), (578, 2), (595, 1), (637, -1), (715, 4), (833, 1), (867, -1), (935, -3), (1001, -2), (1309, 2), (1445, -1), (1547, 1), (1573, -1), (2023, -1), (2057, 1), (2431, 1), (3179, -1)] := by
  change add (mul [(1, -1)] (minor tbl 0x5216520)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x5415420, [(1, 2)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 6), (12, -10), (20, -2), (28, -6), (30, 8), (44, 2), (52, 12), (66, -2), (68, -4), (70, 2), (78, -8), (102, 3), (110, -8), (130, -6), (170, 3), (182, 9), (238, -1), (242, 4), (286, -1), (338, -4), (357, -3), (374, -1), (507, 2), (561, 1), (578, 2), (595, 1), (637, -1), (715, 4), (833, 1), (867, -1), (935, -3), (1001, -2), (1309, 2), (1445, -1), (1547, 1), (1573, -1), (2023, -1), (2057, 1), (2431, 1), (3179, -1)] := by
  change add (mul [(1, 2)] (minor tbl 0x5415420)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x5215420, [(1, 2)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, 6), (12, -10), (20, -6), (28, -2), (30, 12), (42, -4), (44, 2), (52, 16), (66, -2), (68, -4), (78, -12), (98, 2), (102, 3), (110, -8), (130, -6), (170, 3), (182, 5), (238, -1), (242, 4), (273, 2), (286, -1), (338, -4), (357, -3), (374, -1), (507, 2), (561, 1), (578, 2), (595, 1), (637, -1), (715, 4), (833, 1), (867, -1), (935, -3), (1001, -2), (1309, 2), (1445, -1), (1547, 1), (1573, -1), (2023, -1), (2057, 1), (2431, 1), (3179, -1)] := by
  change add (mul [(1, 2)] (minor tbl 0x5215420)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x6516320, [(1, -1)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 6), (12, -11), (20, -6), (28, 1), (30, 12), (42, -4), (52, 16), (66, -1), (68, -4), (78, -11), (98, 1), (102, 8), (110, -8), (130, -6), (153, -2), (182, 2), (238, -3), (242, 4), (273, 2), (286, 1), (338, -4), (357, -2), (374, -1), (429, -1), (507, 2), (561, 2), (578, 2), (595, 3), (663, 1), (715, 4), (867, -3), (935, -4), (1001, -2), (1309, 2), (1573, -1), (2057, 1), (2431, 1), (3179, -1)] := by
  change add (mul [(1, -1)] (minor tbl 0x6516320)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x6416320, [(1, 1)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 6), (12, -11), (20, -7), (28, -1), (30, 12), (42, -4), (44, 3), (52, 16), (66, -1), (68, -4), (70, 1), (78, -11), (98, 1), (102, 5), (110, -8), (130, -5), (153, -2), (170, 5), (182, 4), (238, -3), (242, 3), (273, 2), (286, -2), (338, -4), (357, -3), (374, -3), (425, -2), (429, -1), (455, -1), (507, 2), (561, 4), (578, 2), (595, 4), (663, 1), (715, 4), (867, -2), (935, -3), (1001, -2), (1105, 1), (1309, 2), (1445, -2)] := by
  change add (mul [(1, 1)] (minor tbl 0x6416320)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x5416320, [(1, 2)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 6), (12, -15), (20, -11), (28, 3), (30, 14), (42, -4), (44, 7), (52, 16), (66, -1), (68, -4), (70, 1), (78, -7), (98, 1), (102, 5), (110, -8), (130, -1), (153, -4), (154, -2), (170, 5), (195, -2), (238, -3), (242, 3), (255, 2), (273, 2), (286, -6), (338, -4), (357, -3), (374, -3), (425, -4), (429, -1), (455, -1), (507, 2), (561, 6), (578, 2), (595, 6), (663, 1), (715, 4), (867, -2), (935, -3), (1105, 1), (1445, -2)] := by
  change add (mul [(1, 2)] (minor tbl 0x5416320)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x4325320, [(1, 4)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -2), (12, -7), (20, -3), (28, 11), (30, 18), (42, -4), (44, 15), (52, 4), (66, -9), (68, -4), (70, -7), (78, -7), (98, 1), (102, 5), (110, -8), (130, -1), (153, -4), (154, 2), (170, 5), (195, -2), (238, -3), (242, 3), (255, 2), (273, 2), (286, -6), (338, -4), (357, -3), (374, -3), (425, -4), (429, -1), (455, -1), (507, 2), (561, 6), (578, 2), (595, 6), (663, 1), (715, 4), (867, -2), (935, -3), (1105, 1), (1445, -2)] := by
  change add (mul [(1, 4)] (minor tbl 0x4325320)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x6415320, [(1, -4)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -2), (12, -15), (20, 9), (28, 3), (30, 18), (42, 4), (44, 19), (52, 4), (66, -9), (68, -4), (70, -11), (78, -3), (98, 1), (102, 5), (110, -16), (130, -5), (153, -4), (154, 2), (170, 1), (182, 8), (195, -2), (238, -3), (242, 7), (255, 2), (273, -2), (286, -14), (338, -4), (357, -3), (374, 1), (429, -1), (455, -1), (507, 2), (561, 2), (578, 2), (595, 6), (663, 5), (715, 8), (867, -2), (935, -3), (1105, -3), (1445, -2)] := by
  change add (mul [(1, -4)] (minor tbl 0x6415320)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x6514320, [(1, 5)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, -2), (20, -1), (28, 8), (30, 18), (42, -6), (44, 9), (52, 4), (66, -14), (68, -4), (70, -11), (78, -8), (98, 6), (110, -6), (153, 1), (154, 2), (170, 1), (182, -2), (195, -2), (238, 2), (242, 7), (255, 2), (273, 3), (286, -4), (338, -4), (357, -3), (374, 1), (429, -1), (455, -1), (507, 2), (561, 2), (578, 2), (595, 1), (715, 3), (867, -2), (935, -3), (1105, 2), (1445, -2)] := by
  change add (mul [(1, 5)] (minor tbl 0x6514320)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x6414320, [(1, 1)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, -2), (12, 2), (20, -4), (28, 10), (30, 18), (42, -8), (44, 8), (52, 4), (66, -14), (68, -4), (70, -10), (78, -8), (98, 6), (110, -4), (153, 1), (154, 2), (170, 2), (182, -2), (195, -2), (238, 2), (242, 6), (255, 2), (273, 3), (286, -4), (338, -4), (357, -3), (425, -1), (429, -1), (455, -1), (507, 2), (561, 3), (578, 2), (595, 1), (715, 3), (867, -2), (935, -3), (1105, 2), (1445, -2)] := by
  change add (mul [(1, 1)] (minor tbl 0x6414320)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x5414320, [(1, 2)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, -2), (12, 6), (18, -4), (28, 6), (30, 20), (42, -8), (44, 4), (50, -4), (52, 4), (66, -10), (68, -4), (70, -6), (78, -4), (98, 6), (110, -4), (130, -8), (153, 1), (170, 2), (182, -2), (195, -2), (238, 2), (242, 6), (255, 2), (273, 3), (325, 2), (338, -4), (357, -3), (425, -1), (429, -3), (455, -1), (507, 2), (561, 3), (578, 2), (595, 1), (715, 3), (867, -2), (935, -3), (1105, 2), (1445, -2)] := by
  change add (mul [(1, 2)] (minor tbl 0x5414320)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5316410, [(1, 4)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, -6), (12, 6), (18, -4), (20, -8), (28, 18), (30, 20), (42, -8), (44, 8), (50, -4), (52, -4), (66, -10), (70, -6), (78, -4), (98, 6), (110, -4), (130, 4), (153, 1), (170, -2), (182, -10), (195, -2), (238, 2), (242, 6), (255, 2), (273, 3), (286, -4), (325, 2), (338, 4), (357, -3), (374, -4), (425, -1), (429, -3), (455, -1), (507, 2), (561, 3), (578, 2), (595, 1), (715, 3), (845, -4), (867, -2), (935, -3), (1105, 6), (1445, -2)] := by
  change add (mul [(1, 4)] (minor tbl 0x5316410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x6216410, [(1, 4)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, -10), (12, 6), (18, -4), (20, -4), (28, 18), (30, 20), (42, -8), (44, 4), (50, -4), (52, 8), (66, -10), (68, 8), (70, -6), (78, -4), (98, 6), (102, 4), (110, -4), (130, -4), (153, 1), (170, -10), (182, -10), (195, -2), (238, 2), (242, 6), (255, 2), (273, 3), (325, 2), (338, -4), (357, -3), (425, -1), (429, -3), (442, 4), (455, -1), (507, 2), (561, 3), (578, -2), (595, 1), (663, 4), (715, 3), (867, -6), (935, -3), (1105, -2), (1445, 2)] := by
  change add (mul [(1, 4)] (minor tbl 0x6216410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x5216410, [(1, 2)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, -12), (12, 2), (18, -4), (20, -2), (28, 18), (30, 20), (42, -8), (44, 10), (50, -4), (52, 4), (66, -10), (68, 10), (70, -6), (78, 2), (98, 6), (102, 2), (110, -4), (130, -6), (153, 1), (170, -12), (182, -10), (195, -2), (238, 2), (242, 6), (255, 2), (273, 3), (286, -4), (325, 2), (357, -3), (425, -1), (429, -3), (442, 4), (455, -1), (561, 3), (578, -2), (595, 1), (663, 6), (715, 3), (867, -6), (935, -3), (1105, -2), (1445, 2)] := by
  change add (mul [(1, 2)] (minor tbl 0x5216410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x4216410, [(1, -8)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, -4), (12, 18), (18, -4), (20, -10), (28, 18), (30, 20), (42, -8), (44, -14), (50, -4), (52, 20), (66, -10), (68, 2), (70, -6), (78, -14), (98, 6), (102, 10), (110, -4), (130, 2), (153, 1), (170, -4), (182, -10), (195, -2), (238, 2), (242, 6), (255, 2), (273, 3), (286, -4), (325, 2), (357, -3), (425, -1), (429, -3), (442, 4), (455, -1), (561, 3), (578, -2), (595, 1), (663, 6), (715, 3), (867, -6), (935, -3), (1105, -2), (1445, 2)] := by
  change add (mul [(1, -8)] (minor tbl 0x4216410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x5415410, [(1, 3)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, -4), (12, 18), (18, -4), (20, -10), (28, 18), (30, 20), (42, -8), (44, -14), (50, -4), (52, 38), (66, -10), (68, 2), (70, -6), (78, -14), (98, 6), (102, 10), (110, -4), (130, 2), (153, 1), (170, -4), (182, -10), (195, -2), (238, 2), (242, 6), (255, 2), (273, 3), (286, -4), (325, 2), (338, -6), (357, -3), (425, -1), (429, -3), (442, 4), (455, -1), (561, 3), (578, -2), (595, 1), (663, 6), (715, 3), (867, -6), (935, -3), (1105, -2), (1445, 2)] := by
  change add (mul [(1, 3)] (minor tbl 0x5415410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x5315410, [(1, -8)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, -4), (12, -6), (18, -4), (20, -10), (28, 18), (30, 20), (42, -8), (44, 10), (50, -4), (52, 22), (66, -10), (68, 2), (70, -6), (78, 2), (98, 6), (102, 10), (110, -4), (130, -6), (153, 1), (170, -4), (182, -10), (195, -2), (238, 2), (242, 6), (255, 2), (273, 3), (286, -4), (325, 2), (338, -6), (357, -3), (425, -1), (429, -3), (442, 4), (455, -1), (561, 3), (578, -2), (595, 1), (663, 6), (715, 3), (867, -6), (935, -3), (1105, -2), (1445, 2)] := by
  change add (mul [(1, -8)] (minor tbl 0x5315410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x4315410, [(1, 2)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, -4), (18, -4), (20, -10), (28, 18), (30, 20), (42, -8), (44, 4), (50, -4), (52, 18), (66, -10), (68, 2), (70, -6), (78, 2), (98, 6), (102, 10), (110, -4), (130, -8), (153, 1), (170, -4), (182, -10), (195, -2), (238, 2), (242, 6), (255, 2), (273, 3), (325, 2), (338, -6), (357, -3), (425, -1), (429, -3), (442, 4), (455, -1), (561, 3), (578, -2), (595, 1), (663, 6), (715, 3), (867, -6), (935, -3), (1105, -2), (1445, 2)] := by
  change add (mul [(1, 2)] (minor tbl 0x4315410)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x6215410, [(1, -2)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, -4), (18, -4), (20, -12), (28, 20), (30, 20), (42, -8), (44, 4), (50, -4), (52, 18), (66, -10), (68, 2), (70, -6), (78, 2), (98, 6), (102, 10), (110, -4), (130, -6), (153, 1), (170, -2), (182, -12), (195, -2), (242, 6), (255, 2), (273, 3), (325, 2), (338, -6), (357, -3), (425, -1), (429, -3), (442, 4), (455, -1), (561, 3), (578, -2), (595, 1), (663, 6), (715, 3), (867, -6), (935, -3), (1105, -2), (1445, 2)] := by
  change add (mul [(1, -2)] (minor tbl 0x6215410)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x5215410, [(1, -4)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -4), (18, -4), (28, 8), (30, 20), (42, -8), (44, 4), (50, -4), (52, 10), (66, -10), (68, 2), (70, -6), (78, -2), (98, 6), (102, 10), (110, -4), (130, -6), (153, 1), (170, -2), (182, -4), (195, -2), (242, 6), (255, 2), (273, 3), (325, 2), (338, -6), (357, -3), (425, -1), (429, -3), (442, 4), (455, -1), (561, 3), (578, -2), (595, 1), (663, 6), (715, 3), (867, -6), (935, -3), (1105, -2), (1445, 2)] := by
  change add (mul [(1, -4)] (minor tbl 0x5215410)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4316310, [(1, 1)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, -4), (18, -4), (20, -3), (28, 10), (30, 20), (42, -8), (44, 4), (50, -4), (52, 8), (66, -10), (68, 2), (70, -5), (78, -2), (98, 6), (102, 10), (110, -3), (130, -4), (153, 1), (154, -2), (170, -1), (182, -4), (195, -2), (242, 6), (255, 2), (273, 3), (286, 2), (325, 2), (338, -6), (357, -3), (425, -2), (429, -3), (442, 4), (455, -1), (561, 3), (578, -2), (595, 1), (663, 6), (715, 2), (867, -6), (935, -2), (1105, -2), (1445, 2)] := by
  change add (mul [(1, 1)] (minor tbl 0x4316310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x6216310, [(1, 2)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, -2), (12, -2), (18, -4), (20, -5), (28, 10), (30, 20), (42, -6), (44, 4), (50, -4), (52, 4), (66, -10), (68, -2), (70, -5), (98, 6), (102, 14), (110, -1), (130, -2), (153, 1), (154, -6), (170, 3), (195, -2), (242, 6), (255, -2), (273, 1), (286, 6), (325, 2), (338, -8), (357, -1), (425, -2), (429, -3), (455, -1), (561, 3), (595, 1), (663, 8), (867, -8)] := by
  change add (mul [(1, 2)] (minor tbl 0x6216310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x5216310, [(1, -8)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, -10), (12, 14), (18, -12), (20, 3), (28, 10), (30, 20), (42, -6), (44, -12), (50, -4), (52, 28), (66, 6), (68, 6), (70, -5), (78, -32), (98, 6), (102, 14), (110, -9), (117, 8), (130, -2), (153, -7), (154, -6), (170, -5), (195, -2), (242, 6), (255, 6), (273, 1), (286, 6), (325, 2), (338, -8), (357, -1), (425, -2), (429, -3), (455, -1), (561, 3), (595, 1), (663, 8), (867, -8)] := by
  change add (mul [(1, -8)] (minor tbl 0x5216310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4216310, [(1, 5)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, -5), (12, 4), (18, -12), (20, -2), (28, 10), (30, 20), (42, -6), (44, -2), (50, -4), (52, 13), (66, 11), (68, 1), (70, -5), (78, -22), (98, 6), (102, 14), (110, -4), (117, 8), (130, -2), (153, -7), (154, -6), (195, -2), (242, -4), (255, 1), (273, 1), (286, 16), (325, 2), (338, -8), (357, -1), (425, -2), (429, -8), (455, -1), (561, 8), (595, 1), (663, 8), (867, -8)] := by
  change add (mul [(1, 5)] (minor tbl 0x4216310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x6215310, [(1, -1)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, -6), (12, 5), (18, -12), (28, 8), (30, 20), (42, -7), (44, -2), (50, -4), (52, 16), (66, 11), (68, 2), (70, -6), (78, -22), (98, 8), (102, 13), (110, -4), (117, 8), (130, -4), (153, -7), (154, -6), (182, -2), (195, -2), (242, -4), (255, 2), (273, 1), (286, 16), (325, 2), (338, -8), (357, -1), (425, -2), (429, -8), (561, 8), (663, 8), (867, -8)] := by
  change add (mul [(1, -1)] (minor tbl 0x6215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x5215310, [(1, -2)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 4), (12, -3), (18, -14), (20, -4), (28, 4), (30, 24), (42, -3), (44, -2), (50, -4), (52, 16), (66, 11), (68, 2), (70, -8), (78, -22), (98, 8), (102, 13), (110, -4), (117, 8), (130, -4), (153, -7), (154, -6), (182, -2), (195, -2), (242, -4), (255, 2), (273, 1), (286, 16), (325, 2), (338, -8), (357, -1), (425, -2), (429, -8), (561, 8), (663, 8), (867, -8)] := by
  change add (mul [(1, -2)] (minor tbl 0x5215310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x4215310, [(1, -4)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 24), (12, -11), (18, -14), (20, -12), (28, -4), (30, 32), (42, -3), (44, -10), (50, -4), (52, 8), (66, 7), (68, 2), (70, -12), (78, -14), (98, 8), (102, 13), (110, -4), (117, 8), (130, 4), (153, -7), (154, 2), (182, -2), (195, -6), (242, -4), (255, 2), (273, 1), (286, 16), (325, 2), (338, -8), (357, -1), (425, -2), (429, -8), (561, 8), (663, 8), (867, -8)] := by
  change add (mul [(1, -4)] (minor tbl 0x4215310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x4314310, [(1, 2)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 20), (12, -11), (18, -14), (20, -4), (28, -4), (30, 32), (42, -3), (44, -2), (50, -8), (52, 8), (66, 7), (68, 2), (70, -12), (78, -14), (98, 8), (102, 13), (117, 8), (130, 4), (153, -7), (154, 2), (182, -2), (195, -6), (242, -8), (255, 2), (273, 1), (286, 16), (325, 2), (338, -8), (357, -1), (425, -2), (429, -8), (561, 8), (663, 8), (867, -8)] := by
  change add (mul [(1, 2)] (minor tbl 0x4314310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x6214310, [(1, 2)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 22), (12, -13), (18, -14), (20, -8), (30, 32), (42, -1), (44, -2), (50, -6), (52, 2), (66, 7), (70, -16), (78, -14), (98, 8), (102, 15), (117, 8), (130, 12), (153, -7), (154, 2), (182, -2), (195, -6), (242, -8), (273, 1), (286, 16), (338, -8), (357, -1), (429, -8), (561, 8), (663, 8), (867, -8)] := by
  change add (mul [(1, 2)] (minor tbl 0x6214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x5214310, [(1, 6)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -8), (12, 11), (18, -8), (20, 16), (30, 8), (42, -1), (44, -2), (52, 14), (66, 7), (70, -16), (78, -26), (98, 8), (102, 15), (117, 8), (153, -7), (154, 2), (182, -2), (242, -8), (273, 1), (286, 16), (338, -8), (357, -1), (429, -8), (561, 8), (663, 8), (867, -8)] := by
  change add (mul [(1, 6)] (minor tbl 0x5214310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x6216210, [(1, -4)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, -8), (12, 19), (18, -8), (20, 16), (30, 8), (42, -1), (44, -2), (52, 14), (66, -1), (70, -16), (78, -34), (98, 8), (102, -1), (117, 8), (153, 1), (154, 2), (182, -2), (273, 1), (357, -1)] := by
  change add (mul [(1, -4)] (minor tbl 0x6216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5216210, [(1, 1)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -8), (12, 16), (18, -8), (20, 16), (30, 8), (52, 12), (70, -16), (78, -32), (98, 8), (117, 8)] := by
  change add (mul [(1, 1)] (minor tbl 0x5216210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x5215210, [(1, 4)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, -16), (12, 32), (18, -16), (20, 16), (28, 16), (30, 8), (42, 8), (52, 12), (70, -16), (78, -32), (117, 8)] := by
  change add (mul [(1, 4)] (minor tbl 0x5215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x4215210, [(1, -8)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(52, 12)] := by
  change add (mul [(1, -8)] (minor tbl 0x4215210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x15991a140470000, scale := 12,
    factors := [(0, 0), (0, 0), (5, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 12) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes654300

#print axioms Core4Spokes654300.all_checked
#print axioms Core4Spokes654300.no_realization

namespace Core4Spokes654306

private abbrev tbl := table 7 7 0x615991a140470000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x4216210 = [(12, -3), (30, 1), (44, 2), (52, -2), (66, 1), (78, 2), (102, 1), (110, -2), (130, 2), (153, -1), (195, -1), (255, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x5216210 = [(12, 1), (18, -1), (42, 1), (44, 2), (52, -2), (66, 1), (78, 2), (102, -3), (154, -2), (182, 2), (273, -1), (357, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x6216210 = [(12, -2), (66, 2), (78, 2), (102, 4), (153, -2), (242, -2), (286, 4), (338, -2), (429, -2), (561, 2), (663, 2), (867, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x6214310 = [(8, 1), (12, -1), (20, -2), (28, 2), (42, 1), (50, 1), (52, -3), (68, -1), (70, -2), (102, 1), (130, 4), (255, -1), (325, -1), (425, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x6215310 = [(8, -1), (12, 1), (28, 2), (30, -1), (42, 1), (52, -3), (68, 1), (70, 1), (98, -2), (102, -1), (130, 2), (170, -2), (182, 2), (455, -1), (595, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4216310 = [(8, 1), (12, -2), (20, -1), (44, 2), (52, -3), (66, 1), (68, -1), (78, 2), (110, 1), (170, 1), (242, -2), (255, -1), (286, 2), (429, -1), (561, 1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x5216310 = [(8, -1), (18, 1), (20, 1), (30, -1), (44, 2), (52, -3), (66, -2), (68, 1), (78, 4), (102, -2), (110, 1), (117, -1), (153, 1), (170, -1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x6216310 = [(8, 1), (12, -1), (20, -1), (42, 1), (52, -2), (68, -2), (78, 1), (102, 2), (110, 1), (130, 1), (154, -2), (170, 2), (182, 2), (255, -2), (273, -1), (286, 2), (338, -1), (357, 1), (442, -2), (578, 1), (663, 1), (715, -1), (867, -1), (935, 1), (1105, 1), (1445, -1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x4316310 = [(20, -3), (28, 2), (52, -2), (70, 1), (110, 1), (130, 2), (154, -2), (170, 1), (286, 2), (425, -1), (715, -1), (935, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x5316310 = [(20, 1), (28, 2), (30, 1), (42, -2), (50, -1), (52, -2), (70, 1), (78, 2), (130, 2), (170, -3), (195, -1), (255, 1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x6316310 = [(20, -2), (70, 2), (98, -2), (130, 2), (170, 4), (182, 4), (338, -2), (425, -2), (455, -2), (595, 2), (1105, 2), (1445, -2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_22 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_23 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x6315410 = [(8, 2), (12, -1), (20, 1), (44, -1), (68, -2), (78, 1), (102, 1), (170, -1), (286, -1), (374, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_26 : minor tbl 0x4216410 = [(8, -1), (12, -2), (20, 1), (44, 3), (52, -2), (68, 1), (78, 2), (102, -1), (130, -1), (170, -1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x5216410 = [(8, 1), (12, -1), (20, -1), (44, 3), (52, -2), (68, -1), (78, 3), (102, -2), (130, -1), (170, 1), (286, -2), (338, 2), (507, -1), (663, 1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x6216410 = [(8, -1), (20, 1), (44, -1), (52, 3), (68, 2), (102, 1), (130, -2), (170, -2), (286, 1), (338, -2), (374, 1), (442, 1), (578, -1), (663, 1), (845, 1), (867, -1), (1105, -2), (1445, 1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x4316410 = [(8, -1), (20, -2), (28, 3), (44, 1), (52, -2), (68, 1), (130, 2), (170, -1), (286, -1), (374, -1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5316410 = [(8, 1), (20, -1), (28, 3), (44, -1), (52, -2), (68, -1), (130, 3), (170, -2), (182, -2), (286, -1), (338, 2), (374, 1), (845, -1), (1105, 1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x5416410 = [(8, 3), (52, -1), (68, -3), (338, 1), (442, 1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x5216510 = [(8, 1), (12, -1), (28, -1), (44, 3), (52, -2), (68, -1), (78, 2), (102, -2), (182, -1), (238, 1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x6316510 = [(8, -1), (12, 1), (20, -1), (28, 1), (52, 1), (68, 2), (78, -2), (102, -2), (130, 1), (170, 1), (182, 1), (238, -1), (338, -2), (442, 3), (507, 1), (578, -1), (663, -2), (867, 1)] := by decide +kernel

private def tail_34 : List WeightedMinor := []
private theorem value_34 : sumTerms tbl tail_34 = [] := rfl
private def tail_33 : List WeightedMinor := (0x6316510, [(1, -2)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 2), (12, -2), (20, 2), (28, -2), (52, -2), (68, -4), (78, 4), (102, 4), (130, -2), (170, -2), (182, -2), (238, 2), (338, 4), (442, -6), (507, -2), (578, 2), (663, 4), (867, -2)] := by
  change add (mul [(1, -2)] (minor tbl 0x6316510)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x5216510, [(1, -2)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(20, 2), (44, -6), (52, 2), (68, -2), (102, 8), (130, -2), (170, -2), (338, 4), (442, -6), (507, -2), (578, 2), (663, 4), (867, -2)] := by
  change add (mul [(1, -2)] (minor tbl 0x5216510)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x5416410, [(1, -4)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -12), (20, 2), (44, -6), (52, 6), (68, 10), (102, 8), (130, -2), (170, -2), (442, -10), (507, -2), (578, 2), (663, 4), (867, -2)] := by
  change add (mul [(1, -4)] (minor tbl 0x5416410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5316410, [(1, -6)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, -18), (20, 8), (28, -18), (52, 18), (68, 16), (102, 8), (130, -20), (170, 10), (182, 12), (286, 6), (338, -12), (374, -6), (442, -10), (507, -2), (578, 2), (663, 4), (845, 6), (867, -2), (1105, -6)] := by
  change add (mul [(1, -6)] (minor tbl 0x5316410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x4316410, [(1, -6)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -12), (20, 20), (28, -36), (44, -6), (52, 30), (68, 10), (102, 8), (130, -32), (170, 16), (182, 12), (286, 12), (338, -12), (442, -10), (507, -2), (578, 2), (663, 4), (845, 6), (867, -2), (1105, -6)] := by
  change add (mul [(1, -6)] (minor tbl 0x4316410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x6216410, [(1, -6)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -6), (20, 14), (28, -36), (52, 12), (68, -2), (102, 2), (130, -20), (170, 28), (182, 12), (286, 6), (374, -6), (442, -16), (507, -2), (578, 8), (663, -2), (867, 4), (1105, 6), (1445, -6)] := by
  change add (mul [(1, -6)] (minor tbl 0x6216410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x5216410, [(1, -2)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -8), (12, 2), (20, 16), (28, -36), (44, -6), (52, 16), (78, -6), (102, 6), (130, -18), (170, 26), (182, 12), (286, 10), (338, -4), (374, -6), (442, -16), (578, 8), (663, -4), (867, 4), (1105, 6), (1445, -6)] := by
  change add (mul [(1, -2)] (minor tbl 0x5216410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x4216410, [(1, 6)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -14), (12, -10), (20, 22), (28, -36), (44, 12), (52, 4), (68, 6), (78, 6), (130, -24), (170, 20), (182, 12), (286, 10), (338, -4), (374, -6), (442, -16), (578, 8), (663, -4), (867, 4), (1105, 6), (1445, -6)] := by
  change add (mul [(1, 6)] (minor tbl 0x4216410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5415410, [(1, -5)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, -14), (12, -10), (20, 22), (28, -36), (44, 12), (52, -26), (68, 6), (78, 6), (130, -24), (170, 20), (182, 12), (286, 10), (338, 6), (374, -6), (442, -16), (578, 8), (663, -4), (867, 4), (1105, 6), (1445, -6)] := by
  change add (mul [(1, -5)] (minor tbl 0x5415410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x6315410, [(1, 6)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, -2), (12, -16), (20, 28), (28, -36), (44, 6), (52, -26), (68, -6), (78, 12), (102, 6), (130, -24), (170, 14), (182, 12), (286, 4), (338, 6), (442, -16), (578, 8), (663, -4), (867, 4), (1105, 6), (1445, -6)] := by
  change add (mul [(1, 6)] (minor tbl 0x6315410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x5315410, [(1, 4)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, -2), (12, -4), (20, 28), (28, -36), (44, -6), (52, -18), (68, -6), (78, 4), (102, 6), (130, -20), (170, 14), (182, 12), (286, 4), (338, 6), (442, -16), (578, 8), (663, -4), (867, 4), (1105, 6), (1445, -6)] := by
  change add (mul [(1, 4)] (minor tbl 0x5315410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x4315410, [(1, -2)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, -2), (12, -10), (20, 28), (28, -36), (52, -14), (68, -6), (78, 4), (102, 6), (130, -18), (170, 14), (182, 12), (338, 6), (442, -16), (578, 8), (663, -4), (867, 4), (1105, 6), (1445, -6)] := by
  change add (mul [(1, -2)] (minor tbl 0x4315410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x5215410, [(1, 6)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, -2), (12, -10), (20, 10), (28, -18), (52, -2), (68, -6), (78, 10), (102, 6), (130, -18), (170, 14), (338, 6), (442, -16), (578, 8), (663, -4), (867, 4), (1105, 6), (1445, -6)] := by
  change add (mul [(1, 6)] (minor tbl 0x5215410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x4215410, [(1, 6)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, -2), (12, -10), (20, -8), (52, -14), (68, -6), (78, 4), (102, 6), (130, -6), (170, 14), (338, 6), (442, -16), (578, 8), (663, -4), (867, 4), (1105, 6), (1445, -6)] := by
  change add (mul [(1, 6)] (minor tbl 0x4215410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x6316310, [(1, 1)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, -2), (12, -10), (20, -10), (52, -14), (68, -6), (70, 2), (78, 4), (98, -2), (102, 6), (130, -4), (170, 18), (182, 4), (338, 4), (425, -2), (442, -16), (455, -2), (578, 8), (595, 2), (663, -4), (867, 4), (1105, 8), (1445, -8)] := by
  change add (mul [(1, 1)] (minor tbl 0x6316310)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x5316310, [(1, 4)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, -2), (12, -10), (20, -6), (28, 8), (30, 4), (42, -8), (50, -4), (52, -22), (68, -6), (70, 6), (78, 12), (98, -2), (102, 6), (130, 4), (170, 6), (182, 4), (195, -4), (255, 4), (338, 4), (425, -2), (442, -16), (455, -2), (578, 8), (595, 2), (663, -4), (867, 4), (1105, 8), (1445, -8)] := by
  change add (mul [(1, 4)] (minor tbl 0x5316310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x4316310, [(1, 8)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, -2), (12, -10), (20, -30), (28, 24), (30, 4), (42, -8), (50, -4), (52, -38), (68, -6), (70, 14), (78, 12), (98, -2), (102, 6), (110, 8), (130, 20), (154, -16), (170, 14), (182, 4), (195, -4), (255, 4), (286, 16), (338, 4), (425, -10), (442, -16), (455, -2), (578, 8), (595, 2), (663, -4), (715, -8), (867, 4), (935, 8), (1105, 8), (1445, -8)] := by
  change add (mul [(1, 8)] (minor tbl 0x4316310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x6216310, [(1, -8)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, -10), (12, -2), (20, -22), (28, 24), (30, 4), (42, -16), (50, -4), (52, -22), (68, 10), (70, 14), (78, 4), (98, -2), (102, -10), (130, 12), (170, -2), (182, -12), (195, -4), (255, 20), (273, 8), (338, 12), (357, -8), (425, -10), (455, -2), (595, 2), (663, -12), (867, 12)] := by
  change add (mul [(1, -8)] (minor tbl 0x6216310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x5216310, [(1, -10)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(12, -2), (18, -10), (20, -32), (28, 24), (30, 14), (42, -16), (44, -20), (50, -4), (52, 8), (66, 20), (70, 14), (78, -36), (98, -2), (102, 10), (110, -10), (117, 10), (130, 12), (153, -10), (170, 8), (182, -12), (195, -4), (255, 20), (273, 8), (338, 12), (357, -8), (425, -10), (455, -2), (595, 2), (663, -12), (867, 12)] := by
  change add (mul [(1, -10)] (minor tbl 0x5216310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4216310, [(1, -12)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -12), (12, 22), (18, -10), (20, -20), (28, 24), (30, 14), (42, -16), (44, -44), (50, -4), (52, 44), (66, 8), (68, 12), (70, 14), (78, -60), (98, -2), (102, 10), (110, -22), (117, 10), (130, 12), (153, -10), (170, -4), (182, -12), (195, -4), (242, 24), (255, 32), (273, 8), (286, -24), (338, 12), (357, -8), (425, -10), (429, 12), (455, -2), (561, -12), (595, 2), (663, -12), (867, 12)] := by
  change add (mul [(1, -12)] (minor tbl 0x4216310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4315310, [(1, 10)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, -32), (12, 42), (18, -10), (20, 20), (28, 24), (30, 24), (42, -16), (44, -24), (50, -24), (52, 44), (66, -12), (68, 12), (70, 14), (78, -60), (98, -2), (102, 10), (110, -12), (117, 10), (130, -28), (153, -10), (170, -4), (182, -12), (195, -4), (242, 24), (255, 32), (273, 8), (286, -24), (325, 10), (338, 12), (357, -8), (425, -10), (429, 12), (455, -2), (561, -12), (595, 2), (663, -12), (867, 12)] := by
  change add (mul [(1, 10)] (minor tbl 0x4315310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x6215310, [(1, -2)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, -30), (12, 40), (18, -10), (20, 20), (28, 20), (30, 26), (42, -18), (44, -24), (50, -24), (52, 50), (66, -12), (68, 10), (70, 12), (78, -60), (98, 2), (102, 12), (110, -12), (117, 10), (130, -32), (153, -10), (182, -16), (195, -4), (242, 24), (255, 32), (273, 8), (286, -24), (325, 10), (338, 12), (357, -8), (425, -10), (429, 12), (561, -12), (663, -12), (867, 12)] := by
  change add (mul [(1, -2)] (minor tbl 0x6215310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x5215310, [(1, -4)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, -10), (12, 24), (18, -14), (20, 12), (28, 12), (30, 34), (42, -10), (44, -24), (50, -24), (52, 50), (66, -12), (68, 10), (70, 8), (78, -60), (98, 2), (102, 12), (110, -12), (117, 10), (130, -32), (153, -10), (182, -16), (195, -4), (242, 24), (255, 32), (273, 8), (286, -24), (325, 10), (338, 12), (357, -8), (425, -10), (429, 12), (561, -12), (663, -12), (867, 12)] := by
  change add (mul [(1, -4)] (minor tbl 0x5215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4215310, [(1, -8)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 30), (12, 8), (18, -14), (20, -4), (28, -4), (30, 50), (42, -10), (44, -40), (50, -24), (52, 34), (66, -20), (68, 10), (78, -44), (98, 2), (102, 12), (110, -12), (117, 10), (130, -16), (153, -10), (154, 16), (182, -16), (195, -12), (242, 24), (255, 32), (273, 8), (286, -24), (325, 10), (338, 12), (357, -8), (425, -10), (429, 12), (561, -12), (663, -12), (867, 12)] := by
  change add (mul [(1, -8)] (minor tbl 0x4215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4314310, [(1, 6)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 18), (12, 8), (18, -14), (20, 20), (28, -4), (30, 50), (42, -10), (44, -16), (50, -36), (52, 34), (66, -20), (68, 10), (78, -44), (98, 2), (102, 12), (117, 10), (130, -16), (153, -10), (154, 16), (182, -16), (195, -12), (242, 12), (255, 32), (273, 8), (286, -24), (325, 10), (338, 12), (357, -8), (425, -10), (429, 12), (561, -12), (663, -12), (867, 12)] := by
  change add (mul [(1, 6)] (minor tbl 0x4314310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x6214310, [(1, 10)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 28), (12, -2), (18, -14), (28, 16), (30, 50), (44, -16), (50, -26), (52, 4), (66, -20), (70, -20), (78, -44), (98, 2), (102, 22), (117, 10), (130, 24), (153, -10), (154, 16), (182, -16), (195, -12), (242, 12), (255, 22), (273, 8), (286, -24), (338, 12), (357, -8), (429, 12), (561, -12), (663, -12), (867, 12)] := by
  change add (mul [(1, 10)] (minor tbl 0x6214310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x5214310, [(1, -10)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 78), (12, -42), (18, -24), (20, -40), (28, 16), (30, 90), (44, -16), (50, -36), (52, -16), (66, -20), (70, -20), (78, -24), (98, 2), (102, 22), (117, 10), (130, 44), (153, -10), (154, 16), (182, -16), (195, -22), (242, 12), (255, 22), (273, 8), (286, -24), (338, 12), (357, -8), (429, 12), (561, -12), (663, -12), (867, 12)] := by
  change add (mul [(1, -10)] (minor tbl 0x5214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x4214310, [(1, 22)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, -32), (12, 2), (18, -24), (20, 48), (28, 16), (30, 46), (44, 28), (50, -14), (52, -16), (66, 2), (70, -20), (78, -24), (98, 2), (102, 22), (110, -44), (117, 10), (130, 44), (153, -10), (154, 16), (182, -16), (195, -22), (242, 12), (255, 22), (273, 8), (286, -24), (338, 12), (357, -8), (429, 12), (561, -12), (663, -12), (867, 12)] := by
  change add (mul [(1, 22)] (minor tbl 0x4214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x6216210, [(1, 6)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -32), (12, -10), (18, -24), (20, 48), (28, 16), (30, 46), (44, 28), (50, -14), (52, -16), (66, 14), (70, -20), (78, -12), (98, 2), (102, 46), (110, -44), (117, 10), (130, 44), (153, -22), (154, 16), (182, -16), (195, -22), (255, 22), (273, 8), (357, -8)] := by
  change add (mul [(1, 6)] (minor tbl 0x6216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x5216210, [(1, 8)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -32), (12, -2), (18, -32), (20, 48), (28, 16), (30, 46), (42, 8), (44, 44), (50, -14), (52, -32), (66, 22), (70, -20), (78, 4), (98, 2), (102, 22), (110, -44), (117, 10), (130, 44), (153, -22), (195, -22), (255, 22)] := by
  change add (mul [(1, 8)] (minor tbl 0x5216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x4216210, [(1, -22)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, -32), (12, 64), (18, -32), (20, 48), (28, 16), (30, 24), (42, 8), (50, -14), (52, 12), (70, -20), (78, -40), (98, 2), (117, 10)] := by
  change add (mul [(1, -22)] (minor tbl 0x4216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, 1)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -34), (12, 68), (18, -34), (20, 48), (28, 20), (30, 24), (42, 10), (50, -14), (52, 12), (70, -20), (78, -40), (117, 10)] := by
  change add (mul [(1, 1)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x4215210, [(1, -10)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, -14), (12, 28), (18, -14), (20, 28), (30, 14), (50, -14), (52, 12)] := by
  change add (mul [(1, -10)] (minor tbl 0x4215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -7)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(52, 12)] := by
  change add (mul [(1, -7)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x615991a140470000, scale := 12,
    factors := [(0, 0), (0, 0), (5, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 12) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes654306

#print axioms Core4Spokes654306.all_checked
#print axioms Core4Spokes654306.no_realization

namespace Core4Spokes654316

private abbrev tbl := table 7 7 0x635991a140470000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(8, 2), (12, 3), (18, -2), (20, -4), (30, 4), (50, 2), (66, -4), (75, -1), (99, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x3215210 = [(8, 2), (12, 3), (18, -6), (20, -2), (27, 1), (28, -2), (30, 2), (42, 2), (70, 2), (105, -1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x6216210 = [(12, -2), (66, 2), (78, 2), (102, 4), (153, -2), (242, -2), (286, 4), (338, -2), (429, -2), (561, 2), (663, 2), (867, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x6214310 = [(8, -1), (12, 3), (18, -2), (28, 2), (30, -3), (42, 1), (45, 1), (50, 1), (52, -3), (68, -1), (70, -2), (102, 1), (130, 4), (255, -1), (325, -1), (425, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x6215310 = [(8, -1), (12, 1), (28, 2), (30, -1), (42, 1), (52, -3), (68, 1), (70, 1), (98, -2), (102, -1), (130, 2), (170, -2), (182, 2), (455, -1), (595, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4216310 = [(8, -1), (12, 2), (18, -2), (20, 1), (30, -3), (44, 2), (45, 1), (52, -3), (66, 1), (68, -1), (78, 2), (110, 1), (170, 1), (242, -2), (255, -1), (286, 2), (429, -1), (561, 1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x5216310 = [(8, -1), (18, 1), (20, 1), (30, -1), (44, 2), (52, -3), (66, -2), (68, 1), (78, 4), (102, -2), (110, 1), (117, -1), (153, 1), (170, -1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x6316310 = [(20, -2), (70, 2), (98, -2), (130, 2), (170, 4), (182, 4), (338, -2), (425, -2), (455, -2), (595, 2), (1105, 2), (1445, -2)] := by decide +kernel
private theorem minor_17 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x6215410 = [(12, 2), (18, 1), (20, -1), (28, 1), (42, -2), (68, -2), (102, -1), (130, -1), (170, 1), (182, 1), (238, 1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x6315410 = [(12, 3), (18, -2), (30, 1), (44, -1), (68, -2), (78, 1), (102, 1), (170, -1), (286, -1), (374, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_23 : minor tbl 0x4216410 = [(8, 1), (12, -3), (18, -1), (20, -1), (30, 2), (44, 3), (52, -2), (68, 1), (78, 2), (102, -1), (130, -1), (170, -1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5216410 = [(8, 1), (12, -1), (20, -1), (44, 3), (52, -2), (68, -1), (78, 3), (102, -2), (130, -1), (170, 1), (286, -2), (338, 2), (507, -1), (663, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x6216410 = [(8, -1), (12, -1), (18, 1), (20, 1), (44, 1), (52, 1), (66, -2), (68, 2), (78, 3), (117, -1), (130, -2), (153, 1), (170, -2), (286, 1), (338, -2), (374, 1), (442, 1), (578, -1), (663, 1), (845, 1), (867, -1), (1105, -2), (1445, 1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x4316410 = [(8, 1), (12, -2), (20, -1), (28, 3), (30, -1), (44, -1), (52, -2), (66, 2), (68, 1), (130, 2), (170, -1), (286, -1), (374, -1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x5316410 = [(8, 1), (20, -1), (28, 3), (44, -1), (52, -2), (68, -1), (130, 3), (170, -2), (182, -2), (286, -1), (338, 2), (374, 1), (845, -1), (1105, 1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x5416410 = [(12, 3), (52, 1), (68, -3), (78, -2), (338, 1), (442, 1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x6416410 = [(8, -2), (12, 2), (18, -2), (52, 2), (68, 2), (78, 2), (102, 2), (338, -2), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5216510 = [(8, 1), (12, -1), (28, -1), (44, 3), (52, -2), (68, -1), (78, 2), (102, -2), (182, -1), (238, 1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x5316510 = [(8, 1), (12, -1), (20, -1), (28, 3), (52, -2), (68, -1), (78, -1), (102, 1), (130, 2), (170, -2)] := by decide +kernel
private theorem minor_32 : minor tbl 0x6316510 = [(8, -1), (12, 1), (20, -1), (28, 1), (52, 1), (68, 2), (78, -2), (102, -2), (130, 1), (170, 1), (182, 1), (238, -1), (338, -2), (442, 3), (507, 1), (578, -1), (663, -2), (867, 1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x5416510 = [(12, 3), (52, -1), (68, -3), (338, -1), (442, 1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x5414320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, 2), (130, -4), (154, -1), (286, 2), (325, 1), (429, -1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x6414320 = [(18, 2), (20, 1), (28, 2), (30, -4), (42, -2), (44, -3), (50, -1), (66, 3), (70, 1), (75, 1), (99, -1), (110, 2), (170, 1), (242, -1), (374, -1), (425, -1), (561, 1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x6514320 = [(12, -1), (18, 5), (27, -1), (28, 3), (30, -2), (42, -4), (44, -2), (66, -1), (70, -1), (78, -1), (98, 1), (102, -1), (105, 1), (110, 2), (130, 1), (153, 1), (182, -2), (238, 1), (273, 1), (286, 2), (595, -1), (663, -1), (715, -1), (1105, 1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x5415320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, -4), (117, 1), (130, 2), (154, -1), (182, 2), (455, -1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x6415320 = [(20, 1), (28, 2), (42, -2), (44, -3), (50, -1), (66, 1), (70, 1), (78, -1), (102, 2), (110, 2), (130, 1), (170, -3), (182, -2), (242, -1), (273, 1), (286, 2), (374, 1), (663, -1), (715, -1), (1105, 1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x6515320 = [(12, -1), (18, 1), (28, 3), (42, -2), (44, -2), (66, -1), (70, -1), (98, 1), (102, 3), (110, 2), (170, -2), (238, -1)] := by decide +kernel
private theorem minor_40 : minor tbl 0x3216320 = [(8, -1), (12, 1), (20, 1), (28, 2), (42, 1), (44, 2), (52, -3), (66, -2), (68, -1), (70, -2), (102, 1), (110, 1), (170, 1)] := by decide +kernel

private def tail_41 : List WeightedMinor := []
private theorem value_41 : sumTerms tbl tail_41 = [] := rfl
private def tail_40 : List WeightedMinor := (0x3216320, [(1, -24)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(8, 24), (12, -24), (20, -24), (28, -48), (42, -24), (44, -48), (52, 72), (66, 48), (68, 24), (70, 48), (102, -24), (110, -24), (170, -24)] := by
  change add (mul [(1, -24)] (minor tbl 0x3216320)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x6515320, [(1, 9)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(8, 24), (12, -33), (18, 9), (20, -24), (28, -21), (42, -42), (44, -66), (52, 72), (66, 39), (68, 24), (70, 39), (98, 9), (102, 3), (110, -6), (170, -42), (238, -9)] := by
  change add (mul [(1, 9)] (minor tbl 0x6515320)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x6415320, [(1, -3)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, 24), (12, -33), (18, 9), (20, -27), (28, -27), (42, -36), (44, -57), (50, 3), (52, 72), (66, 36), (68, 24), (70, 36), (78, 3), (98, 9), (102, -3), (110, -12), (130, -3), (170, -33), (182, 6), (238, -9), (242, 3), (273, -3), (286, -6), (374, -3), (663, 3), (715, 3), (1105, -3)] := by
  change add (mul [(1, -3)] (minor tbl 0x6415320)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x5415320, [(1, -3)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, 24), (12, -39), (18, 15), (20, -33), (28, -21), (30, -3), (42, -36), (44, -51), (50, 9), (52, 72), (66, 30), (68, 24), (70, 30), (78, 15), (98, 9), (102, -3), (110, -12), (117, -3), (130, -9), (154, 3), (170, -33), (238, -9), (242, 3), (273, -3), (286, -6), (374, -3), (455, 3), (663, 3), (715, 3), (1105, -3)] := by
  change add (mul [(1, -3)] (minor tbl 0x5415320)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x6514320, [(1, 3)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, 24), (12, -42), (18, 30), (20, -33), (27, -3), (28, -12), (30, -9), (42, -48), (44, -57), (50, 9), (52, 72), (66, 27), (68, 24), (70, 27), (78, 12), (98, 12), (102, -6), (105, 3), (110, -6), (117, -3), (130, -6), (153, 3), (154, 3), (170, -33), (182, -6), (238, -6), (242, 3), (374, -3), (455, 3), (595, -3)] := by
  change add (mul [(1, 3)] (minor tbl 0x6514320)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x6414320, [(1, 13)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, 24), (12, -42), (18, 56), (20, -20), (27, -3), (28, 14), (30, -61), (42, -74), (44, -96), (50, -4), (52, 72), (66, 66), (68, 24), (70, 40), (75, 13), (78, 12), (98, 12), (99, -13), (102, -6), (105, 3), (110, 20), (117, -3), (130, -6), (153, 3), (154, 3), (170, -20), (182, -6), (238, -6), (242, -10), (374, -16), (425, -13), (455, 3), (561, 13), (595, -3)] := by
  change add (mul [(1, 13)] (minor tbl 0x6414320)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x5414320, [(1, 13)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 24), (12, -16), (18, 30), (20, 6), (27, -3), (28, -12), (30, -48), (42, -74), (44, -122), (50, -30), (52, 72), (66, 92), (68, 24), (70, 66), (75, 13), (78, 38), (98, 12), (99, -13), (102, -6), (105, 3), (110, 20), (117, -3), (130, -58), (153, 3), (154, -10), (170, -20), (182, -6), (238, -6), (242, -10), (286, 26), (325, 13), (374, -16), (425, -13), (429, -13), (455, 3), (561, 13), (595, -3)] := by
  change add (mul [(1, 13)] (minor tbl 0x5414320)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x5416510, [(1, 4)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 24), (12, -4), (18, 30), (20, 6), (27, -3), (28, -12), (30, -48), (42, -74), (44, -122), (50, -30), (52, 68), (66, 92), (68, 12), (70, 66), (75, 13), (78, 38), (98, 12), (99, -13), (102, -6), (105, 3), (110, 20), (117, -3), (130, -58), (153, 3), (154, -10), (170, -20), (182, -6), (238, -6), (242, -10), (286, 26), (325, 13), (338, -4), (374, -16), (425, -13), (429, -13), (442, 4), (455, 3), (561, 13), (595, -3)] := by
  change add (mul [(1, 4)] (minor tbl 0x5416510)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x6316510, [(1, 8)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 16), (12, 4), (18, 30), (20, -2), (27, -3), (28, -4), (30, -48), (42, -74), (44, -122), (50, -30), (52, 76), (66, 92), (68, 28), (70, 66), (75, 13), (78, 22), (98, 12), (99, -13), (102, -22), (105, 3), (110, 20), (117, -3), (130, -50), (153, 3), (154, -10), (170, -12), (182, 2), (238, -14), (242, -10), (286, 26), (325, 13), (338, -20), (374, -16), (425, -13), (429, -13), (442, 28), (455, 3), (507, 8), (561, 13), (578, -8), (595, -3), (663, -16), (867, 8)] := by
  change add (mul [(1, 8)] (minor tbl 0x6316510)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x5316510, [(1, 14)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, 30), (12, -10), (18, 30), (20, -16), (27, -3), (28, 38), (30, -48), (42, -74), (44, -122), (50, -30), (52, 48), (66, 92), (68, 14), (70, 66), (75, 13), (78, 8), (98, 12), (99, -13), (102, -8), (105, 3), (110, 20), (117, -3), (130, -22), (153, 3), (154, -10), (170, -40), (182, 2), (238, -14), (242, -10), (286, 26), (325, 13), (338, -20), (374, -16), (425, -13), (429, -13), (442, 28), (455, 3), (507, 8), (561, 13), (578, -8), (595, -3), (663, -16), (867, 8)] := by
  change add (mul [(1, 14)] (minor tbl 0x5316510)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5216510, [(1, 5)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 35), (12, -15), (18, 30), (20, -16), (27, -3), (28, 33), (30, -48), (42, -74), (44, -107), (50, -30), (52, 38), (66, 92), (68, 9), (70, 66), (75, 13), (78, 18), (98, 12), (99, -13), (102, -18), (105, 3), (110, 20), (117, -3), (130, -22), (153, 3), (154, -10), (170, -40), (182, -3), (238, -9), (242, -10), (286, 26), (325, 13), (338, -20), (374, -16), (425, -13), (429, -13), (442, 28), (455, 3), (507, 8), (561, 13), (578, -8), (595, -3), (663, -16), (867, 8)] := by
  change add (mul [(1, 5)] (minor tbl 0x5216510)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x6416410, [(1, -6)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 47), (12, -27), (18, 42), (20, -16), (27, -3), (28, 33), (30, -48), (42, -74), (44, -107), (50, -30), (52, 26), (66, 92), (68, -3), (70, 66), (75, 13), (78, 6), (98, 12), (99, -13), (102, -30), (105, 3), (110, 20), (117, -3), (130, -22), (153, 3), (154, -10), (170, -40), (182, -3), (238, -9), (242, -10), (286, 26), (325, 13), (338, -8), (374, -16), (425, -13), (429, -13), (442, 16), (455, 3), (507, 8), (561, 13), (578, 4), (595, -3), (663, -16), (867, 8)] := by
  change add (mul [(1, -6)] (minor tbl 0x6416410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x5416410, [(1, -20)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 47), (12, -87), (18, 42), (20, -16), (27, -3), (28, 33), (30, -48), (42, -74), (44, -107), (50, -30), (52, 6), (66, 92), (68, 57), (70, 66), (75, 13), (78, 46), (98, 12), (99, -13), (102, -30), (105, 3), (110, 20), (117, -3), (130, -22), (153, 3), (154, -10), (170, -40), (182, -3), (238, -9), (242, -10), (286, 26), (325, 13), (338, -28), (374, -16), (425, -13), (429, -13), (442, -4), (455, 3), (507, 8), (561, 13), (578, 4), (595, -3), (663, -16), (867, 8)] := by
  change add (mul [(1, -20)] (minor tbl 0x5416410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x5316410, [(1, 4)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 51), (12, -87), (18, 42), (20, -20), (27, -3), (28, 45), (30, -48), (42, -74), (44, -111), (50, -30), (52, -2), (66, 92), (68, 53), (70, 66), (75, 13), (78, 46), (98, 12), (99, -13), (102, -30), (105, 3), (110, 20), (117, -3), (130, -10), (153, 3), (154, -10), (170, -48), (182, -11), (238, -9), (242, -10), (286, 22), (325, 13), (338, -20), (374, -12), (425, -13), (429, -13), (442, -4), (455, 3), (507, 8), (561, 13), (578, 4), (595, -3), (663, -16), (845, -4), (867, 8), (1105, 4)] := by
  change add (mul [(1, 4)] (minor tbl 0x5316410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x4316410, [(1, -12)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 39), (12, -63), (18, 42), (20, -8), (27, -3), (28, 9), (30, -36), (42, -74), (44, -99), (50, -30), (52, 22), (66, 68), (68, 41), (70, 66), (75, 13), (78, 46), (98, 12), (99, -13), (102, -30), (105, 3), (110, 20), (117, -3), (130, -34), (153, 3), (154, -10), (170, -36), (182, -11), (238, -9), (242, -10), (286, 34), (325, 13), (338, -20), (425, -13), (429, -13), (442, -4), (455, 3), (507, 8), (561, 13), (578, 4), (595, -3), (663, -16), (845, -4), (867, 8), (1105, 4)] := by
  change add (mul [(1, -12)] (minor tbl 0x4316410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x6216410, [(1, 4)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 35), (12, -67), (18, 46), (20, -4), (27, -3), (28, 9), (30, -36), (42, -74), (44, -95), (50, -30), (52, 26), (66, 60), (68, 49), (70, 66), (75, 13), (78, 58), (98, 12), (99, -13), (102, -30), (105, 3), (110, 20), (117, -7), (130, -42), (153, 7), (154, -10), (170, -44), (182, -11), (238, -9), (242, -10), (286, 38), (325, 13), (338, -28), (374, 4), (425, -13), (429, -13), (455, 3), (507, 8), (561, 13), (595, -3), (663, -12), (867, 4), (1105, -4), (1445, 4)] := by
  change add (mul [(1, 4)] (minor tbl 0x6216410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5216410, [(1, 8)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 43), (12, -75), (18, 46), (20, -12), (27, -3), (28, 9), (30, -36), (42, -74), (44, -71), (50, -30), (52, 10), (66, 60), (68, 41), (70, 66), (75, 13), (78, 82), (98, 12), (99, -13), (102, -46), (105, 3), (110, 20), (117, -7), (130, -50), (153, 7), (154, -10), (170, -36), (182, -11), (238, -9), (242, -10), (286, 22), (325, 13), (338, -12), (374, 4), (425, -13), (429, -13), (455, 3), (561, 13), (595, -3), (663, -4), (867, 4), (1105, -4), (1445, 4)] := by
  change add (mul [(1, 8)] (minor tbl 0x5216410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x4216410, [(1, -27)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 16), (12, 6), (18, 73), (20, 15), (27, -3), (28, 9), (30, -90), (42, -74), (44, -152), (50, -30), (52, 64), (66, 60), (68, 14), (70, 66), (75, 13), (78, 28), (98, 12), (99, -13), (102, -19), (105, 3), (110, 20), (117, -7), (130, -23), (153, 7), (154, -10), (170, -9), (182, -11), (238, -9), (242, -10), (286, 22), (325, 13), (338, -12), (374, 4), (425, -13), (429, -13), (455, 3), (561, 13), (595, -3), (663, -4), (867, 4), (1105, -4), (1445, 4)] := by
  change add (mul [(1, -27)] (minor tbl 0x4216410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5415410, [(1, -10)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 16), (12, 6), (18, 73), (20, 15), (27, -3), (28, 9), (30, -90), (42, -74), (44, -152), (50, -30), (52, 4), (66, 60), (68, 14), (70, 66), (75, 13), (78, 28), (98, 12), (99, -13), (102, -19), (105, 3), (110, 20), (117, -7), (130, -23), (153, 7), (154, -10), (170, -9), (182, -11), (238, -9), (242, -10), (286, 22), (325, 13), (338, 8), (374, 4), (425, -13), (429, -13), (455, 3), (561, 13), (595, -3), (663, -4), (867, 4), (1105, -4), (1445, 4)] := by
  change add (mul [(1, -10)] (minor tbl 0x5415410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x6315410, [(1, -4)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 16), (12, -6), (18, 81), (20, 15), (27, -3), (28, 9), (30, -94), (42, -74), (44, -148), (50, -30), (52, 4), (66, 60), (68, 22), (70, 66), (75, 13), (78, 24), (98, 12), (99, -13), (102, -23), (105, 3), (110, 20), (117, -7), (130, -23), (153, 7), (154, -10), (170, -5), (182, -11), (238, -9), (242, -10), (286, 26), (325, 13), (338, 8), (425, -13), (429, -13), (455, 3), (561, 13), (595, -3), (663, -4), (867, 4), (1105, -4), (1445, 4)] := by
  change add (mul [(1, -4)] (minor tbl 0x6315410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x5315410, [(1, -14)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 16), (12, -48), (18, 81), (20, 15), (27, -3), (28, 9), (30, -94), (42, -74), (44, -106), (50, -30), (52, -24), (66, 60), (68, 22), (70, 66), (75, 13), (78, 52), (98, 12), (99, -13), (102, -23), (105, 3), (110, 20), (117, -7), (130, -37), (153, 7), (154, -10), (170, -5), (182, -11), (238, -9), (242, -10), (286, 26), (325, 13), (338, 8), (425, -13), (429, -13), (455, 3), (561, 13), (595, -3), (663, -4), (867, 4), (1105, -4), (1445, 4)] := by
  change add (mul [(1, -14)] (minor tbl 0x5315410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x6215410, [(1, 9)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 16), (12, -30), (18, 90), (20, 6), (27, -3), (28, 18), (30, -94), (42, -92), (44, -106), (50, -30), (52, -24), (66, 60), (68, 4), (70, 66), (75, 13), (78, 52), (98, 12), (99, -13), (102, -32), (105, 3), (110, 20), (117, -7), (130, -46), (153, 7), (154, -10), (170, 4), (182, -2), (242, -10), (286, 26), (325, 13), (338, 8), (425, -13), (429, -13), (455, 3), (561, 13), (595, -3), (663, -4), (867, 4), (1105, -4), (1445, 4)] := by
  change add (mul [(1, 9)] (minor tbl 0x6215410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x5215410, [(1, 2)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 16), (12, -30), (18, 90), (27, -3), (28, 24), (30, -94), (42, -92), (44, -106), (50, -30), (52, -20), (66, 60), (68, 4), (70, 66), (75, 13), (78, 54), (98, 12), (99, -13), (102, -32), (105, 3), (110, 20), (117, -7), (130, -46), (153, 7), (154, -10), (170, 4), (182, -6), (242, -10), (286, 26), (325, 13), (338, 8), (425, -13), (429, -13), (455, 3), (561, 13), (595, -3), (663, -4), (867, 4), (1105, -4), (1445, 4)] := by
  change add (mul [(1, 2)] (minor tbl 0x5215410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x4215410, [(1, -4)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 16), (12, -30), (18, 90), (20, 12), (27, -3), (28, 12), (30, -94), (42, -92), (44, -106), (50, -30), (52, -12), (66, 60), (68, 4), (70, 66), (75, 13), (78, 58), (98, 12), (99, -13), (102, -32), (105, 3), (110, 20), (117, -7), (130, -54), (153, 7), (154, -10), (170, 4), (182, -6), (242, -10), (286, 26), (325, 13), (338, 8), (425, -13), (429, -13), (455, 3), (561, 13), (595, -3), (663, -4), (867, 4), (1105, -4), (1445, 4)] := by
  change add (mul [(1, -4)] (minor tbl 0x4215410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x6316310, [(1, 2)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 16), (12, -30), (18, 90), (20, 8), (27, -3), (28, 12), (30, -94), (42, -92), (44, -106), (50, -30), (52, -12), (66, 60), (68, 4), (70, 70), (75, 13), (78, 58), (98, 8), (99, -13), (102, -32), (105, 3), (110, 20), (117, -7), (130, -50), (153, 7), (154, -10), (170, 12), (182, 2), (242, -10), (286, 26), (325, 13), (338, 4), (425, -17), (429, -13), (455, -1), (561, 13), (595, 1), (663, -4), (867, 4)] := by
  change add (mul [(1, 2)] (minor tbl 0x6316310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x5216310, [(1, -3)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 19), (12, -30), (18, 87), (20, 5), (27, -3), (28, 12), (30, -91), (42, -92), (44, -112), (50, -30), (52, -3), (66, 66), (68, 1), (70, 70), (75, 13), (78, 46), (98, 8), (99, -13), (102, -26), (105, 3), (110, 17), (117, -4), (130, -50), (153, 4), (154, -10), (170, 15), (182, 2), (242, -10), (286, 26), (325, 13), (338, 4), (425, -17), (429, -13), (455, -1), (561, 13), (595, 1), (663, -4), (867, 4)] := by
  change add (mul [(1, -3)] (minor tbl 0x5216310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4216310, [(1, -17)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 36), (12, -64), (18, 121), (20, -12), (27, -3), (28, 12), (30, -40), (42, -92), (44, -146), (45, -17), (50, -30), (52, 48), (66, 49), (68, 18), (70, 70), (75, 13), (78, 12), (98, 8), (99, -13), (102, -26), (105, 3), (117, -4), (130, -50), (153, 4), (154, -10), (170, -2), (182, 2), (242, 24), (255, 17), (286, -8), (325, 13), (338, 4), (425, -17), (429, 4), (455, -1), (561, -4), (595, 1), (663, -4), (867, 4)] := by
  change add (mul [(1, -17)] (minor tbl 0x4216310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4315310, [(1, 4)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 28), (12, -56), (18, 121), (20, 4), (27, -3), (28, 12), (30, -36), (42, -92), (44, -138), (45, -17), (50, -38), (52, 48), (66, 41), (68, 18), (70, 70), (75, 13), (78, 12), (98, 8), (99, -13), (102, -26), (105, 3), (110, 4), (117, -4), (130, -66), (153, 4), (154, -10), (170, -2), (182, 2), (242, 24), (255, 17), (286, -8), (325, 17), (338, 4), (425, -17), (429, 4), (455, -1), (561, -4), (595, 1), (663, -4), (867, 4)] := by
  change add (mul [(1, 4)] (minor tbl 0x4315310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x6215310, [(1, -1)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 29), (12, -57), (18, 121), (20, 4), (27, -3), (28, 10), (30, -35), (42, -93), (44, -138), (45, -17), (50, -38), (52, 51), (66, 41), (68, 17), (70, 69), (75, 13), (78, 12), (98, 10), (99, -13), (102, -25), (105, 3), (110, 4), (117, -4), (130, -68), (153, 4), (154, -10), (242, 24), (255, 17), (286, -8), (325, 17), (338, 4), (425, -17), (429, 4), (561, -4), (663, -4), (867, 4)] := by
  change add (mul [(1, -1)] (minor tbl 0x6215310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x5215310, [(1, -28)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 169), (12, -169), (18, 93), (20, -52), (27, -3), (28, -46), (30, 21), (42, -37), (44, -138), (45, -17), (50, -38), (52, 51), (66, 41), (68, 17), (70, 41), (75, 13), (78, 12), (98, 10), (99, -13), (102, -25), (105, 3), (110, 4), (117, -4), (130, -68), (153, 4), (154, -10), (242, 24), (255, 17), (286, -8), (325, 17), (338, 4), (425, -17), (429, 4), (561, -4), (663, -4), (867, 4)] := by
  change add (mul [(1, -28)] (minor tbl 0x5215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4215310, [(1, -5)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 194), (12, -179), (18, 93), (20, -62), (27, -3), (28, -56), (30, 31), (42, -37), (44, -148), (45, -17), (50, -38), (52, 41), (66, 36), (68, 17), (70, 36), (75, 13), (78, 22), (98, 10), (99, -13), (102, -25), (105, 3), (110, 4), (117, -4), (130, -58), (153, 4), (195, -5), (242, 24), (255, 17), (286, -8), (325, 17), (338, 4), (425, -17), (429, 4), (561, -4), (663, -4), (867, 4)] := by
  change add (mul [(1, -5)] (minor tbl 0x4215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4314310, [(1, 10)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 174), (12, -179), (18, 93), (20, -22), (27, -3), (28, -56), (30, 31), (42, -37), (44, -108), (45, -17), (50, -58), (52, 41), (66, 36), (68, 17), (70, 36), (75, 13), (78, 22), (98, 10), (99, -13), (102, -25), (105, 3), (110, 24), (117, -4), (130, -58), (153, 4), (195, -5), (242, 4), (255, 17), (286, -8), (325, 17), (338, 4), (425, -17), (429, 4), (561, -4), (663, -4), (867, 4)] := by
  change add (mul [(1, 10)] (minor tbl 0x4314310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x6214310, [(1, 17)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 157), (12, -128), (18, 59), (20, -22), (27, -3), (28, -22), (30, -20), (42, -20), (44, -108), (50, -41), (52, -10), (66, 36), (70, 2), (75, 13), (78, 22), (98, 10), (99, -13), (102, -8), (105, 3), (110, 24), (117, -4), (130, 10), (153, 4), (195, -5), (242, 4), (286, -8), (338, 4), (429, 4), (561, -4), (663, -4), (867, 4)] := by
  change add (mul [(1, 17)] (minor tbl 0x6214310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x5214310, [(1, 5)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 132), (12, -108), (18, 64), (20, -2), (27, -3), (28, -22), (30, -40), (42, -20), (44, -108), (50, -36), (66, 36), (70, 2), (75, 13), (78, 12), (98, 10), (99, -13), (102, -8), (105, 3), (110, 24), (117, -4), (153, 4), (242, 4), (286, -8), (338, 4), (429, 4), (561, -4), (663, -4), (867, 4)] := by
  change add (mul [(1, 5)] (minor tbl 0x5214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x4214310, [(1, 12)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 72), (12, -84), (18, 64), (20, 46), (27, -3), (28, -22), (30, -64), (42, -20), (44, -84), (50, -24), (66, 48), (70, 2), (75, 13), (78, 12), (98, 10), (99, -13), (102, -8), (105, 3), (117, -4), (153, 4), (242, 4), (286, -8), (338, 4), (429, 4), (561, -4), (663, -4), (867, 4)] := by
  change add (mul [(1, 12)] (minor tbl 0x4214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x6216210, [(1, 2)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 72), (12, -88), (18, 64), (20, 46), (27, -3), (28, -22), (30, -64), (42, -20), (44, -84), (50, -24), (66, 52), (70, 2), (75, 13), (78, 16), (98, 10), (99, -13), (105, 3), (117, -4)] := by
  change add (mul [(1, 2)] (minor tbl 0x6216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x5215210, [(1, 5)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 62), (12, -68), (18, 54), (20, 46), (27, -3), (28, -2), (30, -64), (42, -10), (44, -84), (50, -24), (66, 52), (70, 2), (75, 13), (78, 16), (99, -13), (105, 3), (117, -4)] := by
  change add (mul [(1, 5)] (minor tbl 0x5215210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x4215210, [(1, 4)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 54), (12, -52), (18, 46), (20, 54), (27, -3), (28, 6), (30, -60), (42, -6), (44, -84), (50, -24), (66, 52), (70, -6), (75, 13), (99, -13), (105, 3)] := by
  change add (mul [(1, 4)] (minor tbl 0x4215210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x3215210, [(1, 3)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 60), (12, -43), (18, 28), (20, 48), (30, -54), (44, -84), (50, -24), (66, 52), (75, 13), (99, -13)] := by
  change add (mul [(1, 3)] (minor tbl 0x3215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, 13)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 86), (12, -4), (18, 2), (20, -4), (30, -2), (44, -84), (50, 2)] := by
  change add (mul [(1, 13)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 1)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 84), (44, -84)] := by
  change add (mul [(1, 1)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x635991a140470000, scale := 84,
    factors := [(0, 0), (0, 0), (0, 5)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 84) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes654316

#print axioms Core4Spokes654316.all_checked
#print axioms Core4Spokes654316.no_realization

namespace Core4Spokes654326

private abbrev tbl := table 7 7 0x655991a140470000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x6216210 = [(12, -2), (66, 2), (78, 2), (102, 4), (153, -2), (242, -2), (286, 4), (338, -2), (429, -2), (561, 2), (663, 2), (867, -2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x3214310 = [(8, -2), (12, 2), (20, -3), (30, -2), (44, 2), (50, 6), (66, -2), (110, -2), (125, -1), (165, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x6214310 = [(8, -1), (12, 1), (20, 2), (28, 2), (30, -3), (42, 1), (50, -1), (52, -3), (68, -1), (70, -2), (75, 1), (102, 1), (130, 4), (255, -1), (325, -1), (425, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_9 : minor tbl 0x3215310 = [(8, -2), (12, 4), (18, -2), (20, -3), (30, -4), (45, 1), (50, 2), (70, 4), (175, -1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x6215310 = [(8, -1), (12, 1), (28, 2), (30, -1), (42, 1), (52, -3), (68, 1), (70, 1), (98, -2), (102, -1), (130, 2), (170, -2), (182, 2), (455, -1), (595, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4216310 = [(8, -1), (20, 3), (30, -3), (44, 2), (50, -2), (52, -3), (66, 1), (68, -1), (75, 1), (78, 2), (110, 1), (170, 1), (242, -2), (255, -1), (286, 2), (429, -1), (561, 1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x5216310 = [(8, -1), (18, 1), (20, 1), (30, -1), (44, 2), (52, -3), (66, -2), (68, 1), (78, 4), (102, -2), (110, 1), (117, -1), (153, 1), (170, -1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x5316310 = [(20, 1), (28, 2), (30, 1), (42, -2), (50, -1), (52, -2), (70, 1), (78, 2), (130, 2), (170, -3), (195, -1), (255, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x6316310 = [(20, -2), (70, 2), (98, -2), (130, 2), (170, 4), (182, 4), (338, -2), (425, -2), (455, -2), (595, 2), (1105, 2), (1445, -2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x6215410 = [(20, 1), (28, 1), (30, 1), (68, -2), (70, -2), (102, -1), (130, -1), (170, 1), (182, 1), (238, 1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x6315410 = [(12, 1), (20, 2), (30, -2), (44, -1), (50, 1), (68, -2), (78, 1), (102, 1), (170, -1), (286, -1), (374, 1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_25 : minor tbl 0x4216410 = [(8, 1), (12, -1), (20, -3), (30, -1), (44, 3), (50, 2), (52, -2), (68, 1), (78, 2), (102, -1), (130, -1), (170, -1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x5216410 = [(8, 1), (12, -1), (20, -1), (44, 3), (52, -2), (68, -1), (78, 3), (102, -2), (130, -1), (170, 1), (286, -2), (338, 2), (507, -1), (663, 1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x6216410 = [(8, -1), (12, -1), (20, 1), (30, 1), (44, 1), (52, 1), (68, 2), (78, 1), (110, -2), (170, -2), (195, -1), (255, 1), (286, 1), (338, -2), (374, 1), (442, 1), (578, -1), (663, 1), (845, 1), (867, -1), (1105, -2), (1445, 1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x4316410 = [(8, 1), (20, -3), (28, 3), (44, -1), (50, -1), (52, -2), (68, 1), (110, 2), (130, 2), (170, -1), (286, -1), (374, -1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x5316410 = [(8, 1), (20, -1), (28, 3), (44, -1), (52, -2), (68, -1), (130, 3), (170, -2), (182, -2), (286, -1), (338, 2), (374, 1), (845, -1), (1105, 1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5416410 = [(20, 3), (52, 1), (68, -3), (130, -2), (338, 1), (442, 1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x6416410 = [(8, -2), (20, 2), (50, -2), (52, 2), (68, 2), (130, 2), (170, 2), (338, -2), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_32 : minor tbl 0x5216510 = [(8, 1), (12, -1), (28, -1), (44, 3), (52, -2), (68, -1), (78, 2), (102, -2), (182, -1), (238, 1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x5316510 = [(8, 1), (12, -1), (20, -1), (28, 3), (52, -2), (68, -1), (78, -1), (102, 1), (130, 2), (170, -2)] := by decide +kernel
private theorem minor_34 : minor tbl 0x6316510 = [(8, -1), (12, 1), (20, -1), (28, 1), (52, 1), (68, 2), (78, -2), (102, -2), (130, 1), (170, 1), (182, 1), (238, -1), (338, -2), (442, 3), (507, 1), (578, -1), (663, -2), (867, 1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x5416510 = [(20, 3), (52, -1), (68, -3), (338, -1), (442, 1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x6516510 = [(8, -2), (52, 2), (68, 4), (338, -2), (442, 4), (578, -2)] := by decide +kernel
private theorem minor_37 : minor tbl 0x5314320 = [(8, 2), (12, 3), (18, -2), (20, -2), (28, -2), (52, -2), (66, -4), (70, 2), (78, 2), (99, 1), (110, 2), (130, -1), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x5414320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, 2), (130, -4), (154, -1), (286, 2), (325, 1), (429, -1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x6414320 = [(20, 1), (28, 2), (30, 2), (42, -2), (44, -3), (50, -5), (66, 1), (70, 1), (110, 4), (125, 1), (165, -1), (170, 1), (242, -1), (374, -1), (425, -1), (561, 1)] := by decide +kernel
private theorem minor_40 : minor tbl 0x6514320 = [(12, -1), (18, 1), (28, 3), (30, 4), (42, -2), (44, -2), (45, -1), (50, -2), (66, -1), (70, -3), (78, -1), (98, 1), (102, -1), (110, 2), (130, 1), (153, 1), (175, 1), (182, -2), (238, 1), (273, 1), (286, 2), (595, -1), (663, -1), (715, -1), (1105, 1)] := by decide +kernel
private theorem minor_41 : minor tbl 0x5415320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, -4), (117, 1), (130, 2), (154, -1), (182, 2), (455, -1)] := by decide +kernel
private theorem minor_42 : minor tbl 0x6415320 = [(20, 1), (28, 2), (42, -2), (44, -3), (50, -1), (66, 1), (70, 1), (78, -1), (102, 2), (110, 2), (130, 1), (170, -3), (182, -2), (242, -1), (273, 1), (286, 2), (374, 1), (663, -1), (715, -1), (1105, 1)] := by decide +kernel
private theorem minor_43 : minor tbl 0x6515320 = [(12, -1), (18, 1), (28, 3), (42, -2), (44, -2), (66, -1), (70, -1), (98, 1), (102, 3), (110, 2), (170, -2), (238, -1)] := by decide +kernel
private theorem minor_44 : minor tbl 0x3216320 = [(8, -1), (12, 1), (20, 1), (28, 2), (42, 1), (44, 2), (52, -3), (66, -2), (68, -1), (70, -2), (102, 1), (110, 1), (170, 1)] := by decide +kernel
private theorem minor_45 : minor tbl 0x5216320 = [(12, 1), (18, -1), (28, -1), (52, -2), (66, -4), (68, 2), (70, 1), (78, 2), (99, 1), (102, 2), (110, 2), (153, -1), (154, 2), (170, -2), (182, -1), (238, -1), (385, -1), (595, 1)] := by decide +kernel

private def tail_46 : List WeightedMinor := []
private theorem value_46 : sumTerms tbl tail_46 = [] := rfl
private def tail_45 : List WeightedMinor := (0x5216320, [(1, 32)]) :: tail_46
private theorem value_45 : sumTerms tbl tail_45 = [(12, 32), (18, -32), (28, -32), (52, -64), (66, -128), (68, 64), (70, 32), (78, 64), (99, 32), (102, 64), (110, 64), (153, -32), (154, 64), (170, -64), (182, -32), (238, -32), (385, -32), (595, 32)] := by
  change add (mul [(1, 32)] (minor tbl 0x5216320)) (sumTerms tbl tail_46) = _
  rw [minor_45, value_46] <;> decide +kernel
private def tail_44 : List WeightedMinor := (0x3216320, [(1, 92)]) :: tail_45
private theorem value_44 : sumTerms tbl tail_44 = [(8, -92), (12, 124), (18, -32), (20, 92), (28, 152), (42, 92), (44, 184), (52, -340), (66, -312), (68, -28), (70, -152), (78, 64), (99, 32), (102, 156), (110, 156), (153, -32), (154, 64), (170, 28), (182, -32), (238, -32), (385, -32), (595, 32)] := by
  change add (mul [(1, 92)] (minor tbl 0x3216320)) (sumTerms tbl tail_45) = _
  rw [minor_44, value_45] <;> decide +kernel
private def tail_43 : List WeightedMinor := (0x6515320, [(1, 271)]) :: tail_44
private theorem value_43 : sumTerms tbl tail_43 = [(8, -92), (12, -147), (18, 239), (20, 92), (28, 965), (42, -450), (44, -358), (52, -340), (66, -583), (68, -28), (70, -423), (78, 64), (98, 271), (99, 32), (102, 969), (110, 698), (153, -32), (154, 64), (170, -514), (182, -32), (238, -303), (385, -32), (595, 32)] := by
  change add (mul [(1, 271)] (minor tbl 0x6515320)) (sumTerms tbl tail_44) = _
  rw [minor_43, value_44] <;> decide +kernel
private def tail_42 : List WeightedMinor := (0x6415320, [(1, -303)]) :: tail_43
private theorem value_42 : sumTerms tbl tail_42 = [(8, -92), (12, -147), (18, 239), (20, -211), (28, 359), (42, 156), (44, 551), (50, 303), (52, -340), (66, -886), (68, -28), (70, -726), (78, 367), (98, 271), (99, 32), (102, 363), (110, 92), (130, -303), (153, -32), (154, 64), (170, 395), (182, 574), (238, -303), (242, 303), (273, -303), (286, -606), (374, -303), (385, -32), (595, 32), (663, 303), (715, 303), (1105, -303)] := by
  change add (mul [(1, -303)] (minor tbl 0x6415320)) (sumTerms tbl tail_43) = _
  rw [minor_42, value_43] <;> decide +kernel
private def tail_41 : List WeightedMinor := (0x5415320, [(1, -271)]) :: tail_42
private theorem value_41 : sumTerms tbl tail_41 = [(8, -92), (12, -689), (18, 781), (20, -753), (28, 901), (30, -271), (42, 156), (44, 1093), (50, 845), (52, -340), (66, -1428), (68, -28), (70, -1268), (78, 1451), (98, 271), (99, 32), (102, 363), (110, 92), (117, -271), (130, -845), (153, -32), (154, 335), (170, 395), (182, 32), (238, -303), (242, 303), (273, -303), (286, -606), (374, -303), (385, -32), (455, 271), (595, 32), (663, 303), (715, 303), (1105, -303)] := by
  change add (mul [(1, -271)] (minor tbl 0x5415320)) (sumTerms tbl tail_42) = _
  rw [minor_41, value_42] <;> decide +kernel
private def tail_40 : List WeightedMinor := (0x6514320, [(1, 303)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(8, -92), (12, -992), (18, 1084), (20, -753), (28, 1810), (30, 941), (42, -450), (44, 487), (45, -303), (50, 239), (52, -340), (66, -1731), (68, -28), (70, -2177), (78, 1148), (98, 574), (99, 32), (102, 60), (110, 698), (117, -271), (130, -542), (153, 271), (154, 335), (170, 395), (175, 303), (182, -574), (242, 303), (374, -303), (385, -32), (455, 271), (595, -271)] := by
  change add (mul [(1, 303)] (minor tbl 0x6514320)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x6414320, [(1, -687)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(8, -92), (12, -992), (18, 1084), (20, -1440), (28, 436), (30, -433), (42, 924), (44, 2548), (45, -303), (50, 3674), (52, -340), (66, -2418), (68, -28), (70, -2864), (78, 1148), (98, 574), (99, 32), (102, 60), (110, -2050), (117, -271), (125, -687), (130, -542), (153, 271), (154, 335), (165, 687), (170, -292), (175, 303), (182, -574), (242, 990), (374, 384), (385, -32), (425, 687), (455, 271), (561, -687), (595, -271)] := by
  change add (mul [(1, -687)] (minor tbl 0x6414320)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x5414320, [(1, -687)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, -92), (12, -2366), (18, 2458), (20, -2814), (28, 1810), (30, -1120), (42, 924), (44, 3922), (45, -303), (50, 5048), (52, -340), (66, -3792), (68, -28), (70, -4238), (78, -226), (98, 574), (99, 32), (102, 60), (110, -2050), (117, -271), (125, -687), (130, 2206), (153, 271), (154, 1022), (165, 687), (170, -292), (175, 303), (182, -574), (242, 990), (286, -1374), (325, -687), (374, 384), (385, -32), (425, 687), (429, 687), (455, 271), (561, -687), (595, -271)] := by
  change add (mul [(1, -687)] (minor tbl 0x5414320)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x5314320, [(1, -32)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, -156), (12, -2462), (18, 2522), (20, -2750), (28, 1874), (30, -1120), (42, 924), (44, 3922), (45, -303), (50, 5048), (52, -276), (66, -3664), (68, -28), (70, -4302), (78, -290), (98, 574), (102, 60), (110, -2114), (117, -271), (125, -687), (130, 2238), (153, 271), (154, 958), (165, 687), (170, -292), (175, 303), (182, -574), (242, 990), (286, -1374), (325, -687), (374, 384), (425, 687), (429, 687), (455, 271), (561, -687), (595, -271)] := by
  change add (mul [(1, -32)] (minor tbl 0x5314320)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x6516510, [(1, 36)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, -228), (12, -2462), (18, 2522), (20, -2750), (28, 1874), (30, -1120), (42, 924), (44, 3922), (45, -303), (50, 5048), (52, -204), (66, -3664), (68, 116), (70, -4302), (78, -290), (98, 574), (102, 60), (110, -2114), (117, -271), (125, -687), (130, 2238), (153, 271), (154, 958), (165, 687), (170, -292), (175, 303), (182, -574), (242, 990), (286, -1374), (325, -687), (338, -72), (374, 384), (425, 687), (429, 687), (442, 144), (455, 271), (561, -687), (578, -72), (595, -271)] := by
  change add (mul [(1, 36)] (minor tbl 0x6516510)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x5416510, [(1, 435)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, -228), (12, -2462), (18, 2522), (20, -1445), (28, 1874), (30, -1120), (42, 924), (44, 3922), (45, -303), (50, 5048), (52, -639), (66, -3664), (68, -1189), (70, -4302), (78, -290), (98, 574), (102, 60), (110, -2114), (117, -271), (125, -687), (130, 2238), (153, 271), (154, 958), (165, 687), (170, -292), (175, 303), (182, -574), (242, 990), (286, -1374), (325, -687), (338, -507), (374, 384), (425, 687), (429, 687), (442, 579), (455, 271), (561, -687), (578, -72), (595, -271)] := by
  change add (mul [(1, 435)] (minor tbl 0x5416510)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x6316510, [(1, -288)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 60), (12, -2750), (18, 2522), (20, -1157), (28, 1586), (30, -1120), (42, 924), (44, 3922), (45, -303), (50, 5048), (52, -927), (66, -3664), (68, -1765), (70, -4302), (78, 286), (98, 574), (102, 636), (110, -2114), (117, -271), (125, -687), (130, 1950), (153, 271), (154, 958), (165, 687), (170, -580), (175, 303), (182, -862), (238, 288), (242, 990), (286, -1374), (325, -687), (338, 69), (374, 384), (425, 687), (429, 687), (442, -285), (455, 271), (507, -288), (561, -687), (578, 216), (595, -271), (663, 576), (867, -288)] := by
  change add (mul [(1, -288)] (minor tbl 0x6316510)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x5316510, [(1, -736)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, -676), (12, -2014), (18, 2522), (20, -421), (28, -622), (30, -1120), (42, 924), (44, 3922), (45, -303), (50, 5048), (52, 545), (66, -3664), (68, -1029), (70, -4302), (78, 1022), (98, 574), (102, -100), (110, -2114), (117, -271), (125, -687), (130, 478), (153, 271), (154, 958), (165, 687), (170, 892), (175, 303), (182, -862), (238, 288), (242, 990), (286, -1374), (325, -687), (338, 69), (374, 384), (425, 687), (429, 687), (442, -285), (455, 271), (507, -288), (561, -687), (578, 216), (595, -271), (663, 576), (867, -288)] := by
  change add (mul [(1, -736)] (minor tbl 0x5316510)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x5216510, [(1, -156)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, -832), (12, -1858), (18, 2522), (20, -421), (28, -466), (30, -1120), (42, 924), (44, 3454), (45, -303), (50, 5048), (52, 857), (66, -3664), (68, -873), (70, -4302), (78, 710), (98, 574), (102, 212), (110, -2114), (117, -271), (125, -687), (130, 478), (153, 271), (154, 958), (165, 687), (170, 892), (175, 303), (182, -706), (238, 132), (242, 990), (286, -1374), (325, -687), (338, 69), (374, 384), (425, 687), (429, 687), (442, -285), (455, 271), (507, -288), (561, -687), (578, 216), (595, -271), (663, 576), (867, -288)] := by
  change add (mul [(1, -156)] (minor tbl 0x5216510)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x6416410, [(1, 180)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -1192), (12, -1858), (18, 2522), (20, -61), (28, -466), (30, -1120), (42, 924), (44, 3454), (45, -303), (50, 4688), (52, 1217), (66, -3664), (68, -513), (70, -4302), (78, 710), (98, 574), (102, 212), (110, -2114), (117, -271), (125, -687), (130, 838), (153, 271), (154, 958), (165, 687), (170, 1252), (175, 303), (182, -706), (238, 132), (242, 990), (286, -1374), (325, -687), (338, -291), (374, 384), (425, 687), (429, 687), (442, 75), (455, 271), (507, -288), (561, -687), (578, -144), (595, -271), (663, 576), (867, -288)] := by
  change add (mul [(1, 180)] (minor tbl 0x6416410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5416410, [(1, 69)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, -1192), (12, -1858), (18, 2522), (20, 146), (28, -466), (30, -1120), (42, 924), (44, 3454), (45, -303), (50, 4688), (52, 1286), (66, -3664), (68, -720), (70, -4302), (78, 710), (98, 574), (102, 212), (110, -2114), (117, -271), (125, -687), (130, 700), (153, 271), (154, 958), (165, 687), (170, 1252), (175, 303), (182, -706), (238, 132), (242, 990), (286, -1374), (325, -687), (338, -222), (374, 384), (425, 687), (429, 687), (442, 144), (455, 271), (507, -288), (561, -687), (578, -144), (595, -271), (663, 576), (867, -288)] := by
  change add (mul [(1, 69)] (minor tbl 0x5416410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x5316410, [(1, -144)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -1336), (12, -1858), (18, 2522), (20, 290), (28, -898), (30, -1120), (42, 924), (44, 3598), (45, -303), (50, 4688), (52, 1574), (66, -3664), (68, -576), (70, -4302), (78, 710), (98, 574), (102, 212), (110, -2114), (117, -271), (125, -687), (130, 268), (153, 271), (154, 958), (165, 687), (170, 1540), (175, 303), (182, -418), (238, 132), (242, 990), (286, -1230), (325, -687), (338, -510), (374, 240), (425, 687), (429, 687), (442, 144), (455, 271), (507, -288), (561, -687), (578, -144), (595, -271), (663, 576), (845, 144), (867, -288), (1105, -144)] := by
  change add (mul [(1, -144)] (minor tbl 0x5316410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x4316410, [(1, 360)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -976), (12, -1858), (18, 2522), (20, -790), (28, 182), (30, -1120), (42, 924), (44, 3238), (45, -303), (50, 4328), (52, 854), (66, -3664), (68, -216), (70, -4302), (78, 710), (98, 574), (102, 212), (110, -1394), (117, -271), (125, -687), (130, 988), (153, 271), (154, 958), (165, 687), (170, 1180), (175, 303), (182, -418), (238, 132), (242, 990), (286, -1590), (325, -687), (338, -510), (374, -120), (425, 687), (429, 687), (442, 144), (455, 271), (507, -288), (561, -687), (578, -144), (595, -271), (663, 576), (845, 144), (867, -288), (1105, -144)] := by
  change add (mul [(1, 360)] (minor tbl 0x4316410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x6216410, [(1, -144)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -832), (12, -1714), (18, 2522), (20, -934), (28, 182), (30, -1264), (42, 924), (44, 3094), (45, -303), (50, 4328), (52, 710), (66, -3664), (68, -504), (70, -4302), (78, 566), (98, 574), (102, 212), (110, -1106), (117, -271), (125, -687), (130, 988), (153, 271), (154, 958), (165, 687), (170, 1468), (175, 303), (182, -418), (195, 144), (238, 132), (242, 990), (255, -144), (286, -1734), (325, -687), (338, -222), (374, -264), (425, 687), (429, 687), (455, 271), (507, -288), (561, -687), (595, -271), (663, 432), (867, -144), (1105, 144), (1445, -144)] := by
  change add (mul [(1, -144)] (minor tbl 0x6216410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x5216410, [(1, -288)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -1120), (12, -1426), (18, 2522), (20, -646), (28, 182), (30, -1264), (42, 924), (44, 2230), (45, -303), (50, 4328), (52, 1286), (66, -3664), (68, -216), (70, -4302), (78, -298), (98, 574), (102, 788), (110, -1106), (117, -271), (125, -687), (130, 1276), (153, 271), (154, 958), (165, 687), (170, 1180), (175, 303), (182, -418), (195, 144), (238, 132), (242, 990), (255, -144), (286, -1158), (325, -687), (338, -798), (374, -264), (425, 687), (429, 687), (455, 271), (561, -687), (595, -271), (663, 144), (867, -144), (1105, 144), (1445, -144)] := by
  change add (mul [(1, -288)] (minor tbl 0x5216410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x4216410, [(1, 480)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, -640), (12, -1906), (18, 2522), (20, -2086), (28, 182), (30, -1744), (42, 924), (44, 3670), (45, -303), (50, 5288), (52, 326), (66, -3664), (68, 264), (70, -4302), (78, 662), (98, 574), (102, 308), (110, -1106), (117, -271), (125, -687), (130, 796), (153, 271), (154, 958), (165, 687), (170, 700), (175, 303), (182, -418), (195, 144), (238, 132), (242, 990), (255, -144), (286, -1158), (325, -687), (338, -798), (374, -264), (425, 687), (429, 687), (455, 271), (561, -687), (595, -271), (663, 144), (867, -144), (1105, 144), (1445, -144)] := by
  change add (mul [(1, 480)] (minor tbl 0x4216410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5415410, [(1, -255)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, -640), (12, -1906), (18, 2522), (20, -2086), (28, 182), (30, -1744), (42, 924), (44, 3670), (45, -303), (50, 5288), (52, -1204), (66, -3664), (68, 264), (70, -4302), (78, 662), (98, 574), (102, 308), (110, -1106), (117, -271), (125, -687), (130, 796), (153, 271), (154, 958), (165, 687), (170, 700), (175, 303), (182, -418), (195, 144), (238, 132), (242, 990), (255, -144), (286, -1158), (325, -687), (338, -288), (374, -264), (425, 687), (429, 687), (455, 271), (561, -687), (595, -271), (663, 144), (867, -144), (1105, 144), (1445, -144)] := by
  change add (mul [(1, -255)] (minor tbl 0x5415410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x6315410, [(1, 264)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, -640), (12, -1642), (18, 2522), (20, -1558), (28, 182), (30, -2272), (42, 924), (44, 3406), (45, -303), (50, 5552), (52, -1204), (66, -3664), (68, -264), (70, -4302), (78, 926), (98, 574), (102, 572), (110, -1106), (117, -271), (125, -687), (130, 796), (153, 271), (154, 958), (165, 687), (170, 436), (175, 303), (182, -418), (195, 144), (238, 132), (242, 990), (255, -144), (286, -1422), (325, -687), (338, -288), (425, 687), (429, 687), (455, 271), (561, -687), (595, -271), (663, 144), (867, -144), (1105, 144), (1445, -144)] := by
  change add (mul [(1, 264)] (minor tbl 0x6315410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5315410, [(1, 806)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, -640), (12, 776), (18, 2522), (20, -1558), (28, 182), (30, -2272), (42, 924), (44, 988), (45, -303), (50, 5552), (52, 408), (66, -3664), (68, -264), (70, -4302), (78, -686), (98, 574), (102, 572), (110, -1106), (117, -271), (125, -687), (130, 1602), (153, 271), (154, 958), (165, 687), (170, 436), (175, 303), (182, -418), (195, 144), (238, 132), (242, 990), (255, -144), (286, -1422), (325, -687), (338, -288), (425, 687), (429, 687), (455, 271), (561, -687), (595, -271), (663, 144), (867, -144), (1105, 144), (1445, -144)] := by
  change add (mul [(1, 806)] (minor tbl 0x5315410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x4315410, [(1, 24)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, -640), (12, 848), (18, 2522), (20, -1558), (28, 182), (30, -2272), (42, 924), (44, 916), (45, -303), (50, 5552), (52, 360), (66, -3664), (68, -264), (70, -4302), (78, -686), (98, 574), (102, 572), (110, -1106), (117, -271), (125, -687), (130, 1578), (153, 271), (154, 958), (165, 687), (170, 436), (175, 303), (182, -418), (195, 144), (238, 132), (242, 990), (255, -144), (286, -1374), (325, -687), (338, -288), (425, 687), (429, 687), (455, 271), (561, -687), (595, -271), (663, 144), (867, -144), (1105, 144), (1445, -144)] := by
  change add (mul [(1, 24)] (minor tbl 0x4315410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x6215410, [(1, -132)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, -640), (12, 848), (18, 2522), (20, -1690), (28, 50), (30, -2404), (42, 924), (44, 916), (45, -303), (50, 5552), (52, 360), (66, -3664), (70, -4038), (78, -686), (98, 574), (102, 704), (110, -1106), (117, -271), (125, -687), (130, 1710), (153, 271), (154, 958), (165, 687), (170, 304), (175, 303), (182, -550), (195, 144), (242, 990), (255, -144), (286, -1374), (325, -687), (338, -288), (425, 687), (429, 687), (455, 271), (561, -687), (595, -271), (663, 144), (867, -144), (1105, 144), (1445, -144)] := by
  change add (mul [(1, -132)] (minor tbl 0x6215410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x5215410, [(1, -4)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, -640), (12, 848), (18, 2522), (20, -1678), (28, 38), (30, -2404), (42, 924), (44, 916), (45, -303), (50, 5552), (52, 352), (66, -3664), (70, -4038), (78, -690), (98, 574), (102, 704), (110, -1106), (117, -271), (125, -687), (130, 1710), (153, 271), (154, 958), (165, 687), (170, 304), (175, 303), (182, -542), (195, 144), (242, 990), (255, -144), (286, -1374), (325, -687), (338, -288), (425, 687), (429, 687), (455, 271), (561, -687), (595, -271), (663, 144), (867, -144), (1105, 144), (1445, -144)] := by
  change add (mul [(1, -4)] (minor tbl 0x5215410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x4215410, [(1, 32)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, -640), (12, 848), (18, 2522), (20, -1774), (28, 134), (30, -2404), (42, 924), (44, 916), (45, -303), (50, 5552), (52, 288), (66, -3664), (70, -4038), (78, -722), (98, 574), (102, 704), (110, -1106), (117, -271), (125, -687), (130, 1774), (153, 271), (154, 958), (165, 687), (170, 304), (175, 303), (182, -542), (195, 144), (242, 990), (255, -144), (286, -1374), (325, -687), (338, -288), (425, 687), (429, 687), (455, 271), (561, -687), (595, -271), (663, 144), (867, -144), (1105, 144), (1445, -144)] := by
  change add (mul [(1, 32)] (minor tbl 0x4215410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x6316310, [(1, -72)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, -640), (12, 848), (18, 2522), (20, -1630), (28, 134), (30, -2404), (42, 924), (44, 916), (45, -303), (50, 5552), (52, 288), (66, -3664), (70, -4182), (78, -722), (98, 718), (102, 704), (110, -1106), (117, -271), (125, -687), (130, 1630), (153, 271), (154, 958), (165, 687), (170, 16), (175, 303), (182, -830), (195, 144), (242, 990), (255, -144), (286, -1374), (325, -687), (338, -144), (425, 831), (429, 687), (455, 415), (561, -687), (595, -415), (663, 144), (867, -144)] := by
  change add (mul [(1, -72)] (minor tbl 0x6316310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x5316310, [(1, 144)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, -640), (12, 848), (18, 2522), (20, -1486), (28, 422), (30, -2260), (42, 636), (44, 916), (45, -303), (50, 5408), (66, -3664), (70, -4038), (78, -434), (98, 718), (102, 704), (110, -1106), (117, -271), (125, -687), (130, 1918), (153, 271), (154, 958), (165, 687), (170, -416), (175, 303), (182, -830), (242, 990), (286, -1374), (325, -687), (338, -144), (425, 831), (429, 687), (455, 415), (561, -687), (595, -415), (663, 144), (867, -144)] := by
  change add (mul [(1, 144)] (minor tbl 0x5316310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x5216310, [(1, -415)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, -225), (12, 848), (18, 2107), (20, -1901), (28, 422), (30, -1845), (42, 636), (44, 86), (45, -303), (50, 5408), (52, 1245), (66, -2834), (68, -415), (70, -4038), (78, -2094), (98, 718), (102, 1534), (110, -1521), (117, 144), (125, -687), (130, 1918), (153, -144), (154, 958), (165, 687), (170, -1), (175, 303), (182, -830), (242, 990), (286, -1374), (325, -687), (338, -144), (425, 831), (429, 687), (455, 415), (561, -687), (595, -415), (663, 144), (867, -144)] := by
  change add (mul [(1, -415)] (minor tbl 0x5216310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4216310, [(1, 831)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -1056), (12, 848), (18, 2107), (20, 592), (28, 422), (30, -4338), (42, 636), (44, 1748), (45, -303), (50, 3746), (52, -1248), (66, -2003), (68, -1246), (70, -4038), (75, 831), (78, -432), (98, 718), (102, 1534), (110, -690), (117, 144), (125, -687), (130, 1918), (153, -144), (154, 958), (165, 687), (170, 830), (175, 303), (182, -830), (242, -672), (255, -831), (286, 288), (325, -687), (338, -144), (425, 831), (429, -144), (455, 415), (561, 144), (595, -415), (663, 144), (867, -144)] := by
  change add (mul [(1, 831)] (minor tbl 0x4216310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4315310, [(1, -144)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, -768), (12, 560), (18, 2107), (20, 16), (28, 422), (30, -4482), (42, 636), (44, 1460), (45, -303), (50, 4034), (52, -1248), (66, -1715), (68, -1246), (70, -4038), (75, 831), (78, -432), (98, 718), (102, 1534), (110, -834), (117, 144), (125, -687), (130, 2494), (153, -144), (154, 958), (165, 687), (170, 830), (175, 303), (182, -830), (242, -672), (255, -831), (286, 288), (325, -831), (338, -144), (425, 831), (429, -144), (455, 415), (561, 144), (595, -415), (663, 144), (867, -144)] := by
  change add (mul [(1, -144)] (minor tbl 0x4315310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x6215310, [(1, 415)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, -1183), (12, 975), (18, 2107), (20, 16), (28, 1252), (30, -4897), (42, 1051), (44, 1460), (45, -303), (50, 4034), (52, -2493), (66, -1715), (68, -831), (70, -3623), (75, 831), (78, -432), (98, -112), (102, 1119), (110, -834), (117, 144), (125, -687), (130, 3324), (153, -144), (154, 958), (165, 687), (175, 303), (242, -672), (255, -831), (286, 288), (325, -831), (338, -144), (425, 831), (429, -144), (561, 144), (663, 144), (867, -144)] := by
  change add (mul [(1, 415)] (minor tbl 0x6215310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x5215310, [(1, -18)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, -1093), (12, 903), (18, 2089), (20, -20), (28, 1216), (30, -4861), (42, 1087), (44, 1460), (45, -303), (50, 4034), (52, -2493), (66, -1715), (68, -831), (70, -3641), (75, 831), (78, -432), (98, -112), (102, 1119), (110, -834), (117, 144), (125, -687), (130, 3324), (153, -144), (154, 958), (165, 687), (175, 303), (242, -672), (255, -831), (286, 288), (325, -831), (338, -144), (425, 831), (429, -144), (561, 144), (663, 144), (867, -144)] := by
  change add (mul [(1, -18)] (minor tbl 0x5215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4215310, [(1, 479)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, -3488), (12, 1861), (18, 2089), (20, 938), (28, 2174), (30, -5819), (42, 1087), (44, 2418), (45, -303), (50, 4034), (52, -1535), (66, -1236), (68, -831), (70, -3162), (75, 831), (78, -1390), (98, -112), (102, 1119), (110, -834), (117, 144), (125, -687), (130, 2366), (153, -144), (165, 687), (175, 303), (195, 479), (242, -672), (255, -831), (286, 288), (325, -831), (338, -144), (425, 831), (429, -144), (561, 144), (663, 144), (867, -144)] := by
  change add (mul [(1, 479)] (minor tbl 0x4215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x3215310, [(1, 303)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, -4094), (12, 3073), (18, 1483), (20, 29), (28, 2174), (30, -7031), (42, 1087), (44, 2418), (50, 4640), (52, -1535), (66, -1236), (68, -831), (70, -1950), (75, 831), (78, -1390), (98, -112), (102, 1119), (110, -834), (117, 144), (125, -687), (130, 2366), (153, -144), (165, 687), (195, 479), (242, -672), (255, -831), (286, 288), (325, -831), (338, -144), (425, 831), (429, -144), (561, 144), (663, 144), (867, -144)] := by
  change add (mul [(1, 303)] (minor tbl 0x3215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4314310, [(1, -264)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, -3566), (12, 3073), (18, 1483), (20, -1027), (28, 2174), (30, -7031), (42, 1087), (44, 1362), (50, 5168), (52, -1535), (66, -1236), (68, -831), (70, -1950), (75, 831), (78, -1390), (98, -112), (102, 1119), (110, -1362), (117, 144), (125, -687), (130, 2366), (153, -144), (165, 687), (195, 479), (242, -144), (255, -831), (286, 288), (325, -831), (338, -144), (425, 831), (429, -144), (561, 144), (663, 144), (867, -144)] := by
  change add (mul [(1, -264)] (minor tbl 0x4314310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x6214310, [(1, -831)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, -2735), (12, 2242), (18, 1483), (20, -2689), (28, 512), (30, -4538), (42, 256), (44, 1362), (50, 5999), (52, 958), (66, -1236), (70, -288), (78, -1390), (98, -112), (102, 288), (110, -1362), (117, 144), (125, -687), (130, -958), (153, -144), (165, 687), (195, 479), (242, -144), (286, 288), (338, -144), (429, -144), (561, 144), (663, 144), (867, -144)] := by
  change add (mul [(1, -831)] (minor tbl 0x6214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x5214310, [(1, -479)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, -340), (12, 326), (18, 1004), (20, -4605), (28, 512), (30, -2622), (42, 256), (44, 1362), (50, 5520), (66, -1236), (70, -288), (78, -432), (98, -112), (102, 288), (110, -1362), (117, 144), (125, -687), (153, -144), (165, 687), (242, -144), (286, 288), (338, -144), (429, -144), (561, 144), (663, 144), (867, -144)] := by
  change add (mul [(1, -479)] (minor tbl 0x5214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4214310, [(1, 6)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -370), (12, 338), (18, 1004), (20, -4581), (28, 512), (30, -2634), (42, 256), (44, 1374), (50, 5526), (66, -1230), (70, -288), (78, -432), (98, -112), (102, 288), (110, -1374), (117, 144), (125, -687), (153, -144), (165, 687), (242, -144), (286, 288), (338, -144), (429, -144), (561, 144), (663, 144), (867, -144)] := by
  change add (mul [(1, 6)] (minor tbl 0x4214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x3214310, [(1, -687)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 1004), (12, -1036), (18, 1004), (20, -2520), (28, 512), (30, -1260), (42, 256), (50, 1404), (66, 144), (70, -288), (78, -432), (98, -112), (102, 288), (117, 144), (153, -144), (242, -144), (286, 288), (338, -144), (429, -144), (561, 144), (663, 144), (867, -144)] := by
  change add (mul [(1, -687)] (minor tbl 0x3214310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x6216210, [(1, -72)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 1004), (12, -892), (18, 1004), (20, -2520), (28, 512), (30, -1260), (42, 256), (50, 1404), (70, -288), (78, -576), (98, -112), (117, 144)] := by
  change add (mul [(1, -72)] (minor tbl 0x6216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, -56)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 1116), (12, -1116), (18, 1116), (20, -2520), (28, 288), (30, -1260), (42, 144), (50, 1404), (70, -288), (78, -576), (117, 144)] := by
  change add (mul [(1, -56)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x4215210, [(1, -144)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 1404), (12, -1692), (18, 1404), (20, -2808), (30, -1404), (50, 1404)] := by
  change add (mul [(1, -144)] (minor tbl 0x4215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 702)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(12, 1116)] := by
  change add (mul [(1, 702)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x655991a140470000, scale := 1116,
    factors := [(0, 0), (0, 0), (1, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 1116) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes654326

#print axioms Core4Spokes654326.all_checked
#print axioms Core4Spokes654326.no_realization

namespace Core4Spokes654336

private abbrev tbl := table 7 7 0x675991a140470000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x5216210 = [(12, 1), (18, -1), (42, 1), (44, 2), (52, -2), (66, 1), (78, 2), (102, -3), (154, -2), (182, 2), (273, -1), (357, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x6216210 = [(12, -2), (66, 2), (78, 2), (102, 4), (153, -2), (242, -2), (286, 4), (338, -2), (429, -2), (561, 2), (663, 2), (867, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x6214310 = [(8, -1), (12, 1), (28, 4), (30, -1), (42, -1), (50, 1), (52, -3), (68, -1), (70, -4), (102, 1), (105, 1), (130, 4), (255, -1), (325, -1), (425, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x6215310 = [(8, -1), (12, 1), (28, 2), (30, -1), (42, 1), (52, -3), (68, 1), (70, 1), (98, -2), (102, -1), (130, 2), (170, -2), (182, 2), (455, -1), (595, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4216310 = [(8, -1), (20, 1), (28, 2), (30, -1), (42, -2), (44, 2), (52, -3), (66, 1), (68, -1), (70, -2), (78, 2), (105, 1), (110, 1), (170, 1), (242, -2), (255, -1), (286, 2), (429, -1), (561, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x5216310 = [(8, -1), (18, 1), (20, 1), (30, -1), (44, 2), (52, -3), (66, -2), (68, 1), (78, 4), (102, -2), (110, 1), (117, -1), (153, 1), (170, -1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x6216310 = [(8, 1), (12, -1), (20, -1), (42, 1), (52, -2), (68, -2), (78, 1), (102, 2), (110, 1), (130, 1), (154, -2), (170, 2), (182, 2), (255, -2), (273, -1), (286, 2), (338, -1), (357, 1), (442, -2), (578, 1), (663, 1), (715, -1), (867, -1), (935, 1), (1105, 1), (1445, -1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x5316310 = [(20, 1), (28, 2), (30, 1), (42, -2), (50, -1), (52, -2), (70, 1), (78, 2), (130, 2), (170, -3), (195, -1), (255, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x6316310 = [(20, -2), (70, 2), (98, -2), (130, 2), (170, 4), (182, 4), (338, -2), (425, -2), (455, -2), (595, 2), (1105, 2), (1445, -2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x6215410 = [(20, -1), (28, 3), (42, 1), (68, -2), (98, -2), (102, -1), (130, -1), (170, 1), (182, 1), (238, 1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x6315410 = [(12, 1), (28, 2), (42, -2), (44, -1), (68, -2), (70, 1), (78, 1), (102, 1), (170, -1), (286, -1), (374, 1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_25 : minor tbl 0x4216410 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, -1), (44, 3), (52, -2), (68, 1), (70, 2), (78, 2), (102, -1), (130, -1), (170, -1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x5216410 = [(8, 1), (12, -1), (20, -1), (44, 3), (52, -2), (68, -1), (78, 3), (102, -2), (130, -1), (170, 1), (286, -2), (338, 2), (507, -1), (663, 1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x6216410 = [(8, -1), (12, -1), (20, 1), (42, 1), (44, 1), (52, 1), (68, 2), (78, 1), (130, -2), (154, -2), (170, -2), (182, 2), (273, -1), (286, 1), (338, -2), (357, 1), (374, 1), (442, 1), (578, -1), (663, 1), (845, 1), (867, -1), (1105, -2), (1445, 1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x4316410 = [(8, 1), (20, -1), (28, 1), (44, -1), (52, -2), (68, 1), (70, -1), (130, 2), (154, 2), (170, -1), (286, -1), (374, -1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x5316410 = [(8, 1), (20, -1), (28, 3), (44, -1), (52, -2), (68, -1), (130, 3), (170, -2), (182, -2), (286, -1), (338, 2), (374, 1), (845, -1), (1105, 1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5416410 = [(28, 3), (52, 1), (68, -3), (182, -2), (338, 1), (442, 1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x6416410 = [(8, -2), (28, 2), (52, 2), (68, 2), (98, -2), (182, 2), (238, 2), (338, -2), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_32 : minor tbl 0x5216510 = [(8, 1), (12, -1), (28, -1), (44, 3), (52, -2), (68, -1), (78, 2), (102, -2), (182, -1), (238, 1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x5316510 = [(8, 1), (12, -1), (20, -1), (28, 3), (52, -2), (68, -1), (78, -1), (102, 1), (130, 2), (170, -2)] := by decide +kernel
private theorem minor_34 : minor tbl 0x6316510 = [(8, -1), (12, 1), (20, -1), (28, 1), (52, 1), (68, 2), (78, -2), (102, -2), (130, 1), (170, 1), (182, 1), (238, -1), (338, -2), (442, 3), (507, 1), (578, -1), (663, -2), (867, 1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x5416510 = [(28, 3), (52, -1), (68, -3), (338, -1), (442, 1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x6516510 = [(8, -2), (52, 2), (68, 4), (338, -2), (442, 4), (578, -2)] := by decide +kernel
private theorem minor_37 : minor tbl 0x6314320 = [(8, 1), (20, -1), (28, 1), (44, -2), (66, -1), (68, 1), (70, -1), (110, 3), (154, -2), (170, -1), (231, 1), (242, 2), (561, -1), (605, -1), (935, 1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x5414320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, 2), (130, -4), (154, -1), (286, 2), (325, 1), (429, -1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x6414320 = [(20, 1), (28, 2), (44, -3), (50, -1), (66, 1), (70, -3), (110, 2), (154, 2), (170, 1), (175, 1), (231, -1), (242, -1), (374, -1), (425, -1), (561, 1)] := by decide +kernel
private theorem minor_40 : minor tbl 0x6514320 = [(12, -1), (18, 1), (28, 3), (42, 2), (44, -2), (63, -1), (66, -1), (70, -3), (78, -1), (98, -1), (102, -1), (110, 2), (130, 1), (153, 1), (182, -2), (238, 1), (245, 1), (273, 1), (286, 2), (595, -1), (663, -1), (715, -1), (1105, 1)] := by decide +kernel
private theorem minor_41 : minor tbl 0x4215320 = [(8, -2), (12, 2), (20, -3), (42, -2), (44, 2), (50, 2), (52, 2), (66, -2), (70, 4), (78, 1), (130, -2), (154, -2), (175, -1), (231, 1)] := by decide +kernel
private theorem minor_42 : minor tbl 0x5215320 = [(8, -2), (12, 4), (18, -2), (28, -3), (42, -4), (63, 1), (70, 4), (98, 2), (245, -1)] := by decide +kernel
private theorem minor_43 : minor tbl 0x5415320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, -4), (117, 1), (130, 2), (154, -1), (182, 2), (455, -1)] := by decide +kernel
private theorem minor_44 : minor tbl 0x6415320 = [(20, 1), (28, 2), (42, -2), (44, -3), (50, -1), (66, 1), (70, 1), (78, -1), (102, 2), (110, 2), (130, 1), (170, -3), (182, -2), (242, -1), (273, 1), (286, 2), (374, 1), (663, -1), (715, -1), (1105, 1)] := by decide +kernel
private theorem minor_45 : minor tbl 0x6515320 = [(12, -1), (18, 1), (28, 3), (42, -2), (44, -2), (66, -1), (70, -1), (98, 1), (102, 3), (110, 2), (170, -2), (238, -1)] := by decide +kernel
private theorem minor_46 : minor tbl 0x3216320 = [(8, -1), (12, 1), (20, 1), (28, 2), (42, 1), (44, 2), (52, -3), (66, -2), (68, -1), (70, -2), (102, 1), (110, 1), (170, 1)] := by decide +kernel
private theorem minor_47 : minor tbl 0x6216320 = [(8, 1), (12, 1), (20, -1), (42, -1), (44, -1), (52, -1), (66, -1), (68, -2), (110, 2), (154, -2), (170, 2), (182, 2), (231, 1), (242, 2), (286, -1), (357, -1), (374, -1), (442, -1), (561, -1), (578, 1), (605, -1), (867, 1), (935, 2), (1445, -1)] := by decide +kernel

private def tail_48 : List WeightedMinor := []
private theorem value_48 : sumTerms tbl tail_48 = [] := rfl
private def tail_47 : List WeightedMinor := (0x6216320, [(1, 92)]) :: tail_48
private theorem value_47 : sumTerms tbl tail_47 = [(8, 92), (12, 92), (20, -92), (42, -92), (44, -92), (52, -92), (66, -92), (68, -184), (110, 184), (154, -184), (170, 184), (182, 184), (231, 92), (242, 184), (286, -92), (357, -92), (374, -92), (442, -92), (561, -92), (578, 92), (605, -92), (867, 92), (935, 184), (1445, -92)] := by
  change add (mul [(1, 92)] (minor tbl 0x6216320)) (sumTerms tbl tail_48) = _
  rw [minor_47, value_48] <;> decide +kernel
private def tail_46 : List WeightedMinor := (0x3216320, [(1, 84)]) :: tail_47
private theorem value_46 : sumTerms tbl tail_46 = [(8, 8), (12, 176), (20, -8), (28, 168), (42, -8), (44, 76), (52, -344), (66, -260), (68, -268), (70, -168), (102, 84), (110, 268), (154, -184), (170, 268), (182, 184), (231, 92), (242, 184), (286, -92), (357, -92), (374, -92), (442, -92), (561, -92), (578, 92), (605, -92), (867, 92), (935, 184), (1445, -92)] := by
  change add (mul [(1, 84)] (minor tbl 0x3216320)) (sumTerms tbl tail_47) = _
  rw [minor_46, value_47] <;> decide +kernel
private def tail_45 : List WeightedMinor := (0x6515320, [(1, -105)]) :: tail_46
private theorem value_45 : sumTerms tbl tail_45 = [(8, 8), (12, 281), (18, -105), (20, -8), (28, -147), (42, 202), (44, 286), (52, -344), (66, -155), (68, -268), (70, -63), (98, -105), (102, -231), (110, 58), (154, -184), (170, 478), (182, 184), (231, 92), (238, 105), (242, 184), (286, -92), (357, -92), (374, -92), (442, -92), (561, -92), (578, 92), (605, -92), (867, 92), (935, 184), (1445, -92)] := by
  change add (mul [(1, -105)] (minor tbl 0x6515320)) (sumTerms tbl tail_46) = _
  rw [minor_45, value_46] <;> decide +kernel
private def tail_44 : List WeightedMinor := (0x6415320, [(1, 173)]) :: tail_45
private theorem value_44 : sumTerms tbl tail_44 = [(8, 8), (12, 281), (18, -105), (20, 165), (28, 199), (42, -144), (44, -233), (50, -173), (52, -344), (66, 18), (68, -268), (70, 110), (78, -173), (98, -105), (102, 115), (110, 404), (130, 173), (154, -184), (170, -41), (182, -162), (231, 92), (238, 105), (242, 11), (273, 173), (286, 254), (357, -92), (374, 81), (442, -92), (561, -92), (578, 92), (605, -92), (663, -173), (715, -173), (867, 92), (935, 184), (1105, 173), (1445, -92)] := by
  change add (mul [(1, 173)] (minor tbl 0x6415320)) (sumTerms tbl tail_45) = _
  rw [minor_44, value_45] <;> decide +kernel
private def tail_43 : List WeightedMinor := (0x5415320, [(1, 81)]) :: tail_44
private theorem value_43 : sumTerms tbl tail_43 = [(8, 8), (12, 443), (18, -267), (20, 327), (28, 37), (30, 81), (42, -144), (44, -395), (50, -335), (52, -344), (66, 180), (68, -268), (70, 272), (78, -497), (98, -105), (102, 115), (110, 404), (117, 81), (130, 335), (154, -265), (170, -41), (231, 92), (238, 105), (242, 11), (273, 173), (286, 254), (357, -92), (374, 81), (442, -92), (455, -81), (561, -92), (578, 92), (605, -92), (663, -173), (715, -173), (867, 92), (935, 184), (1105, 173), (1445, -92)] := by
  change add (mul [(1, 81)] (minor tbl 0x5415320)) (sumTerms tbl tail_44) = _
  rw [minor_43, value_44] <;> decide +kernel
private def tail_42 : List WeightedMinor := (0x5215320, [(1, -81)]) :: tail_43
private theorem value_42 : sumTerms tbl tail_42 = [(8, 170), (12, 119), (18, -105), (20, 327), (28, 280), (30, 81), (42, 180), (44, -395), (50, -335), (52, -344), (63, -81), (66, 180), (68, -268), (70, -52), (78, -497), (98, -267), (102, 115), (110, 404), (117, 81), (130, 335), (154, -265), (170, -41), (231, 92), (238, 105), (242, 11), (245, 81), (273, 173), (286, 254), (357, -92), (374, 81), (442, -92), (455, -81), (561, -92), (578, 92), (605, -92), (663, -173), (715, -173), (867, 92), (935, 184), (1105, 173), (1445, -92)] := by
  change add (mul [(1, -81)] (minor tbl 0x5215320)) (sumTerms tbl tail_43) = _
  rw [minor_42, value_43] <;> decide +kernel
private def tail_41 : List WeightedMinor := (0x4215320, [(1, 29)]) :: tail_42
private theorem value_41 : sumTerms tbl tail_41 = [(8, 112), (12, 177), (18, -105), (20, 240), (28, 280), (30, 81), (42, 122), (44, -337), (50, -277), (52, -286), (63, -81), (66, 122), (68, -268), (70, 64), (78, -468), (98, -267), (102, 115), (110, 404), (117, 81), (130, 277), (154, -323), (170, -41), (175, -29), (231, 121), (238, 105), (242, 11), (245, 81), (273, 173), (286, 254), (357, -92), (374, 81), (442, -92), (455, -81), (561, -92), (578, 92), (605, -92), (663, -173), (715, -173), (867, 92), (935, 184), (1105, 173), (1445, -92)] := by
  change add (mul [(1, 29)] (minor tbl 0x4215320)) (sumTerms tbl tail_42) = _
  rw [minor_41, value_42] <;> decide +kernel
private def tail_40 : List WeightedMinor := (0x6514320, [(1, -81)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(8, 112), (12, 258), (18, -186), (20, 240), (28, 37), (30, 81), (42, -40), (44, -175), (50, -277), (52, -286), (66, 203), (68, -268), (70, 307), (78, -387), (98, -186), (102, 196), (110, 242), (117, 81), (130, 196), (153, -81), (154, -323), (170, -41), (175, -29), (182, 162), (231, 121), (238, 24), (242, 11), (273, 92), (286, 92), (357, -92), (374, 81), (442, -92), (455, -81), (561, -92), (578, 92), (595, 81), (605, -92), (663, -92), (715, -92), (867, 92), (935, 184), (1105, 92), (1445, -92)] := by
  change add (mul [(1, -81)] (minor tbl 0x6514320)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x6414320, [(1, 29)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(8, 112), (12, 258), (18, -186), (20, 269), (28, 95), (30, 81), (42, -40), (44, -262), (50, -306), (52, -286), (66, 232), (68, -268), (70, 220), (78, -387), (98, -186), (102, 196), (110, 300), (117, 81), (130, 196), (153, -81), (154, -265), (170, -12), (182, 162), (231, 92), (238, 24), (242, -18), (273, 92), (286, 92), (357, -92), (374, 52), (425, -29), (442, -92), (455, -81), (561, -63), (578, 92), (595, 81), (605, -92), (663, -92), (715, -92), (867, 92), (935, 184), (1105, 92), (1445, -92)] := by
  change add (mul [(1, 29)] (minor tbl 0x6414320)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x5414320, [(1, 29)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, 112), (12, 316), (18, -244), (20, 327), (28, 37), (30, 110), (42, -40), (44, -320), (50, -364), (52, -286), (66, 290), (68, -268), (70, 278), (78, -329), (98, -186), (102, 196), (110, 300), (117, 81), (130, 80), (153, -81), (154, -294), (170, -12), (182, 162), (231, 92), (238, 24), (242, -18), (273, 92), (286, 150), (325, 29), (357, -92), (374, 52), (425, -29), (429, -29), (442, -92), (455, -81), (561, -63), (578, 92), (595, 81), (605, -92), (663, -92), (715, -92), (867, 92), (935, 184), (1105, 92), (1445, -92)] := by
  change add (mul [(1, 29)] (minor tbl 0x5414320)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x6314320, [(1, -92)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, 20), (12, 316), (18, -244), (20, 419), (28, -55), (30, 110), (42, -40), (44, -136), (50, -364), (52, -286), (66, 382), (68, -360), (70, 370), (78, -329), (98, -186), (102, 196), (110, 24), (117, 81), (130, 80), (153, -81), (154, -110), (170, 80), (182, 162), (238, 24), (242, -202), (273, 92), (286, 150), (325, 29), (357, -92), (374, 52), (425, -29), (429, -29), (442, -92), (455, -81), (561, 29), (578, 92), (595, 81), (663, -92), (715, -92), (867, 92), (935, 92), (1105, 92), (1445, -92)] := by
  change add (mul [(1, -92)] (minor tbl 0x6314320)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x6516510, [(1, -40)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, 100), (12, 316), (18, -244), (20, 419), (28, -55), (30, 110), (42, -40), (44, -136), (50, -364), (52, -366), (66, 382), (68, -520), (70, 370), (78, -329), (98, -186), (102, 196), (110, 24), (117, 81), (130, 80), (153, -81), (154, -110), (170, 80), (182, 162), (238, 24), (242, -202), (273, 92), (286, 150), (325, 29), (338, 80), (357, -92), (374, 52), (425, -29), (429, -29), (442, -252), (455, -81), (561, 29), (578, 172), (595, 81), (663, -92), (715, -92), (867, 92), (935, 92), (1105, 92), (1445, -92)] := by
  change add (mul [(1, -40)] (minor tbl 0x6516510)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x5416510, [(1, -109)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, 100), (12, 316), (18, -244), (20, 419), (28, -382), (30, 110), (42, -40), (44, -136), (50, -364), (52, -257), (66, 382), (68, -193), (70, 370), (78, -329), (98, -186), (102, 196), (110, 24), (117, 81), (130, 80), (153, -81), (154, -110), (170, 80), (182, 162), (238, 24), (242, -202), (273, 92), (286, 150), (325, 29), (338, 189), (357, -92), (374, 52), (425, -29), (429, -29), (442, -361), (455, -81), (561, 29), (578, 172), (595, 81), (663, -92), (715, -92), (867, 92), (935, 92), (1105, 92), (1445, -92)] := by
  change add (mul [(1, -109)] (minor tbl 0x5416510)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x6316510, [(1, -40)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 140), (12, 276), (18, -244), (20, 459), (28, -422), (30, 110), (42, -40), (44, -136), (50, -364), (52, -297), (66, 382), (68, -273), (70, 370), (78, -249), (98, -186), (102, 276), (110, 24), (117, 81), (130, 40), (153, -81), (154, -110), (170, 40), (182, 122), (238, 64), (242, -202), (273, 92), (286, 150), (325, 29), (338, 269), (357, -92), (374, 52), (425, -29), (429, -29), (442, -481), (455, -81), (507, -40), (561, 29), (578, 212), (595, 81), (663, -12), (715, -92), (867, 52), (935, 92), (1105, 92), (1445, -92)] := by
  change add (mul [(1, -40)] (minor tbl 0x6316510)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x5316510, [(1, 32)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 172), (12, 244), (18, -244), (20, 427), (28, -326), (30, 110), (42, -40), (44, -136), (50, -364), (52, -361), (66, 382), (68, -305), (70, 370), (78, -281), (98, -186), (102, 308), (110, 24), (117, 81), (130, 104), (153, -81), (154, -110), (170, -24), (182, 122), (238, 64), (242, -202), (273, 92), (286, 150), (325, 29), (338, 269), (357, -92), (374, 52), (425, -29), (429, -29), (442, -481), (455, -81), (507, -40), (561, 29), (578, 212), (595, 81), (663, -12), (715, -92), (867, 52), (935, 92), (1105, 92), (1445, -92)] := by
  change add (mul [(1, 32)] (minor tbl 0x5316510)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x5216510, [(1, -88)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 84), (12, 332), (18, -244), (20, 427), (28, -238), (30, 110), (42, -40), (44, -400), (50, -364), (52, -185), (66, 382), (68, -217), (70, 370), (78, -457), (98, -186), (102, 484), (110, 24), (117, 81), (130, 104), (153, -81), (154, -110), (170, -24), (182, 210), (238, -24), (242, -202), (273, 92), (286, 150), (325, 29), (338, 269), (357, -92), (374, 52), (425, -29), (429, -29), (442, -481), (455, -81), (507, -40), (561, 29), (578, 212), (595, 81), (663, -12), (715, -92), (867, 52), (935, 92), (1105, 92), (1445, -92)] := by
  change add (mul [(1, -88)] (minor tbl 0x5216510)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x6416410, [(1, 24)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, 36), (12, 332), (18, -244), (20, 427), (28, -190), (30, 110), (42, -40), (44, -400), (50, -364), (52, -137), (66, 382), (68, -169), (70, 370), (78, -457), (98, -234), (102, 484), (110, 24), (117, 81), (130, 104), (153, -81), (154, -110), (170, -24), (182, 258), (238, 24), (242, -202), (273, 92), (286, 150), (325, 29), (338, 221), (357, -92), (374, 52), (425, -29), (429, -29), (442, -433), (455, -81), (507, -40), (561, 29), (578, 164), (595, 81), (663, -12), (715, -92), (867, 52), (935, 92), (1105, 92), (1445, -92)] := by
  change add (mul [(1, 24)] (minor tbl 0x6416410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5416410, [(1, 177)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 36), (12, 332), (18, -244), (20, 427), (28, 341), (30, 110), (42, -40), (44, -400), (50, -364), (52, 40), (66, 382), (68, -700), (70, 370), (78, -457), (98, -234), (102, 484), (110, 24), (117, 81), (130, 104), (153, -81), (154, -110), (170, -24), (182, -96), (238, 24), (242, -202), (273, 92), (286, 150), (325, 29), (338, 398), (357, -92), (374, 52), (425, -29), (429, -29), (442, -256), (455, -81), (507, -40), (561, 29), (578, 164), (595, 81), (663, -12), (715, -92), (867, 52), (935, 92), (1105, 92), (1445, -92)] := by
  change add (mul [(1, 177)] (minor tbl 0x5416410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x5316410, [(1, 72)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 108), (12, 332), (18, -244), (20, 355), (28, 557), (30, 110), (42, -40), (44, -472), (50, -364), (52, -104), (66, 382), (68, -772), (70, 370), (78, -457), (98, -234), (102, 484), (110, 24), (117, 81), (130, 320), (153, -81), (154, -110), (170, -168), (182, -240), (238, 24), (242, -202), (273, 92), (286, 78), (325, 29), (338, 542), (357, -92), (374, 124), (425, -29), (429, -29), (442, -256), (455, -81), (507, -40), (561, 29), (578, 164), (595, 81), (663, -12), (715, -92), (845, -72), (867, 52), (935, 92), (1105, 164), (1445, -92)] := by
  change add (mul [(1, 72)] (minor tbl 0x5316410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x4316410, [(1, 140)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 248), (12, 332), (18, -244), (20, 215), (28, 697), (30, 110), (42, -40), (44, -612), (50, -364), (52, -384), (66, 382), (68, -632), (70, 230), (78, -457), (98, -234), (102, 484), (110, 24), (117, 81), (130, 600), (153, -81), (154, 170), (170, -308), (182, -240), (238, 24), (242, -202), (273, 92), (286, -62), (325, 29), (338, 542), (357, -92), (374, -16), (425, -29), (429, -29), (442, -256), (455, -81), (507, -40), (561, 29), (578, 164), (595, 81), (663, -12), (715, -92), (845, -72), (867, 52), (935, 92), (1105, 164), (1445, -92)] := by
  change add (mul [(1, 140)] (minor tbl 0x4316410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x6216410, [(1, 72)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 176), (12, 260), (18, -244), (20, 287), (28, 697), (30, 110), (42, 32), (44, -540), (50, -364), (52, -312), (66, 382), (68, -488), (70, 230), (78, -385), (98, -234), (102, 484), (110, 24), (117, 81), (130, 456), (153, -81), (154, 26), (170, -452), (182, -96), (238, 24), (242, -202), (273, 20), (286, 10), (325, 29), (338, 398), (357, -20), (374, 56), (425, -29), (429, -29), (442, -184), (455, -81), (507, -40), (561, 29), (578, 92), (595, 81), (663, 60), (715, -92), (867, -20), (935, 92), (1105, 20), (1445, -20)] := by
  change add (mul [(1, 72)] (minor tbl 0x6216410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x5216410, [(1, -40)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 136), (12, 300), (18, -244), (20, 327), (28, 697), (30, 110), (42, 32), (44, -660), (50, -364), (52, -232), (66, 382), (68, -448), (70, 230), (78, -505), (98, -234), (102, 564), (110, 24), (117, 81), (130, 496), (153, -81), (154, 26), (170, -492), (182, -96), (238, 24), (242, -202), (273, 20), (286, 90), (325, 29), (338, 318), (357, -20), (374, 56), (425, -29), (429, -29), (442, -184), (455, -81), (561, 29), (578, 92), (595, 81), (663, 20), (715, -92), (867, -20), (935, 92), (1105, 20), (1445, -20)] := by
  change add (mul [(1, -40)] (minor tbl 0x5216410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x4216410, [(1, 104)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 240), (12, 196), (18, -244), (20, 223), (28, 489), (30, 110), (42, -72), (44, -348), (50, -364), (52, -440), (66, 382), (68, -344), (70, 438), (78, -297), (98, -234), (102, 460), (110, 24), (117, 81), (130, 392), (153, -81), (154, 26), (170, -596), (182, -96), (238, 24), (242, -202), (273, 20), (286, 90), (325, 29), (338, 318), (357, -20), (374, 56), (425, -29), (429, -29), (442, -184), (455, -81), (561, 29), (578, 92), (595, 81), (663, 20), (715, -92), (867, -20), (935, 92), (1105, 20), (1445, -20)] := by
  change add (mul [(1, 104)] (minor tbl 0x4216410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5415410, [(1, 133)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 240), (12, 196), (18, -244), (20, 223), (28, 489), (30, 110), (42, -72), (44, -348), (50, -364), (52, 358), (66, 382), (68, -344), (70, 438), (78, -297), (98, -234), (102, 460), (110, 24), (117, 81), (130, 392), (153, -81), (154, 26), (170, -596), (182, -96), (238, 24), (242, -202), (273, 20), (286, 90), (325, 29), (338, 52), (357, -20), (374, 56), (425, -29), (429, -29), (442, -184), (455, -81), (561, 29), (578, 92), (595, 81), (663, 20), (715, -92), (867, -20), (935, 92), (1105, 20), (1445, -20)] := by
  change add (mul [(1, 133)] (minor tbl 0x5415410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x6315410, [(1, -56)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 240), (12, 140), (18, -244), (20, 223), (28, 377), (30, 110), (42, 40), (44, -292), (50, -364), (52, 358), (66, 382), (68, -232), (70, 382), (78, -353), (98, -234), (102, 404), (110, 24), (117, 81), (130, 392), (153, -81), (154, 26), (170, -540), (182, -96), (238, 24), (242, -202), (273, 20), (286, 146), (325, 29), (338, 52), (357, -20), (425, -29), (429, -29), (442, -184), (455, -81), (561, 29), (578, 92), (595, 81), (663, 20), (715, -92), (867, -20), (935, 92), (1105, 20), (1445, -20)] := by
  change add (mul [(1, -56)] (minor tbl 0x6315410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5315410, [(1, -46)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 240), (12, 2), (18, -244), (20, 223), (28, 377), (30, 110), (42, 40), (44, -154), (50, -364), (52, 266), (66, 382), (68, -232), (70, 382), (78, -261), (98, -234), (102, 404), (110, 24), (117, 81), (130, 346), (153, -81), (154, 26), (170, -540), (182, -96), (238, 24), (242, -202), (273, 20), (286, 146), (325, 29), (338, 52), (357, -20), (425, -29), (429, -29), (442, -184), (455, -81), (561, 29), (578, 92), (595, 81), (663, 20), (715, -92), (867, -20), (935, 92), (1105, 20), (1445, -20)] := by
  change add (mul [(1, -46)] (minor tbl 0x5315410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x4315410, [(1, 48)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 240), (12, 146), (18, -244), (20, 223), (28, 377), (30, 110), (42, 40), (44, -298), (50, -364), (52, 170), (66, 382), (68, -232), (70, 382), (78, -261), (98, -234), (102, 404), (110, 24), (117, 81), (130, 298), (153, -81), (154, 26), (170, -540), (182, -96), (238, 24), (242, -202), (273, 20), (286, 242), (325, 29), (338, 52), (357, -20), (425, -29), (429, -29), (442, -184), (455, -81), (561, 29), (578, 92), (595, 81), (663, 20), (715, -92), (867, -20), (935, 92), (1105, 20), (1445, -20)] := by
  change add (mul [(1, 48)] (minor tbl 0x4315410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x6215410, [(1, -24)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 240), (12, 146), (18, -244), (20, 247), (28, 305), (30, 110), (42, 16), (44, -298), (50, -364), (52, 170), (66, 382), (68, -184), (70, 382), (78, -261), (98, -186), (102, 428), (110, 24), (117, 81), (130, 322), (153, -81), (154, 26), (170, -564), (182, -120), (242, -202), (273, 20), (286, 242), (325, 29), (338, 52), (357, -20), (425, -29), (429, -29), (442, -184), (455, -81), (561, 29), (578, 92), (595, 81), (663, 20), (715, -92), (867, -20), (935, 92), (1105, 20), (1445, -20)] := by
  change add (mul [(1, -24)] (minor tbl 0x6215410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x5215410, [(1, -121)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 240), (12, 146), (18, -244), (20, 610), (28, -58), (30, 110), (42, 16), (44, -298), (50, -364), (52, -72), (66, 382), (68, -184), (70, 382), (78, -382), (98, -186), (102, 428), (110, 24), (117, 81), (130, 322), (153, -81), (154, 26), (170, -564), (182, 122), (242, -202), (273, 20), (286, 242), (325, 29), (338, 52), (357, -20), (425, -29), (429, -29), (442, -184), (455, -81), (561, 29), (578, 92), (595, 81), (663, 20), (715, -92), (867, -20), (935, 92), (1105, 20), (1445, -20)] := by
  change add (mul [(1, -121)] (minor tbl 0x5215410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x4215410, [(1, -56)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 240), (12, 146), (18, -244), (20, 778), (28, -226), (30, 110), (42, 16), (44, -298), (50, -364), (52, 40), (66, 382), (68, -184), (70, 382), (78, -326), (98, -186), (102, 428), (110, 24), (117, 81), (130, 210), (153, -81), (154, 26), (170, -564), (182, 122), (242, -202), (273, 20), (286, 242), (325, 29), (338, 52), (357, -20), (425, -29), (429, -29), (442, -184), (455, -81), (561, 29), (578, 92), (595, 81), (663, 20), (715, -92), (867, -20), (935, 92), (1105, 20), (1445, -20)] := by
  change add (mul [(1, -56)] (minor tbl 0x4215410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x6316310, [(1, 36)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 240), (12, 146), (18, -244), (20, 706), (28, -226), (30, 110), (42, 16), (44, -298), (50, -364), (52, 40), (66, 382), (68, -184), (70, 454), (78, -326), (98, -258), (102, 428), (110, 24), (117, 81), (130, 282), (153, -81), (154, 26), (170, -420), (182, 266), (242, -202), (273, 20), (286, 242), (325, 29), (338, -20), (357, -20), (425, -101), (429, -29), (442, -184), (455, -153), (561, 29), (578, 92), (595, 153), (663, 20), (715, -92), (867, -20), (935, 92), (1105, 92), (1445, -92)] := by
  change add (mul [(1, 36)] (minor tbl 0x6316310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x5316310, [(1, -184)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 240), (12, 146), (18, -244), (20, 522), (28, -594), (30, -74), (42, 384), (44, -298), (50, -180), (52, 408), (66, 382), (68, -184), (70, 270), (78, -694), (98, -258), (102, 428), (110, 24), (117, 81), (130, -86), (153, -81), (154, 26), (170, 132), (182, 266), (195, 184), (242, -202), (255, -184), (273, 20), (286, 242), (325, 29), (338, -20), (357, -20), (425, -101), (429, -29), (442, -184), (455, -153), (561, 29), (578, 92), (595, 153), (663, 20), (715, -92), (867, -20), (935, 92), (1105, 92), (1445, -92)] := by
  change add (mul [(1, -184)] (minor tbl 0x5316310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x6216310, [(1, -92)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 148), (12, 238), (18, -244), (20, 614), (28, -594), (30, -74), (42, 292), (44, -298), (50, -180), (52, 592), (66, 382), (70, 270), (78, -786), (98, -258), (102, 244), (110, -68), (117, 81), (130, -178), (153, -81), (154, 210), (170, -52), (182, 82), (195, 184), (242, -202), (273, 112), (286, 58), (325, 29), (338, 72), (357, -112), (425, -101), (429, -29), (455, -153), (561, 29), (595, 153), (663, -72), (867, 72)] := by
  change add (mul [(1, -92)] (minor tbl 0x6216310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x5216310, [(1, 153)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -5), (12, 238), (18, -91), (20, 767), (28, -594), (30, -227), (42, 292), (44, 8), (50, -180), (52, 133), (66, 76), (68, 153), (70, 270), (78, -174), (98, -258), (102, -62), (110, 85), (117, -72), (130, -178), (153, 72), (154, 210), (170, -205), (182, 82), (195, 184), (242, -202), (273, 112), (286, 58), (325, 29), (338, 72), (357, -112), (425, -101), (429, -29), (455, -153), (561, 29), (595, 153), (663, -72), (867, 72)] := by
  change add (mul [(1, 153)] (minor tbl 0x5216310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4216310, [(1, -101)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 96), (12, 238), (18, -91), (20, 666), (28, -796), (30, -126), (42, 494), (44, -194), (50, -180), (52, 436), (66, -25), (68, 254), (70, 472), (78, -376), (98, -258), (102, -62), (105, -101), (110, -16), (117, -72), (130, -178), (153, 72), (154, 210), (170, -306), (182, 82), (195, 184), (255, 101), (273, 112), (286, -144), (325, 29), (338, 72), (357, -112), (425, -101), (429, 72), (455, -153), (561, -72), (595, 153), (663, -72), (867, 72)] := by
  change add (mul [(1, -101)] (minor tbl 0x4216310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4315310, [(1, 72)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, -48), (12, 382), (18, -91), (20, 954), (28, -796), (30, -54), (42, 494), (44, -50), (50, -324), (52, 436), (66, -169), (68, 254), (70, 472), (78, -376), (98, -258), (102, -62), (105, -101), (110, 56), (117, -72), (130, -466), (153, 72), (154, 210), (170, -306), (182, 82), (195, 184), (255, 101), (273, 112), (286, -144), (325, 101), (338, 72), (357, -112), (425, -101), (429, 72), (455, -153), (561, -72), (595, 153), (663, -72), (867, 72)] := by
  change add (mul [(1, 72)] (minor tbl 0x4315310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x6215310, [(1, -153)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 105), (12, 229), (18, -91), (20, 954), (28, -1102), (30, 99), (42, 341), (44, -50), (50, -324), (52, 895), (66, -169), (68, 101), (70, 319), (78, -376), (98, 48), (102, 91), (105, -101), (110, 56), (117, -72), (130, -772), (153, 72), (154, 210), (182, -224), (195, 184), (255, 101), (273, 112), (286, -144), (325, 101), (338, 72), (357, -112), (425, -101), (429, 72), (561, -72), (663, -72), (867, 72)] := by
  change add (mul [(1, -153)] (minor tbl 0x6215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x5215310, [(1, 236)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, -1075), (12, 1173), (18, 145), (20, 1426), (28, -630), (30, -373), (42, -131), (44, -50), (50, -324), (52, 895), (66, -169), (68, 101), (70, 555), (78, -376), (98, 48), (102, 91), (105, -101), (110, 56), (117, -72), (130, -772), (153, 72), (154, 210), (182, -224), (195, 184), (255, 101), (273, 112), (286, -144), (325, 101), (338, 72), (357, -112), (425, -101), (429, 72), (561, -72), (663, -72), (867, 72)] := by
  change add (mul [(1, 236)] (minor tbl 0x5215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4215310, [(1, -7)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, -1040), (12, 1159), (18, 145), (20, 1412), (28, -644), (30, -359), (42, -131), (44, -64), (50, -324), (52, 881), (66, -176), (68, 101), (70, 548), (78, -362), (98, 48), (102, 91), (105, -101), (110, 56), (117, -72), (130, -758), (153, 72), (154, 224), (182, -224), (195, 177), (255, 101), (273, 112), (286, -144), (325, 101), (338, 72), (357, -112), (425, -101), (429, 72), (561, -72), (663, -72), (867, 72)] := by
  change add (mul [(1, -7)] (minor tbl 0x4215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4314310, [(1, -36)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, -968), (12, 1159), (18, 145), (20, 1268), (28, -644), (30, -359), (42, -131), (44, -208), (50, -252), (52, 881), (66, -176), (68, 101), (70, 548), (78, -362), (98, 48), (102, 91), (105, -101), (110, -16), (117, -72), (130, -758), (153, 72), (154, 224), (182, -224), (195, 177), (242, 72), (255, 101), (273, 112), (286, -144), (325, 101), (338, 72), (357, -112), (425, -101), (429, 72), (561, -72), (663, -72), (867, 72)] := by
  change add (mul [(1, -36)] (minor tbl 0x4314310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x6214310, [(1, 101)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, -1069), (12, 1260), (18, 145), (20, 1268), (28, -240), (30, -460), (42, -232), (44, -208), (50, -151), (52, 578), (66, -176), (70, 144), (78, -362), (98, 48), (102, 192), (110, -16), (117, -72), (130, -354), (153, 72), (154, 224), (182, -224), (195, 177), (242, 72), (273, 112), (286, -144), (338, 72), (357, -112), (429, 72), (561, -72), (663, -72), (867, 72)] := by
  change add (mul [(1, 101)] (minor tbl 0x6214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x5214310, [(1, -177)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, -184), (12, 552), (18, -32), (20, 560), (28, -240), (30, 248), (42, -232), (44, -208), (50, -328), (52, 224), (66, -176), (70, 144), (78, -8), (98, 48), (102, 192), (110, -16), (117, -72), (153, 72), (154, 224), (182, -224), (242, 72), (273, 112), (286, -144), (338, 72), (357, -112), (429, 72), (561, -72), (663, -72), (867, 72)] := by
  change add (mul [(1, -177)] (minor tbl 0x5214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4214310, [(1, -8)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -144), (12, 536), (18, -32), (20, 528), (28, -240), (30, 264), (42, -232), (44, -224), (50, -336), (52, 224), (66, -184), (70, 144), (78, -8), (98, 48), (102, 192), (117, -72), (153, 72), (154, 224), (182, -224), (242, 72), (273, 112), (286, -144), (338, 72), (357, -112), (429, 72), (561, -72), (663, -72), (867, 72)] := by
  change add (mul [(1, -8)] (minor tbl 0x4214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x6216210, [(1, 36)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -144), (12, 464), (18, -32), (20, 528), (28, -240), (30, 264), (42, -232), (44, -224), (50, -336), (52, 224), (66, -112), (70, 144), (78, 64), (98, 48), (102, 336), (117, -72), (154, 224), (182, -224), (273, 112), (357, -112)] := by
  change add (mul [(1, 36)] (minor tbl 0x6216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x5216210, [(1, 112)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, -144), (12, 576), (18, -144), (20, 528), (28, -240), (30, 264), (42, -120), (50, -336), (70, 144), (78, 288), (98, 48), (117, -72)] := by
  change add (mul [(1, 112)] (minor tbl 0x5216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, 24)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -192), (12, 672), (18, -192), (20, 528), (28, -144), (30, 264), (42, -72), (50, -336), (70, 144), (78, 288), (117, -72)] := by
  change add (mul [(1, 24)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x4215210, [(1, 72)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, -336), (12, 960), (18, -336), (20, 672), (30, 336), (50, -336)] := by
  change add (mul [(1, 72)] (minor tbl 0x4215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -168)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(12, 288)] := by
  change add (mul [(1, -168)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x675991a140470000, scale := 288,
    factors := [(0, 0), (0, 0), (1, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 288) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes654336

#print axioms Core4Spokes654336.all_checked
#print axioms Core4Spokes654336.no_realization

end Erdos132.CoreFourSingleGram
