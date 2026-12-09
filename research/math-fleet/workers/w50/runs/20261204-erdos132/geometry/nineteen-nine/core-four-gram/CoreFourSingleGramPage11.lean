import ReflectedGramSoundness
import PatternRestriction

namespace Erdos132.CoreFourSingleGram

open Erdos132.ReflectedSparse Erdos132.ReflectedPattern
open Erdos132.PatternRestriction

set_option maxHeartbeats 0
set_option maxRecDepth 150000

namespace Core4Spokes516634

private abbrev tbl := table 7 7 0x477199a040468000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(8, 2), (12, 3), (18, -2), (20, -4), (30, 4), (50, 2), (66, -4), (75, -1), (99, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x3215210 = [(8, 2), (12, 3), (18, -6), (20, -2), (27, 1), (28, -2), (30, 2), (42, 2), (70, 2), (105, -1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x3216210 = [(12, 3), (30, -1), (68, -2), (78, 1), (102, -2), (117, -1), (153, 1), (170, 2), (195, 1), (255, -1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x6216210 = [(12, -2), (78, 4), (102, 6), (153, -2), (507, -2), (578, -2), (663, 2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_8 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x6214310 = [(8, -1), (12, -2), (28, 2), (30, 3), (42, -2), (50, 1), (52, -1), (68, 2), (70, -2), (75, -1), (78, 1), (102, 1), (105, 1), (170, -2), (195, -1), (325, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_11 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x6215310 = [(8, -1), (12, -2), (30, 1), (42, 2), (44, 2), (52, -1), (66, -2), (68, 2), (70, 1), (78, 1), (102, 1), (105, -1), (110, -2), (165, 1), (195, -1), (238, -2), (455, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x4216310 = [(8, -1), (12, -3), (18, 2), (20, 1), (28, 2), (30, -1), (42, -2), (52, -1), (66, 3), (68, 2), (70, -2), (99, -1), (105, 1), (130, 1), (170, 1), (195, -1), (374, -2), (429, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x5216310 = [(8, -1), (12, -3), (18, 5), (20, 1), (27, -1), (30, -1), (44, 2), (52, -1), (66, -2), (68, 2), (102, -2), (110, -2), (117, 1), (130, 1), (165, 1), (170, 1), (195, -1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x6216310 = [(8, 1), (12, -3), (20, -1), (30, 1), (52, -2), (102, 5), (117, 1), (130, 2), (153, -1), (170, 1), (195, -1), (255, -1), (338, 1), (507, -1), (578, -2), (663, 1), (845, -1), (1105, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x6316310 = [(18, -2), (20, -2), (30, 2), (102, 4), (130, 4), (170, 2), (195, 2), (255, -2), (325, -2), (578, -2), (845, -2), (1105, 2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x6215410 = [(20, -1), (28, 3), (30, -1), (42, 2), (44, -2), (66, -1), (98, -2), (110, 2), (130, -1), (182, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x6315410 = [(12, 1), (18, 1), (28, 2), (42, -2), (44, -3), (66, -1), (70, 1), (78, 1), (110, -1), (242, 2), (286, -1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_25 : minor tbl 0x4216410 = [(8, 1), (12, -3), (18, 2), (20, -1), (28, -2), (30, -1), (42, -1), (52, 1), (68, 3), (70, 2), (78, -1), (130, -1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x4316410 = [(8, 1), (12, -2), (20, -1), (28, -2), (30, 2), (44, -1), (52, 1), (66, -1), (68, 3), (70, -1), (130, -1), (154, 2), (286, -1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x5416410 = [(28, 3), (44, -3), (52, 1), (78, 1), (182, -2), (338, 1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x6416410 = [(8, -2), (12, 2), (18, -2), (28, 2), (42, 2), (52, 2), (78, 2), (98, -2), (182, 2), (338, -2)] := by decide +kernel
private theorem minor_29 : minor tbl 0x5216510 = [(8, 1), (12, -3), (18, 2), (28, -1), (42, -1), (44, -2), (52, 1), (66, -1), (68, 3), (78, -1), (154, 2), (182, -1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5316510 = [(8, 1), (12, -3), (18, -1), (20, -1), (30, 2), (44, -2), (52, 1), (66, 2), (68, 3), (78, -1), (110, -1), (130, -1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x5416510 = [(28, 3), (44, -3), (52, -1), (78, -1), (286, 2), (338, -1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x5414320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, 2), (130, -4), (154, -1), (286, 2), (325, 1), (429, -1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x6414320 = [(20, 1), (42, 2), (44, -1), (50, -1), (66, 1), (70, -4), (102, -2), (130, 1), (154, 2), (170, 3), (175, 1), (231, -1), (286, -1), (325, -1), (374, -1), (429, 1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x6514320 = [(12, -1), (18, 1), (28, 1), (42, 4), (63, -1), (70, -3), (78, -2), (98, -2), (102, -3), (117, 1), (130, 1), (170, 2), (182, 1), (238, 1), (245, 1), (455, -1), (507, -1), (663, 1), (845, 1), (1105, -1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x4215320 = [(8, -2), (12, 2), (20, -3), (42, -2), (44, 2), (50, 2), (52, 2), (66, -2), (70, 4), (78, 1), (130, -2), (154, -2), (175, -1), (231, 1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x5215320 = [(8, -2), (12, 4), (18, -2), (28, -3), (42, -4), (63, 1), (70, 4), (98, 2), (245, -1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x5415320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, -4), (117, 1), (130, 2), (154, -1), (182, 2), (455, -1)] := by decide +kernel

private def tail_38 : List WeightedMinor := []
private theorem value_38 : sumTerms tbl tail_38 = [] := rfl
private def tail_37 : List WeightedMinor := (0x5415320, [(1, -27)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(12, -54), (18, 54), (20, -54), (28, 54), (30, -27), (44, 54), (50, 54), (66, -54), (70, -54), (78, 108), (117, -27), (130, -54), (154, 27), (182, -54), (455, 27)] := by
  change add (mul [(1, -27)] (minor tbl 0x5415320)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x5215320, [(1, 54)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, -108), (12, 162), (18, -54), (20, -54), (28, -108), (30, -27), (42, -216), (44, 54), (50, 54), (63, 54), (66, -54), (70, 162), (78, 108), (98, 108), (117, -27), (130, -54), (154, 27), (182, -54), (245, -54), (455, 27)] := by
  change add (mul [(1, 54)] (minor tbl 0x5215320)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x4215320, [(1, -18)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, -72), (12, 126), (18, -54), (28, -108), (30, -27), (42, -180), (44, 18), (50, 18), (52, -36), (63, 54), (66, -18), (70, 90), (78, 90), (98, 108), (117, -27), (130, -18), (154, 63), (175, 18), (182, -54), (231, -18), (245, -54), (455, 27)] := by
  change add (mul [(1, -18)] (minor tbl 0x4215320)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x6514320, [(1, 54)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, -72), (12, 72), (28, -54), (30, -27), (42, 36), (44, 18), (50, 18), (52, -36), (66, -18), (70, -72), (78, -18), (102, -162), (117, 27), (130, 36), (154, 63), (170, 108), (175, 18), (231, -18), (238, 54), (455, -27), (507, -54), (663, 54), (845, 54), (1105, -54)] := by
  change add (mul [(1, 54)] (minor tbl 0x6514320)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x6414320, [(1, -18)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, -72), (12, 72), (20, -18), (28, -54), (30, -27), (44, 36), (50, 36), (52, -36), (66, -36), (78, -18), (102, -126), (117, 27), (130, 18), (154, 27), (170, 54), (238, 54), (286, 18), (325, 18), (374, 18), (429, -18), (455, -27), (507, -54), (663, 54), (845, 54), (1105, -54)] := by
  change add (mul [(1, -18)] (minor tbl 0x6414320)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x5414320, [(1, -9)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, -72), (12, 54), (18, 18), (20, -36), (28, -36), (30, -36), (44, 54), (50, 54), (52, -36), (66, -54), (70, -18), (78, -36), (102, -126), (117, 27), (130, 54), (154, 36), (170, 54), (238, 54), (325, 9), (374, 18), (429, -9), (455, -27), (507, -54), (663, 54), (845, 54), (1105, -54)] := by
  change add (mul [(1, -9)] (minor tbl 0x5414320)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x5416510, [(1, -51)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -72), (12, 54), (18, 18), (20, -36), (28, -189), (30, -36), (44, 207), (50, 54), (52, 15), (66, -54), (70, -18), (78, 15), (102, -126), (117, 27), (130, 54), (154, 36), (170, 54), (238, 54), (286, -102), (325, 9), (338, 51), (374, 18), (429, -9), (455, -27), (507, -54), (663, 54), (845, 54), (1105, -54)] := by
  change add (mul [(1, -51)] (minor tbl 0x5416510)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5316510, [(1, 129)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 57), (12, -333), (18, -111), (20, -165), (28, -189), (30, 222), (44, -51), (50, 54), (52, 144), (66, 204), (68, 387), (70, -18), (78, -114), (102, -126), (110, -129), (117, 27), (130, -75), (154, 36), (170, 54), (238, 54), (286, -102), (325, 9), (338, 51), (374, 18), (429, -9), (455, -27), (507, -54), (663, 54), (845, 54), (1105, -54)] := by
  change add (mul [(1, 129)] (minor tbl 0x5316510)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x5216510, [(1, -54)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 3), (12, -171), (18, -219), (20, -165), (28, -135), (30, 222), (42, 54), (44, 57), (50, 54), (52, 90), (66, 258), (68, 225), (70, -18), (78, -60), (102, -126), (110, -129), (117, 27), (130, -75), (154, -72), (170, 54), (182, 54), (238, 54), (286, -102), (325, 9), (338, 51), (374, 18), (429, -9), (455, -27), (507, -54), (663, 54), (845, 54), (1105, -54)] := by
  change add (mul [(1, -54)] (minor tbl 0x5216510)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x6416410, [(1, -9)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 21), (12, -189), (18, -201), (20, -165), (28, -153), (30, 222), (42, 36), (44, 57), (50, 54), (52, 72), (66, 258), (68, 225), (70, -18), (78, -78), (98, 18), (102, -126), (110, -129), (117, 27), (130, -75), (154, -72), (170, 54), (182, 36), (238, 54), (286, -102), (325, 9), (338, 69), (374, 18), (429, -9), (455, -27), (507, -54), (663, 54), (845, 54), (1105, -54)] := by
  change add (mul [(1, -9)] (minor tbl 0x6416410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x5416410, [(1, -15)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 21), (12, -189), (18, -201), (20, -165), (28, -198), (30, 222), (42, 36), (44, 102), (50, 54), (52, 57), (66, 258), (68, 225), (70, -18), (78, -93), (98, 18), (102, -126), (110, -129), (117, 27), (130, -75), (154, -72), (170, 54), (182, 66), (238, 54), (286, -102), (325, 9), (338, 54), (374, 18), (429, -9), (455, -27), (507, -54), (663, 54), (845, 54), (1105, -54)] := by
  change add (mul [(1, -15)] (minor tbl 0x5416410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x4316410, [(1, -129)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -108), (12, 69), (18, -201), (20, -36), (28, 60), (30, -36), (42, 36), (44, 231), (50, 54), (52, -72), (66, 387), (68, -162), (70, 111), (78, -93), (98, 18), (102, -126), (110, -129), (117, 27), (130, 54), (154, -330), (170, 54), (182, 66), (238, 54), (286, 27), (325, 9), (338, 54), (374, 18), (429, -9), (455, -27), (507, -54), (663, 54), (845, 54), (1105, -54)] := by
  change add (mul [(1, -129)] (minor tbl 0x4316410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x4216410, [(1, 18)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, -90), (12, 15), (18, -165), (20, -54), (28, 24), (30, -54), (42, 18), (44, 231), (50, 54), (52, -54), (66, 387), (68, -108), (70, 147), (78, -111), (98, 18), (102, -126), (110, -129), (117, 27), (130, 36), (154, -330), (170, 54), (182, 66), (238, 54), (286, 27), (325, 9), (338, 54), (374, 18), (429, -9), (455, -27), (507, -54), (663, 54), (845, 54), (1105, -54)] := by
  change add (mul [(1, 18)] (minor tbl 0x4216410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5415410, [(1, 9)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, -90), (12, 15), (18, -165), (20, -54), (28, 24), (30, -54), (42, 18), (44, 231), (50, 54), (66, 387), (68, -108), (70, 147), (78, -111), (98, 18), (102, -126), (110, -129), (117, 27), (130, 36), (154, -330), (170, 54), (182, 66), (238, 54), (286, 27), (325, 9), (338, 36), (374, 18), (429, -9), (455, -27), (507, -54), (663, 54), (845, 54), (1105, -54)] := by
  change add (mul [(1, 9)] (minor tbl 0x5415410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x6315410, [(1, 27)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, -90), (12, 42), (18, -138), (20, -54), (28, 78), (30, -54), (42, -36), (44, 150), (50, 54), (66, 360), (68, -108), (70, 174), (78, -84), (98, 18), (102, -126), (110, -156), (117, 27), (130, 36), (154, -330), (170, 54), (182, 66), (238, 54), (242, 54), (325, 9), (338, 36), (374, 18), (429, -9), (455, -27), (507, -54), (663, 54), (845, 54), (1105, -54)] := by
  change add (mul [(1, 27)] (minor tbl 0x6315410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5315410, [(1, 32)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, -90), (12, 138), (18, -138), (20, -54), (28, 78), (30, -54), (42, -36), (44, 54), (50, 54), (52, 64), (66, 360), (68, -108), (70, 174), (78, -148), (98, 18), (102, -126), (110, -156), (117, 27), (130, 68), (154, -330), (170, 54), (182, 66), (238, 54), (242, 54), (325, 9), (338, 36), (374, 18), (429, -9), (455, -27), (507, -54), (663, 54), (845, 54), (1105, -54)] := by
  change add (mul [(1, 32)] (minor tbl 0x5315410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x6215410, [(1, 24)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, -90), (12, 138), (18, -138), (20, -78), (28, 150), (30, -78), (42, 12), (44, 6), (50, 54), (52, 64), (66, 336), (68, -108), (70, 174), (78, -148), (98, -30), (102, -126), (110, -108), (117, 27), (130, 44), (154, -330), (170, 54), (182, 90), (238, 54), (242, 54), (325, 9), (338, 36), (374, 18), (429, -9), (455, -27), (507, -54), (663, 54), (845, 54), (1105, -54)] := by
  change add (mul [(1, 24)] (minor tbl 0x6215410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x5215410, [(1, 45)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, -90), (12, 138), (18, -138), (20, -213), (28, 285), (30, -78), (42, 12), (44, 6), (50, 54), (52, 154), (66, 336), (68, -108), (70, 174), (78, -103), (98, -30), (102, -126), (110, -108), (117, 27), (130, 44), (154, -330), (170, 54), (238, 54), (242, 54), (325, 9), (338, 36), (374, 18), (429, -9), (455, -27), (507, -54), (663, 54), (845, 54), (1105, -54)] := by
  change add (mul [(1, 45)] (minor tbl 0x5215410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x4215410, [(1, 41)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, -90), (12, 138), (18, -138), (20, -336), (28, 408), (30, -78), (42, 12), (44, 6), (50, 54), (52, 72), (66, 336), (68, -108), (70, 174), (78, -144), (98, -30), (102, -126), (110, -108), (117, 27), (130, 126), (154, -330), (170, 54), (238, 54), (242, 54), (325, 9), (338, 36), (374, 18), (429, -9), (455, -27), (507, -54), (663, 54), (845, 54), (1105, -54)] := by
  change add (mul [(1, 41)] (minor tbl 0x4215410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x6316310, [(1, 45)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, -90), (12, 138), (18, -228), (20, -426), (28, 408), (30, 12), (42, 12), (44, 6), (50, 54), (52, 72), (66, 336), (68, -108), (70, 174), (78, -144), (98, -30), (102, 54), (110, -108), (117, 27), (130, 306), (154, -330), (170, 144), (195, 90), (238, 54), (242, 54), (255, -90), (325, -81), (338, 36), (374, 18), (429, -9), (455, -27), (507, -54), (578, -90), (663, 54), (845, -36), (1105, 36)] := by
  change add (mul [(1, 45)] (minor tbl 0x6316310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x6216310, [(1, -36)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, -126), (12, 246), (18, -228), (20, -390), (28, 408), (30, -24), (42, 12), (44, 6), (50, 54), (52, 144), (66, 336), (68, -108), (70, 174), (78, -144), (98, -30), (102, -126), (110, -108), (117, -9), (130, 234), (153, 36), (154, -330), (170, 108), (195, 126), (238, 54), (242, 54), (255, -54), (325, -81), (374, 18), (429, -9), (455, -27), (507, -18), (578, -18), (663, 18)] := by
  change add (mul [(1, -36)] (minor tbl 0x6216310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x5216310, [(1, -27)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, -99), (12, 327), (18, -363), (20, -417), (27, 27), (28, 408), (30, 3), (42, 12), (44, -48), (50, 54), (52, 171), (66, 390), (68, -162), (70, 174), (78, -144), (98, -30), (102, -72), (110, -54), (117, -36), (130, 207), (153, 36), (154, -330), (165, -27), (170, 81), (195, 153), (238, 54), (242, 54), (255, -54), (325, -81), (374, 18), (429, -9), (455, -27), (507, -18), (578, -18), (663, 18)] := by
  change add (mul [(1, -27)] (minor tbl 0x5216310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x4216310, [(1, 9)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, -108), (12, 300), (18, -345), (20, -408), (27, 27), (28, 426), (30, -6), (42, -6), (44, -48), (50, 54), (52, 162), (66, 417), (68, -144), (70, 156), (78, -144), (98, -30), (99, -9), (102, -72), (105, 9), (110, -54), (117, -36), (130, 216), (153, 36), (154, -330), (165, -27), (170, 90), (195, 144), (238, 54), (242, 54), (255, -54), (325, -81), (455, -27), (507, -18), (578, -18), (663, 18)] := by
  change add (mul [(1, 9)] (minor tbl 0x4216310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4315310, [(1, 90)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -288), (12, 480), (18, -345), (20, -48), (27, 27), (28, 426), (30, 84), (42, -6), (44, 132), (50, -126), (52, 162), (66, 237), (68, -144), (70, 156), (78, -144), (98, -30), (99, -9), (102, -72), (105, 9), (110, 36), (117, -36), (130, -144), (153, 36), (154, -330), (165, -27), (170, 90), (195, 144), (238, 54), (242, 54), (255, -54), (325, 9), (455, -27), (507, -18), (578, -18), (663, 18)] := by
  change add (mul [(1, 90)] (minor tbl 0x4315310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x6215310, [(1, 27)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, -315), (12, 426), (18, -345), (20, -48), (27, 27), (28, 426), (30, 111), (42, 48), (44, 186), (50, -126), (52, 135), (66, 183), (68, -90), (70, 183), (78, -117), (98, -30), (99, -9), (102, -45), (105, -18), (110, -18), (117, -36), (130, -144), (153, 36), (154, -330), (170, 90), (195, 117), (242, 54), (255, -54), (325, 9), (507, -18), (578, -18), (663, 18)] := by
  change add (mul [(1, 27)] (minor tbl 0x6215310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x5215310, [(1, -18)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, -225), (12, 354), (18, -363), (20, -84), (27, 27), (28, 390), (30, 147), (42, 84), (44, 186), (50, -126), (52, 135), (66, 183), (68, -90), (70, 165), (78, -117), (98, -30), (99, -9), (102, -45), (105, -18), (110, -18), (117, -36), (130, -144), (153, 36), (154, -330), (170, 90), (195, 117), (242, 54), (255, -54), (325, 9), (507, -18), (578, -18), (663, 18)] := by
  change add (mul [(1, -18)] (minor tbl 0x5215310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x4215310, [(1, -165)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 600), (12, 24), (18, -363), (20, -414), (27, 27), (28, 60), (30, 477), (42, 84), (44, -144), (50, -126), (52, -195), (66, 18), (68, -90), (78, 213), (98, -30), (99, -9), (102, -45), (105, -18), (110, -18), (117, -36), (130, 186), (153, 36), (170, 90), (195, -48), (242, 54), (255, -54), (325, 9), (507, -18), (578, -18), (663, 18)] := by
  change add (mul [(1, -165)] (minor tbl 0x4215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4314310, [(1, 27)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 546), (12, 24), (18, -363), (20, -306), (27, 27), (28, 60), (30, 477), (42, 84), (44, -36), (50, -180), (52, -195), (66, 18), (68, -90), (78, 213), (98, -30), (99, -9), (102, -45), (105, -18), (110, 36), (117, -36), (130, 186), (153, 36), (170, 90), (195, -48), (255, -54), (325, 9), (507, -18), (578, -18), (663, 18)] := by
  change add (mul [(1, 27)] (minor tbl 0x4314310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x6214310, [(1, -9)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 555), (12, 42), (18, -363), (20, -306), (27, 27), (28, 42), (30, 450), (42, 102), (44, -36), (50, -189), (52, -186), (66, 18), (68, -108), (70, 18), (75, 9), (78, 204), (98, -30), (99, -9), (102, -54), (105, -27), (110, 36), (117, -36), (130, 186), (153, 36), (170, 108), (195, -39), (255, -54), (507, -18), (578, -18), (663, 18)] := by
  change add (mul [(1, -9)] (minor tbl 0x6214310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x5214310, [(1, 93)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 90), (12, 414), (18, -270), (20, 66), (27, 27), (28, 42), (30, 78), (42, 102), (44, -36), (50, -96), (66, 18), (68, -108), (70, 18), (75, 9), (78, 18), (98, -30), (99, -9), (102, -54), (105, -27), (110, 36), (117, -36), (153, 36), (170, 108), (195, 54), (255, -54), (507, -18), (578, -18), (663, 18)] := by
  change add (mul [(1, 93)] (minor tbl 0x5214310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x4214310, [(1, 18)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(12, 450), (18, -270), (20, 138), (27, 27), (28, 42), (30, 42), (42, 102), (50, -78), (66, 36), (68, -108), (70, 18), (75, 9), (78, 18), (98, -30), (99, -9), (102, -54), (105, -27), (117, -36), (153, 36), (170, 108), (195, 54), (255, -54), (507, -18), (578, -18), (663, 18)] := by
  change add (mul [(1, 18)] (minor tbl 0x4214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x6216210, [(1, -9)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(12, 468), (18, -270), (20, 138), (27, 27), (28, 42), (30, 42), (42, 102), (50, -78), (66, 36), (68, -108), (70, 18), (75, 9), (78, -18), (98, -30), (99, -9), (102, -108), (105, -27), (117, -36), (153, 54), (170, 108), (195, 54), (255, -54)] := by
  change add (mul [(1, -9)] (minor tbl 0x6216210)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x3216210, [(1, -54)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(12, 306), (18, -270), (20, 138), (27, 27), (28, 42), (30, 96), (42, 102), (50, -78), (66, 36), (70, 18), (75, 9), (78, -72), (98, -30), (99, -9), (105, -27), (117, 18)] := by
  change add (mul [(1, -54)] (minor tbl 0x3216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x5215210, [(1, -15)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 30), (12, 246), (18, -240), (20, 138), (27, 27), (28, -18), (30, 96), (42, 72), (50, -78), (66, 36), (70, 18), (75, 9), (78, -72), (99, -9), (105, -27), (117, 18)] := by
  change add (mul [(1, -15)] (minor tbl 0x5215210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x4215210, [(1, -18)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 66), (12, 174), (18, -204), (20, 102), (27, 27), (28, -54), (30, 78), (42, 54), (50, -78), (66, 36), (70, 54), (75, 9), (99, -9), (105, -27)] := by
  change add (mul [(1, -18)] (minor tbl 0x4215210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x3215210, [(1, -27)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 12), (12, 93), (18, -42), (20, 156), (30, 24), (50, -78), (66, 36), (75, 9), (99, -9)] := by
  change add (mul [(1, -27)] (minor tbl 0x3215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, 9)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 30), (12, 120), (18, -60), (20, 120), (30, 60), (50, -60)] := by
  change add (mul [(1, 9)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -30)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 90)] := by
  change add (mul [(1, -30)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x477199a040468000, scale := 90,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 90) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes516634

#print axioms Core4Spokes516634.all_checked
#print axioms Core4Spokes516634.no_realization

namespace Core4Spokes530664

private abbrev tbl := table 7 7 0x4d7181a0c0468000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x6216210 = [(8, -2), (28, 4), (78, 6), (98, -2), (117, -2), (273, 2), (507, -2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x6214310 = [(8, -1), (12, 1), (28, -3), (30, -1), (50, 1), (52, -1), (68, 4), (70, 4), (78, 1), (102, -1), (170, -4), (175, -1), (195, -1), (255, 1), (325, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x6215310 = [(8, -1), (12, 1), (28, -3), (30, -1), (44, 2), (52, -1), (66, -2), (68, 2), (70, 3), (78, 1), (98, 2), (102, 1), (110, -2), (165, 1), (195, -1), (238, -2), (245, -1), (455, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x4216310 = [(8, 1), (20, 2), (28, -3), (30, -1), (42, 2), (44, -2), (52, -1), (66, 1), (68, 2), (102, -2), (130, 1), (154, 2), (170, -2), (195, -1), (231, -1), (255, 1), (429, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x5216310 = [(8, 1), (12, -2), (18, 1), (20, 2), (28, -3), (30, -1), (42, 4), (44, 2), (52, -1), (63, -1), (66, -2), (110, -2), (117, 1), (130, 1), (165, 1), (195, -1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x6216310 = [(8, 1), (12, -1), (42, 1), (52, -2), (68, -2), (78, 2), (98, -1), (102, 1), (130, 3), (182, -2), (195, -2), (238, 2), (273, 1), (338, 1), (357, -1), (455, 1), (507, -1), (663, 1), (845, -1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_15 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_16 : minor tbl 0x6215410 = [(20, -1), (28, 1), (44, -2), (66, -1), (68, 2), (70, -1), (98, 1), (102, 1), (110, 2), (130, -1), (182, 1), (238, -2)] := by decide +kernel
private theorem minor_17 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x6315410 = [(12, 1), (42, 1), (44, -3), (68, 2), (78, 1), (102, -2), (110, -1), (154, -1), (170, 1), (242, 2), (286, -1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x4216410 = [(8, 4), (12, -1), (20, -1), (28, -2), (42, 2), (52, 1), (68, -2), (70, -1), (78, -1), (102, -1), (130, -1), (170, 2)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5216410 = [(8, 4), (12, -1), (20, -1), (28, -2), (42, 2), (44, -2), (52, -1), (66, -1), (70, -1), (110, 2), (130, -1), (182, 2), (273, -1), (507, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x5316410 = [(8, 1), (20, -1), (28, -2), (44, -3), (52, 1), (68, 3), (70, 2), (110, -1), (154, -1), (182, 2), (242, 2), (286, -1), (442, -2), (455, -1), (845, 1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5416410 = [(44, -3), (52, 1), (68, 3), (182, 1), (338, 1), (442, -2)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5216510 = [(8, 4), (12, -1), (28, -3), (42, 2), (44, -2), (52, 1), (66, -1), (78, -1), (98, -1), (154, 2), (182, -1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x5316510 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, -1), (44, -2), (52, 1), (66, 2), (68, 3), (70, 2), (78, -1), (110, -1), (130, -1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x5416510 = [(44, -3), (52, -1), (68, 3), (182, -1), (286, 2), (338, -1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x6516510 = [(8, -2), (28, 2), (44, 2), (52, 2), (98, -2), (154, 2), (182, 2), (242, -2), (286, 2), (338, -2)] := by decide +kernel
private theorem minor_29 : minor tbl 0x4314320 = [(8, 2), (20, -4), (44, 3), (50, 2), (66, -4), (110, 4), (242, -2), (275, -1), (363, 1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5314320 = [(8, 2), (12, 3), (18, -2), (20, -2), (28, -2), (52, -2), (66, -4), (70, 2), (78, 2), (99, 1), (110, 2), (130, -1), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x5414320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, 2), (130, -4), (154, -1), (286, 2), (325, 1), (429, -1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x4215320 = [(8, -2), (12, 2), (20, -3), (42, -2), (44, 2), (50, 2), (52, 2), (66, -2), (70, 4), (78, 1), (130, -2), (154, -2), (175, -1), (231, 1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x5215320 = [(8, -2), (12, 4), (18, -2), (28, -3), (42, -4), (63, 1), (70, 4), (98, 2), (245, -1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x6215320 = [(8, -4), (12, 1), (20, 2), (28, 2), (42, -1), (44, 2), (52, -1), (66, 1), (68, 2), (78, 1), (102, -2), (110, -2), (238, -2), (273, -1), (357, 1), (455, 1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x5415320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, -4), (117, 1), (130, 2), (154, -1), (182, 2), (455, -1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x6415320 = [(8, -2), (20, 3), (44, -2), (50, -1), (52, 2), (66, 3), (68, 2), (78, -1), (102, -2), (110, -4), (130, 1), (170, 1), (242, 2), (275, 1), (286, -1), (325, -1), (363, -1), (429, 1), (442, -2), (507, -1), (663, 1), (845, 1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x6515320 = [(8, -2), (12, -2), (18, 1), (20, 2), (28, 1), (66, 4), (68, 2), (70, -1), (78, -1), (99, -1), (102, -2), (110, -2), (117, 1), (154, -2), (182, 1), (238, 1), (385, 1), (455, -1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x4325320 = [(8, -2), (12, 2), (20, 2), (28, 2), (30, 1), (44, 2), (52, -3), (66, -2), (70, -2), (154, 1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x3216320 = [(8, 1), (12, -1), (20, 2), (28, -3), (52, -1), (68, 2), (78, 1), (102, 1), (130, 1), (170, -2)] := by decide +kernel

private def tail_40 : List WeightedMinor := []
private theorem value_40 : sumTerms tbl tail_40 = [] := rfl
private def tail_39 : List WeightedMinor := (0x3216320, [(1, 782)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(8, 782), (12, -782), (20, 1564), (28, -2346), (52, -782), (68, 1564), (78, 782), (102, 782), (130, 782), (170, -1564)] := by
  change add (mul [(1, 782)] (minor tbl 0x3216320)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x4325320, [(1, 1332)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, -1882), (12, 1882), (20, 4228), (28, 318), (30, 1332), (44, 2664), (52, -4778), (66, -2664), (68, 1564), (70, -2664), (78, 782), (102, 782), (130, 782), (154, 1332), (170, -1564)] := by
  change add (mul [(1, 1332)] (minor tbl 0x4325320)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x6515320, [(1, -526)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, -830), (12, 2934), (18, -526), (20, 3176), (28, -208), (30, 1332), (44, 2664), (52, -4778), (66, -4768), (68, 512), (70, -2138), (78, 1308), (99, 526), (102, 1834), (110, 1052), (117, -526), (130, 782), (154, 2384), (170, -1564), (182, -526), (238, -526), (385, -526), (455, 526)] := by
  change add (mul [(1, -526)] (minor tbl 0x6515320)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x6415320, [(1, 18)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, -866), (12, 2934), (18, -526), (20, 3230), (28, -208), (30, 1332), (44, 2628), (50, -18), (52, -4742), (66, -4714), (68, 548), (70, -2138), (78, 1290), (99, 526), (102, 1798), (110, 980), (117, -526), (130, 800), (154, 2384), (170, -1546), (182, -526), (238, -526), (242, 36), (275, 18), (286, -18), (325, -18), (363, -18), (385, -526), (429, 18), (442, -36), (455, 526), (507, -18), (663, 18), (845, 18)] := by
  change add (mul [(1, 18)] (minor tbl 0x6415320)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x5415320, [(1, 667)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, -866), (12, 4268), (18, -1860), (20, 4564), (28, -1542), (30, 1999), (44, 1294), (50, -1352), (52, -4742), (66, -3380), (68, 548), (70, -804), (78, -1378), (99, 526), (102, 1798), (110, 980), (117, 141), (130, 2134), (154, 1717), (170, -1546), (182, 808), (238, -526), (242, 36), (275, 18), (286, -18), (325, -18), (363, -18), (385, -526), (429, 18), (442, -36), (455, -141), (507, -18), (663, 18), (845, 18)] := by
  change add (mul [(1, 667)] (minor tbl 0x5415320)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x6215320, [(1, -18)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, -794), (12, 4250), (18, -1860), (20, 4528), (28, -1578), (30, 1999), (42, 18), (44, 1258), (50, -1352), (52, -4724), (66, -3398), (68, 512), (70, -804), (78, -1396), (99, 526), (102, 1834), (110, 1016), (117, 141), (130, 2134), (154, 1717), (170, -1546), (182, 808), (238, -490), (242, 36), (273, 18), (275, 18), (286, -18), (325, -18), (357, -18), (363, -18), (385, -526), (429, 18), (442, -36), (455, -159), (507, -18), (663, 18), (845, 18)] := by
  change add (mul [(1, -18)] (minor tbl 0x6215320)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x5215320, [(1, -141)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, -512), (12, 3686), (18, -1578), (20, 4528), (28, -1155), (30, 1999), (42, 582), (44, 1258), (50, -1352), (52, -4724), (63, -141), (66, -3398), (68, 512), (70, -1368), (78, -1396), (98, -282), (99, 526), (102, 1834), (110, 1016), (117, 141), (130, 2134), (154, 1717), (170, -1546), (182, 808), (238, -490), (242, 36), (245, 141), (273, 18), (275, 18), (286, -18), (325, -18), (357, -18), (363, -18), (385, -526), (429, 18), (442, -36), (455, -159), (507, -18), (663, 18), (845, 18)] := by
  change add (mul [(1, -141)] (minor tbl 0x5215320)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x4215320, [(1, 1125)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, -2762), (12, 5936), (18, -1578), (20, 1153), (28, -1155), (30, 1999), (42, -1668), (44, 3508), (50, 898), (52, -2474), (63, -141), (66, -5648), (68, 512), (70, 3132), (78, -271), (98, -282), (99, 526), (102, 1834), (110, 1016), (117, 141), (130, -116), (154, -533), (170, -1546), (175, -1125), (182, 808), (231, 1125), (238, -490), (242, 36), (245, 141), (273, 18), (275, 18), (286, -18), (325, -18), (357, -18), (363, -18), (385, -526), (429, 18), (442, -36), (455, -159), (507, -18), (663, 18), (845, 18)] := by
  change add (mul [(1, 1125)] (minor tbl 0x4215320)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x5414320, [(1, 1143)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -2762), (12, 8222), (18, -3864), (20, 3439), (28, -3441), (30, 3142), (42, -1668), (44, 1222), (50, -1388), (52, -2474), (63, -141), (66, -3362), (68, 512), (70, 5418), (78, 2015), (98, -282), (99, 526), (102, 1834), (110, 1016), (117, 141), (130, -4688), (154, -1676), (170, -1546), (175, -1125), (182, 808), (231, 1125), (238, -490), (242, 36), (245, 141), (273, 18), (275, 18), (286, 2268), (325, 1125), (357, -18), (363, -18), (385, -526), (429, -1125), (442, -36), (455, -159), (507, -18), (663, 18), (845, 18)] := by
  change add (mul [(1, 1143)] (minor tbl 0x5414320)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5314320, [(1, -526)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, -3814), (12, 6644), (18, -2812), (20, 4491), (28, -2389), (30, 3142), (42, -1668), (44, 1222), (50, -1388), (52, -1422), (63, -141), (66, -1258), (68, 512), (70, 4366), (78, 963), (98, -282), (102, 1834), (110, -36), (117, 141), (130, -4162), (154, -2728), (170, -1546), (175, -1125), (182, 808), (231, 1125), (238, -490), (242, 36), (245, 141), (273, 18), (275, 18), (286, 2268), (325, 1125), (357, -18), (363, -18), (429, -1125), (442, -36), (455, -159), (507, -18), (663, 18), (845, 18)] := by
  change add (mul [(1, -526)] (minor tbl 0x5314320)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x4314320, [(1, 18)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -3778), (12, 6644), (18, -2812), (20, 4419), (28, -2389), (30, 3142), (42, -1668), (44, 1276), (50, -1352), (52, -1422), (63, -141), (66, -1330), (68, 512), (70, 4366), (78, 963), (98, -282), (102, 1834), (110, 36), (117, 141), (130, -4162), (154, -2728), (170, -1546), (175, -1125), (182, 808), (231, 1125), (238, -490), (245, 141), (273, 18), (286, 2268), (325, 1125), (357, -18), (429, -1125), (442, -36), (455, -159), (507, -18), (663, 18), (845, 18)] := by
  change add (mul [(1, 18)] (minor tbl 0x4314320)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x6516510, [(1, -112)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -3554), (12, 6644), (18, -2812), (20, 4419), (28, -2613), (30, 3142), (42, -1668), (44, 1052), (50, -1352), (52, -1646), (63, -141), (66, -1330), (68, 512), (70, 4366), (78, 963), (98, -58), (102, 1834), (110, 36), (117, 141), (130, -4162), (154, -2952), (170, -1546), (175, -1125), (182, 584), (231, 1125), (238, -490), (242, 224), (245, 141), (273, 18), (286, 2044), (325, 1125), (338, 224), (357, -18), (429, -1125), (442, -36), (455, -159), (507, -18), (663, 18), (845, 18)] := by
  change add (mul [(1, -112)] (minor tbl 0x6516510)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x5416510, [(1, -278)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -3554), (12, 6644), (18, -2812), (20, 4419), (28, -2613), (30, 3142), (42, -1668), (44, 1886), (50, -1352), (52, -1368), (63, -141), (66, -1330), (68, -322), (70, 4366), (78, 963), (98, -58), (102, 1834), (110, 36), (117, 141), (130, -4162), (154, -2952), (170, -1546), (175, -1125), (182, 862), (231, 1125), (238, -490), (242, 224), (245, 141), (273, 18), (286, 1488), (325, 1125), (338, 502), (357, -18), (429, -1125), (442, -36), (455, -159), (507, -18), (663, 18), (845, 18)] := by
  change add (mul [(1, -278)] (minor tbl 0x5416510)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x5316510, [(1, 284)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -3270), (12, 6360), (18, -2812), (20, 4135), (28, -3181), (30, 3142), (42, -1952), (44, 1318), (50, -1352), (52, -1084), (63, -141), (66, -762), (68, 530), (70, 4934), (78, 679), (98, -58), (102, 1834), (110, -248), (117, 141), (130, -4446), (154, -2952), (170, -1546), (175, -1125), (182, 862), (231, 1125), (238, -490), (242, 224), (245, 141), (273, 18), (286, 1488), (325, 1125), (338, 502), (357, -18), (429, -1125), (442, -36), (455, -159), (507, -18), (663, 18), (845, 18)] := by
  change add (mul [(1, 284)] (minor tbl 0x5316510)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5216510, [(1, -214)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, -4126), (12, 6574), (18, -2812), (20, 4135), (28, -2539), (30, 3142), (42, -2380), (44, 1746), (50, -1352), (52, -1298), (63, -141), (66, -548), (68, 530), (70, 4934), (78, 893), (98, 156), (102, 1834), (110, -248), (117, 141), (130, -4446), (154, -3380), (170, -1546), (175, -1125), (182, 1076), (231, 1125), (238, -490), (242, 224), (245, 141), (273, 18), (286, 1488), (325, 1125), (338, 502), (357, -18), (429, -1125), (442, -36), (455, -159), (507, -18), (663, 18), (845, 18)] := by
  change add (mul [(1, -214)] (minor tbl 0x5216510)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5416410, [(1, 18)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, -4126), (12, 6574), (18, -2812), (20, 4135), (28, -2539), (30, 3142), (42, -2380), (44, 1692), (50, -1352), (52, -1280), (63, -141), (66, -548), (68, 584), (70, 4934), (78, 893), (98, 156), (102, 1834), (110, -248), (117, 141), (130, -4446), (154, -3380), (170, -1546), (175, -1125), (182, 1094), (231, 1125), (238, -490), (242, 224), (245, 141), (273, 18), (286, 1488), (325, 1125), (338, 520), (357, -18), (429, -1125), (442, -72), (455, -159), (507, -18), (663, 18), (845, 18)] := by
  change add (mul [(1, 18)] (minor tbl 0x5416410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x5316410, [(1, -36)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, -4162), (12, 6574), (18, -2812), (20, 4171), (28, -2467), (30, 3142), (42, -2380), (44, 1800), (50, -1352), (52, -1316), (63, -141), (66, -548), (68, 476), (70, 4862), (78, 893), (98, 156), (102, 1834), (110, -212), (117, 141), (130, -4446), (154, -3344), (170, -1546), (175, -1125), (182, 1022), (231, 1125), (238, -490), (242, 152), (245, 141), (273, 18), (286, 1524), (325, 1125), (338, 520), (357, -18), (429, -1125), (455, -123), (507, -18), (663, 18), (845, -18)] := by
  change add (mul [(1, -36)] (minor tbl 0x5316410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5216410, [(1, 156)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, -3538), (12, 6418), (18, -2812), (20, 4015), (28, -2779), (30, 3142), (42, -2068), (44, 1488), (50, -1352), (52, -1472), (63, -141), (66, -704), (68, 476), (70, 4706), (78, 893), (98, 156), (102, 1834), (110, 100), (117, 141), (130, -4602), (154, -3344), (170, -1546), (175, -1125), (182, 1334), (231, 1125), (238, -490), (242, 152), (245, 141), (273, -138), (286, 1524), (325, 1125), (338, 520), (357, -18), (429, -1125), (455, -123), (507, 138), (663, 18), (845, -18)] := by
  change add (mul [(1, 156)] (minor tbl 0x5216410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x4216410, [(1, -612)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, -5986), (12, 7030), (18, -2812), (20, 4627), (28, -1555), (30, 3142), (42, -3292), (44, 1488), (50, -1352), (52, -2084), (63, -141), (66, -704), (68, 1700), (70, 5318), (78, 1505), (98, 156), (102, 2446), (110, 100), (117, 141), (130, -3990), (154, -3344), (170, -2770), (175, -1125), (182, 1334), (231, 1125), (238, -490), (242, 152), (245, 141), (273, -138), (286, 1524), (325, 1125), (338, 520), (357, -18), (429, -1125), (455, -123), (507, 138), (663, 18), (845, -18)] := by
  change add (mul [(1, -612)] (minor tbl 0x4216410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x5415410, [(1, 251)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, -5986), (12, 7030), (18, -2812), (20, 4627), (28, -1555), (30, 3142), (42, -3292), (44, 1488), (50, -1352), (52, -578), (63, -141), (66, -704), (68, 1700), (70, 5318), (78, 1505), (98, 156), (102, 2446), (110, 100), (117, 141), (130, -3990), (154, -3344), (170, -2770), (175, -1125), (182, 1334), (231, 1125), (238, -490), (242, 152), (245, 141), (273, -138), (286, 1524), (325, 1125), (338, 18), (357, -18), (429, -1125), (455, -123), (507, 138), (663, 18), (845, -18)] := by
  change add (mul [(1, 251)] (minor tbl 0x5415410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x6315410, [(1, 520)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, -5986), (12, 7550), (18, -2812), (20, 4627), (28, -1555), (30, 3142), (42, -2772), (44, -72), (50, -1352), (52, -578), (63, -141), (66, -704), (68, 2740), (70, 5318), (78, 2025), (98, 156), (102, 1406), (110, -420), (117, 141), (130, -3990), (154, -3864), (170, -2250), (175, -1125), (182, 1334), (231, 1125), (238, -490), (242, 1192), (245, 141), (273, -138), (286, 1004), (325, 1125), (338, 18), (357, -18), (429, -1125), (455, -123), (507, 138), (663, 18), (845, -18)] := by
  change add (mul [(1, 520)] (minor tbl 0x6315410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x5315410, [(1, 242)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, -5986), (12, 8276), (18, -2812), (20, 4627), (28, -1555), (30, 3142), (42, -2772), (44, -798), (50, -1352), (52, -94), (63, -141), (66, -704), (68, 2740), (70, 5318), (78, 1541), (98, 156), (102, 1406), (110, -420), (117, 141), (130, -3748), (154, -3864), (170, -2250), (175, -1125), (182, 1334), (231, 1125), (238, -490), (242, 1192), (245, 141), (273, -138), (286, 1004), (325, 1125), (338, 18), (357, -18), (429, -1125), (455, -123), (507, 138), (663, 18), (845, -18)] := by
  change add (mul [(1, 242)] (minor tbl 0x5315410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x4315410, [(1, -502)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, -5986), (12, 6770), (18, -2812), (20, 4627), (28, -1555), (30, 3142), (42, -2772), (44, 708), (50, -1352), (52, 910), (63, -141), (66, -704), (68, 2740), (70, 5318), (78, 1541), (98, 156), (102, 1406), (110, -420), (117, 141), (130, -3246), (154, -3864), (170, -2250), (175, -1125), (182, 1334), (231, 1125), (238, -490), (242, 1192), (245, 141), (273, -138), (325, 1125), (338, 18), (357, -18), (429, -1125), (455, -123), (507, 138), (663, 18), (845, -18)] := by
  change add (mul [(1, -502)] (minor tbl 0x4315410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x6215410, [(1, -404)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, -5986), (12, 6770), (18, -2812), (20, 5031), (28, -1959), (30, 3142), (42, -2772), (44, 1516), (50, -1352), (52, 910), (63, -141), (66, -300), (68, 1932), (70, 5722), (78, 1541), (98, -248), (102, 1002), (110, -1228), (117, 141), (130, -2842), (154, -3864), (170, -2250), (175, -1125), (182, 930), (231, 1125), (238, 318), (242, 1192), (245, 141), (273, -138), (325, 1125), (338, 18), (357, -18), (429, -1125), (455, -123), (507, 138), (663, 18), (845, -18)] := by
  change add (mul [(1, -404)] (minor tbl 0x6215410)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x5215410, [(1, 483)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, -5986), (12, 6770), (18, -2812), (20, 3582), (28, -510), (30, 3142), (42, -2772), (44, 1516), (50, -1352), (52, 1876), (63, -141), (66, -300), (68, 1932), (70, 5722), (78, 2024), (98, -248), (102, 1002), (110, -1228), (117, 141), (130, -2842), (154, -3864), (170, -2250), (175, -1125), (182, -36), (231, 1125), (238, 318), (242, 1192), (245, 141), (273, -138), (325, 1125), (338, 18), (357, -18), (429, -1125), (455, -123), (507, 138), (663, 18), (845, -18)] := by
  change add (mul [(1, 483)] (minor tbl 0x5215410)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4215410, [(1, 920)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -5986), (12, 6770), (18, -2812), (20, 822), (28, 2250), (30, 3142), (42, -2772), (44, 1516), (50, -1352), (52, 36), (63, -141), (66, -300), (68, 1932), (70, 5722), (78, 1104), (98, -248), (102, 1002), (110, -1228), (117, 141), (130, -1002), (154, -3864), (170, -2250), (175, -1125), (182, -36), (231, 1125), (238, 318), (242, 1192), (245, 141), (273, -138), (325, 1125), (338, 18), (357, -18), (429, -1125), (455, -123), (507, 138), (663, 18), (845, -18)] := by
  change add (mul [(1, 920)] (minor tbl 0x4215410)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x6216310, [(1, -18)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, -6004), (12, 6788), (18, -2812), (20, 822), (28, 2250), (30, 3142), (42, -2790), (44, 1516), (50, -1352), (52, 72), (63, -141), (66, -300), (68, 1968), (70, 5722), (78, 1068), (98, -230), (102, 984), (110, -1228), (117, 141), (130, -1056), (154, -3864), (170, -2250), (175, -1125), (195, 36), (231, 1125), (238, 282), (242, 1192), (245, 141), (273, -156), (325, 1125), (429, -1125), (455, -141), (507, 156)] := by
  change add (mul [(1, -18)] (minor tbl 0x6216310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x5216310, [(1, -141)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, -6145), (12, 7070), (18, -2953), (20, 540), (28, 2673), (30, 3283), (42, -3354), (44, 1234), (50, -1352), (52, 213), (66, -18), (68, 1968), (70, 5722), (78, 1068), (98, -230), (102, 984), (110, -946), (130, -1197), (154, -3864), (165, -141), (170, -2250), (175, -1125), (195, 177), (231, 1125), (238, 282), (242, 1192), (245, 141), (273, -156), (325, 1125), (429, -1125), (455, -141), (507, 156)] := by
  change add (mul [(1, -141)] (minor tbl 0x5216310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x4216310, [(1, 1125)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, -5020), (12, 7070), (18, -2953), (20, 2790), (28, -702), (30, 2158), (42, -1104), (44, -1016), (50, -1352), (52, -912), (66, 1107), (68, 4218), (70, 5722), (78, 1068), (98, -230), (102, -1266), (110, -946), (130, -72), (154, -1614), (165, -141), (170, -4500), (175, -1125), (195, -948), (238, 282), (242, 1192), (245, 141), (255, 1125), (273, -156), (325, 1125), (455, -141), (507, 156)] := by
  change add (mul [(1, 1125)] (minor tbl 0x4216310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x6215310, [(1, 141)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, -5161), (12, 7211), (18, -2953), (20, 2790), (28, -1125), (30, 2017), (42, -1104), (44, -734), (50, -1352), (52, -1053), (66, 825), (68, 4500), (70, 6145), (78, 1209), (98, 52), (102, -1125), (110, -1228), (130, -72), (154, -1614), (170, -4500), (175, -1125), (195, -1089), (242, 1192), (255, 1125), (273, -156), (325, 1125), (507, 156)] := by
  change add (mul [(1, 141)] (minor tbl 0x6215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x5215310, [(1, -526)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, -2531), (12, 5107), (18, -3479), (20, 1738), (28, -2177), (30, 3069), (42, -52), (44, -734), (50, -1352), (52, -1053), (66, 825), (68, 4500), (70, 5619), (78, 1209), (98, 52), (102, -1125), (110, -1228), (130, -72), (154, -1614), (170, -4500), (175, -1125), (195, -1089), (242, 1192), (255, 1125), (273, -156), (325, 1125), (507, 156)] := by
  change add (mul [(1, -526)] (minor tbl 0x5215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4215310, [(1, -807)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 1504), (12, 3493), (18, -3479), (20, 124), (28, -3791), (30, 4683), (42, -52), (44, -2348), (50, -1352), (52, -2667), (66, 18), (68, 4500), (70, 4812), (78, 2823), (98, 52), (102, -1125), (110, -1228), (130, 1542), (170, -4500), (175, -1125), (195, -1896), (242, 1192), (255, 1125), (273, -156), (325, 1125), (507, 156)] := by
  change add (mul [(1, -807)] (minor tbl 0x4215310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x4314310, [(1, 596)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 312), (12, 3493), (18, -3479), (20, 2508), (28, -3791), (30, 4683), (42, -52), (44, 36), (50, -2544), (52, -2667), (66, 18), (68, 4500), (70, 4812), (78, 2823), (98, 52), (102, -1125), (110, -36), (130, 1542), (170, -4500), (175, -1125), (195, -1896), (255, 1125), (273, -156), (325, 1125), (507, 156)] := by
  change add (mul [(1, 596)] (minor tbl 0x4314310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x6214310, [(1, -1125)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 1437), (12, 2368), (18, -3479), (20, 2508), (28, -416), (30, 5808), (42, -52), (44, 36), (50, -3669), (52, -1542), (66, 18), (70, 312), (78, 1698), (98, 52), (110, -36), (130, 1542), (195, -771), (273, -156), (507, 156)] := by
  change add (mul [(1, -1125)] (minor tbl 0x6214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x5214310, [(1, 771)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -2418), (12, 5452), (18, -2708), (20, 5592), (28, -416), (30, 2724), (42, -52), (44, 36), (50, -2898), (66, 18), (70, 312), (78, 156), (98, 52), (110, -36), (273, -156), (507, 156)] := by
  change add (mul [(1, 771)] (minor tbl 0x5214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x4214310, [(1, -18)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -2328), (12, 5416), (18, -2708), (20, 5520), (28, -416), (30, 2760), (42, -52), (50, -2916), (70, 312), (78, 156), (98, 52), (273, -156), (507, 156)] := by
  change add (mul [(1, -18)] (minor tbl 0x4214310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x6216210, [(1, 78)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, -2484), (12, 5416), (18, -2708), (20, 5520), (28, -104), (30, 2760), (42, -52), (50, -2916), (70, 312), (78, 624), (98, -104), (117, -156)] := by
  change add (mul [(1, 78)] (minor tbl 0x6216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, -52)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -2380), (12, 5208), (18, -2604), (20, 5520), (28, -312), (30, 2760), (42, -156), (50, -2916), (70, 312), (78, 624), (117, -156)] := by
  change add (mul [(1, -52)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x4215210, [(1, 156)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, -2692), (12, 5832), (18, -2916), (20, 5832), (30, 2916), (50, -2916)] := by
  change add (mul [(1, 156)] (minor tbl 0x4215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -1458)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 224)] := by
  change add (mul [(1, -1458)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x4d7181a0c0468000, scale := 224,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 224) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes530664

#print axioms Core4Spokes530664.all_checked
#print axioms Core4Spokes530664.no_realization

namespace Core4Spokes531664

private abbrev tbl := table 7 7 0x4d7185a0c0468000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(8, 2), (12, 3), (18, -2), (20, -4), (30, 4), (50, 2), (66, -4), (75, -1), (99, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x3216210 = [(12, -1), (18, 1), (28, 2), (30, 3), (42, 1), (45, -1), (70, -2), (78, 1), (102, -4), (117, -1), (153, 1), (195, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4216210 = [(12, 3), (28, -2), (30, -1), (42, 2), (70, 2), (78, 1), (102, -4), (105, -1), (117, -1), (153, 1), (195, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x6216210 = [(12, -2), (42, 6), (63, -2), (78, 4), (98, -2), (273, 2), (507, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_8 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x6214310 = [(8, -1), (12, 1), (28, -3), (30, -1), (50, 1), (52, -1), (68, 4), (70, 4), (78, 1), (102, -1), (170, -4), (175, -1), (195, -1), (255, 1), (325, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_11 : minor tbl 0x3215310 = [(8, -2), (12, 4), (18, -2), (20, -3), (30, -4), (45, 1), (50, 2), (70, 4), (175, -1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x6215310 = [(8, -1), (12, 1), (28, -3), (30, -1), (44, 2), (52, -1), (66, -2), (68, 2), (70, 3), (78, 1), (98, 2), (102, 1), (110, -2), (165, 1), (195, -1), (238, -2), (245, -1), (455, 1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x3216310 = [(20, -1), (28, -2), (30, 3), (42, 2), (50, 1), (68, 2), (70, -1), (75, -1), (102, -2), (130, -1), (170, -2), (195, -1), (255, 1), (325, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x4216310 = [(8, -1), (12, 2), (20, 1), (28, -3), (42, 2), (52, -1), (66, -1), (68, 2), (102, -2), (130, 1), (154, 2), (170, -2), (195, -1), (231, -1), (255, 1), (429, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x5216310 = [(8, -1), (12, 2), (18, -1), (20, 1), (28, -3), (42, 4), (44, 2), (52, -1), (63, -1), (66, -2), (110, -2), (117, 1), (130, 1), (165, 1), (195, -1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x6216310 = [(8, 1), (12, -1), (20, -1), (28, -2), (30, 1), (42, 3), (52, -2), (70, 1), (78, 2), (98, -1), (102, -1), (105, -1), (130, 2), (182, -2), (195, -1), (238, 2), (273, 1), (338, 1), (357, -1), (455, 1), (507, -1), (663, 1), (845, -1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x4316310 = [(20, 1), (28, -2), (50, -1), (68, 2), (70, 2), (110, 1), (130, 1), (154, 2), (170, -3), (325, -1), (374, -2), (385, -1), (425, 1), (715, 1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_22 : minor tbl 0x6215410 = [(20, -1), (28, 1), (44, -2), (66, -1), (68, 2), (70, -1), (98, 1), (102, 1), (110, 2), (130, -1), (182, 1), (238, -2)] := by decide +kernel
private theorem minor_23 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x6315410 = [(12, 1), (42, 1), (44, -3), (68, 2), (78, 1), (102, -2), (110, -1), (154, -1), (170, 1), (242, 2), (286, -1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_27 : minor tbl 0x4216410 = [(8, 1), (12, 2), (20, -1), (28, -2), (42, 2), (52, 1), (68, -2), (70, -1), (78, -1), (102, -1), (130, -1), (170, 2)] := by decide +kernel
private theorem minor_28 : minor tbl 0x5216410 = [(8, 1), (12, 2), (20, -1), (28, -2), (42, 2), (44, -2), (52, 1), (66, -1), (70, -1), (78, -2), (110, 2), (130, -1), (182, 2), (273, -1), (507, 1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x6216410 = [(8, -1), (20, 1), (28, 1), (42, 2), (52, 2), (70, -2), (78, 1), (98, -2), (102, -1), (130, -2), (182, 1), (238, 2), (245, 1), (273, 1), (338, -1), (357, -1), (455, -2), (507, -1), (663, 1), (845, 1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x4316410 = [(8, 1), (20, -1), (28, -2), (44, -1), (52, 1), (68, 1), (70, 2), (130, -1), (154, -1), (170, -1), (286, -1), (374, 2)] := by decide +kernel
private theorem minor_31 : minor tbl 0x5316410 = [(8, 1), (20, -1), (28, -2), (44, -3), (52, 1), (68, 3), (70, 2), (110, -1), (154, -1), (182, 2), (242, 2), (286, -1), (442, -2), (455, -1), (845, 1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x5416410 = [(44, -3), (52, 1), (68, 3), (182, 1), (338, 1), (442, -2)] := by decide +kernel
private theorem minor_33 : minor tbl 0x5216510 = [(8, 1), (12, 2), (28, -3), (42, 2), (44, -2), (52, 1), (66, -1), (78, -1), (98, -1), (154, 2), (182, -1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x5316510 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, -1), (44, -2), (52, 1), (66, 2), (68, 3), (70, 2), (78, -1), (110, -1), (130, -1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x5416510 = [(44, -3), (52, -1), (68, 3), (182, -1), (286, 2), (338, -1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x6516510 = [(8, -2), (28, 2), (44, 2), (52, 2), (98, -2), (154, 2), (182, 2), (242, -2), (286, 2), (338, -2)] := by decide +kernel
private theorem minor_37 : minor tbl 0x4314320 = [(8, 2), (20, -4), (44, 3), (50, 2), (66, -4), (110, 4), (242, -2), (275, -1), (363, 1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x5314320 = [(8, 2), (12, 3), (18, -2), (20, -2), (28, -2), (52, -2), (66, -4), (70, 2), (78, 2), (99, 1), (110, 2), (130, -1), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x6314320 = [(8, 1), (12, -2), (20, -1), (30, 2), (52, 1), (66, 1), (68, 1), (110, 1), (130, -1), (165, -1), (170, -1), (374, -2), (429, -1), (561, 1), (715, 1)] := by decide +kernel
private theorem minor_40 : minor tbl 0x5414320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, 2), (130, -4), (154, -1), (286, 2), (325, 1), (429, -1)] := by decide +kernel
private theorem minor_41 : minor tbl 0x6414320 = [(12, -2), (20, 1), (30, 2), (44, -1), (50, -1), (68, 2), (130, 1), (170, -3), (286, -1), (325, -1), (374, 2), (425, 1), (429, 1), (561, -1)] := by decide +kernel
private theorem minor_42 : minor tbl 0x4215320 = [(8, -2), (12, 2), (20, -3), (42, -2), (44, 2), (50, 2), (52, 2), (66, -2), (70, 4), (78, 1), (130, -2), (154, -2), (175, -1), (231, 1)] := by decide +kernel
private theorem minor_43 : minor tbl 0x5215320 = [(8, -2), (12, 4), (18, -2), (28, -3), (42, -4), (63, 1), (70, 4), (98, 2), (245, -1)] := by decide +kernel
private theorem minor_44 : minor tbl 0x6215320 = [(8, -1), (12, -2), (30, 2), (42, 1), (44, 2), (52, -1), (66, 1), (68, 2), (70, 1), (78, 1), (102, -2), (105, -1), (110, -2), (238, -2), (273, -1), (357, 1), (455, 1)] := by decide +kernel
private theorem minor_45 : minor tbl 0x5415320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, -4), (117, 1), (130, 2), (154, -1), (182, 2), (455, -1)] := by decide +kernel
private theorem minor_46 : minor tbl 0x6415320 = [(12, -2), (20, 1), (30, 2), (44, -1), (50, -1), (66, 2), (68, 2), (78, 1), (102, -2), (110, -4), (130, 2), (170, 1), (195, -1), (242, 2), (275, 1), (286, -1), (325, -1), (363, -1), (429, 1), (442, -2), (507, -1), (663, 1), (845, 1)] := by decide +kernel
private theorem minor_47 : minor tbl 0x6515320 = [(12, -3), (28, 1), (30, 2), (66, 4), (68, 2), (70, -1), (78, -1), (99, -1), (102, -2), (110, -2), (117, 1), (154, -2), (182, 1), (238, 1), (385, 1), (455, -1)] := by decide +kernel
private theorem minor_48 : minor tbl 0x4325320 = [(8, -2), (12, 2), (20, 2), (28, 2), (30, 1), (44, 2), (52, -3), (66, -2), (70, -2), (154, 1)] := by decide +kernel
private theorem minor_49 : minor tbl 0x3216320 = [(8, -1), (12, 3), (18, -2), (20, 1), (28, -3), (30, 1), (52, -1), (68, 2), (78, 1), (102, 1), (130, 1), (170, -2)] := by decide +kernel

private def tail_50 : List WeightedMinor := []
private theorem value_50 : sumTerms tbl tail_50 = [] := rfl
private def tail_49 : List WeightedMinor := (0x3216320, [(1, 13141)]) :: tail_50
private theorem value_49 : sumTerms tbl tail_49 = [(8, -13141), (12, 39423), (18, -26282), (20, 13141), (28, -39423), (30, 13141), (52, -13141), (68, 26282), (78, 13141), (102, 13141), (130, 13141), (170, -26282)] := by
  change add (mul [(1, 13141)] (minor tbl 0x3216320)) (sumTerms tbl tail_50) = _
  rw [minor_49, value_50] <;> decide +kernel
private def tail_48 : List WeightedMinor := (0x4325320, [(1, 96859)]) :: tail_49
private theorem value_48 : sumTerms tbl tail_48 = [(8, -206859), (12, 233141), (18, -26282), (20, 206859), (28, 154295), (30, 110000), (44, 193718), (52, -303718), (66, -193718), (68, 26282), (70, -193718), (78, 13141), (102, 13141), (130, 13141), (154, 96859), (170, -26282)] := by
  change add (mul [(1, 96859)] (minor tbl 0x4325320)) (sumTerms tbl tail_49) = _
  rw [minor_48, value_49] <;> decide +kernel
private def tail_47 : List WeightedMinor := (0x6515320, [(1, -53420)]) :: tail_48
private theorem value_47 : sumTerms tbl tail_47 = [(8, -206859), (12, 393401), (18, -26282), (20, 206859), (28, 100875), (30, 3160), (44, 193718), (52, -303718), (66, -407398), (68, -80558), (70, -140298), (78, 66561), (99, 53420), (102, 119981), (110, 106840), (117, -53420), (130, 13141), (154, 203699), (170, -26282), (182, -53420), (238, -53420), (385, -53420), (455, 53420)] := by
  change add (mul [(1, -53420)] (minor tbl 0x6515320)) (sumTerms tbl tail_48) = _
  rw [minor_47, value_48] <;> decide +kernel
private def tail_46 : List WeightedMinor := (0x6415320, [(1, 8604)]) :: tail_47
private theorem value_46 : sumTerms tbl tail_46 = [(8, -206859), (12, 376193), (18, -26282), (20, 215463), (28, 100875), (30, 20368), (44, 185114), (50, -8604), (52, -303718), (66, -390190), (68, -63350), (70, -140298), (78, 75165), (99, 53420), (102, 102773), (110, 72424), (117, -53420), (130, 30349), (154, 203699), (170, -17678), (182, -53420), (195, -8604), (238, -53420), (242, 17208), (275, 8604), (286, -8604), (325, -8604), (363, -8604), (385, -53420), (429, 8604), (442, -17208), (455, 53420), (507, -8604), (663, 8604), (845, 8604)] := by
  change add (mul [(1, 8604)] (minor tbl 0x6415320)) (sumTerms tbl tail_47) = _
  rw [minor_46, value_47] <;> decide +kernel
private def tail_45 : List WeightedMinor := (0x5415320, [(1, 28541)]) :: tail_46
private theorem value_45 : sumTerms tbl tail_45 = [(8, -206859), (12, 433275), (18, -83364), (20, 272545), (28, 43793), (30, 48909), (44, 128032), (50, -65686), (52, -303718), (66, -333108), (68, -63350), (70, -83216), (78, -38999), (99, 53420), (102, 102773), (110, 72424), (117, -24879), (130, 87431), (154, 175158), (170, -17678), (182, 3662), (195, -8604), (238, -53420), (242, 17208), (275, 8604), (286, -8604), (325, -8604), (363, -8604), (385, -53420), (429, 8604), (442, -17208), (455, 24879), (507, -8604), (663, 8604), (845, 8604)] := by
  change add (mul [(1, 28541)] (minor tbl 0x5415320)) (sumTerms tbl tail_46) = _
  rw [minor_45, value_46] <;> decide +kernel
private def tail_44 : List WeightedMinor := (0x6215320, [(1, -8604)]) :: tail_45
private theorem value_44 : sumTerms tbl tail_44 = [(8, -198255), (12, 450483), (18, -83364), (20, 272545), (28, 43793), (30, 31701), (42, -8604), (44, 110824), (50, -65686), (52, -295114), (66, -341712), (68, -80558), (70, -91820), (78, -47603), (99, 53420), (102, 119981), (105, 8604), (110, 89632), (117, -24879), (130, 87431), (154, 175158), (170, -17678), (182, 3662), (195, -8604), (238, -36212), (242, 17208), (273, 8604), (275, 8604), (286, -8604), (325, -8604), (357, -8604), (363, -8604), (385, -53420), (429, 8604), (442, -17208), (455, 16275), (507, -8604), (663, 8604), (845, 8604)] := by
  change add (mul [(1, -8604)] (minor tbl 0x6215320)) (sumTerms tbl tail_45) = _
  rw [minor_44, value_45] <;> decide +kernel
private def tail_43 : List WeightedMinor := (0x5215320, [(1, 24879)]) :: tail_44
private theorem value_43 : sumTerms tbl tail_43 = [(8, -248013), (12, 549999), (18, -133122), (20, 272545), (28, -30844), (30, 31701), (42, -108120), (44, 110824), (50, -65686), (52, -295114), (63, 24879), (66, -341712), (68, -80558), (70, 7696), (78, -47603), (98, 49758), (99, 53420), (102, 119981), (105, 8604), (110, 89632), (117, -24879), (130, 87431), (154, 175158), (170, -17678), (182, 3662), (195, -8604), (238, -36212), (242, 17208), (245, -24879), (273, 8604), (275, 8604), (286, -8604), (325, -8604), (357, -8604), (363, -8604), (385, -53420), (429, 8604), (442, -17208), (455, 16275), (507, -8604), (663, 8604), (845, 8604)] := by
  change add (mul [(1, 24879)] (minor tbl 0x5215320)) (sumTerms tbl tail_44) = _
  rw [minor_43, value_44] <;> decide +kernel
private def tail_42 : List WeightedMinor := (0x4215320, [(1, 15588)]) :: tail_43
private theorem value_42 : sumTerms tbl tail_42 = [(8, -279189), (12, 581175), (18, -133122), (20, 225781), (28, -30844), (30, 31701), (42, -139296), (44, 142000), (50, -34510), (52, -263938), (63, 24879), (66, -372888), (68, -80558), (70, 70048), (78, -32015), (98, 49758), (99, 53420), (102, 119981), (105, 8604), (110, 89632), (117, -24879), (130, 56255), (154, 143982), (170, -17678), (175, -15588), (182, 3662), (195, -8604), (231, 15588), (238, -36212), (242, 17208), (245, -24879), (273, 8604), (275, 8604), (286, -8604), (325, -8604), (357, -8604), (363, -8604), (385, -53420), (429, 8604), (442, -17208), (455, 16275), (507, -8604), (663, 8604), (845, 8604)] := by
  change add (mul [(1, 15588)] (minor tbl 0x4215320)) (sumTerms tbl tail_43) = _
  rw [minor_42, value_43] <;> decide +kernel
private def tail_41 : List WeightedMinor := (0x6414320, [(1, 12696)]) :: tail_42
private theorem value_41 : sumTerms tbl tail_41 = [(8, -279189), (12, 555783), (18, -133122), (20, 238477), (28, -30844), (30, 57093), (42, -139296), (44, 129304), (50, -47206), (52, -263938), (63, 24879), (66, -372888), (68, -55166), (70, 70048), (78, -32015), (98, 49758), (99, 53420), (102, 119981), (105, 8604), (110, 89632), (117, -24879), (130, 68951), (154, 143982), (170, -55766), (175, -15588), (182, 3662), (195, -8604), (231, 15588), (238, -36212), (242, 17208), (245, -24879), (273, 8604), (275, 8604), (286, -21300), (325, -21300), (357, -8604), (363, -8604), (374, 25392), (385, -53420), (425, 12696), (429, 21300), (442, -17208), (455, 16275), (507, -8604), (561, -12696), (663, 8604), (845, 8604)] := by
  change add (mul [(1, 12696)] (minor tbl 0x6414320)) (sumTerms tbl tail_42) = _
  rw [minor_41, value_42] <;> decide +kernel
private def tail_40 : List WeightedMinor := (0x5414320, [(1, 24192)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(8, -279189), (12, 604167), (18, -181506), (20, 286861), (28, -79228), (30, 81285), (42, -139296), (44, 80920), (50, -95590), (52, -263938), (63, 24879), (66, -324504), (68, -55166), (70, 118432), (78, 16369), (98, 49758), (99, 53420), (102, 119981), (105, 8604), (110, 89632), (117, -24879), (130, -27817), (154, 119790), (170, -55766), (175, -15588), (182, 3662), (195, -8604), (231, 15588), (238, -36212), (242, 17208), (245, -24879), (273, 8604), (275, 8604), (286, 27084), (325, 2892), (357, -8604), (363, -8604), (374, 25392), (385, -53420), (425, 12696), (429, -2892), (442, -17208), (455, 16275), (507, -8604), (561, -12696), (663, 8604), (845, 8604)] := by
  change add (mul [(1, 24192)] (minor tbl 0x5414320)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x6314320, [(1, 12696)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(8, -266493), (12, 578775), (18, -181506), (20, 274165), (28, -79228), (30, 106677), (42, -139296), (44, 80920), (50, -95590), (52, -251242), (63, 24879), (66, -311808), (68, -42470), (70, 118432), (78, 16369), (98, 49758), (99, 53420), (102, 119981), (105, 8604), (110, 102328), (117, -24879), (130, -40513), (154, 119790), (165, -12696), (170, -68462), (175, -15588), (182, 3662), (195, -8604), (231, 15588), (238, -36212), (242, 17208), (245, -24879), (273, 8604), (275, 8604), (286, 27084), (325, 2892), (357, -8604), (363, -8604), (385, -53420), (425, 12696), (429, -15588), (442, -17208), (455, 16275), (507, -8604), (663, 8604), (715, 12696), (845, 8604)] := by
  change add (mul [(1, 12696)] (minor tbl 0x6314320)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x5314320, [(1, -40724)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, -347941), (12, 456603), (18, -100058), (20, 355613), (28, 2220), (30, 106677), (42, -139296), (44, 80920), (50, -95590), (52, -169794), (63, 24879), (66, -148912), (68, -42470), (70, 36984), (78, -65079), (98, 49758), (99, 12696), (102, 119981), (105, 8604), (110, 20880), (117, -24879), (130, 211), (154, 38342), (165, -12696), (170, -68462), (175, -15588), (182, 3662), (195, -8604), (231, 15588), (238, -36212), (242, 17208), (245, -24879), (273, 8604), (275, 8604), (286, 27084), (325, 2892), (357, -8604), (363, -8604), (385, -12696), (425, 12696), (429, -15588), (442, -17208), (455, 16275), (507, -8604), (663, 8604), (715, 12696), (845, 8604)] := by
  change add (mul [(1, -40724)] (minor tbl 0x5314320)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x4314320, [(1, 8604)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, -330733), (12, 456603), (18, -100058), (20, 321197), (28, 2220), (30, 106677), (42, -139296), (44, 106732), (50, -78382), (52, -169794), (63, 24879), (66, -183328), (68, -42470), (70, 36984), (78, -65079), (98, 49758), (99, 12696), (102, 119981), (105, 8604), (110, 55296), (117, -24879), (130, 211), (154, 38342), (165, -12696), (170, -68462), (175, -15588), (182, 3662), (195, -8604), (231, 15588), (238, -36212), (245, -24879), (273, 8604), (286, 27084), (325, 2892), (357, -8604), (385, -12696), (425, 12696), (429, -15588), (442, -17208), (455, 16275), (507, -8604), (663, 8604), (715, 12696), (845, 8604)] := by
  change add (mul [(1, 8604)] (minor tbl 0x4314320)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x6516510, [(1, 21637)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, -374007), (12, 456603), (18, -100058), (20, 321197), (28, 45494), (30, 106677), (42, -139296), (44, 150006), (50, -78382), (52, -126520), (63, 24879), (66, -183328), (68, -42470), (70, 36984), (78, -65079), (98, 6484), (99, 12696), (102, 119981), (105, 8604), (110, 55296), (117, -24879), (130, 211), (154, 81616), (165, -12696), (170, -68462), (175, -15588), (182, 46936), (195, -8604), (231, 15588), (238, -36212), (242, -43274), (245, -24879), (273, 8604), (286, 70358), (325, 2892), (338, -43274), (357, -8604), (385, -12696), (425, 12696), (429, -15588), (442, -17208), (455, 16275), (507, -8604), (663, 8604), (715, 12696), (845, 8604)] := by
  change add (mul [(1, 21637)] (minor tbl 0x6516510)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x5416510, [(1, -93874)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, -374007), (12, 456603), (18, -100058), (20, 321197), (28, 45494), (30, 106677), (42, -139296), (44, 431628), (50, -78382), (52, -32646), (63, 24879), (66, -183328), (68, -324092), (70, 36984), (78, -65079), (98, 6484), (99, 12696), (102, 119981), (105, 8604), (110, 55296), (117, -24879), (130, 211), (154, 81616), (165, -12696), (170, -68462), (175, -15588), (182, 140810), (195, -8604), (231, 15588), (238, -36212), (242, -43274), (245, -24879), (273, 8604), (286, -117390), (325, 2892), (338, 50600), (357, -8604), (385, -12696), (425, 12696), (429, -15588), (442, -17208), (455, 16275), (507, -8604), (663, 8604), (715, 12696), (845, 8604)] := by
  change add (mul [(1, -93874)] (minor tbl 0x5416510)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x5316510, [(1, 91006)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, -283001), (12, 365597), (18, -100058), (20, 230191), (28, -136518), (30, 106677), (42, -230302), (44, 249616), (50, -78382), (52, 58360), (63, 24879), (66, -1316), (68, -51074), (70, 218996), (78, -156085), (98, 6484), (99, 12696), (102, 119981), (105, 8604), (110, -35710), (117, -24879), (130, -90795), (154, 81616), (165, -12696), (170, -68462), (175, -15588), (182, 140810), (195, -8604), (231, 15588), (238, -36212), (242, -43274), (245, -24879), (273, 8604), (286, -117390), (325, 2892), (338, 50600), (357, -8604), (385, -12696), (425, 12696), (429, -15588), (442, -17208), (455, 16275), (507, -8604), (663, 8604), (715, 12696), (845, 8604)] := by
  change add (mul [(1, 91006)] (minor tbl 0x5316510)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x5216510, [(1, -61235)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, -344236), (12, 243127), (18, -100058), (20, 230191), (28, 47187), (30, 106677), (42, -352772), (44, 372086), (50, -78382), (52, -2875), (63, 24879), (66, 59919), (68, -51074), (70, 218996), (78, -94850), (98, 67719), (99, 12696), (102, 119981), (105, 8604), (110, -35710), (117, -24879), (130, -90795), (154, -40854), (165, -12696), (170, -68462), (175, -15588), (182, 202045), (195, -8604), (231, 15588), (238, -36212), (242, -43274), (245, -24879), (273, 8604), (286, -117390), (325, 2892), (338, 50600), (357, -8604), (385, -12696), (425, 12696), (429, -15588), (442, -17208), (455, 16275), (507, -8604), (663, 8604), (715, 12696), (845, 8604)] := by
  change add (mul [(1, -61235)] (minor tbl 0x5216510)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x5416410, [(1, -51204)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, -344236), (12, 243127), (18, -100058), (20, 230191), (28, 47187), (30, 106677), (42, -352772), (44, 525698), (50, -78382), (52, -54079), (63, 24879), (66, 59919), (68, -204686), (70, 218996), (78, -94850), (98, 67719), (99, 12696), (102, 119981), (105, 8604), (110, -35710), (117, -24879), (130, -90795), (154, -40854), (165, -12696), (170, -68462), (175, -15588), (182, 150841), (195, -8604), (231, 15588), (238, -36212), (242, -43274), (245, -24879), (273, 8604), (286, -117390), (325, 2892), (338, -604), (357, -8604), (385, -12696), (425, 12696), (429, -15588), (442, 85200), (455, 16275), (507, -8604), (663, 8604), (715, 12696), (845, 8604)] := by
  change add (mul [(1, -51204)] (minor tbl 0x5416410)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x5316410, [(1, 42600)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -301636), (12, 243127), (18, -100058), (20, 187591), (28, -38013), (30, 106677), (42, -352772), (44, 397898), (50, -78382), (52, -11479), (63, 24879), (66, 59919), (68, -76886), (70, 304196), (78, -94850), (98, 67719), (99, 12696), (102, 119981), (105, 8604), (110, -78310), (117, -24879), (130, -90795), (154, -83454), (165, -12696), (170, -68462), (175, -15588), (182, 236041), (195, -8604), (231, 15588), (238, -36212), (242, 41926), (245, -24879), (273, 8604), (286, -159990), (325, 2892), (338, -604), (357, -8604), (385, -12696), (425, 12696), (429, -15588), (455, -26325), (507, -8604), (663, 8604), (715, 12696), (845, 51204)] := by
  change add (mul [(1, 42600)] (minor tbl 0x5316410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x4316410, [(1, -12696)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, -314332), (12, 243127), (18, -100058), (20, 200287), (28, -12621), (30, 106677), (42, -352772), (44, 410594), (50, -78382), (52, -24175), (63, 24879), (66, 59919), (68, -89582), (70, 278804), (78, -94850), (98, 67719), (99, 12696), (102, 119981), (105, 8604), (110, -78310), (117, -24879), (130, -78099), (154, -70758), (165, -12696), (170, -55766), (175, -15588), (182, 236041), (195, -8604), (231, 15588), (238, -36212), (242, 41926), (245, -24879), (273, 8604), (286, -147294), (325, 2892), (338, -604), (357, -8604), (374, -25392), (385, -12696), (425, 12696), (429, -15588), (455, -26325), (507, -8604), (663, 8604), (715, 12696), (845, 51204)] := by
  change add (mul [(1, -12696)] (minor tbl 0x4316410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x6216410, [(1, -29904)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -284428), (12, 243127), (18, -100058), (20, 170383), (28, -42525), (30, 106677), (42, -412580), (44, 410594), (50, -78382), (52, -83983), (63, 24879), (66, 59919), (68, -89582), (70, 338612), (78, -124754), (98, 127527), (99, 12696), (102, 149885), (105, 8604), (110, -78310), (117, -24879), (130, -18291), (154, -70758), (165, -12696), (170, -55766), (175, -15588), (182, 206137), (195, -8604), (231, 15588), (238, -96020), (242, 41926), (245, -54783), (273, -21300), (286, -147294), (325, 2892), (338, 29300), (357, 21300), (374, -25392), (385, -12696), (425, 12696), (429, -15588), (455, 33483), (507, 21300), (663, -21300), (715, 12696), (845, 21300)] := by
  change add (mul [(1, -29904)] (minor tbl 0x6216410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x5216410, [(1, -42600)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -327028), (12, 157927), (18, -100058), (20, 212983), (28, 42675), (30, 106677), (42, -497780), (44, 495794), (50, -78382), (52, -126583), (63, 24879), (66, 102519), (68, -89582), (70, 381212), (78, -39554), (98, 127527), (99, 12696), (102, 149885), (105, 8604), (110, -163510), (117, -24879), (130, 24309), (154, -70758), (165, -12696), (170, -55766), (175, -15588), (182, 120937), (195, -8604), (231, 15588), (238, -96020), (242, 41926), (245, -54783), (273, 21300), (286, -147294), (325, 2892), (338, 29300), (357, 21300), (374, -25392), (385, -12696), (425, 12696), (429, -15588), (455, 33483), (507, -21300), (663, -21300), (715, 12696), (845, 21300)] := by
  change add (mul [(1, -42600)] (minor tbl 0x5216410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x4216410, [(1, -50457)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -377485), (12, 57013), (18, -100058), (20, 263440), (28, 143589), (30, 106677), (42, -598694), (44, 495794), (50, -78382), (52, -177040), (63, 24879), (66, 102519), (68, 11332), (70, 431669), (78, 10903), (98, 127527), (99, 12696), (102, 200342), (105, 8604), (110, -163510), (117, -24879), (130, 74766), (154, -70758), (165, -12696), (170, -156680), (175, -15588), (182, 120937), (195, -8604), (231, 15588), (238, -96020), (242, 41926), (245, -54783), (273, 21300), (286, -147294), (325, 2892), (338, 29300), (357, 21300), (374, -25392), (385, -12696), (425, 12696), (429, -15588), (455, 33483), (507, -21300), (663, -21300), (715, 12696), (845, 21300)] := by
  change add (mul [(1, -50457)] (minor tbl 0x4216410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x5415410, [(1, 25300)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -377485), (12, 57013), (18, -100058), (20, 263440), (28, 143589), (30, 106677), (42, -598694), (44, 495794), (50, -78382), (52, -25240), (63, 24879), (66, 102519), (68, 11332), (70, 431669), (78, 10903), (98, 127527), (99, 12696), (102, 200342), (105, 8604), (110, -163510), (117, -24879), (130, 74766), (154, -70758), (165, -12696), (170, -156680), (175, -15588), (182, 120937), (195, -8604), (231, 15588), (238, -96020), (242, 41926), (245, -54783), (273, 21300), (286, -147294), (325, 2892), (338, -21300), (357, 21300), (374, -25392), (385, -12696), (425, 12696), (429, -15588), (455, 33483), (507, -21300), (663, -21300), (715, 12696), (845, 21300)] := by
  change add (mul [(1, 25300)] (minor tbl 0x5415410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x6315410, [(1, 62024)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, -377485), (12, 119037), (18, -100058), (20, 263440), (28, 143589), (30, 106677), (42, -536670), (44, 309722), (50, -78382), (52, -25240), (63, 24879), (66, 102519), (68, 135380), (70, 431669), (78, 72927), (98, 127527), (99, 12696), (102, 76294), (105, 8604), (110, -225534), (117, -24879), (130, 74766), (154, -132782), (165, -12696), (170, -94656), (175, -15588), (182, 120937), (195, -8604), (231, 15588), (238, -96020), (242, 165974), (245, -54783), (273, 21300), (286, -209318), (325, 2892), (338, -21300), (357, 21300), (374, -25392), (385, -12696), (425, 12696), (429, -15588), (455, 33483), (507, -21300), (663, -21300), (715, 12696), (845, 21300)] := by
  change add (mul [(1, 62024)] (minor tbl 0x6315410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5315410, [(1, 42813)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, -377485), (12, 247476), (18, -100058), (20, 263440), (28, 143589), (30, 106677), (42, -536670), (44, 181283), (50, -78382), (52, 60386), (63, 24879), (66, 102519), (68, 135380), (70, 431669), (78, -12699), (98, 127527), (99, 12696), (102, 76294), (105, 8604), (110, -225534), (117, -24879), (130, 117579), (154, -132782), (165, -12696), (170, -94656), (175, -15588), (182, 120937), (195, -8604), (231, 15588), (238, -96020), (242, 165974), (245, -54783), (273, 21300), (286, -209318), (325, 2892), (338, -21300), (357, 21300), (374, -25392), (385, -12696), (425, 12696), (429, -15588), (455, 33483), (507, -21300), (663, -21300), (715, 12696), (845, 21300)] := by
  change add (mul [(1, 42813)] (minor tbl 0x5315410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x4315410, [(1, 104659)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, -377485), (12, 561453), (18, -100058), (20, 263440), (28, 143589), (30, 106677), (42, -536670), (44, -132694), (50, -78382), (52, -148932), (63, 24879), (66, 102519), (68, 135380), (70, 431669), (78, -12699), (98, 127527), (99, 12696), (102, 76294), (105, 8604), (110, -225534), (117, -24879), (130, 12920), (154, -132782), (165, -12696), (170, -94656), (175, -15588), (182, 120937), (195, -8604), (231, 15588), (238, -96020), (242, 165974), (245, -54783), (273, 21300), (325, 2892), (338, -21300), (357, 21300), (374, -25392), (385, -12696), (425, 12696), (429, -15588), (455, 33483), (507, -21300), (663, -21300), (715, 12696), (845, 21300)] := by
  change add (mul [(1, 104659)] (minor tbl 0x4315410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x6215410, [(1, 28073)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, -377485), (12, 561453), (18, -100058), (20, 235367), (28, 171662), (30, 106677), (42, -536670), (44, -188840), (50, -78382), (52, -148932), (63, 24879), (66, 74446), (68, 191526), (70, 403596), (78, -12699), (98, 155600), (99, 12696), (102, 104367), (105, 8604), (110, -169388), (117, -24879), (130, -15153), (154, -132782), (165, -12696), (170, -94656), (175, -15588), (182, 149010), (195, -8604), (231, 15588), (238, -152166), (242, 165974), (245, -54783), (273, 21300), (325, 2892), (338, -21300), (357, 21300), (374, -25392), (385, -12696), (425, 12696), (429, -15588), (455, 33483), (507, -21300), (663, -21300), (715, 12696), (845, 21300)] := by
  change add (mul [(1, 28073)] (minor tbl 0x6215410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x5215410, [(1, 53205)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, -377485), (12, 561453), (18, -100058), (20, 75752), (28, 331277), (30, 106677), (42, -536670), (44, -188840), (50, -78382), (52, -42522), (63, 24879), (66, 74446), (68, 191526), (70, 403596), (78, 40506), (98, 155600), (99, 12696), (102, 104367), (105, 8604), (110, -169388), (117, -24879), (130, -15153), (154, -132782), (165, -12696), (170, -94656), (175, -15588), (182, 42600), (195, -8604), (231, 15588), (238, -152166), (242, 165974), (245, -54783), (273, 21300), (325, 2892), (338, -21300), (357, 21300), (374, -25392), (385, -12696), (425, 12696), (429, -15588), (455, 33483), (507, -21300), (663, -21300), (715, 12696), (845, 21300)] := by
  change add (mul [(1, 53205)] (minor tbl 0x5215410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x4215410, [(1, 39)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, -377485), (12, 561453), (18, -100058), (20, 75635), (28, 331394), (30, 106677), (42, -536670), (44, -188840), (50, -78382), (52, -42600), (63, 24879), (66, 74446), (68, 191526), (70, 403596), (78, 40467), (98, 155600), (99, 12696), (102, 104367), (105, 8604), (110, -169388), (117, -24879), (130, -15075), (154, -132782), (165, -12696), (170, -94656), (175, -15588), (182, 42600), (195, -8604), (231, 15588), (238, -152166), (242, 165974), (245, -54783), (273, 21300), (325, 2892), (338, -21300), (357, 21300), (374, -25392), (385, -12696), (425, 12696), (429, -15588), (455, 33483), (507, -21300), (663, -21300), (715, 12696), (845, 21300)] := by
  change add (mul [(1, 39)] (minor tbl 0x4215410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x4316310, [(1, -12696)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, -377485), (12, 561453), (18, -100058), (20, 62939), (28, 356786), (30, 106677), (42, -536670), (44, -188840), (50, -65686), (52, -42600), (63, 24879), (66, 74446), (68, 166134), (70, 378204), (78, 40467), (98, 155600), (99, 12696), (102, 104367), (105, 8604), (110, -182084), (117, -24879), (130, -27771), (154, -158174), (165, -12696), (170, -56568), (175, -15588), (182, 42600), (195, -8604), (231, 15588), (238, -152166), (242, 165974), (245, -54783), (273, 21300), (325, 15588), (338, -21300), (357, 21300), (429, -15588), (455, 33483), (507, -21300), (663, -21300), (845, 21300)] := by
  change add (mul [(1, -12696)] (minor tbl 0x4316310)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x6216310, [(1, 21300)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, -356185), (12, 540153), (18, -100058), (20, 41639), (28, 314186), (30, 127977), (42, -472770), (44, -188840), (50, -65686), (52, -85200), (63, 24879), (66, 74446), (68, 166134), (70, 399504), (78, 83067), (98, 134300), (99, 12696), (102, 83067), (105, -12696), (110, -182084), (117, -24879), (130, 14829), (154, -158174), (165, -12696), (170, -56568), (175, -15588), (195, -29904), (231, 15588), (238, -109566), (242, 165974), (245, -54783), (273, 42600), (325, 15588), (429, -15588), (455, 54783), (507, -42600)] := by
  change add (mul [(1, 21300)] (minor tbl 0x6216310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x5216310, [(1, 67479)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, -423664), (12, 675111), (18, -167537), (20, 109118), (28, 111749), (30, 127977), (42, -202854), (44, -53882), (50, -65686), (52, -152679), (63, -42600), (66, -60512), (68, 166134), (70, 399504), (78, 83067), (98, 134300), (99, 12696), (102, 83067), (105, -12696), (110, -317042), (117, 42600), (130, 82308), (154, -158174), (165, 54783), (170, -56568), (175, -15588), (195, -97383), (231, 15588), (238, -109566), (242, 165974), (245, -54783), (273, 42600), (325, 15588), (429, -15588), (455, 54783), (507, -42600)] := by
  change add (mul [(1, 67479)] (minor tbl 0x5216310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x4216310, [(1, 15588)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, -439252), (12, 706287), (18, -167537), (20, 124706), (28, 64985), (30, 127977), (42, -171678), (44, -53882), (50, -65686), (52, -168267), (63, -42600), (66, -76100), (68, 197310), (70, 399504), (78, 83067), (98, 134300), (99, 12696), (102, 51891), (105, -12696), (110, -317042), (117, 42600), (130, 97896), (154, -126998), (165, 54783), (170, -87744), (175, -15588), (195, -112971), (238, -109566), (242, 165974), (245, -54783), (255, 15588), (273, 42600), (325, 15588), (455, 54783), (507, -42600)] := by
  change add (mul [(1, 15588)] (minor tbl 0x4216310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x3216310, [(1, 12696)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, -439252), (12, 706287), (18, -167537), (20, 112010), (28, 39593), (30, 166065), (42, -146286), (44, -53882), (50, -52990), (52, -168267), (63, -42600), (66, -76100), (68, 222702), (70, 386808), (75, -12696), (78, 83067), (98, 134300), (99, 12696), (102, 26499), (105, -12696), (110, -317042), (117, 42600), (130, 85200), (154, -126998), (165, 54783), (170, -113136), (175, -15588), (195, -125667), (238, -109566), (242, 165974), (245, -54783), (255, 28284), (273, 42600), (325, 28284), (455, 54783), (507, -42600)] := by
  change add (mul [(1, 12696)] (minor tbl 0x3216310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x6215310, [(1, -54783)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -384469), (12, 651504), (18, -167537), (20, 112010), (28, 203942), (30, 220848), (42, -146286), (44, -163448), (50, -52990), (52, -113484), (63, -42600), (66, 33466), (68, 113136), (70, 222459), (75, -12696), (78, 28284), (98, 24734), (99, 12696), (102, -28284), (105, -12696), (110, -207476), (117, 42600), (130, 85200), (154, -126998), (170, -113136), (175, -15588), (195, -70884), (242, 165974), (255, 28284), (273, 42600), (325, 28284), (507, -42600)] := by
  change add (mul [(1, -54783)] (minor tbl 0x6215310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x5215310, [(1, -131024)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 270651), (12, 127408), (18, -298561), (20, -150038), (28, -58106), (30, 482896), (42, 115762), (44, -163448), (50, -52990), (52, -113484), (63, -42600), (66, 33466), (68, 113136), (70, 91435), (75, -12696), (78, 28284), (98, 24734), (99, 12696), (102, -28284), (105, -12696), (110, -207476), (117, 42600), (130, 85200), (154, -126998), (170, -113136), (175, -15588), (195, -70884), (242, 165974), (255, 28284), (273, 42600), (325, 28284), (507, -42600)] := by
  change add (mul [(1, -131024)] (minor tbl 0x5215310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4215310, [(1, -63499)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 588146), (12, 410), (18, -298561), (20, -277036), (28, -185104), (30, 609894), (42, 115762), (44, -290446), (50, -52990), (52, -240482), (63, -42600), (66, -30033), (68, 113136), (70, 27936), (75, -12696), (78, 155282), (98, 24734), (99, 12696), (102, -28284), (105, -12696), (110, -207476), (117, 42600), (130, 212198), (170, -113136), (175, -15588), (195, -134383), (242, 165974), (255, 28284), (273, 42600), (325, 28284), (507, -42600)] := by
  change add (mul [(1, -63499)] (minor tbl 0x4215310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x3215310, [(1, 12696)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 562754), (12, 51194), (18, -323953), (20, -315124), (28, -185104), (30, 559110), (42, 115762), (44, -290446), (45, 12696), (50, -27598), (52, -240482), (63, -42600), (66, -30033), (68, 113136), (70, 78720), (75, -12696), (78, 155282), (98, 24734), (99, 12696), (102, -28284), (105, -12696), (110, -207476), (117, 42600), (130, 212198), (170, -113136), (175, -28284), (195, -134383), (242, 165974), (255, 28284), (273, 42600), (325, 28284), (507, -42600)] := by
  change add (mul [(1, 12696)] (minor tbl 0x3215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4314310, [(1, 82987)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 396780), (12, 51194), (18, -323953), (20, 16824), (28, -185104), (30, 559110), (42, 115762), (44, 41502), (45, 12696), (50, -193572), (52, -240482), (63, -42600), (66, -30033), (68, 113136), (70, 78720), (75, -12696), (78, 155282), (98, 24734), (99, 12696), (102, -28284), (105, -12696), (110, -41502), (117, 42600), (130, 212198), (170, -113136), (175, -28284), (195, -134383), (255, 28284), (273, 42600), (325, 28284), (507, -42600)] := by
  change add (mul [(1, 82987)] (minor tbl 0x4314310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x6214310, [(1, -28284)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 425064), (12, 22910), (18, -323953), (20, 16824), (28, -100252), (30, 587394), (42, 115762), (44, 41502), (45, 12696), (50, -221856), (52, -212198), (63, -42600), (66, -30033), (70, -34416), (75, -12696), (78, 126998), (98, 24734), (99, 12696), (105, -12696), (110, -41502), (117, 42600), (130, 212198), (195, -106099), (273, 42600), (507, -42600)] := by
  change add (mul [(1, -28284)] (minor tbl 0x6214310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x5214310, [(1, 106099)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, -105431), (12, 447306), (18, -217854), (20, 441220), (28, -100252), (30, 162998), (42, 115762), (44, 41502), (45, 12696), (50, -115757), (63, -42600), (66, -30033), (70, -34416), (75, -12696), (78, -85200), (98, 24734), (99, 12696), (105, -12696), (110, -41502), (117, 42600), (273, 42600), (507, -42600)] := by
  change add (mul [(1, 106099)] (minor tbl 0x5214310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x4214310, [(1, -20751)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, -1676), (12, 405804), (18, -217854), (20, 358216), (28, -100252), (30, 204500), (42, 115762), (45, 12696), (50, -136508), (63, -42600), (66, -50784), (70, -34416), (75, -12696), (78, -85200), (98, 24734), (99, 12696), (105, -12696), (117, 42600), (273, 42600), (507, -42600)] := by
  change add (mul [(1, -20751)] (minor tbl 0x4214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x6216210, [(1, -21300)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, -1676), (12, 448404), (18, -217854), (20, 358216), (28, -100252), (30, 204500), (42, -12038), (45, 12696), (50, -136508), (66, -50784), (70, -34416), (75, -12696), (78, -170400), (98, 67334), (99, 12696), (105, -12696), (117, 42600)] := by
  change add (mul [(1, -21300)] (minor tbl 0x6216210)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4216210, [(1, -12696)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -1676), (12, 410316), (18, -217854), (20, 358216), (28, -74860), (30, 217196), (42, -37430), (45, 12696), (50, -136508), (66, -50784), (70, -59808), (75, -12696), (78, -183096), (98, 67334), (99, 12696), (102, 50784), (117, 55296), (153, -12696), (195, -12696)] := by
  change add (mul [(1, -12696)] (minor tbl 0x4216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x3216210, [(1, 12696)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -1676), (12, 397620), (18, -205158), (20, 358216), (28, -49468), (30, 255284), (42, -24734), (50, -136508), (66, -50784), (70, -85200), (75, -12696), (78, -170400), (98, 67334), (99, 12696), (117, 42600)] := by
  change add (mul [(1, 12696)] (minor tbl 0x3216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x5215210, [(1, 33667)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, -69010), (12, 532288), (18, -272492), (20, 358216), (28, 85200), (30, 255284), (42, 42600), (50, -136508), (66, -50784), (70, -85200), (75, -12696), (78, -170400), (99, 12696), (117, 42600)] := by
  change add (mul [(1, 33667)] (minor tbl 0x5215210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x4215210, [(1, -42600)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 16190), (12, 361888), (18, -187292), (20, 273016), (30, 212684), (50, -136508), (66, -50784), (75, -12696), (99, 12696)] := by
  change add (mul [(1, -42600)] (minor tbl 0x4215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, -12696)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, -9202), (12, 323800), (18, -161900), (20, 323800), (30, 161900), (50, -161900)] := by
  change add (mul [(1, -12696)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -80950)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 152698)] := by
  change add (mul [(1, -80950)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x4d7185a0c0468000, scale := 152698,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 152698) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes531664

#print axioms Core4Spokes531664.all_checked
#print axioms Core4Spokes531664.no_realization

namespace Core4Spokes532664

private abbrev tbl := table 7 7 0x4d7189a0c0468000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(8, 2), (12, 3), (18, -2), (20, -4), (30, 4), (50, 2), (66, -4), (75, -1), (99, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x3216210 = [(12, 1), (18, -1), (20, -2), (28, 2), (30, 3), (42, 1), (50, 2), (70, -2), (75, -1), (78, 1), (102, -4), (117, -1), (153, 1), (195, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x4216210 = [(12, 1), (18, -1), (20, 2), (28, -2), (30, 2), (42, 2), (50, -2), (70, 2), (78, 1), (102, -4), (105, -1), (117, -1), (153, 1), (195, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x3214310 = [(8, -2), (12, 2), (20, -3), (30, -2), (44, 2), (50, 6), (66, -2), (110, -2), (125, -1), (165, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x6214310 = [(8, -1), (12, 1), (28, -3), (30, -1), (50, 1), (52, -1), (68, 4), (70, 4), (78, 1), (102, -1), (170, -4), (175, -1), (195, -1), (255, 1), (325, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x6215310 = [(8, -1), (12, 1), (28, -3), (30, -1), (44, 2), (52, -1), (66, -2), (68, 2), (70, 3), (78, 1), (98, 2), (102, 1), (110, -2), (165, 1), (195, -1), (238, -2), (245, -1), (455, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x3216310 = [(20, -1), (28, -2), (30, -1), (42, 2), (50, 5), (68, 2), (70, -1), (102, -2), (125, -1), (130, -1), (170, -2), (195, -1), (255, 1), (325, 1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x4216310 = [(8, -1), (20, 3), (28, -3), (30, -1), (42, 2), (50, 1), (52, -1), (66, 1), (68, 2), (102, -2), (110, -2), (130, 1), (154, 2), (170, -2), (195, -1), (231, -1), (255, 1), (429, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x5216310 = [(8, -1), (18, 1), (20, 3), (28, -3), (30, -3), (42, 4), (44, 2), (50, 1), (52, -1), (63, -1), (66, -2), (110, -2), (117, 1), (130, 1), (165, 1), (195, -1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x4316310 = [(20, 1), (28, -2), (50, -1), (68, 2), (70, 2), (110, 1), (130, 1), (154, 2), (170, -3), (325, -1), (374, -2), (385, -1), (425, 1), (715, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x5316310 = [(20, 1), (28, -2), (30, 1), (42, 2), (50, -1), (68, 2), (70, 2), (102, -2), (105, -1), (110, -4), (130, 1), (170, 1), (195, 1), (275, 1), (325, -1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x6215410 = [(20, -1), (28, 1), (44, -2), (66, -1), (68, 2), (70, -1), (98, 1), (102, 1), (110, 2), (130, -1), (182, 1), (238, -2)] := by decide +kernel
private theorem minor_22 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_23 : minor tbl 0x6315410 = [(12, 1), (42, 1), (44, -3), (68, 2), (78, 1), (102, -2), (110, -1), (154, -1), (170, 1), (242, 2), (286, -1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_25 : minor tbl 0x4216410 = [(8, 1), (12, -1), (20, 2), (28, -2), (42, 2), (52, 1), (68, -2), (70, -1), (78, -1), (102, -1), (130, -1), (170, 2)] := by decide +kernel
private theorem minor_26 : minor tbl 0x6216410 = [(8, -1), (12, -1), (20, 2), (28, 1), (42, 1), (52, 2), (70, -1), (98, -2), (102, 1), (130, -1), (170, -2), (182, 1), (238, 2), (245, 1), (273, 1), (338, -1), (357, -1), (455, -2), (507, -1), (663, 1), (845, 1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x4316410 = [(8, 1), (20, -1), (28, -2), (44, -1), (52, 1), (68, 1), (70, 2), (130, -1), (154, -1), (170, -1), (286, -1), (374, 2)] := by decide +kernel
private theorem minor_28 : minor tbl 0x5416410 = [(44, -3), (52, 1), (68, 3), (182, 1), (338, 1), (442, -2)] := by decide +kernel
private theorem minor_29 : minor tbl 0x5216510 = [(8, 1), (12, -1), (20, 3), (28, -3), (42, 2), (44, -2), (52, 1), (66, -1), (78, -1), (98, -1), (154, 2), (182, -1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5316510 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, -1), (44, -2), (52, 1), (66, 2), (68, 3), (70, 2), (78, -1), (110, -1), (130, -1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x5416510 = [(44, -3), (52, -1), (68, 3), (182, -1), (286, 2), (338, -1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x6516510 = [(8, -2), (28, 2), (44, 2), (52, 2), (98, -2), (154, 2), (182, 2), (242, -2), (286, 2), (338, -2)] := by decide +kernel
private theorem minor_33 : minor tbl 0x4314320 = [(8, 2), (20, -4), (44, 3), (50, 2), (66, -4), (110, 4), (242, -2), (275, -1), (363, 1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x5314320 = [(8, 2), (12, 3), (18, -2), (20, -2), (28, -2), (52, -2), (66, -4), (70, 2), (78, 2), (99, 1), (110, 2), (130, -1), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x6314320 = [(8, 1), (20, -3), (50, 2), (52, 1), (66, -1), (68, 1), (110, 3), (130, -1), (170, -1), (275, -1), (374, -2), (429, -1), (561, 1), (715, 1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x5414320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, 2), (130, -4), (154, -1), (286, 2), (325, 1), (429, -1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x6414320 = [(20, -1), (44, -1), (50, 1), (66, 1), (68, 2), (110, -1), (130, 1), (170, -3), (286, -1), (325, -1), (374, 2), (425, 1), (429, 1), (561, -1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x4215320 = [(8, -2), (12, 2), (20, -3), (42, -2), (44, 2), (50, 2), (52, 2), (66, -2), (70, 4), (78, 1), (130, -2), (154, -2), (175, -1), (231, 1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x5215320 = [(8, -2), (12, 4), (18, -2), (28, -3), (42, -4), (63, 1), (70, 4), (98, 2), (245, -1)] := by decide +kernel
private theorem minor_40 : minor tbl 0x6215320 = [(8, -1), (12, 1), (20, -3), (42, -1), (44, 2), (50, 2), (52, -1), (66, 1), (68, 2), (70, 3), (78, 1), (102, -2), (110, -2), (175, -1), (238, -2), (273, -1), (357, 1), (455, 1)] := by decide +kernel
private theorem minor_41 : minor tbl 0x5415320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, -4), (117, 1), (130, 2), (154, -1), (182, 2), (455, -1)] := by decide +kernel
private theorem minor_42 : minor tbl 0x6415320 = [(20, -1), (44, -1), (50, 1), (66, 3), (68, 2), (78, -1), (102, -2), (110, -5), (130, 4), (170, 1), (242, 2), (275, 1), (286, -1), (325, -2), (363, -1), (429, 1), (442, -2), (507, -1), (663, 1), (845, 1)] := by decide +kernel
private theorem minor_43 : minor tbl 0x6515320 = [(12, -1), (18, 1), (20, -2), (28, 1), (30, -1), (50, 2), (66, 4), (68, 2), (70, -1), (78, -1), (99, -1), (102, -2), (110, -2), (117, 1), (154, -2), (182, 1), (238, 1), (385, 1), (455, -1)] := by decide +kernel
private theorem minor_44 : minor tbl 0x4325320 = [(8, -2), (12, 2), (20, 2), (28, 2), (30, 1), (44, 2), (52, -3), (66, -2), (70, -2), (154, 1)] := by decide +kernel
private theorem minor_45 : minor tbl 0x3216320 = [(8, -1), (12, 1), (20, 3), (28, -3), (30, -2), (50, 1), (52, -1), (68, 2), (78, 1), (102, 1), (130, 1), (170, -2)] := by decide +kernel

private def tail_46 : List WeightedMinor := []
private theorem value_46 : sumTerms tbl tail_46 = [] := rfl
private def tail_45 : List WeightedMinor := (0x3216320, [(1, -197)]) :: tail_46
private theorem value_45 : sumTerms tbl tail_45 = [(8, 197), (12, -197), (20, -591), (28, 591), (30, 394), (50, -197), (52, 197), (68, -394), (78, -197), (102, -197), (130, -197), (170, 394)] := by
  change add (mul [(1, -197)] (minor tbl 0x3216320)) (sumTerms tbl tail_46) = _
  rw [minor_45, value_46] <;> decide +kernel
private def tail_44 : List WeightedMinor := (0x4325320, [(1, 403)]) :: tail_45
private theorem value_44 : sumTerms tbl tail_44 = [(8, -609), (12, 609), (20, 215), (28, 1397), (30, 797), (44, 806), (50, -197), (52, -1012), (66, -806), (68, -394), (70, -806), (78, -197), (102, -197), (130, -197), (154, 403), (170, 394)] := by
  change add (mul [(1, 403)] (minor tbl 0x4325320)) (sumTerms tbl tail_45) = _
  rw [minor_44, value_45] <;> decide +kernel
private def tail_43 : List WeightedMinor := (0x6515320, [(1, -1020)]) :: tail_44
private theorem value_43 : sumTerms tbl tail_43 = [(8, -609), (12, 1629), (18, -1020), (20, 2255), (28, 377), (30, 1817), (44, 806), (50, -2237), (52, -1012), (66, -4886), (68, -2434), (70, 214), (78, 823), (99, 1020), (102, 1843), (110, 2040), (117, -1020), (130, -197), (154, 2443), (170, 394), (182, -1020), (238, -1020), (385, -1020), (455, 1020)] := by
  change add (mul [(1, -1020)] (minor tbl 0x6515320)) (sumTerms tbl tail_44) = _
  rw [minor_43, value_44] <;> decide +kernel
private def tail_42 : List WeightedMinor := (0x6415320, [(1, 342)]) :: tail_43
private theorem value_42 : sumTerms tbl tail_42 = [(8, -609), (12, 1629), (18, -1020), (20, 1913), (28, 377), (30, 1817), (44, 464), (50, -1895), (52, -1012), (66, -3860), (68, -1750), (70, 214), (78, 481), (99, 1020), (102, 1159), (110, 330), (117, -1020), (130, 1171), (154, 2443), (170, 736), (182, -1020), (238, -1020), (242, 684), (275, 342), (286, -342), (325, -684), (363, -342), (385, -1020), (429, 342), (442, -684), (455, 1020), (507, -342), (663, 342), (845, 342)] := by
  change add (mul [(1, 342)] (minor tbl 0x6415320)) (sumTerms tbl tail_43) = _
  rw [minor_42, value_43] <;> decide +kernel
private def tail_41 : List WeightedMinor := (0x5415320, [(1, 522)]) :: tail_42
private theorem value_41 : sumTerms tbl tail_41 = [(8, -609), (12, 2673), (18, -2064), (20, 2957), (28, -667), (30, 2339), (44, -580), (50, -2939), (52, -1012), (66, -2816), (68, -1750), (70, 1258), (78, -1607), (99, 1020), (102, 1159), (110, 330), (117, -498), (130, 2215), (154, 1921), (170, 736), (182, 24), (238, -1020), (242, 684), (275, 342), (286, -342), (325, -684), (363, -342), (385, -1020), (429, 342), (442, -684), (455, 498), (507, -342), (663, 342), (845, 342)] := by
  change add (mul [(1, 522)] (minor tbl 0x5415320)) (sumTerms tbl tail_42) = _
  rw [minor_41, value_42] <;> decide +kernel
private def tail_40 : List WeightedMinor := (0x6215320, [(1, -342)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(8, -267), (12, 2331), (18, -2064), (20, 3983), (28, -667), (30, 2339), (42, 342), (44, -1264), (50, -3623), (52, -670), (66, -3158), (68, -2434), (70, 232), (78, -1949), (99, 1020), (102, 1843), (110, 1014), (117, -498), (130, 2215), (154, 1921), (170, 736), (175, 342), (182, 24), (238, -336), (242, 684), (273, 342), (275, 342), (286, -342), (325, -684), (357, -342), (363, -342), (385, -1020), (429, 342), (442, -684), (455, 156), (507, -342), (663, 342), (845, 342)] := by
  change add (mul [(1, -342)] (minor tbl 0x6215320)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x5215320, [(1, 498)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(8, -1263), (12, 4323), (18, -3060), (20, 3983), (28, -2161), (30, 2339), (42, -1650), (44, -1264), (50, -3623), (52, -670), (63, 498), (66, -3158), (68, -2434), (70, 2224), (78, -1949), (98, 996), (99, 1020), (102, 1843), (110, 1014), (117, -498), (130, 2215), (154, 1921), (170, 736), (175, 342), (182, 24), (238, -336), (242, 684), (245, -498), (273, 342), (275, 342), (286, -342), (325, -684), (357, -342), (363, -342), (385, -1020), (429, 342), (442, -684), (455, 156), (507, -342), (663, 342), (845, 342)] := by
  change add (mul [(1, 498)] (minor tbl 0x5215320)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x4215320, [(1, 267)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, -1797), (12, 4857), (18, -3060), (20, 3182), (28, -2161), (30, 2339), (42, -2184), (44, -730), (50, -3089), (52, -136), (63, 498), (66, -3692), (68, -2434), (70, 3292), (78, -1682), (98, 996), (99, 1020), (102, 1843), (110, 1014), (117, -498), (130, 1681), (154, 1387), (170, 736), (175, 75), (182, 24), (231, 267), (238, -336), (242, 684), (245, -498), (273, 342), (275, 342), (286, -342), (325, -684), (357, -342), (363, -342), (385, -1020), (429, 342), (442, -684), (455, 156), (507, -342), (663, 342), (845, 342)] := by
  change add (mul [(1, 267)] (minor tbl 0x4215320)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x6414320, [(1, 336)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, -1797), (12, 4857), (18, -3060), (20, 2846), (28, -2161), (30, 2339), (42, -2184), (44, -1066), (50, -2753), (52, -136), (63, 498), (66, -3356), (68, -1762), (70, 3292), (78, -1682), (98, 996), (99, 1020), (102, 1843), (110, 678), (117, -498), (130, 2017), (154, 1387), (170, -272), (175, 75), (182, 24), (231, 267), (238, -336), (242, 684), (245, -498), (273, 342), (275, 342), (286, -678), (325, -1020), (357, -342), (363, -342), (374, 672), (385, -1020), (425, 336), (429, 678), (442, -684), (455, 156), (507, -342), (561, -336), (663, 342), (845, 342)] := by
  change add (mul [(1, 336)] (minor tbl 0x6414320)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x5414320, [(1, 609)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, -1797), (12, 6075), (18, -4278), (20, 4064), (28, -3379), (30, 2948), (42, -2184), (44, -2284), (50, -3971), (52, -136), (63, 498), (66, -2138), (68, -1762), (70, 4510), (78, -464), (98, 996), (99, 1020), (102, 1843), (110, 678), (117, -498), (130, -419), (154, 778), (170, -272), (175, 75), (182, 24), (231, 267), (238, -336), (242, 684), (245, -498), (273, 342), (275, 342), (286, 540), (325, -411), (357, -342), (363, -342), (374, 672), (385, -1020), (425, 336), (429, 69), (442, -684), (455, 156), (507, -342), (561, -336), (663, 342), (845, 342)] := by
  change add (mul [(1, 609)] (minor tbl 0x5414320)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x6314320, [(1, 336)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, -1461), (12, 6075), (18, -4278), (20, 3056), (28, -3379), (30, 2948), (42, -2184), (44, -2284), (50, -3299), (52, 200), (63, 498), (66, -2474), (68, -1426), (70, 4510), (78, -464), (98, 996), (99, 1020), (102, 1843), (110, 1686), (117, -498), (130, -755), (154, 778), (170, -608), (175, 75), (182, 24), (231, 267), (238, -336), (242, 684), (245, -498), (273, 342), (275, 6), (286, 540), (325, -411), (357, -342), (363, -342), (385, -1020), (425, 336), (429, -267), (442, -684), (455, 156), (507, -342), (663, 342), (715, 336), (845, 342)] := by
  change add (mul [(1, 336)] (minor tbl 0x6314320)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x5314320, [(1, -684)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, -2829), (12, 4023), (18, -2910), (20, 4424), (28, -2011), (30, 2948), (42, -2184), (44, -2284), (50, -3299), (52, 1568), (63, 498), (66, 262), (68, -1426), (70, 3142), (78, -1832), (98, 996), (99, 336), (102, 1843), (110, 318), (117, -498), (130, -71), (154, -590), (170, -608), (175, 75), (182, 24), (231, 267), (238, -336), (242, 684), (245, -498), (273, 342), (275, 6), (286, 540), (325, -411), (357, -342), (363, -342), (385, -336), (425, 336), (429, -267), (442, -684), (455, 156), (507, -342), (663, 342), (715, 336), (845, 342)] := by
  change add (mul [(1, -684)] (minor tbl 0x5314320)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x4314320, [(1, 342)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, -2145), (12, 4023), (18, -2910), (20, 3056), (28, -2011), (30, 2948), (42, -2184), (44, -1258), (50, -2615), (52, 1568), (63, 498), (66, -1106), (68, -1426), (70, 3142), (78, -1832), (98, 996), (99, 336), (102, 1843), (110, 1686), (117, -498), (130, -71), (154, -590), (170, -608), (175, 75), (182, 24), (231, 267), (238, -336), (245, -498), (273, 342), (275, -336), (286, 540), (325, -411), (357, -342), (385, -336), (425, 336), (429, -267), (442, -684), (455, 156), (507, -342), (663, 342), (715, 336), (845, 342)] := by
  change add (mul [(1, 342)] (minor tbl 0x4314320)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x6516510, [(1, -189)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, -1767), (12, 4023), (18, -2910), (20, 3056), (28, -2389), (30, 2948), (42, -2184), (44, -1636), (50, -2615), (52, 1190), (63, 498), (66, -1106), (68, -1426), (70, 3142), (78, -1832), (98, 1374), (99, 336), (102, 1843), (110, 1686), (117, -498), (130, -71), (154, -968), (170, -608), (175, 75), (182, -354), (231, 267), (238, -336), (242, 378), (245, -498), (273, 342), (275, -336), (286, 162), (325, -411), (338, 378), (357, -342), (385, -336), (425, 336), (429, -267), (442, -684), (455, 156), (507, -342), (663, 342), (715, 336), (845, 342)] := by
  change add (mul [(1, -189)] (minor tbl 0x6516510)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x5416510, [(1, -762)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -1767), (12, 4023), (18, -2910), (20, 3056), (28, -2389), (30, 2948), (42, -2184), (44, 650), (50, -2615), (52, 1952), (63, 498), (66, -1106), (68, -3712), (70, 3142), (78, -1832), (98, 1374), (99, 336), (102, 1843), (110, 1686), (117, -498), (130, -71), (154, -968), (170, -608), (175, 75), (182, 408), (231, 267), (238, -336), (242, 378), (245, -498), (273, 342), (275, -336), (286, -1362), (325, -411), (338, 1140), (357, -342), (385, -336), (425, 336), (429, -267), (442, -684), (455, 156), (507, -342), (663, 342), (715, 336), (845, 342)] := by
  change add (mul [(1, -762)] (minor tbl 0x5416510)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5316510, [(1, 648)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, -1119), (12, 3375), (18, -2910), (20, 2408), (28, -3685), (30, 2948), (42, -2832), (44, -646), (50, -2615), (52, 2600), (63, 498), (66, 190), (68, -1768), (70, 4438), (78, -2480), (98, 1374), (99, 336), (102, 1843), (110, 1038), (117, -498), (130, -719), (154, -968), (170, -608), (175, 75), (182, 408), (231, 267), (238, -336), (242, 378), (245, -498), (273, 342), (275, -336), (286, -1362), (325, -411), (338, 1140), (357, -342), (385, -336), (425, 336), (429, -267), (442, -684), (455, 156), (507, -342), (663, 342), (715, 336), (845, 342)] := by
  change add (mul [(1, 648)] (minor tbl 0x5316510)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x5216510, [(1, -18)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -1137), (12, 3393), (18, -2910), (20, 2354), (28, -3631), (30, 2948), (42, -2868), (44, -610), (50, -2615), (52, 2582), (63, 498), (66, 208), (68, -1768), (70, 4438), (78, -2462), (98, 1392), (99, 336), (102, 1843), (110, 1038), (117, -498), (130, -719), (154, -1004), (170, -608), (175, 75), (182, 426), (231, 267), (238, -336), (242, 378), (245, -498), (273, 342), (275, -336), (286, -1362), (325, -411), (338, 1140), (357, -342), (385, -336), (425, 336), (429, -267), (442, -684), (455, 156), (507, -342), (663, 342), (715, 336), (845, 342)] := by
  change add (mul [(1, -18)] (minor tbl 0x5216510)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x5416410, [(1, -342)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -1137), (12, 3393), (18, -2910), (20, 2354), (28, -3631), (30, 2948), (42, -2868), (44, 416), (50, -2615), (52, 2240), (63, 498), (66, 208), (68, -2794), (70, 4438), (78, -2462), (98, 1392), (99, 336), (102, 1843), (110, 1038), (117, -498), (130, -719), (154, -1004), (170, -608), (175, 75), (182, 84), (231, 267), (238, -336), (242, 378), (245, -498), (273, 342), (275, -336), (286, -1362), (325, -411), (338, 798), (357, -342), (385, -336), (425, 336), (429, -267), (455, 156), (507, -342), (663, 342), (715, 336), (845, 342)] := by
  change add (mul [(1, -342)] (minor tbl 0x5416410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x4316410, [(1, -336)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -1473), (12, 3393), (18, -2910), (20, 2690), (28, -2959), (30, 2948), (42, -2868), (44, 752), (50, -2615), (52, 1904), (63, 498), (66, 208), (68, -3130), (70, 3766), (78, -2462), (98, 1392), (99, 336), (102, 1843), (110, 1038), (117, -498), (130, -383), (154, -668), (170, -272), (175, 75), (182, 84), (231, 267), (238, -336), (242, 378), (245, -498), (273, 342), (275, -336), (286, -1026), (325, -411), (338, 798), (357, -342), (374, -672), (385, -336), (425, 336), (429, -267), (455, 156), (507, -342), (663, 342), (715, 336), (845, 342)] := by
  change add (mul [(1, -336)] (minor tbl 0x4316410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x6216410, [(1, -342)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -1131), (12, 3735), (18, -2910), (20, 2006), (28, -3301), (30, 2948), (42, -3210), (44, 752), (50, -2615), (52, 1220), (63, 498), (66, 208), (68, -3130), (70, 4108), (78, -2462), (98, 2076), (99, 336), (102, 1501), (110, 1038), (117, -498), (130, -41), (154, -668), (170, 412), (175, 75), (182, -258), (231, 267), (238, -1020), (242, 378), (245, -840), (275, -336), (286, -1026), (325, -411), (338, 1140), (374, -672), (385, -336), (425, 336), (429, -267), (455, 840), (715, 336)] := by
  change add (mul [(1, -342)] (minor tbl 0x6216410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x4216410, [(1, -1202)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, -2333), (12, 4937), (18, -2910), (20, -398), (28, -897), (30, 2948), (42, -5614), (44, 752), (50, -2615), (52, 18), (63, 498), (66, 208), (68, -726), (70, 5310), (78, -1260), (98, 2076), (99, 336), (102, 2703), (110, 1038), (117, -498), (130, 1161), (154, -668), (170, -1992), (175, 75), (182, -258), (231, 267), (238, -1020), (242, 378), (245, -840), (275, -336), (286, -1026), (325, -411), (338, 1140), (374, -672), (385, -336), (425, 336), (429, -267), (455, 840), (715, 336)] := by
  change add (mul [(1, -1202)] (minor tbl 0x4216410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5415410, [(1, 570)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, -2333), (12, 4937), (18, -2910), (20, -398), (28, -897), (30, 2948), (42, -5614), (44, 752), (50, -2615), (52, 3438), (63, 498), (66, 208), (68, -726), (70, 5310), (78, -1260), (98, 2076), (99, 336), (102, 2703), (110, 1038), (117, -498), (130, 1161), (154, -668), (170, -1992), (175, 75), (182, -258), (231, 267), (238, -1020), (242, 378), (245, -840), (275, -336), (286, -1026), (325, -411), (374, -672), (385, -336), (425, 336), (429, -267), (455, 840), (715, 336)] := by
  change add (mul [(1, 570)] (minor tbl 0x5415410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x6315410, [(1, 798)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, -2333), (12, 5735), (18, -2910), (20, -398), (28, -897), (30, 2948), (42, -4816), (44, -1642), (50, -2615), (52, 3438), (63, 498), (66, 208), (68, 870), (70, 5310), (78, -462), (98, 2076), (99, 336), (102, 1107), (110, 240), (117, -498), (130, 1161), (154, -1466), (170, -1194), (175, 75), (182, -258), (231, 267), (238, -1020), (242, 1974), (245, -840), (275, -336), (286, -1824), (325, -411), (374, -672), (385, -336), (425, 336), (429, -267), (455, 840), (715, 336)] := by
  change add (mul [(1, 798)] (minor tbl 0x6315410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x4315410, [(1, 912)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, -2333), (12, 8471), (18, -2910), (20, -398), (28, -897), (30, 2948), (42, -4816), (44, -4378), (50, -2615), (52, 1614), (63, 498), (66, 208), (68, 870), (70, 5310), (78, -462), (98, 2076), (99, 336), (102, 1107), (110, 240), (117, -498), (130, 249), (154, -1466), (170, -1194), (175, 75), (182, -258), (231, 267), (238, -1020), (242, 1974), (245, -840), (275, -336), (325, -411), (374, -672), (385, -336), (425, 336), (429, -267), (455, 840), (715, 336)] := by
  change add (mul [(1, 912)] (minor tbl 0x4315410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x6215410, [(1, 330)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, -2333), (12, 8471), (18, -2910), (20, -728), (28, -567), (30, 2948), (42, -4816), (44, -5038), (50, -2615), (52, 1614), (63, 498), (66, -122), (68, 1530), (70, 4980), (78, -462), (98, 2406), (99, 336), (102, 1437), (110, 900), (117, -498), (130, -81), (154, -1466), (170, -1194), (175, 75), (182, 72), (231, 267), (238, -1680), (242, 1974), (245, -840), (275, -336), (325, -411), (374, -672), (385, -336), (425, 336), (429, -267), (455, 840), (715, 336)] := by
  change add (mul [(1, 330)] (minor tbl 0x6215410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x5215410, [(1, 36)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, -2333), (12, 8471), (18, -2910), (20, -836), (28, -459), (30, 2948), (42, -4816), (44, -5038), (50, -2615), (52, 1686), (63, 498), (66, -122), (68, 1530), (70, 4980), (78, -426), (98, 2406), (99, 336), (102, 1437), (110, 900), (117, -498), (130, -81), (154, -1466), (170, -1194), (175, 75), (231, 267), (238, -1680), (242, 1974), (245, -840), (275, -336), (325, -411), (374, -672), (385, -336), (425, 336), (429, -267), (455, 840), (715, 336)] := by
  change add (mul [(1, 36)] (minor tbl 0x5215410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x4215410, [(1, 165)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, -2333), (12, 8471), (18, -2910), (20, -1331), (28, 36), (30, 2948), (42, -4816), (44, -5038), (50, -2615), (52, 1356), (63, 498), (66, -122), (68, 1530), (70, 4980), (78, -591), (98, 2406), (99, 336), (102, 1437), (110, 900), (117, -498), (130, 249), (154, -1466), (170, -1194), (175, 75), (231, 267), (238, -1680), (242, 1974), (245, -840), (275, -336), (325, -411), (374, -672), (385, -336), (425, 336), (429, -267), (455, 840), (715, 336)] := by
  change add (mul [(1, 165)] (minor tbl 0x4215410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x5316310, [(1, 336)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, -2333), (12, 8471), (18, -2910), (20, -995), (28, -636), (30, 3284), (42, -4144), (44, -5038), (50, -2951), (52, 1356), (63, 498), (66, -122), (68, 2202), (70, 5652), (78, -591), (98, 2406), (99, 336), (102, 765), (105, -336), (110, -444), (117, -498), (130, 585), (154, -1466), (170, -858), (175, 75), (195, 336), (231, 267), (238, -1680), (242, 1974), (245, -840), (325, -747), (374, -672), (385, -336), (425, 336), (429, -267), (455, 840), (715, 336)] := by
  change add (mul [(1, 336)] (minor tbl 0x5316310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x4316310, [(1, -336)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, -2333), (12, 8471), (18, -2910), (20, -1331), (28, 36), (30, 3284), (42, -4144), (44, -5038), (50, -2615), (52, 1356), (63, 498), (66, -122), (68, 1530), (70, 4980), (78, -591), (98, 2406), (99, 336), (102, 765), (105, -336), (110, -780), (117, -498), (130, 249), (154, -2138), (170, 150), (175, 75), (195, 336), (231, 267), (238, -1680), (242, 1974), (245, -840), (325, -411), (429, -267), (455, 840)] := by
  change add (mul [(1, -336)] (minor tbl 0x4316310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x5216310, [(1, 498)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, -2831), (12, 8471), (18, -2412), (20, 163), (28, -1458), (30, 1790), (42, -2152), (44, -4042), (50, -2117), (52, 858), (66, -1118), (68, 1530), (70, 4980), (78, -591), (98, 2406), (99, 336), (102, 765), (105, -336), (110, -1776), (130, 747), (154, -2138), (165, 498), (170, 150), (175, 75), (195, -162), (231, 267), (238, -1680), (242, 1974), (245, -840), (325, -411), (429, -267), (455, 840)] := by
  change add (mul [(1, 498)] (minor tbl 0x5216310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x4216310, [(1, 267)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, -3098), (12, 8471), (18, -2412), (20, 964), (28, -2259), (30, 1523), (42, -1618), (44, -4042), (50, -1850), (52, 591), (66, -851), (68, 2064), (70, 4980), (78, -591), (98, 2406), (99, 336), (102, 231), (105, -336), (110, -2310), (130, 1014), (154, -1604), (165, 498), (170, -384), (175, 75), (195, -429), (238, -1680), (242, 1974), (245, -840), (255, 267), (325, -411), (455, 840)] := by
  change add (mul [(1, 267)] (minor tbl 0x4216310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x3216310, [(1, -342)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -3098), (12, 8471), (18, -2412), (20, 1306), (28, -1575), (30, 1865), (42, -2302), (44, -4042), (50, -3560), (52, 591), (66, -851), (68, 1380), (70, 5322), (78, -591), (98, 2406), (99, 336), (102, 915), (105, -336), (110, -2310), (125, 342), (130, 1356), (154, -1604), (165, 498), (170, 300), (175, 75), (195, -87), (238, -1680), (242, 1974), (245, -840), (255, -75), (325, -753), (455, 840)] := by
  change add (mul [(1, -342)] (minor tbl 0x3216310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4315310, [(1, 678)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, -4454), (12, 9827), (18, -2412), (20, 4018), (28, -1575), (30, 2543), (42, -2302), (44, -2686), (50, -4916), (52, 591), (66, -2207), (68, 1380), (70, 5322), (78, -591), (98, 2406), (99, 336), (102, 915), (105, -336), (110, -1632), (125, 342), (130, -1356), (154, -1604), (165, 498), (170, 300), (175, 75), (195, -87), (238, -1680), (242, 1974), (245, -840), (255, -75), (325, -75), (455, 840)] := by
  change add (mul [(1, 678)] (minor tbl 0x4315310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x6215310, [(1, -840)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, -3614), (12, 8987), (18, -2412), (20, 4018), (28, 945), (30, 3383), (42, -2302), (44, -4366), (50, -4916), (52, 1431), (66, -527), (68, -300), (70, 2802), (78, -1431), (98, 726), (99, 336), (102, 75), (105, -336), (110, 48), (125, 342), (130, -1356), (154, -1604), (165, -342), (170, 300), (175, 75), (195, 753), (242, 1974), (255, -75), (325, -75)] := by
  change add (mul [(1, -840)] (minor tbl 0x6215310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x5215310, [(1, -956)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 1166), (12, 5163), (18, -3368), (20, 2106), (28, -967), (30, 5295), (42, -390), (44, -4366), (50, -4916), (52, 1431), (66, -527), (68, -300), (70, 1846), (78, -1431), (98, 726), (99, 336), (102, 75), (105, -336), (110, 48), (125, 342), (130, -1356), (154, -1604), (165, -342), (170, 300), (175, 75), (195, 753), (242, 1974), (255, -75), (325, -75)] := by
  change add (mul [(1, -956)] (minor tbl 0x5215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4215310, [(1, -802)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 5176), (12, 3559), (18, -3368), (20, 502), (28, -2571), (30, 6899), (42, -390), (44, -5970), (50, -4916), (52, -173), (66, -1329), (68, -300), (70, 1044), (78, 173), (98, 726), (99, 336), (102, 75), (105, -336), (110, 48), (125, 342), (130, 248), (165, -342), (170, 300), (175, 75), (195, -49), (242, 1974), (255, -75), (325, -75)] := by
  change add (mul [(1, -802)] (minor tbl 0x4215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4314310, [(1, 987)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 3202), (12, 3559), (18, -3368), (20, 4450), (28, -2571), (30, 6899), (42, -390), (44, -2022), (50, -6890), (52, -173), (66, -1329), (68, -300), (70, 1044), (78, 173), (98, 726), (99, 336), (102, 75), (105, -336), (110, 2022), (125, 342), (130, 248), (165, -342), (170, 300), (175, 75), (195, -49), (255, -75), (325, -75)] := by
  change add (mul [(1, 987)] (minor tbl 0x4314310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x6214310, [(1, 75)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 3127), (12, 3634), (18, -3368), (20, 4450), (28, -2796), (30, 6824), (42, -390), (44, -2022), (50, -6815), (52, -248), (66, -1329), (70, 1344), (78, 248), (98, 726), (99, 336), (105, -336), (110, 2022), (125, 342), (130, 248), (165, -342), (195, -124)] := by
  change add (mul [(1, 75)] (minor tbl 0x6214310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x5214310, [(1, 124)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 2507), (12, 4130), (18, -3244), (20, 4946), (28, -2796), (30, 6328), (42, -390), (44, -2022), (50, -6691), (66, -1329), (70, 1344), (98, 726), (99, 336), (105, -336), (110, 2022), (125, 342), (165, -342)] := by
  change add (mul [(1, 124)] (minor tbl 0x5214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x4214310, [(1, 669)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, -838), (12, 5468), (18, -3244), (20, 7622), (28, -2796), (30, 4990), (42, -390), (44, -684), (50, -6022), (66, -660), (70, 1344), (98, 726), (99, 336), (105, -336), (110, 684), (125, 342), (165, -342)] := by
  change add (mul [(1, 669)] (minor tbl 0x4214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x3214310, [(1, 342)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -1522), (12, 6152), (18, -3244), (20, 6596), (28, -2796), (30, 4306), (42, -390), (50, -3970), (66, -1344), (70, 1344), (98, 726), (99, 336), (105, -336)] := by
  change add (mul [(1, 342)] (minor tbl 0x3214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x4216210, [(1, -336)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -1522), (12, 5816), (18, -2908), (20, 5924), (28, -2124), (30, 3634), (42, -1062), (50, -3298), (66, -1344), (70, 672), (78, -336), (98, 726), (99, 336), (102, 1344), (117, 336), (153, -336), (195, -336)] := by
  change add (mul [(1, -336)] (minor tbl 0x4216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x3216210, [(1, 336)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, -1522), (12, 6152), (18, -3244), (20, 5252), (28, -1452), (30, 4642), (42, -726), (50, -2626), (66, -1344), (75, -336), (98, 726), (99, 336)] := by
  change add (mul [(1, 336)] (minor tbl 0x3216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, 363)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -2248), (12, 7604), (18, -3970), (20, 5252), (30, 4642), (50, -2626), (66, -1344), (75, -336), (99, 336)] := by
  change add (mul [(1, 363)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, -336)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, -2920), (12, 6596), (18, -3298), (20, 6596), (30, 3298), (50, -3298)] := by
  change add (mul [(1, -336)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -1649)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 378)] := by
  change add (mul [(1, -1649)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x4d7189a0c0468000, scale := 378,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 378) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes532664

#print axioms Core4Spokes532664.all_checked
#print axioms Core4Spokes532664.no_realization

namespace Core4Spokes533664

private abbrev tbl := table 7 7 0x4d718da0c0468000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_2 : minor tbl 0x3216210 = [(12, 1), (18, -1), (30, 1), (42, 3), (78, 1), (102, -4), (105, -1), (117, -1), (153, 1), (195, 1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x6216210 = [(12, -2), (42, 4), (78, 4), (117, -2), (147, -2), (273, 4), (507, -2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x6214310 = [(8, -1), (12, 1), (28, -3), (30, -1), (50, 1), (52, -1), (68, 4), (70, 4), (78, 1), (102, -1), (170, -4), (175, -1), (195, -1), (255, 1), (325, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x6215310 = [(8, -1), (12, 1), (28, -3), (30, -1), (44, 2), (52, -1), (66, -2), (68, 2), (70, 3), (78, 1), (98, 2), (102, 1), (110, -2), (165, 1), (195, -1), (238, -2), (245, -1), (455, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x3216310 = [(20, -1), (28, -2), (30, -1), (42, 2), (50, 1), (68, 2), (70, 3), (102, -2), (130, -1), (170, -2), (175, -1), (195, -1), (255, 1), (325, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4216310 = [(8, -1), (20, 1), (28, -1), (30, -1), (42, 2), (52, -1), (66, 1), (68, 2), (70, 1), (102, -2), (130, 1), (170, -2), (195, -1), (231, -1), (255, 1), (429, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x5216310 = [(8, -1), (18, 1), (20, 1), (28, -1), (30, -1), (42, 2), (44, 2), (52, -1), (63, -1), (66, -2), (70, 1), (110, -2), (117, 1), (130, 1), (165, 1), (195, -1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_15 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_16 : minor tbl 0x6215410 = [(20, -1), (28, 1), (44, -2), (66, -1), (68, 2), (70, -1), (98, 1), (102, 1), (110, 2), (130, -1), (182, 1), (238, -2)] := by decide +kernel
private theorem minor_17 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x6315410 = [(12, 1), (42, 1), (44, -3), (68, 2), (78, 1), (102, -2), (110, -1), (154, -1), (170, 1), (242, 2), (286, -1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x6216410 = [(8, -1), (12, -1), (20, 1), (28, 2), (42, 1), (52, 2), (70, -2), (98, -1), (102, 1), (130, -2), (182, 2), (245, 1), (273, 1), (338, -1), (357, -1), (455, -2), (507, -1), (663, 1), (845, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x4316410 = [(8, 1), (20, -1), (28, -2), (44, -1), (52, 1), (68, 1), (70, 2), (130, -1), (154, -1), (170, -1), (286, -1), (374, 2)] := by decide +kernel
private theorem minor_23 : minor tbl 0x6316410 = [(8, -1), (20, -1), (28, 1), (44, 1), (52, 2), (68, 1), (70, 1), (98, -2), (154, -2), (170, 1), (182, 1), (238, 3), (286, -2), (338, -1), (442, 1), (455, 1), (539, 1), (578, -2), (595, -1), (845, -1), (1001, -2), (1105, 1), (1859, 1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5416410 = [(44, -3), (52, 1), (68, 3), (182, 1), (338, 1), (442, -2)] := by decide +kernel
private theorem minor_25 : minor tbl 0x6416410 = [(8, -2), (28, 2), (52, 2), (68, 2), (98, -2), (182, 2), (238, 2), (338, -2), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_26 : minor tbl 0x5216510 = [(8, 1), (12, -1), (42, 2), (44, -2), (52, 1), (66, -1), (78, -1), (98, -1), (154, 2), (182, -1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x5316510 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, -1), (44, -2), (52, 1), (66, 2), (68, 3), (70, 2), (78, -1), (110, -1), (130, -1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x6316510 = [(8, -1), (12, 1), (20, -1), (28, 1), (42, -2), (52, 2), (68, 1), (70, 1), (78, -2), (98, -2), (110, 1), (147, 1), (154, 2), (182, 1), (238, 1), (273, -2), (338, -1), (374, -2), (385, -1), (442, 1), (455, 1), (507, 1), (715, 1), (845, -1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x5416510 = [(44, -3), (52, -1), (68, 3), (182, -1), (286, 2), (338, -1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x6516510 = [(8, -2), (28, 2), (44, 2), (52, 2), (98, -2), (154, 2), (182, 2), (242, -2), (286, 2), (338, -2)] := by decide +kernel
private theorem minor_31 : minor tbl 0x4314320 = [(8, 2), (20, -4), (44, 3), (50, 2), (66, -4), (110, 4), (242, -2), (275, -1), (363, 1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x5314320 = [(8, 2), (12, 3), (18, -2), (20, -2), (28, -2), (52, -2), (66, -4), (70, 2), (78, 2), (99, 1), (110, 2), (130, -1), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x6314320 = [(8, 1), (20, -1), (28, -2), (52, 1), (66, -1), (68, 1), (70, 2), (110, 1), (130, -1), (154, 2), (170, -1), (374, -2), (385, -1), (429, -1), (561, 1), (715, 1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x5414320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, 2), (130, -4), (154, -1), (286, 2), (325, 1), (429, -1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x6514320 = [(12, -1), (18, 1), (28, -1), (42, -1), (68, 2), (70, 1), (78, -2), (102, 2), (117, 1), (130, 1), (153, -1), (170, -2), (182, 3), (238, -1), (442, -2), (455, -2), (507, -1), (595, 1), (663, 1), (845, 1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x4215320 = [(8, -2), (12, 2), (20, -3), (42, -2), (44, 2), (50, 2), (52, 2), (66, -2), (70, 4), (78, 1), (130, -2), (154, -2), (175, -1), (231, 1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x5215320 = [(8, -2), (12, 4), (18, -2), (28, -3), (42, -4), (63, 1), (70, 4), (98, 2), (245, -1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x6215320 = [(8, -1), (12, 1), (28, -3), (42, -1), (44, 2), (52, -1), (66, 1), (68, 2), (70, 3), (78, 1), (98, 2), (102, -2), (110, -2), (238, -2), (245, -1), (273, -1), (357, 1), (455, 1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x5415320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, -4), (117, 1), (130, 2), (154, -1), (182, 2), (455, -1)] := by decide +kernel
private theorem minor_40 : minor tbl 0x6415320 = [(20, 1), (28, -2), (44, -1), (50, -1), (66, 3), (68, 2), (70, 2), (78, -1), (102, -2), (110, -4), (130, 2), (154, -1), (170, 1), (182, 2), (242, 2), (275, 1), (286, -1), (325, -1), (363, -1), (429, 1), (442, -2), (455, -1), (507, -1), (663, 1), (845, 1)] := by decide +kernel
private theorem minor_41 : minor tbl 0x6515320 = [(12, -1), (18, 1), (28, -1), (42, -1), (66, 4), (68, 2), (70, 1), (78, -1), (99, -1), (102, -2), (110, -2), (117, 1), (154, -2), (182, 1), (238, 1), (385, 1), (455, -1)] := by decide +kernel
private theorem minor_42 : minor tbl 0x5316320 = [(12, 1), (18, -1), (20, -1), (28, 2), (42, 1), (44, -2), (66, 2), (70, 1), (78, 1), (98, -2), (102, -4), (110, -1), (117, -1), (130, -1), (153, 1), (170, 2), (238, 2), (455, 1), (595, -1)] := by decide +kernel
private theorem minor_43 : minor tbl 0x5416320 = [(18, -1), (30, 1), (42, 2), (50, -1), (66, 3), (70, 3), (98, -2), (102, -4), (105, -1), (110, -4), (117, -1), (153, 1), (154, -3), (170, 2), (195, 1), (238, 2), (242, 2), (275, 1), (325, -1), (363, -1), (429, 1), (455, 1), (539, 1), (595, -1), (1001, -1)] := by decide +kernel
private theorem minor_44 : minor tbl 0x6316520 = [(8, -2), (12, 2), (28, 2), (42, -2), (44, 1), (52, 2), (66, -1), (68, 1), (78, -4), (98, -2), (102, -1), (117, 2), (147, 1), (154, 1), (182, 2), (238, 1), (273, -2), (286, 1), (338, -2), (374, -2), (429, -1), (442, 1), (507, 2), (561, 1), (663, -1)] := by decide +kernel
private theorem minor_45 : minor tbl 0x5416430 = [(12, 1), (42, -2), (44, -3), (68, 2), (78, 1), (102, 1), (110, 2), (130, -1), (154, 2), (170, -2), (182, 2), (242, -1), (442, -2), (845, -1), (1001, -1), (1105, 1), (1859, 1)] := by decide +kernel

private def tail_46 : List WeightedMinor := []
private theorem value_46 : sumTerms tbl tail_46 = [] := rfl
private def tail_45 : List WeightedMinor := (0x5416430, [(1, 850)]) :: tail_46
private theorem value_45 : sumTerms tbl tail_45 = [(12, 850), (42, -1700), (44, -2550), (68, 1700), (78, 850), (102, 850), (110, 1700), (130, -850), (154, 1700), (170, -1700), (182, 1700), (242, -850), (442, -1700), (845, -850), (1001, -850), (1105, 850), (1859, 850)] := by
  change add (mul [(1, 850)] (minor tbl 0x5416430)) (sumTerms tbl tail_46) = _
  rw [minor_45, value_46] <;> decide +kernel
private def tail_44 : List WeightedMinor := (0x6316520, [(1, -690)]) :: tail_45
private theorem value_44 : sumTerms tbl tail_44 = [(8, 1380), (12, -530), (28, -1380), (42, -320), (44, -3240), (52, -1380), (66, 690), (68, 1010), (78, 3610), (98, 1380), (102, 1540), (110, 1700), (117, -1380), (130, -850), (147, -690), (154, 1010), (170, -1700), (182, 320), (238, -690), (242, -850), (273, 1380), (286, -690), (338, 1380), (374, 1380), (429, 690), (442, -2390), (507, -1380), (561, -690), (663, 690), (845, -850), (1001, -850), (1105, 850), (1859, 850)] := by
  change add (mul [(1, -690)] (minor tbl 0x6316520)) (sumTerms tbl tail_45) = _
  rw [minor_44, value_45] <;> decide +kernel
private def tail_43 : List WeightedMinor := (0x5416320, [(1, 850)]) :: tail_44
private theorem value_43 : sumTerms tbl tail_43 = [(8, 1380), (12, -530), (18, -850), (28, -1380), (30, 850), (42, 1380), (44, -3240), (50, -850), (52, -1380), (66, 3240), (68, 1010), (70, 2550), (78, 3610), (98, -320), (102, -1860), (105, -850), (110, -1700), (117, -2230), (130, -850), (147, -690), (153, 850), (154, -1540), (182, 320), (195, 850), (238, 1010), (242, 850), (273, 1380), (275, 850), (286, -690), (325, -850), (338, 1380), (363, -850), (374, 1380), (429, 1540), (442, -2390), (455, 850), (507, -1380), (539, 850), (561, -690), (595, -850), (663, 690), (845, -850), (1001, -1700), (1105, 850), (1859, 850)] := by
  change add (mul [(1, 850)] (minor tbl 0x5416320)) (sumTerms tbl tail_44) = _
  rw [minor_43, value_44] <;> decide +kernel
private def tail_42 : List WeightedMinor := (0x5316320, [(1, -239)]) :: tail_43
private theorem value_42 : sumTerms tbl tail_42 = [(8, 1380), (12, -769), (18, -611), (20, 239), (28, -1858), (30, 850), (42, 1141), (44, -2762), (50, -850), (52, -1380), (66, 2762), (68, 1010), (70, 2311), (78, 3371), (98, 158), (102, -904), (105, -850), (110, -1461), (117, -1991), (130, -611), (147, -690), (153, 611), (154, -1540), (170, -478), (182, 320), (195, 850), (238, 532), (242, 850), (273, 1380), (275, 850), (286, -690), (325, -850), (338, 1380), (363, -850), (374, 1380), (429, 1540), (442, -2390), (455, 611), (507, -1380), (539, 850), (561, -690), (595, -611), (663, 690), (845, -850), (1001, -1700), (1105, 850), (1859, 850)] := by
  change add (mul [(1, -239)] (minor tbl 0x5316320)) (sumTerms tbl tail_43) = _
  rw [minor_42, value_43] <;> decide +kernel
private def tail_41 : List WeightedMinor := (0x6515320, [(1, 899)]) :: tail_42
private theorem value_41 : sumTerms tbl tail_41 = [(8, 1380), (12, -1668), (18, 288), (20, 239), (28, -2757), (30, 850), (42, 242), (44, -2762), (50, -850), (52, -1380), (66, 6358), (68, 2808), (70, 3210), (78, 2472), (98, 158), (99, -899), (102, -2702), (105, -850), (110, -3259), (117, -1092), (130, -611), (147, -690), (153, 611), (154, -3338), (170, -478), (182, 1219), (195, 850), (238, 1431), (242, 850), (273, 1380), (275, 850), (286, -690), (325, -850), (338, 1380), (363, -850), (374, 1380), (385, 899), (429, 1540), (442, -2390), (455, -288), (507, -1380), (539, 850), (561, -690), (595, -611), (663, 690), (845, -850), (1001, -1700), (1105, 850), (1859, 850)] := by
  change add (mul [(1, 899)] (minor tbl 0x6515320)) (sumTerms tbl tail_42) = _
  rw [minor_41, value_42] <;> decide +kernel
private def tail_40 : List WeightedMinor := (0x6415320, [(1, -651)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(8, 1380), (12, -1668), (18, 288), (20, -412), (28, -1455), (30, 850), (42, 242), (44, -2111), (50, -199), (52, -1380), (66, 4405), (68, 1506), (70, 1908), (78, 3123), (98, 158), (99, -899), (102, -1400), (105, -850), (110, -655), (117, -1092), (130, -1913), (147, -690), (153, 611), (154, -2687), (170, -1129), (182, -83), (195, 850), (238, 1431), (242, -452), (273, 1380), (275, 199), (286, -39), (325, -199), (338, 1380), (363, -199), (374, 1380), (385, 899), (429, 889), (442, -1088), (455, 363), (507, -729), (539, 850), (561, -690), (595, -611), (663, 39), (845, -1501), (1001, -1700), (1105, 850), (1859, 850)] := by
  change add (mul [(1, -651)] (minor tbl 0x6415320)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x5415320, [(1, -38)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(8, 1380), (12, -1744), (18, 364), (20, -488), (28, -1379), (30, 812), (42, 242), (44, -2035), (50, -123), (52, -1380), (66, 4329), (68, 1506), (70, 1832), (78, 3275), (98, 158), (99, -899), (102, -1400), (105, -850), (110, -655), (117, -1130), (130, -1989), (147, -690), (153, 611), (154, -2649), (170, -1129), (182, -159), (195, 850), (238, 1431), (242, -452), (273, 1380), (275, 199), (286, -39), (325, -199), (338, 1380), (363, -199), (374, 1380), (385, 899), (429, 889), (442, -1088), (455, 401), (507, -729), (539, 850), (561, -690), (595, -611), (663, 39), (845, -1501), (1001, -1700), (1105, 850), (1859, 850)] := by
  change add (mul [(1, -38)] (minor tbl 0x5415320)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x6215320, [(1, 200)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, 1180), (12, -1544), (18, 364), (20, -488), (28, -1979), (30, 812), (42, 42), (44, -1635), (50, -123), (52, -1580), (66, 4529), (68, 1906), (70, 2432), (78, 3475), (98, 558), (99, -899), (102, -1800), (105, -850), (110, -1055), (117, -1130), (130, -1989), (147, -690), (153, 611), (154, -2649), (170, -1129), (182, -159), (195, 850), (238, 1031), (242, -452), (245, -200), (273, 1180), (275, 199), (286, -39), (325, -199), (338, 1380), (357, 200), (363, -199), (374, 1380), (385, 899), (429, 889), (442, -1088), (455, 601), (507, -729), (539, 850), (561, -690), (595, -611), (663, 39), (845, -1501), (1001, -1700), (1105, 850), (1859, 850)] := by
  change add (mul [(1, 200)] (minor tbl 0x6215320)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x5215320, [(1, -861)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, 2902), (12, -4988), (18, 2086), (20, -488), (28, 604), (30, 812), (42, 3486), (44, -1635), (50, -123), (52, -1580), (63, -861), (66, 4529), (68, 1906), (70, -1012), (78, 3475), (98, -1164), (99, -899), (102, -1800), (105, -850), (110, -1055), (117, -1130), (130, -1989), (147, -690), (153, 611), (154, -2649), (170, -1129), (182, -159), (195, 850), (238, 1031), (242, -452), (245, 661), (273, 1180), (275, 199), (286, -39), (325, -199), (338, 1380), (357, 200), (363, -199), (374, 1380), (385, 899), (429, 889), (442, -1088), (455, 601), (507, -729), (539, 850), (561, -690), (595, -611), (663, 39), (845, -1501), (1001, -1700), (1105, 850), (1859, 850)] := by
  change add (mul [(1, -861)] (minor tbl 0x5215320)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x4215320, [(1, -381)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, 3664), (12, -5750), (18, 2086), (20, 655), (28, 604), (30, 812), (42, 4248), (44, -2397), (50, -885), (52, -2342), (63, -861), (66, 5291), (68, 1906), (70, -2536), (78, 3094), (98, -1164), (99, -899), (102, -1800), (105, -850), (110, -1055), (117, -1130), (130, -1227), (147, -690), (153, 611), (154, -1887), (170, -1129), (175, 381), (182, -159), (195, 850), (231, -381), (238, 1031), (242, -452), (245, 661), (273, 1180), (275, 199), (286, -39), (325, -199), (338, 1380), (357, 200), (363, -199), (374, 1380), (385, 899), (429, 889), (442, -1088), (455, 601), (507, -729), (539, 850), (561, -690), (595, -611), (663, 39), (845, -1501), (1001, -1700), (1105, 850), (1859, 850)] := by
  change add (mul [(1, -381)] (minor tbl 0x4215320)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x6514320, [(1, -239)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, 3664), (12, -5511), (18, 1847), (20, 655), (28, 843), (30, 812), (42, 4487), (44, -2397), (50, -885), (52, -2342), (63, -861), (66, 5291), (68, 1428), (70, -2775), (78, 3572), (98, -1164), (99, -899), (102, -2278), (105, -850), (110, -1055), (117, -1369), (130, -1466), (147, -690), (153, 850), (154, -1887), (170, -651), (175, 381), (182, -876), (195, 850), (231, -381), (238, 1270), (242, -452), (245, 661), (273, 1180), (275, 199), (286, -39), (325, -199), (338, 1380), (357, 200), (363, -199), (374, 1380), (385, 899), (429, 889), (442, -610), (455, 1079), (507, -490), (539, 850), (561, -690), (595, -850), (663, -200), (845, -1740), (1001, -1700), (1105, 850), (1859, 850)] := by
  change add (mul [(1, -239)] (minor tbl 0x6514320)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x5414320, [(1, -182)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 3664), (12, -5875), (18, 2211), (20, 291), (28, 1207), (30, 630), (42, 4487), (44, -2033), (50, -521), (52, -2342), (63, -861), (66, 4927), (68, 1428), (70, -3139), (78, 3208), (98, -1164), (99, -899), (102, -2278), (105, -850), (110, -1055), (117, -1369), (130, -738), (147, -690), (153, 850), (154, -1705), (170, -651), (175, 381), (182, -876), (195, 850), (231, -381), (238, 1270), (242, -452), (245, 661), (273, 1180), (275, 199), (286, -403), (325, -381), (338, 1380), (357, 200), (363, -199), (374, 1380), (385, 899), (429, 1071), (442, -610), (455, 1079), (507, -490), (539, 850), (561, -690), (595, -850), (663, -200), (845, -1740), (1001, -1700), (1105, 850), (1859, 850)] := by
  change add (mul [(1, -182)] (minor tbl 0x5414320)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x6314320, [(1, 690)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 4354), (12, -5875), (18, 2211), (20, -399), (28, -173), (30, 630), (42, 4487), (44, -2033), (50, -521), (52, -1652), (63, -861), (66, 4237), (68, 2118), (70, -1759), (78, 3208), (98, -1164), (99, -899), (102, -2278), (105, -850), (110, -365), (117, -1369), (130, -1428), (147, -690), (153, 850), (154, -325), (170, -1341), (175, 381), (182, -876), (195, 850), (231, -381), (238, 1270), (242, -452), (245, 661), (273, 1180), (275, 199), (286, -403), (325, -381), (338, 1380), (357, 200), (363, -199), (385, 209), (429, 381), (442, -610), (455, 1079), (507, -490), (539, 850), (595, -850), (663, -200), (715, 690), (845, -1740), (1001, -1700), (1105, 850), (1859, 850)] := by
  change add (mul [(1, 690)] (minor tbl 0x6314320)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x5314320, [(1, 899)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 6152), (12, -3178), (18, 413), (20, -2197), (28, -1971), (30, 630), (42, 4487), (44, -2033), (50, -521), (52, -3450), (63, -861), (66, 641), (68, 2118), (70, 39), (78, 5006), (98, -1164), (102, -2278), (105, -850), (110, 1433), (117, -1369), (130, -2327), (147, -690), (153, 850), (154, 1473), (170, -1341), (175, 381), (182, -876), (195, 850), (231, -381), (238, 1270), (242, -452), (245, 661), (273, 1180), (275, 199), (286, -403), (325, -381), (338, 1380), (357, 200), (363, -199), (385, -690), (429, 381), (442, -610), (455, 1079), (507, -490), (539, 850), (595, -850), (663, -200), (715, 690), (845, -1740), (1001, -1700), (1105, 850), (1859, 850)] := by
  change add (mul [(1, 899)] (minor tbl 0x5314320)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x4314320, [(1, 199)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, 6550), (12, -3178), (18, 413), (20, -2993), (28, -1971), (30, 630), (42, 4487), (44, -1436), (50, -123), (52, -3450), (63, -861), (66, -155), (68, 2118), (70, 39), (78, 5006), (98, -1164), (102, -2278), (105, -850), (110, 2229), (117, -1369), (130, -2327), (147, -690), (153, 850), (154, 1473), (170, -1341), (175, 381), (182, -876), (195, 850), (231, -381), (238, 1270), (242, -850), (245, 661), (273, 1180), (286, -403), (325, -381), (338, 1380), (357, 200), (385, -690), (429, 381), (442, -610), (455, 1079), (507, -490), (539, 850), (595, -850), (663, -200), (715, 690), (845, -1740), (1001, -1700), (1105, 850), (1859, 850)] := by
  change add (mul [(1, 199)] (minor tbl 0x4314320)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x6516510, [(1, 70)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 6410), (12, -3178), (18, 413), (20, -2993), (28, -1831), (30, 630), (42, 4487), (44, -1296), (50, -123), (52, -3310), (63, -861), (66, -155), (68, 2118), (70, 39), (78, 5006), (98, -1304), (102, -2278), (105, -850), (110, 2229), (117, -1369), (130, -2327), (147, -690), (153, 850), (154, 1613), (170, -1341), (175, 381), (182, -736), (195, 850), (231, -381), (238, 1270), (242, -990), (245, 661), (273, 1180), (286, -263), (325, -381), (338, 1240), (357, 200), (385, -690), (429, 381), (442, -610), (455, 1079), (507, -490), (539, 850), (595, -850), (663, -200), (715, 690), (845, -1740), (1001, -1700), (1105, 850), (1859, 850)] := by
  change add (mul [(1, 70)] (minor tbl 0x6516510)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x5416510, [(1, 695)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 6410), (12, -3178), (18, 413), (20, -2993), (28, -1831), (30, 630), (42, 4487), (44, -3381), (50, -123), (52, -4005), (63, -861), (66, -155), (68, 4203), (70, 39), (78, 5006), (98, -1304), (102, -2278), (105, -850), (110, 2229), (117, -1369), (130, -2327), (147, -690), (153, 850), (154, 1613), (170, -1341), (175, 381), (182, -1431), (195, 850), (231, -381), (238, 1270), (242, -990), (245, 661), (273, 1180), (286, 1127), (325, -381), (338, 545), (357, 200), (385, -690), (429, 381), (442, -610), (455, 1079), (507, -490), (539, 850), (595, -850), (663, -200), (715, 690), (845, -1740), (1001, -1700), (1105, 850), (1859, 850)] := by
  change add (mul [(1, 695)] (minor tbl 0x5416510)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x6316510, [(1, -690)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 7100), (12, -3868), (18, 413), (20, -2303), (28, -2521), (30, 630), (42, 5867), (44, -3381), (50, -123), (52, -5385), (63, -861), (66, -155), (68, 3513), (70, -651), (78, 6386), (98, 76), (102, -2278), (105, -850), (110, 1539), (117, -1369), (130, -2327), (147, -1380), (153, 850), (154, 233), (170, -1341), (175, 381), (182, -2121), (195, 850), (231, -381), (238, 580), (242, -990), (245, 661), (273, 2560), (286, 1127), (325, -381), (338, 1235), (357, 200), (374, 1380), (429, 381), (442, -1300), (455, 389), (507, -1180), (539, 850), (595, -850), (663, -200), (845, -1050), (1001, -1700), (1105, 850), (1859, 850)] := by
  change add (mul [(1, -690)] (minor tbl 0x6316510)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x5316510, [(1, -700)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 6400), (12, -3168), (18, 413), (20, -1603), (28, -1121), (30, 630), (42, 6567), (44, -1981), (50, -123), (52, -6085), (63, -861), (66, -1555), (68, 1413), (70, -2051), (78, 7086), (98, 76), (102, -2278), (105, -850), (110, 2239), (117, -1369), (130, -1627), (147, -1380), (153, 850), (154, 233), (170, -1341), (175, 381), (182, -2121), (195, 850), (231, -381), (238, 580), (242, -990), (245, 661), (273, 2560), (286, 1127), (325, -381), (338, 1235), (357, 200), (374, 1380), (429, 381), (442, -1300), (455, 389), (507, -1180), (539, 850), (595, -850), (663, -200), (845, -1050), (1001, -1700), (1105, 850), (1859, 850)] := by
  change add (mul [(1, -700)] (minor tbl 0x5316510)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x5216510, [(1, -186)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 6214), (12, -2982), (18, 413), (20, -1603), (28, -1121), (30, 630), (42, 6195), (44, -1609), (50, -123), (52, -6271), (63, -861), (66, -1369), (68, 1413), (70, -2051), (78, 7272), (98, 262), (102, -2278), (105, -850), (110, 2239), (117, -1369), (130, -1627), (147, -1380), (153, 850), (154, -139), (170, -1341), (175, 381), (182, -1935), (195, 850), (231, -381), (238, 580), (242, -990), (245, 661), (273, 2560), (286, 1127), (325, -381), (338, 1235), (357, 200), (374, 1380), (429, 381), (442, -1300), (455, 389), (507, -1180), (539, 850), (595, -850), (663, -200), (845, -1050), (1001, -1700), (1105, 850), (1859, 850)] := by
  change add (mul [(1, -186)] (minor tbl 0x5216510)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x6416410, [(1, 850)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 4514), (12, -2982), (18, 413), (20, -1603), (28, 579), (30, 630), (42, 6195), (44, -1609), (50, -123), (52, -4571), (63, -861), (66, -1369), (68, 3113), (70, -2051), (78, 7272), (98, -1438), (102, -2278), (105, -850), (110, 2239), (117, -1369), (130, -1627), (147, -1380), (153, 850), (154, -139), (170, -1341), (175, 381), (182, -235), (195, 850), (231, -381), (238, 2280), (242, -990), (245, 661), (273, 2560), (286, 1127), (325, -381), (338, -465), (357, 200), (374, 1380), (429, 381), (442, 400), (455, 389), (507, -1180), (539, 850), (578, -1700), (595, -850), (663, -200), (845, -1050), (1001, -1700), (1105, 850), (1859, 850)] := by
  change add (mul [(1, 850)] (minor tbl 0x6416410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5416410, [(1, -225)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 4514), (12, -2982), (18, 413), (20, -1603), (28, 579), (30, 630), (42, 6195), (44, -934), (50, -123), (52, -4796), (63, -861), (66, -1369), (68, 2438), (70, -2051), (78, 7272), (98, -1438), (102, -2278), (105, -850), (110, 2239), (117, -1369), (130, -1627), (147, -1380), (153, 850), (154, -139), (170, -1341), (175, 381), (182, -460), (195, 850), (231, -381), (238, 2280), (242, -990), (245, 661), (273, 2560), (286, 1127), (325, -381), (338, -690), (357, 200), (374, 1380), (429, 381), (442, 850), (455, 389), (507, -1180), (539, 850), (578, -1700), (595, -850), (663, -200), (845, -1050), (1001, -1700), (1105, 850), (1859, 850)] := by
  change add (mul [(1, -225)] (minor tbl 0x5416410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x6316410, [(1, -850)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 5364), (12, -2982), (18, 413), (20, -753), (28, -271), (30, 630), (42, 6195), (44, -1784), (50, -123), (52, -6496), (63, -861), (66, -1369), (68, 1588), (70, -2901), (78, 7272), (98, 262), (102, -2278), (105, -850), (110, 2239), (117, -1369), (130, -1627), (147, -1380), (153, 850), (154, 1561), (170, -2191), (175, 381), (182, -1310), (195, 850), (231, -381), (238, -270), (242, -990), (245, 661), (273, 2560), (286, 2827), (325, -381), (338, 160), (357, 200), (374, 1380), (429, 381), (455, -461), (507, -1180), (663, -200), (845, -200)] := by
  change add (mul [(1, -850)] (minor tbl 0x6316410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x4316410, [(1, -690)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 4674), (12, -2982), (18, 413), (20, -63), (28, 1109), (30, 630), (42, 6195), (44, -1094), (50, -123), (52, -7186), (63, -861), (66, -1369), (68, 898), (70, -4281), (78, 7272), (98, 262), (102, -2278), (105, -850), (110, 2239), (117, -1369), (130, -937), (147, -1380), (153, 850), (154, 2251), (170, -1501), (175, 381), (182, -1310), (195, 850), (231, -381), (238, -270), (242, -990), (245, 661), (273, 2560), (286, 3517), (325, -381), (338, 160), (357, 200), (429, 381), (455, -461), (507, -1180), (663, -200), (845, -200)] := by
  change add (mul [(1, -690)] (minor tbl 0x4316410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x6216410, [(1, 200)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 4474), (12, -3182), (18, 413), (20, 137), (28, 1509), (30, 630), (42, 6395), (44, -1094), (50, -123), (52, -6786), (63, -861), (66, -1369), (68, 898), (70, -4681), (78, 7272), (98, 62), (102, -2078), (105, -850), (110, 2239), (117, -1369), (130, -1337), (147, -1380), (153, 850), (154, 2251), (170, -1501), (175, 381), (182, -910), (195, 850), (231, -381), (238, -270), (242, -990), (245, 861), (273, 2760), (286, 3517), (325, -381), (338, -40), (429, 381), (455, -861), (507, -1380)] := by
  change add (mul [(1, 200)] (minor tbl 0x6216410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x5415410, [(1, -20)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 4474), (12, -3182), (18, 413), (20, 137), (28, 1509), (30, 630), (42, 6395), (44, -1094), (50, -123), (52, -6906), (63, -861), (66, -1369), (68, 898), (70, -4681), (78, 7272), (98, 62), (102, -2078), (105, -850), (110, 2239), (117, -1369), (130, -1337), (147, -1380), (153, 850), (154, 2251), (170, -1501), (175, 381), (182, -910), (195, 850), (231, -381), (238, -270), (242, -990), (245, 861), (273, 2760), (286, 3517), (325, -381), (429, 381), (455, -861), (507, -1380)] := by
  change add (mul [(1, -20)] (minor tbl 0x5415410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x6315410, [(1, 291)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 4474), (12, -2891), (18, 413), (20, 137), (28, 1509), (30, 630), (42, 6686), (44, -1967), (50, -123), (52, -6906), (63, -861), (66, -1369), (68, 1480), (70, -4681), (78, 7563), (98, 62), (102, -2660), (105, -850), (110, 1948), (117, -1369), (130, -1337), (147, -1380), (153, 850), (154, 1960), (170, -1210), (175, 381), (182, -910), (195, 850), (231, -381), (238, -270), (242, -408), (245, 861), (273, 2760), (286, 3226), (325, -381), (429, 381), (455, -861), (507, -1380)] := by
  change add (mul [(1, 291)] (minor tbl 0x6315410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x5315410, [(1, 1852)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 4474), (12, 2665), (18, 413), (20, 137), (28, 1509), (30, 630), (42, 6686), (44, -7523), (50, -123), (52, -3202), (63, -861), (66, -1369), (68, 1480), (70, -4681), (78, 3859), (98, 62), (102, -2660), (105, -850), (110, 1948), (117, -1369), (130, 515), (147, -1380), (153, 850), (154, 1960), (170, -1210), (175, 381), (182, -910), (195, 850), (231, -381), (238, -270), (242, -408), (245, 861), (273, 2760), (286, 3226), (325, -381), (429, 381), (455, -861), (507, -1380)] := by
  change add (mul [(1, 1852)] (minor tbl 0x5315410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x4315410, [(1, -1613)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 4474), (12, -2174), (18, 413), (20, 137), (28, 1509), (30, 630), (42, 6686), (44, -2684), (50, -123), (52, 24), (63, -861), (66, -1369), (68, 1480), (70, -4681), (78, 3859), (98, 62), (102, -2660), (105, -850), (110, 1948), (117, -1369), (130, 2128), (147, -1380), (153, 850), (154, 1960), (170, -1210), (175, 381), (182, -910), (195, 850), (231, -381), (238, -270), (242, -408), (245, 861), (273, 2760), (325, -381), (429, 381), (455, -861), (507, -1380)] := by
  change add (mul [(1, -1613)] (minor tbl 0x4315410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x6215410, [(1, -996)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 4474), (12, -2174), (18, 413), (20, 1133), (28, 513), (30, 630), (42, 6686), (44, -692), (50, -123), (52, 24), (63, -861), (66, -373), (68, -512), (70, -3685), (78, 3859), (98, -934), (102, -3656), (105, -850), (110, -44), (117, -1369), (130, 3124), (147, -1380), (153, 850), (154, 1960), (170, -1210), (175, 381), (182, -1906), (195, 850), (231, -381), (238, 1722), (242, -408), (245, 861), (273, 2760), (325, -381), (429, 381), (455, -861), (507, -1380)] := by
  change add (mul [(1, -996)] (minor tbl 0x6215410)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x5215410, [(1, -953)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 4474), (12, -2174), (18, 413), (20, 3992), (28, -2346), (30, 630), (42, 6686), (44, -692), (50, -123), (52, -1882), (63, -861), (66, -373), (68, -512), (70, -3685), (78, 2906), (98, -934), (102, -3656), (105, -850), (110, -44), (117, -1369), (130, 3124), (147, -1380), (153, 850), (154, 1960), (170, -1210), (175, 381), (195, 850), (231, -381), (238, 1722), (242, -408), (245, 861), (273, 2760), (325, -381), (429, 381), (455, -861), (507, -1380)] := by
  change add (mul [(1, -953)] (minor tbl 0x5215410)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4215410, [(1, -448)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 4474), (12, -2174), (18, 413), (20, 5336), (28, -3690), (30, 630), (42, 6686), (44, -692), (50, -123), (52, -986), (63, -861), (66, -373), (68, -512), (70, -3685), (78, 3354), (98, -934), (102, -3656), (105, -850), (110, -44), (117, -1369), (130, 2228), (147, -1380), (153, 850), (154, 1960), (170, -1210), (175, 381), (195, 850), (231, -381), (238, 1722), (242, -408), (245, 861), (273, 2760), (325, -381), (429, 381), (455, -861), (507, -1380)] := by
  change add (mul [(1, -448)] (minor tbl 0x4215410)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x5216310, [(1, -861)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 5335), (12, -2174), (18, -448), (20, 4475), (28, -2829), (30, 1491), (42, 4964), (44, -2414), (50, -123), (52, -125), (66, 1349), (68, -512), (70, -4546), (78, 3354), (98, -934), (102, -3656), (105, -850), (110, 1678), (117, -2230), (130, 1367), (147, -1380), (153, 850), (154, 1960), (165, -861), (170, -1210), (175, 381), (195, 1711), (231, -381), (238, 1722), (242, -408), (245, 861), (273, 2760), (325, -381), (429, 381), (455, -861), (507, -1380)] := by
  change add (mul [(1, -861)] (minor tbl 0x5216310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4216310, [(1, -381)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 5716), (12, -2174), (18, -448), (20, 4094), (28, -2448), (30, 1872), (42, 4202), (44, -2414), (50, -123), (52, 256), (66, 968), (68, -1274), (70, -4927), (78, 3354), (98, -934), (102, -2894), (105, -850), (110, 1678), (117, -2230), (130, 986), (147, -1380), (153, 850), (154, 1960), (165, -861), (170, -448), (175, 381), (195, 2092), (238, 1722), (242, -408), (245, 861), (255, -381), (273, 2760), (325, -381), (455, -861), (507, -1380)] := by
  change add (mul [(1, -381)] (minor tbl 0x4216310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x3216310, [(1, 986)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 5716), (12, -2174), (18, -448), (20, 3108), (28, -4420), (30, 886), (42, 6174), (44, -2414), (50, 863), (52, 256), (66, 968), (68, 698), (70, -1969), (78, 3354), (98, -934), (102, -4866), (105, -850), (110, 1678), (117, -2230), (147, -1380), (153, 850), (154, 1960), (165, -861), (170, -2420), (175, -605), (195, 1106), (238, 1722), (242, -408), (245, 861), (255, 605), (273, 2760), (325, 605), (455, -861), (507, -1380)] := by
  change add (mul [(1, 986)] (minor tbl 0x3216310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x6215310, [(1, 861)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 4855), (12, -1313), (18, -448), (20, 3108), (28, -7003), (30, 25), (42, 6174), (44, -692), (50, 863), (52, -605), (66, -754), (68, 2420), (70, 614), (78, 4215), (98, 788), (102, -4005), (105, -850), (110, -44), (117, -2230), (147, -1380), (153, 850), (154, 1960), (170, -2420), (175, -605), (195, 245), (242, -408), (255, 605), (273, 2760), (325, 605), (507, -1380)] := by
  change add (mul [(1, 861)] (minor tbl 0x6215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x5215310, [(1, 826)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 725), (12, 1991), (18, 378), (20, 4760), (28, -5351), (30, -1627), (42, 4522), (44, -692), (50, 863), (52, -605), (66, -754), (68, 2420), (70, 1440), (78, 4215), (98, 788), (102, -4005), (105, -850), (110, -44), (117, -2230), (147, -1380), (153, 850), (154, 1960), (170, -2420), (175, -605), (195, 245), (242, -408), (255, 605), (273, 2760), (325, 605), (507, -1380)] := by
  change add (mul [(1, 826)] (minor tbl 0x5215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4215310, [(1, 980)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, -4175), (12, 3951), (18, 378), (20, 6720), (28, -3391), (30, -3587), (42, 4522), (44, 1268), (50, 863), (52, 1355), (66, 226), (68, 2420), (70, 2420), (78, 2255), (98, 788), (102, -4005), (105, -850), (110, -44), (117, -2230), (130, -1960), (147, -1380), (153, 850), (170, -2420), (175, -605), (195, 1225), (242, -408), (255, 605), (273, 2760), (325, 605), (507, -1380)] := by
  change add (mul [(1, 980)] (minor tbl 0x4215310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x4314310, [(1, -204)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, -3767), (12, 3951), (18, 378), (20, 5904), (28, -3391), (30, -3587), (42, 4522), (44, 452), (50, 1271), (52, 1355), (66, 226), (68, 2420), (70, 2420), (78, 2255), (98, 788), (102, -4005), (105, -850), (110, -452), (117, -2230), (130, -1960), (147, -1380), (153, 850), (170, -2420), (175, -605), (195, 1225), (255, 605), (273, 2760), (325, 605), (507, -1380)] := by
  change add (mul [(1, -204)] (minor tbl 0x4314310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x6214310, [(1, -605)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, -3162), (12, 3346), (18, 378), (20, 5904), (28, -1576), (30, -2982), (42, 4522), (44, 452), (50, 666), (52, 1960), (66, 226), (78, 1650), (98, 788), (102, -3400), (105, -850), (110, -452), (117, -2230), (130, -1960), (147, -1380), (153, 850), (195, 1830), (273, 2760), (507, -1380)] := by
  change add (mul [(1, -605)] (minor tbl 0x6214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x5214310, [(1, -980)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 1738), (12, -574), (18, -602), (20, 1984), (28, -1576), (30, 938), (42, 4522), (44, 452), (50, -314), (66, 226), (78, 3610), (98, 788), (102, -3400), (105, -850), (110, -452), (117, -2230), (147, -1380), (153, 850), (195, 850), (273, 2760), (507, -1380)] := by
  change add (mul [(1, -980)] (minor tbl 0x5214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x4214310, [(1, -226)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 2868), (12, -1026), (18, -602), (20, 1080), (28, -1576), (30, 1390), (42, 4522), (50, -540), (78, 3610), (98, 788), (102, -3400), (105, -850), (117, -2230), (147, -1380), (153, 850), (195, 850), (273, 2760), (507, -1380)] := by
  change add (mul [(1, -226)] (minor tbl 0x4214310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x6216210, [(1, -690)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 2868), (12, 354), (18, -602), (20, 1080), (28, -1576), (30, 1390), (42, 1762), (50, -540), (78, 850), (98, 788), (102, -3400), (105, -850), (117, -850), (153, 850), (195, 850)] := by
  change add (mul [(1, -690)] (minor tbl 0x6216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x3216210, [(1, -850)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 2868), (12, -496), (18, 248), (20, 1080), (28, -1576), (30, 540), (42, -788), (50, -540), (98, 788)] := by
  change add (mul [(1, -850)] (minor tbl 0x3216210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x5215210, [(1, 394)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 2080), (12, 1080), (18, -540), (20, 1080), (30, 540), (50, -540)] := by
  change add (mul [(1, 394)] (minor tbl 0x5215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -270)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 2620)] := by
  change add (mul [(1, -270)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x4d718da0c0468000, scale := 2620,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 2620) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes533664

#print axioms Core4Spokes533664.all_checked
#print axioms Core4Spokes533664.no_realization

namespace Core4Spokes534066

private abbrev tbl := table 7 7 0x6d4191a0c0468000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_2 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x6214310 = [(8, 1), (12, 2), (20, -2), (28, -3), (30, -1), (50, 1), (52, -1), (68, 2), (70, 4), (78, 1), (102, -2), (170, -2), (175, -1), (195, -1), (255, 1), (325, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x6215310 = [(8, 1), (12, 2), (28, -5), (30, -1), (52, -1), (68, 2), (70, 3), (78, 1), (98, 2), (102, -2), (170, -2), (195, -1), (245, -1), (255, 1), (455, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4216310 = [(8, -1), (20, 1), (28, -3), (30, -1), (42, 2), (44, 2), (52, -1), (66, 1), (68, 2), (102, -2), (110, 1), (130, 1), (154, 2), (170, -2), (195, -1), (231, -1), (242, -2), (255, 1), (429, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x5216310 = [(8, -1), (18, 1), (20, 1), (28, -3), (30, -1), (42, 4), (44, 2), (52, -1), (63, -1), (66, -2), (68, 2), (102, -2), (110, 1), (117, 1), (130, 1), (170, -2), (195, -1), (255, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x6216310 = [(8, 1), (20, -1), (44, -2), (52, -2), (70, 1), (78, 3), (98, -1), (110, 1), (130, 2), (154, 2), (182, -2), (195, -2), (273, 1), (338, 1), (385, -1), (455, 1), (507, -1), (715, 1), (845, -1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x6316310 = [(8, -2), (28, 4), (98, -2), (130, 6), (325, -2), (455, 2), (845, -2)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_15 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_16 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_17 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x6315410 = [(12, 1), (42, 1), (44, -1), (78, 1), (102, -2), (154, -1), (286, -1), (374, 2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x4216410 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, 2), (44, 3), (52, 1), (68, -2), (70, -1), (78, -1), (102, -1), (130, -1), (170, 2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x5216410 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, 2), (44, 3), (52, 1), (68, -2), (70, -1), (102, -1), (130, -1), (170, 2), (182, 2), (273, -1), (286, -2), (507, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x4316410 = [(8, 4), (20, -1), (28, -2), (44, -1), (52, 1), (68, -2), (70, 2), (130, -1), (154, -1), (170, -1), (286, -1), (374, 2)] := by decide +kernel
private theorem minor_23 : minor tbl 0x5316410 = [(8, 4), (20, -1), (28, -2), (44, -1), (52, -1), (68, -2), (70, 2), (154, -1), (170, -1), (182, 2), (286, -1), (374, 2), (455, -1), (845, 1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x4314320 = [(8, 2), (20, -4), (44, 3), (50, 2), (66, -4), (110, 4), (242, -2), (275, -1), (363, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5314320 = [(8, 2), (12, 3), (18, -2), (20, -2), (28, -2), (52, -2), (66, -4), (70, 2), (78, 2), (99, 1), (110, 2), (130, -1), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x6314320 = [(8, 4), (12, -2), (20, -1), (44, -4), (52, 1), (68, -2), (102, 2), (110, 3), (130, -1), (170, -1), (242, 2), (429, -1), (605, -1), (715, 1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x5414320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, 2), (130, -4), (154, -1), (286, 2), (325, 1), (429, -1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x6414320 = [(8, 2), (12, -2), (20, 2), (44, -3), (50, -1), (66, 1), (102, 2), (110, 2), (130, 1), (170, -4), (242, -1), (286, -1), (325, -1), (374, 2), (425, 1), (429, 1), (561, -1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x4215320 = [(8, -2), (12, 2), (20, -3), (42, -2), (44, 2), (50, 2), (52, 2), (66, -2), (70, 4), (78, 1), (130, -2), (154, -2), (175, -1), (231, 1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5215320 = [(8, -2), (12, 4), (18, -2), (28, -3), (42, -4), (63, 1), (70, 4), (98, 2), (245, -1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x6215320 = [(8, 1), (12, -1), (28, -2), (44, -3), (52, -1), (68, 2), (70, 1), (78, 1), (102, 1), (110, 2), (154, 2), (170, -2), (273, -1), (385, -1), (455, 1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x5415320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, -4), (117, 1), (130, 2), (154, -1), (182, 2), (455, -1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x6415320 = [(8, 2), (12, -2), (20, 2), (44, -3), (50, -1), (52, -2), (66, 1), (102, 2), (110, 2), (130, 2), (170, -4), (242, -1), (286, 1), (325, -1), (374, 2), (425, 1), (429, 1), (507, -1), (561, -1), (715, -1), (845, 1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x4325320 = [(8, -2), (12, 2), (20, 2), (28, 2), (30, 1), (44, 2), (52, -3), (66, -2), (70, -2), (154, 1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x3216320 = [(8, 1), (12, 2), (20, -1), (28, -3), (44, 2), (52, -1), (66, -2), (78, 1), (110, 1), (130, 1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x4216320 = [(12, 1), (20, -1), (28, -2), (50, 1), (66, -3), (68, 2), (70, -1), (78, 1), (102, 1), (110, 4), (130, -1), (154, 2), (170, -2), (242, -2), (275, -1), (325, 1), (363, 1), (429, -1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x5216320 = [(12, 1), (18, -1), (28, -3), (42, 2), (66, -4), (68, 2), (70, 1), (78, 1), (98, -1), (99, 1), (102, 1), (110, 2), (117, -1), (154, 2), (170, -2), (182, -1), (385, -1), (455, 1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x6216320 = [(8, 1), (20, -1), (28, 1), (44, -3), (52, -2), (78, -1), (110, 2), (130, 2), (154, -1), (182, -1), (242, 2), (286, -1), (338, 1), (429, -1), (507, 1), (605, -1), (715, 2), (845, -1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x4316320 = [(12, -2), (20, 3), (28, 2), (44, -1), (68, -2), (70, -2), (102, 2), (130, -1), (154, 1), (170, -1), (286, 1), (325, 1), (429, -1)] := by decide +kernel

private def tail_40 : List WeightedMinor := []
private theorem value_40 : sumTerms tbl tail_40 = [] := rfl
private def tail_39 : List WeightedMinor := (0x4316320, [(1, -3295)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(12, 6590), (20, -9885), (28, -6590), (44, 3295), (68, 6590), (70, 6590), (102, -6590), (130, 3295), (154, -3295), (170, 3295), (286, -3295), (325, -3295), (429, 3295)] := by
  change add (mul [(1, -3295)] (minor tbl 0x4316320)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x6216320, [(1, -34605)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, -34605), (12, 6590), (20, 24720), (28, -41195), (44, 107110), (52, 69210), (68, 6590), (70, 6590), (78, 34605), (102, -6590), (110, -69210), (130, -65915), (154, 31310), (170, 3295), (182, 34605), (242, -69210), (286, 31310), (325, -3295), (338, -34605), (429, 37900), (507, -34605), (605, 34605), (715, -69210), (845, 34605)] := by
  change add (mul [(1, -34605)] (minor tbl 0x6216320)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x5216320, [(1, -1095)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, -34605), (12, 5495), (18, 1095), (20, 24720), (28, -37910), (42, -2190), (44, 107110), (52, 69210), (66, 4380), (68, 4400), (70, 5495), (78, 33510), (98, 1095), (99, -1095), (102, -7685), (110, -71400), (117, 1095), (130, -65915), (154, 29120), (170, 5485), (182, 35700), (242, -69210), (286, 31310), (325, -3295), (338, -34605), (385, 1095), (429, 37900), (455, -1095), (507, -34605), (605, 34605), (715, -69210), (845, 34605)] := by
  change add (mul [(1, -1095)] (minor tbl 0x5216320)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x4216320, [(1, -34262)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, -34605), (12, -28767), (18, 1095), (20, 58982), (28, 30614), (42, -2190), (44, 107110), (50, -34262), (52, 69210), (66, 107166), (68, -64124), (70, 39757), (78, -752), (98, 1095), (99, -1095), (102, -41947), (110, -208448), (117, 1095), (130, -31653), (154, -39404), (170, 74009), (182, 35700), (242, -686), (275, 34262), (286, 31310), (325, -37557), (338, -34605), (363, -34262), (385, 1095), (429, 72162), (455, -1095), (507, -34605), (605, 34605), (715, -69210), (845, 34605)] := by
  change add (mul [(1, -34262)] (minor tbl 0x4216320)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x3216320, [(1, 28502)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, -6103), (12, 28237), (18, 1095), (20, 30480), (28, -54892), (42, -2190), (44, 164114), (50, -34262), (52, 40708), (66, 50162), (68, -64124), (70, 39757), (78, 27750), (98, 1095), (99, -1095), (102, -41947), (110, -179946), (117, 1095), (130, -3151), (154, -39404), (170, 74009), (182, 35700), (242, -686), (275, 34262), (286, 31310), (325, -37557), (338, -34605), (363, -34262), (385, 1095), (429, 72162), (455, -1095), (507, -34605), (605, 34605), (715, -69210), (845, 34605)] := by
  change add (mul [(1, 28502)] (minor tbl 0x3216320)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x4325320, [(1, 14134)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, -34371), (12, 56505), (18, 1095), (20, 58748), (28, -26624), (30, 14134), (42, -2190), (44, 192382), (50, -34262), (52, -1694), (66, 21894), (68, -64124), (70, 11489), (78, 27750), (98, 1095), (99, -1095), (102, -41947), (110, -179946), (117, 1095), (130, -3151), (154, -25270), (170, 74009), (182, 35700), (242, -686), (275, 34262), (286, 31310), (325, -37557), (338, -34605), (363, -34262), (385, 1095), (429, 72162), (455, -1095), (507, -34605), (605, 34605), (715, -69210), (845, 34605)] := by
  change add (mul [(1, 14134)] (minor tbl 0x4325320)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x6415320, [(1, -60090)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, -154551), (12, 176685), (18, 1095), (20, -61432), (28, -26624), (30, 14134), (42, -2190), (44, 372652), (50, 25828), (52, 118486), (66, -38196), (68, -64124), (70, 11489), (78, 27750), (98, 1095), (99, -1095), (102, -162127), (110, -300126), (117, 1095), (130, -123331), (154, -25270), (170, 314369), (182, 35700), (242, 59404), (275, 34262), (286, -28780), (325, 22533), (338, -34605), (363, -34262), (374, -120180), (385, 1095), (425, -60090), (429, 12072), (455, -1095), (507, 25485), (561, 60090), (605, 34605), (715, -9120), (845, -25485)] := by
  change add (mul [(1, -60090)] (minor tbl 0x6415320)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x5415320, [(1, 15285)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, -154551), (12, 207255), (18, -29475), (20, -30862), (28, -57194), (30, 29419), (42, -2190), (44, 342082), (50, -4742), (52, 118486), (66, -7626), (68, -64124), (70, 42059), (78, -33390), (98, 1095), (99, -1095), (102, -162127), (110, -300126), (117, 16380), (130, -92761), (154, -40555), (170, 314369), (182, 66270), (242, 59404), (275, 34262), (286, -28780), (325, 22533), (338, -34605), (363, -34262), (374, -120180), (385, 1095), (425, -60090), (429, 12072), (455, -16380), (507, 25485), (561, 60090), (605, 34605), (715, -9120), (845, -25485)] := by
  change add (mul [(1, 15285)] (minor tbl 0x5415320)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x6215320, [(1, 25485)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -129066), (12, 181770), (18, -29475), (20, -30862), (28, -108164), (30, 29419), (42, -2190), (44, 265627), (50, -4742), (52, 93001), (66, -7626), (68, -13154), (70, 67544), (78, -7905), (98, 1095), (99, -1095), (102, -136642), (110, -249156), (117, 16380), (130, -92761), (154, 10415), (170, 263399), (182, 66270), (242, 59404), (273, -25485), (275, 34262), (286, -28780), (325, 22533), (338, -34605), (363, -34262), (374, -120180), (385, -24390), (425, -60090), (429, 12072), (455, 9105), (507, 25485), (561, 60090), (605, 34605), (715, -9120), (845, -25485)] := by
  change add (mul [(1, 25485)] (minor tbl 0x6215320)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5215320, [(1, -16380)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, -96306), (12, 116250), (18, 3285), (20, -30862), (28, -59024), (30, 29419), (42, 63330), (44, 265627), (50, -4742), (52, 93001), (63, -16380), (66, -7626), (68, -13154), (70, 2024), (78, -7905), (98, -31665), (99, -1095), (102, -136642), (110, -249156), (117, 16380), (130, -92761), (154, 10415), (170, 263399), (182, 66270), (242, 59404), (245, 16380), (273, -25485), (275, 34262), (286, -28780), (325, 22533), (338, -34605), (363, -34262), (374, -120180), (385, -24390), (425, -60090), (429, 12072), (455, 9105), (507, 25485), (561, 60090), (605, 34605), (715, -9120), (845, -25485)] := by
  change add (mul [(1, -16380)] (minor tbl 0x5215320)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x4215320, [(1, -16378)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -63550), (12, 83494), (18, 3285), (20, 18272), (28, -59024), (30, 29419), (42, 96086), (44, 232871), (50, -37498), (52, 60245), (63, -16380), (66, 25130), (68, -13154), (70, -63488), (78, -24283), (98, -31665), (99, -1095), (102, -136642), (110, -249156), (117, 16380), (130, -60005), (154, 43171), (170, 263399), (175, 16378), (182, 66270), (231, -16378), (242, 59404), (245, 16380), (273, -25485), (275, 34262), (286, -28780), (325, 22533), (338, -34605), (363, -34262), (374, -120180), (385, -24390), (425, -60090), (429, 12072), (455, 9105), (507, 25485), (561, 60090), (605, 34605), (715, -9120), (845, -25485)] := by
  change add (mul [(1, -16378)] (minor tbl 0x4215320)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x6414320, [(1, 60090)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 56630), (12, -36686), (18, 3285), (20, 138452), (28, -59024), (30, 29419), (42, 96086), (44, 52601), (50, -97588), (52, 60245), (63, -16380), (66, 85220), (68, -13154), (70, -63488), (78, -24283), (98, -31665), (99, -1095), (102, -16462), (110, -128976), (117, 16380), (130, 85), (154, 43171), (170, 23039), (175, 16378), (182, 66270), (231, -16378), (242, -686), (245, 16380), (273, -25485), (275, 34262), (286, -88870), (325, -37557), (338, -34605), (363, -34262), (385, -24390), (429, 72162), (455, 9105), (507, 25485), (605, 34605), (715, -9120), (845, -25485)] := by
  change add (mul [(1, 60090)] (minor tbl 0x6414320)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x5414320, [(1, 21179)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 56630), (12, 5672), (18, -39073), (20, 180810), (28, -101382), (30, 50598), (42, 96086), (44, 10243), (50, -139946), (52, 60245), (63, -16380), (66, 127578), (68, -13154), (70, -21130), (78, 18075), (98, -31665), (99, -1095), (102, -16462), (110, -128976), (117, 16380), (130, -84631), (154, 21992), (170, 23039), (175, 16378), (182, 66270), (231, -16378), (242, -686), (245, 16380), (273, -25485), (275, 34262), (286, -46512), (325, -16378), (338, -34605), (363, -34262), (385, -24390), (429, 50983), (455, 9105), (507, 25485), (605, 34605), (715, -9120), (845, -25485)] := by
  change add (mul [(1, 21179)] (minor tbl 0x5414320)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x6314320, [(1, 34605)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 195050), (12, -63538), (18, -39073), (20, 146205), (28, -101382), (30, 50598), (42, 96086), (44, -128177), (50, -139946), (52, 94850), (63, -16380), (66, 127578), (68, -82364), (70, -21130), (78, 18075), (98, -31665), (99, -1095), (102, 52748), (110, -25161), (117, 16380), (130, -119236), (154, 21992), (170, -11566), (175, 16378), (182, 66270), (231, -16378), (242, 68524), (245, 16380), (273, -25485), (275, 34262), (286, -46512), (325, -16378), (338, -34605), (363, -34262), (385, -24390), (429, 16378), (455, 9105), (507, 25485), (715, 25485), (845, -25485)] := by
  change add (mul [(1, 34605)] (minor tbl 0x6314320)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5314320, [(1, 1095)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 197240), (12, -60253), (18, -41263), (20, 144015), (28, -103572), (30, 50598), (42, 96086), (44, -128177), (50, -139946), (52, 92660), (63, -16380), (66, 123198), (68, -82364), (70, -18940), (78, 20265), (98, -31665), (102, 52748), (110, -22971), (117, 16380), (130, -120331), (154, 24182), (170, -11566), (175, 16378), (182, 66270), (231, -16378), (242, 68524), (245, 16380), (273, -25485), (275, 34262), (286, -46512), (325, -16378), (338, -34605), (363, -34262), (385, -25485), (429, 16378), (455, 9105), (507, 25485), (715, 25485), (845, -25485)] := by
  change add (mul [(1, 1095)] (minor tbl 0x5314320)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x4314320, [(1, 34262)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 265764), (12, -60253), (18, -41263), (20, 6967), (28, -103572), (30, 50598), (42, 96086), (44, -25391), (50, -71422), (52, 92660), (63, -16380), (66, -13850), (68, -82364), (70, -18940), (78, 20265), (98, -31665), (102, 52748), (110, 114077), (117, 16380), (130, -120331), (154, 24182), (170, -11566), (175, 16378), (182, 66270), (231, -16378), (245, 16380), (273, -25485), (286, -46512), (325, -16378), (338, -34605), (385, -25485), (429, 16378), (455, 9105), (507, 25485), (715, 25485), (845, -25485)] := by
  change add (mul [(1, 34262)] (minor tbl 0x4314320)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x5316410, [(1, 11370)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 311244), (12, -60253), (18, -41263), (20, -4403), (28, -126312), (30, 50598), (42, 96086), (44, -36761), (50, -71422), (52, 81290), (63, -16380), (66, -13850), (68, -105104), (70, 3800), (78, 20265), (98, -31665), (102, 52748), (110, 114077), (117, 16380), (130, -120331), (154, 12812), (170, -22936), (175, 16378), (182, 89010), (231, -16378), (245, 16380), (273, -25485), (286, -57882), (325, -16378), (338, -34605), (374, 22740), (385, -25485), (429, 16378), (455, -2265), (507, 25485), (715, 25485), (845, -14115)] := by
  change add (mul [(1, 11370)] (minor tbl 0x5316410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x4316410, [(1, -42680)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 140524), (12, -60253), (18, -41263), (20, 38277), (28, -40952), (30, 50598), (42, 96086), (44, 5919), (50, -71422), (52, 38610), (63, -16380), (66, -13850), (68, -19744), (70, -81560), (78, 20265), (98, -31665), (102, 52748), (110, 114077), (117, 16380), (130, -77651), (154, 55492), (170, 19744), (175, 16378), (182, 89010), (231, -16378), (245, 16380), (273, -25485), (286, -15202), (325, -16378), (338, -34605), (374, -62620), (385, -25485), (429, 16378), (455, -2265), (507, 25485), (715, 25485), (845, -14115)] := by
  change add (mul [(1, -42680)] (minor tbl 0x4316410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x5216410, [(1, -50970)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 89554), (12, -9283), (18, -41263), (20, 89247), (28, 60988), (30, 50598), (42, -5854), (44, -146991), (50, -71422), (52, -12360), (63, -16380), (66, -13850), (68, 82196), (70, -30590), (78, 20265), (98, -31665), (102, 103718), (110, 114077), (117, 16380), (130, -26681), (154, 55492), (170, -82196), (175, 16378), (182, -12930), (231, -16378), (245, 16380), (273, 25485), (286, 86738), (325, -16378), (338, -34605), (374, -62620), (385, -25485), (429, 16378), (455, -2265), (507, -25485), (715, 25485), (845, -14115)] := by
  change add (mul [(1, -50970)] (minor tbl 0x5216410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x4216410, [(1, 41098)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 130652), (12, -50381), (18, -41263), (20, 48149), (28, -21208), (30, 50598), (42, 76342), (44, -23697), (50, -71422), (52, 28738), (63, -16380), (66, -13850), (70, -71688), (78, -20833), (98, -31665), (102, 62620), (110, 114077), (117, 16380), (130, -67779), (154, 55492), (175, 16378), (182, -12930), (231, -16378), (245, 16380), (273, 25485), (286, 86738), (325, -16378), (338, -34605), (374, -62620), (385, -25485), (429, 16378), (455, -2265), (507, -25485), (715, 25485), (845, -14115)] := by
  change add (mul [(1, 41098)] (minor tbl 0x4216410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x5415410, [(1, -30045)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 130652), (12, -50381), (18, -41263), (20, 48149), (28, -21208), (30, 50598), (42, 76342), (44, -23697), (50, -71422), (52, -151532), (63, -16380), (66, -13850), (70, -71688), (78, -20833), (98, -31665), (102, 62620), (110, 114077), (117, 16380), (130, -67779), (154, 55492), (175, 16378), (182, -12930), (231, -16378), (245, 16380), (273, 25485), (286, 86738), (325, -16378), (338, 25485), (374, -62620), (385, -25485), (429, 16378), (455, -2265), (507, -25485), (715, 25485), (845, -14115)] := by
  change add (mul [(1, -30045)] (minor tbl 0x5415410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x6315410, [(1, 31310)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 130652), (12, -19071), (18, -41263), (20, 48149), (28, -21208), (30, 50598), (42, 107652), (44, -55007), (50, -71422), (52, -151532), (63, -16380), (66, -13850), (70, -71688), (78, 10477), (98, -31665), (110, 114077), (117, 16380), (130, -67779), (154, 24182), (175, 16378), (182, -12930), (231, -16378), (245, 16380), (273, 25485), (286, 55428), (325, -16378), (338, 25485), (385, -25485), (429, 16378), (455, -2265), (507, -25485), (715, 25485), (845, -14115)] := by
  change add (mul [(1, 31310)] (minor tbl 0x6315410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x5315410, [(1, 47419)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 130652), (12, 123186), (18, -41263), (20, 48149), (28, -21208), (30, 50598), (42, 107652), (44, -197264), (50, -71422), (52, -56694), (63, -16380), (66, -13850), (70, -71688), (78, -84361), (98, -31665), (110, 114077), (117, 16380), (130, -20360), (154, 24182), (175, 16378), (182, -12930), (231, -16378), (245, 16380), (273, 25485), (286, 55428), (325, -16378), (338, 25485), (385, -25485), (429, 16378), (455, -2265), (507, -25485), (715, 25485), (845, -14115)] := by
  change add (mul [(1, 47419)] (minor tbl 0x5315410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x4315410, [(1, -27714)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 130652), (12, 40044), (18, -41263), (20, 48149), (28, -21208), (30, 50598), (42, 107652), (44, -114122), (50, -71422), (52, -1266), (63, -16380), (66, -13850), (70, -71688), (78, -84361), (98, -31665), (110, 114077), (117, 16380), (130, 7354), (154, 24182), (175, 16378), (182, -12930), (231, -16378), (245, 16380), (273, 25485), (325, -16378), (338, 25485), (385, -25485), (429, 16378), (455, -2265), (507, -25485), (715, 25485), (845, -14115)] := by
  change add (mul [(1, -27714)] (minor tbl 0x4315410)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x5215410, [(1, 19020)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 130652), (12, 40044), (18, -41263), (20, -8911), (28, 35852), (30, 50598), (42, 107652), (44, -114122), (50, -71422), (52, 36774), (63, -16380), (66, -13850), (70, -71688), (78, -65341), (98, -31665), (110, 114077), (117, 16380), (130, 7354), (154, 24182), (175, 16378), (182, -50970), (231, -16378), (245, 16380), (273, 25485), (325, -16378), (338, 25485), (385, -25485), (429, 16378), (455, -2265), (507, -25485), (715, 25485), (845, -14115)] := by
  change add (mul [(1, 19020)] (minor tbl 0x5215410)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4215410, [(1, -7098)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 130652), (12, 40044), (18, -41263), (20, 12383), (28, 14558), (30, 50598), (42, 107652), (44, -114122), (50, -71422), (52, 50970), (63, -16380), (66, -13850), (70, -71688), (78, -58243), (98, -31665), (110, 114077), (117, 16380), (130, -6842), (154, 24182), (175, 16378), (182, -50970), (231, -16378), (245, 16380), (273, 25485), (325, -16378), (338, 25485), (385, -25485), (429, 16378), (455, -2265), (507, -25485), (715, 25485), (845, -14115)] := by
  change add (mul [(1, -7098)] (minor tbl 0x4215410)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x6316310, [(1, 5685)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 119282), (12, 40044), (18, -41263), (20, 12383), (28, 37298), (30, 50598), (42, 107652), (44, -114122), (50, -71422), (52, 50970), (63, -16380), (66, -13850), (70, -71688), (78, -58243), (98, -43035), (110, 114077), (117, 16380), (130, 27268), (154, 24182), (175, 16378), (182, -50970), (231, -16378), (245, 16380), (273, 25485), (325, -27748), (338, 25485), (385, -25485), (429, 16378), (455, 9105), (507, -25485), (715, 25485), (845, -25485)] := by
  change add (mul [(1, 5685)] (minor tbl 0x6316310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x6216310, [(1, -25485)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 93797), (12, 40044), (18, -41263), (20, 37868), (28, 37298), (30, 50598), (42, 107652), (44, -63152), (50, -71422), (52, 101940), (63, -16380), (66, -13850), (70, -97173), (78, -134698), (98, -17550), (110, 88592), (117, 16380), (130, -23702), (154, -26788), (175, 16378), (195, 50970), (231, -16378), (245, 16380), (325, -27748), (429, 16378), (455, -16380)] := by
  change add (mul [(1, -25485)] (minor tbl 0x6216310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x5216310, [(1, -16380)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 110177), (12, 40044), (18, -57643), (20, 21488), (28, 86438), (30, 66978), (42, 42132), (44, -95912), (50, -71422), (52, 118320), (66, 18910), (68, -32760), (70, -97173), (78, -134698), (98, -17550), (102, 32760), (110, 72212), (130, -40082), (154, -26788), (170, 32760), (175, 16378), (195, 67350), (231, -16378), (245, 16380), (255, -16380), (325, -27748), (429, 16378), (455, -16380)] := by
  change add (mul [(1, -16380)] (minor tbl 0x5216310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4216310, [(1, -16378)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 126555), (12, 40044), (18, -57643), (20, 5110), (28, 135572), (30, 83356), (42, 9376), (44, -128668), (50, -71422), (52, 134698), (66, 2532), (68, -65516), (70, -97173), (78, -134698), (98, -17550), (102, 65516), (110, 55834), (130, -56460), (154, -59544), (170, 65516), (175, 16378), (195, 83728), (242, 32756), (245, 16380), (255, -32758), (325, -27748), (455, -16380)] := by
  change add (mul [(1, -16378)] (minor tbl 0x4216310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4315310, [(1, 11370)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 103815), (12, 62784), (18, -57643), (20, 50590), (28, 135572), (30, 94726), (42, 9376), (44, -105928), (50, -94162), (52, 134698), (66, -20208), (68, -65516), (70, -97173), (78, -134698), (98, -17550), (102, 65516), (110, 67204), (130, -101940), (154, -59544), (170, 65516), (175, 16378), (195, 83728), (242, 32756), (245, 16380), (255, -32758), (325, -16378), (455, -16380)] := by
  change add (mul [(1, 11370)] (minor tbl 0x4315310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x6215310, [(1, 16380)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 120195), (12, 95544), (18, -57643), (20, 50590), (28, 53672), (30, 78346), (42, 9376), (44, -105928), (50, -94162), (52, 118318), (66, -20208), (68, -32756), (70, -48033), (78, -118318), (98, 15210), (102, 32756), (110, 67204), (130, -101940), (154, -59544), (170, 32756), (175, 16378), (195, 67348), (242, 32756), (255, -16378), (325, -16378)] := by
  change add (mul [(1, 16380)] (minor tbl 0x6215310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x5215310, [(1, 12293)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 58730), (12, 144716), (18, -45350), (20, 75176), (28, 78258), (30, 53760), (42, -15210), (44, -105928), (50, -94162), (52, 118318), (66, -20208), (68, -32756), (70, -35740), (78, -118318), (98, 15210), (102, 32756), (110, 67204), (130, -101940), (154, -59544), (170, 32756), (175, 16378), (195, 67348), (242, 32756), (255, -16378), (325, -16378)] := by
  change add (mul [(1, 12293)] (minor tbl 0x5215310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x4215310, [(1, -29772)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 207590), (12, 85172), (18, -45350), (20, 15632), (28, 18714), (30, 113304), (42, -15210), (44, -165472), (50, -94162), (52, 58774), (66, -49980), (68, -32756), (70, -65512), (78, -58774), (98, 15210), (102, 32756), (110, 67204), (130, -42396), (170, 32756), (175, 16378), (195, 37576), (242, 32756), (255, -16378), (325, -16378)] := by
  change add (mul [(1, -29772)] (minor tbl 0x4215310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4314310, [(1, 16378)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 174834), (12, 85172), (18, -45350), (20, 81144), (28, 18714), (30, 113304), (42, -15210), (44, -99960), (50, -126918), (52, 58774), (66, -49980), (68, -32756), (70, -65512), (78, -58774), (98, 15210), (102, 32756), (110, 99960), (130, -42396), (170, 32756), (175, 16378), (195, 37576), (255, -16378), (325, -16378)] := by
  change add (mul [(1, 16378)] (minor tbl 0x4314310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x6214310, [(1, 16378)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 191212), (12, 117928), (18, -45350), (20, 48388), (28, -30420), (30, 96926), (42, -15210), (44, -99960), (50, -110540), (52, 42396), (66, -49980), (78, -42396), (98, 15210), (110, 99960), (130, -42396), (195, 21198)] := by
  change add (mul [(1, 16378)] (minor tbl 0x6214310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x5214310, [(1, -21198)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 297202), (12, 33136), (18, -66548), (20, -36404), (28, -30420), (30, 181718), (42, -15210), (44, -99960), (50, -131738), (66, -49980), (98, 15210), (110, 99960)] := by
  change add (mul [(1, -21198)] (minor tbl 0x5214310)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x4214310, [(1, 49980)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 47302), (12, 133096), (18, -66548), (20, 163516), (28, -30420), (30, 81758), (42, -15210), (50, -81758), (98, 15210)] := by
  change add (mul [(1, 49980)] (minor tbl 0x4214310)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x5215210, [(1, 7605)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 32092), (12, 163516), (18, -81758), (20, 163516), (30, 81758), (50, -81758)] := by
  change add (mul [(1, 7605)] (minor tbl 0x5215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -40879)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 113850)] := by
  change add (mul [(1, -40879)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x6d4191a0c0468000, scale := 113850,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 113850) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes534066

#print axioms Core4Spokes534066.all_checked
#print axioms Core4Spokes534066.no_realization

namespace Core4Spokes534166

private abbrev tbl := table 7 7 0x6d4991a0c0468000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(8, 2), (12, 3), (18, -2), (20, -4), (30, 4), (50, 2), (66, -4), (75, -1), (99, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x6216210 = [(12, -2), (42, 2), (66, 2), (78, 4), (98, -2), (117, -2), (154, 4), (231, -2), (242, -2), (273, 2), (429, 2), (507, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x6214310 = [(8, -1), (12, 3), (18, 1), (28, -3), (30, -3), (50, 1), (52, -1), (68, 2), (70, 4), (78, 1), (102, -2), (170, -2), (175, -1), (195, -1), (255, 1), (325, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x6215310 = [(8, -1), (12, 3), (18, 1), (28, -3), (30, -1), (42, -2), (52, -1), (68, 2), (70, 3), (78, 1), (98, 2), (102, -2), (170, -2), (195, -1), (245, -1), (255, 1), (455, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4216310 = [(8, -1), (20, 1), (28, -3), (30, -1), (42, 2), (44, 2), (52, -1), (66, 1), (68, 2), (102, -2), (110, 1), (130, 1), (154, 2), (170, -2), (195, -1), (231, -1), (242, -2), (255, 1), (429, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x5216310 = [(8, -1), (18, 1), (20, 1), (28, -3), (30, -1), (42, 4), (44, 2), (52, -1), (63, -1), (66, -2), (68, 2), (102, -2), (110, 1), (117, 1), (130, 1), (170, -2), (195, -1), (255, 1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x6216310 = [(8, 1), (12, -1), (18, 1), (20, -1), (28, -2), (42, 3), (52, -2), (63, -1), (66, -2), (70, 1), (78, 2), (98, -1), (110, 1), (117, 1), (130, 2), (154, 2), (182, -2), (195, -2), (273, 1), (338, 1), (385, -1), (455, 1), (507, -1), (715, 1), (845, -1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x4316310 = [(12, 2), (20, 1), (28, -2), (30, 1), (50, -1), (66, -2), (70, 2), (110, 1), (130, 1), (154, 2), (170, -4), (325, -1), (385, -1), (425, 1), (715, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x5316310 = [(12, 2), (18, -2), (20, 1), (28, -2), (30, 2), (42, 2), (50, -1), (70, 2), (105, -1), (130, 1), (170, -4), (195, 1), (325, -1), (425, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x6316310 = [(18, -2), (20, -2), (30, 2), (42, 4), (70, 2), (98, -2), (105, -2), (130, 4), (195, 2), (325, -2), (455, 2), (845, -2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x6315410 = [(12, 1), (42, 1), (44, -1), (78, 1), (102, -2), (154, -1), (286, -1), (374, 2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_25 : minor tbl 0x4216410 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, 2), (44, 3), (52, 1), (68, -2), (70, -1), (78, -1), (102, -1), (130, -1), (170, 2)] := by decide +kernel
private theorem minor_26 : minor tbl 0x4316410 = [(8, 1), (12, 3), (20, -1), (28, -2), (44, -1), (52, 1), (68, -2), (70, 2), (130, -1), (154, -1), (170, -1), (286, -1), (374, 2)] := by decide +kernel
private theorem minor_27 : minor tbl 0x4314320 = [(8, 2), (20, -4), (44, 3), (50, 2), (66, -4), (110, 4), (242, -2), (275, -1), (363, 1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x5314320 = [(8, 2), (12, 3), (18, -2), (20, -2), (28, -2), (52, -2), (66, -4), (70, 2), (78, 2), (99, 1), (110, 2), (130, -1), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x6314320 = [(8, 1), (12, 3), (18, -2), (20, -1), (44, -2), (52, 1), (66, -3), (68, -2), (99, 1), (102, 2), (110, 3), (130, -1), (170, -1), (242, 2), (429, -1), (605, -1), (715, 1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5414320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, 2), (130, -4), (154, -1), (286, 2), (325, 1), (429, -1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x6414320 = [(12, 2), (18, -2), (20, 1), (30, 1), (44, -3), (50, -1), (66, 1), (102, 2), (110, 2), (130, 1), (170, -4), (242, -1), (286, -1), (325, -1), (374, 2), (425, 1), (429, 1), (561, -1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x4215320 = [(8, -2), (12, 2), (20, -3), (42, -2), (44, 2), (50, 2), (52, 2), (66, -2), (70, 4), (78, 1), (130, -2), (154, -2), (175, -1), (231, 1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x5215320 = [(8, -2), (12, 4), (18, -2), (28, -3), (42, -4), (63, 1), (70, 4), (98, 2), (245, -1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x6215320 = [(8, -1), (12, 3), (18, -2), (42, -3), (44, -3), (52, -1), (63, 1), (68, 2), (70, 1), (78, 1), (102, 1), (110, 2), (154, 2), (170, -2), (273, -1), (385, -1), (455, 1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x5415320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, -4), (117, 1), (130, 2), (154, -1), (182, 2), (455, -1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x6415320 = [(12, 2), (18, -2), (20, 1), (30, 1), (44, -3), (50, -1), (66, 1), (78, -3), (102, 2), (110, 2), (117, 1), (130, 2), (170, -4), (242, -1), (286, 1), (325, -1), (374, 2), (425, 1), (429, 1), (507, -1), (561, -1), (715, -1), (845, 1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x4325320 = [(8, -2), (12, 2), (20, 2), (28, 2), (30, 1), (44, 2), (52, -3), (66, -2), (70, -2), (154, 1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x3216320 = [(8, -1), (12, 3), (18, 1), (20, 1), (28, -3), (30, -2), (44, 2), (52, -1), (66, -2), (78, 1), (110, 1), (130, 1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x4216320 = [(12, 1), (20, -1), (28, -2), (50, 1), (66, -3), (68, 2), (70, -1), (78, 1), (102, 1), (110, 4), (130, -1), (154, 2), (170, -2), (242, -2), (275, -1), (325, 1), (363, 1), (429, -1)] := by decide +kernel
private theorem minor_40 : minor tbl 0x5216320 = [(12, 1), (18, -1), (28, -3), (42, 2), (66, -4), (68, 2), (70, 1), (78, 1), (98, -1), (99, 1), (102, 1), (110, 2), (117, -1), (154, 2), (170, -2), (182, -1), (385, -1), (455, 1)] := by decide +kernel
private theorem minor_41 : minor tbl 0x6216320 = [(8, 1), (12, 1), (18, -1), (20, -1), (28, -1), (42, 2), (44, -1), (52, -2), (66, -3), (99, 1), (110, 2), (117, -1), (130, 2), (154, -1), (182, -1), (242, 2), (286, -1), (338, 1), (429, -1), (507, 1), (605, -1), (715, 2), (845, -1)] := by decide +kernel
private theorem minor_42 : minor tbl 0x4316320 = [(18, -2), (20, -1), (28, 2), (30, 4), (44, 1), (50, 1), (66, -3), (68, -2), (70, -2), (75, -1), (99, 1), (102, 2), (130, -1), (154, 1), (170, -1), (286, 1), (325, 1), (429, -1)] := by decide +kernel

private def tail_43 : List WeightedMinor := []
private theorem value_43 : sumTerms tbl tail_43 = [] := rfl
private def tail_42 : List WeightedMinor := (0x4316320, [(1, -6750)]) :: tail_43
private theorem value_42 : sumTerms tbl tail_42 = [(18, 13500), (20, 6750), (28, -13500), (30, -27000), (44, -6750), (50, -6750), (66, 20250), (68, 13500), (70, 13500), (75, 6750), (99, -6750), (102, -13500), (130, 6750), (154, -6750), (170, 6750), (286, -6750), (325, -6750), (429, 6750)] := by
  change add (mul [(1, -6750)] (minor tbl 0x4316320)) (sumTerms tbl tail_43) = _
  rw [minor_42, value_43] <;> decide +kernel
private def tail_41 : List WeightedMinor := (0x6216320, [(1, 17610)]) :: tail_42
private theorem value_41 : sumTerms tbl tail_41 = [(8, 17610), (12, 17610), (18, -4110), (20, -10860), (28, -31110), (30, -27000), (42, 35220), (44, -24360), (50, -6750), (52, -35220), (66, -32580), (68, 13500), (70, 13500), (75, 6750), (99, 10860), (102, -13500), (110, 35220), (117, -17610), (130, 41970), (154, -24360), (170, 6750), (182, -17610), (242, 35220), (286, -24360), (325, -6750), (338, 17610), (429, -10860), (507, 17610), (605, -17610), (715, 35220), (845, -17610)] := by
  change add (mul [(1, 17610)] (minor tbl 0x6216320)) (sumTerms tbl tail_42) = _
  rw [minor_41, value_42] <;> decide +kernel
private def tail_40 : List WeightedMinor := (0x5216320, [(1, 9940)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(8, 17610), (12, 27550), (18, -14050), (20, -10860), (28, -60930), (30, -27000), (42, 55100), (44, -24360), (50, -6750), (52, -35220), (66, -72340), (68, 33380), (70, 23440), (75, 6750), (78, 9940), (98, -9940), (99, 20800), (102, -3560), (110, 55100), (117, -27550), (130, 41970), (154, -4480), (170, -13130), (182, -27550), (242, 35220), (286, -24360), (325, -6750), (338, 17610), (385, -9940), (429, -10860), (455, 9940), (507, 17610), (605, -17610), (715, 35220), (845, -17610)] := by
  change add (mul [(1, 9940)] (minor tbl 0x5216320)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x4216320, [(1, -31752)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(8, 17610), (12, -4202), (18, -14050), (20, 20892), (28, 2574), (30, -27000), (42, 55100), (44, -24360), (50, -38502), (52, -35220), (66, 22916), (68, -30124), (70, 55192), (75, 6750), (78, -21812), (98, -9940), (99, 20800), (102, -35312), (110, -71908), (117, -27550), (130, 73722), (154, -67984), (170, 50374), (182, -27550), (242, 98724), (275, 31752), (286, -24360), (325, -38502), (338, 17610), (363, -31752), (385, -9940), (429, 20892), (455, 9940), (507, 17610), (605, -17610), (715, 35220), (845, -17610)] := by
  change add (mul [(1, -31752)] (minor tbl 0x4216320)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x3216320, [(1, -6103)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, 23713), (12, -22511), (18, -20153), (20, 14789), (28, 20883), (30, -14794), (42, 55100), (44, -36566), (50, -38502), (52, -29117), (66, 35122), (68, -30124), (70, 55192), (75, 6750), (78, -27915), (98, -9940), (99, 20800), (102, -35312), (110, -78011), (117, -27550), (130, 67619), (154, -67984), (170, 50374), (182, -27550), (242, 98724), (275, 31752), (286, -24360), (325, -38502), (338, 17610), (363, -31752), (385, -9940), (429, 20892), (455, 9940), (507, 17610), (605, -17610), (715, 35220), (845, -17610)] := by
  change add (mul [(1, -6103)] (minor tbl 0x3216320)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x4325320, [(1, -39611)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, 102935), (12, -101733), (18, -20153), (20, -64433), (28, -58339), (30, -54405), (42, 55100), (44, -115788), (50, -38502), (52, 89716), (66, 114344), (68, -30124), (70, 134414), (75, 6750), (78, -27915), (98, -9940), (99, 20800), (102, -35312), (110, -78011), (117, -27550), (130, 67619), (154, -107595), (170, 50374), (182, -27550), (242, 98724), (275, 31752), (286, -24360), (325, -38502), (338, 17610), (363, -31752), (385, -9940), (429, 20892), (455, 9940), (507, 17610), (605, -17610), (715, 35220), (845, -17610)] := by
  change add (mul [(1, -39611)] (minor tbl 0x4325320)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x6415320, [(1, -19320)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, 102935), (12, -140373), (18, 18487), (20, -83753), (28, -58339), (30, -73725), (42, 55100), (44, -57828), (50, -19182), (52, 89716), (66, 95024), (68, -30124), (70, 134414), (75, 6750), (78, 30045), (98, -9940), (99, 20800), (102, -73952), (110, -116651), (117, -46870), (130, 28979), (154, -107595), (170, 127654), (182, -27550), (242, 118044), (275, 31752), (286, -43680), (325, -19182), (338, 17610), (363, -31752), (374, -38640), (385, -9940), (425, -19320), (429, 1572), (455, 9940), (507, 36930), (561, 19320), (605, -17610), (715, 54540), (845, -36930)] := by
  change add (mul [(1, -19320)] (minor tbl 0x6415320)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x5415320, [(1, 16740)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, 102935), (12, -106893), (18, -14993), (20, -50273), (28, -91819), (30, -56985), (42, 55100), (44, -91308), (50, -52662), (52, 89716), (66, 128504), (68, -30124), (70, 167894), (75, 6750), (78, -36915), (98, -9940), (99, 20800), (102, -73952), (110, -116651), (117, -30130), (130, 62459), (154, -124335), (170, 127654), (182, 5930), (242, 118044), (275, 31752), (286, -43680), (325, -19182), (338, 17610), (363, -31752), (374, -38640), (385, -9940), (425, -19320), (429, 1572), (455, -6800), (507, 36930), (561, 19320), (605, -17610), (715, 54540), (845, -36930)] := by
  change add (mul [(1, 16740)] (minor tbl 0x5415320)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x6215320, [(1, 36930)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 66005), (12, 3897), (18, -88853), (20, -50273), (28, -91819), (30, -56985), (42, -55690), (44, -202098), (50, -52662), (52, 52786), (63, 36930), (66, 128504), (68, 43736), (70, 204824), (75, 6750), (78, 15), (98, -9940), (99, 20800), (102, -37022), (110, -42791), (117, -30130), (130, 62459), (154, -50475), (170, 53794), (182, 5930), (242, 118044), (273, -36930), (275, 31752), (286, -43680), (325, -19182), (338, 17610), (363, -31752), (374, -38640), (385, -46870), (425, -19320), (429, 1572), (455, 30130), (507, 36930), (561, 19320), (605, -17610), (715, 54540), (845, -36930)] := by
  change add (mul [(1, 36930)] (minor tbl 0x6215320)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x5215320, [(1, -6800)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 79605), (12, -23303), (18, -75253), (20, -50273), (28, -71419), (30, -56985), (42, -28490), (44, -202098), (50, -52662), (52, 52786), (63, 30130), (66, 128504), (68, 43736), (70, 177624), (75, 6750), (78, 15), (98, -23540), (99, 20800), (102, -37022), (110, -42791), (117, -30130), (130, 62459), (154, -50475), (170, 53794), (182, 5930), (242, 118044), (245, 6800), (273, -36930), (275, 31752), (286, -43680), (325, -19182), (338, 17610), (363, -31752), (374, -38640), (385, -46870), (425, -19320), (429, 1572), (455, 30130), (507, 36930), (561, 19320), (605, -17610), (715, 54540), (845, -36930)] := by
  change add (mul [(1, -6800)] (minor tbl 0x5215320)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x4215320, [(1, -10203)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 100011), (12, -43709), (18, -75253), (20, -19664), (28, -71419), (30, -56985), (42, -8084), (44, -222504), (50, -73068), (52, 32380), (63, 30130), (66, 148910), (68, 43736), (70, 136812), (75, 6750), (78, -10188), (98, -23540), (99, 20800), (102, -37022), (110, -42791), (117, -30130), (130, 82865), (154, -30069), (170, 53794), (175, 10203), (182, 5930), (231, -10203), (242, 118044), (245, 6800), (273, -36930), (275, 31752), (286, -43680), (325, -19182), (338, 17610), (363, -31752), (374, -38640), (385, -46870), (425, -19320), (429, 1572), (455, 30130), (507, 36930), (561, 19320), (605, -17610), (715, 54540), (845, -36930)] := by
  change add (mul [(1, -10203)] (minor tbl 0x4215320)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x6414320, [(1, 19320)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, 100011), (12, -5069), (18, -113893), (20, -344), (28, -71419), (30, -37665), (42, -8084), (44, -280464), (50, -92388), (52, 32380), (63, 30130), (66, 168230), (68, 43736), (70, 136812), (75, 6750), (78, -10188), (98, -23540), (99, 20800), (102, 1618), (110, -4151), (117, -30130), (130, 102185), (154, -30069), (170, -23486), (175, 10203), (182, 5930), (231, -10203), (242, 98724), (245, 6800), (273, -36930), (275, 31752), (286, -63000), (325, -38502), (338, 17610), (363, -31752), (385, -46870), (429, 20892), (455, 30130), (507, 36930), (605, -17610), (715, 54540), (845, -36930)] := by
  change add (mul [(1, 19320)] (minor tbl 0x6414320)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5414320, [(1, 28299)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 100011), (12, 51529), (18, -170491), (20, 56254), (28, -128017), (30, -9366), (42, -8084), (44, -337062), (50, -148986), (52, 32380), (63, 30130), (66, 224828), (68, 43736), (70, 193410), (75, 6750), (78, 46410), (98, -23540), (99, 20800), (102, 1618), (110, -4151), (117, -30130), (130, -11011), (154, -58368), (170, -23486), (175, 10203), (182, 5930), (231, -10203), (242, 98724), (245, 6800), (273, -36930), (275, 31752), (286, -6402), (325, -10203), (338, 17610), (363, -31752), (385, -46870), (429, -7407), (455, 30130), (507, 36930), (605, -17610), (715, 54540), (845, -36930)] := by
  change add (mul [(1, 28299)] (minor tbl 0x5414320)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x6314320, [(1, -17610)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 82401), (12, -1301), (18, -135271), (20, 73864), (28, -128017), (30, -9366), (42, -8084), (44, -301842), (50, -148986), (52, 14770), (63, 30130), (66, 277658), (68, 78956), (70, 193410), (75, 6750), (78, 46410), (98, -23540), (99, 3190), (102, -33602), (110, -56981), (117, -30130), (130, 6599), (154, -58368), (170, -5876), (175, 10203), (182, 5930), (231, -10203), (242, 63504), (245, 6800), (273, -36930), (275, 31752), (286, -6402), (325, -10203), (338, 17610), (363, -31752), (385, -46870), (429, 10203), (455, 30130), (507, 36930), (715, 36930), (845, -36930)] := by
  change add (mul [(1, -17610)] (minor tbl 0x6314320)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x5314320, [(1, -9940)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 62521), (12, -31121), (18, -115391), (20, 93744), (28, -108137), (30, -9366), (42, -8084), (44, -301842), (50, -148986), (52, 34650), (63, 30130), (66, 317418), (68, 78956), (70, 173530), (75, 6750), (78, 26530), (98, -23540), (99, -6750), (102, -33602), (110, -76861), (117, -30130), (130, 16539), (154, -78248), (170, -5876), (175, 10203), (182, 5930), (231, -10203), (242, 63504), (245, 6800), (273, -36930), (275, 31752), (286, -6402), (325, -10203), (338, 17610), (363, -31752), (385, -36930), (429, 10203), (455, 30130), (507, 36930), (715, 36930), (845, -36930)] := by
  change add (mul [(1, -9940)] (minor tbl 0x5314320)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x4314320, [(1, 31752)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 126025), (12, -31121), (18, -115391), (20, -33264), (28, -108137), (30, -9366), (42, -8084), (44, -206586), (50, -85482), (52, 34650), (63, 30130), (66, 190410), (68, 78956), (70, 173530), (75, 6750), (78, 26530), (98, -23540), (99, -6750), (102, -33602), (110, 50147), (117, -30130), (130, 16539), (154, -78248), (170, -5876), (175, 10203), (182, 5930), (231, -10203), (245, 6800), (273, -36930), (286, -6402), (325, -10203), (338, 17610), (385, -36930), (429, 10203), (455, 30130), (507, 36930), (715, 36930), (845, -36930)] := by
  change add (mul [(1, 31752)] (minor tbl 0x4314320)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x4316410, [(1, 24360)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 150385), (12, 41959), (18, -115391), (20, -57624), (28, -156857), (30, -9366), (42, -8084), (44, -230946), (50, -85482), (52, 59010), (63, 30130), (66, 190410), (68, 30236), (70, 222250), (75, 6750), (78, 26530), (98, -23540), (99, -6750), (102, -33602), (110, 50147), (117, -30130), (130, -7821), (154, -102608), (170, -30236), (175, 10203), (182, 5930), (231, -10203), (245, 6800), (273, -36930), (286, -30762), (325, -10203), (338, 17610), (374, 48720), (385, -36930), (429, 10203), (455, 30130), (507, 36930), (715, 36930), (845, -36930)] := by
  change add (mul [(1, 24360)] (minor tbl 0x4316410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x4216410, [(1, 15118)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 165503), (12, 26841), (18, -115391), (20, -72742), (28, -187093), (30, -9366), (42, 22152), (44, -185592), (50, -85482), (52, 74128), (63, 30130), (66, 190410), (70, 207132), (75, 6750), (78, 11412), (98, -23540), (99, -6750), (102, -48720), (110, 50147), (117, -30130), (130, -22939), (154, -102608), (175, 10203), (182, 5930), (231, -10203), (245, 6800), (273, -36930), (286, -30762), (325, -10203), (338, 17610), (374, 48720), (385, -36930), (429, 10203), (455, 30130), (507, 36930), (715, 36930), (845, -36930)] := by
  change add (mul [(1, 15118)] (minor tbl 0x4216410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5415410, [(1, -18315)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 165503), (12, 26841), (18, -115391), (20, -72742), (28, -187093), (30, -9366), (42, 22152), (44, -185592), (50, -85482), (52, -35762), (63, 30130), (66, 190410), (70, 207132), (75, 6750), (78, 11412), (98, -23540), (99, -6750), (102, -48720), (110, 50147), (117, -30130), (130, -22939), (154, -102608), (175, 10203), (182, 5930), (231, -10203), (245, 6800), (273, -36930), (286, -30762), (325, -10203), (338, 54240), (374, 48720), (385, -36930), (429, 10203), (455, 30130), (507, 36930), (715, 36930), (845, -36930)] := by
  change add (mul [(1, -18315)] (minor tbl 0x5415410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x6315410, [(1, -24360)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 165503), (12, 2481), (18, -115391), (20, -72742), (28, -187093), (30, -9366), (42, -2208), (44, -161232), (50, -85482), (52, -35762), (63, 30130), (66, 190410), (70, 207132), (75, 6750), (78, -12948), (98, -23540), (99, -6750), (110, 50147), (117, -30130), (130, -22939), (154, -78248), (175, 10203), (182, 5930), (231, -10203), (245, 6800), (273, -36930), (286, -6402), (325, -10203), (338, 54240), (385, -36930), (429, 10203), (455, 30130), (507, 36930), (715, 36930), (845, -36930)] := by
  change add (mul [(1, -24360)] (minor tbl 0x6315410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5315410, [(1, 1839)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 165503), (12, 7998), (18, -115391), (20, -72742), (28, -187093), (30, -9366), (42, -2208), (44, -166749), (50, -85482), (52, -32084), (63, 30130), (66, 190410), (70, 207132), (75, 6750), (78, -16626), (98, -23540), (99, -6750), (110, 50147), (117, -30130), (130, -21100), (154, -78248), (175, 10203), (182, 5930), (231, -10203), (245, 6800), (273, -36930), (286, -6402), (325, -10203), (338, 54240), (385, -36930), (429, 10203), (455, 30130), (507, 36930), (715, 36930), (845, -36930)] := by
  change add (mul [(1, 1839)] (minor tbl 0x5315410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x4315410, [(1, 3201)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 165503), (12, 17601), (18, -115391), (20, -72742), (28, -187093), (30, -9366), (42, -2208), (44, -176352), (50, -85482), (52, -38486), (63, 30130), (66, 190410), (70, 207132), (75, 6750), (78, -16626), (98, -23540), (99, -6750), (110, 50147), (117, -30130), (130, -24301), (154, -78248), (175, 10203), (182, 5930), (231, -10203), (245, 6800), (273, -36930), (325, -10203), (338, 54240), (385, -36930), (429, 10203), (455, 30130), (507, 36930), (715, 36930), (845, -36930)] := by
  change add (mul [(1, 3201)] (minor tbl 0x4315410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x5215410, [(1, 57205)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 165503), (12, 17601), (18, -115391), (20, -244357), (28, -15478), (30, -9366), (42, -2208), (44, -176352), (50, -85482), (52, 75924), (63, 30130), (66, 190410), (70, 207132), (75, 6750), (78, 40579), (98, -23540), (99, -6750), (110, 50147), (117, -30130), (130, -24301), (154, -78248), (175, 10203), (182, -108480), (231, -10203), (245, 6800), (273, -36930), (325, -10203), (338, 54240), (385, -36930), (429, 10203), (455, 30130), (507, 36930), (715, 36930), (845, -36930)] := by
  change add (mul [(1, 57205)] (minor tbl 0x5215410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x4215410, [(1, -16278)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 165503), (12, 17601), (18, -115391), (20, -195523), (28, -64312), (30, -9366), (42, -2208), (44, -176352), (50, -85482), (52, 108480), (63, 30130), (66, 190410), (70, 207132), (75, 6750), (78, 56857), (98, -23540), (99, -6750), (110, 50147), (117, -30130), (130, -56857), (154, -78248), (175, 10203), (182, -108480), (231, -10203), (245, 6800), (273, -36930), (325, -10203), (338, 54240), (385, -36930), (429, 10203), (455, 30130), (507, 36930), (715, 36930), (845, -36930)] := by
  change add (mul [(1, -16278)] (minor tbl 0x4215410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x6316310, [(1, 8655)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 165503), (12, 17601), (18, -132701), (20, -212833), (28, -64312), (30, 7944), (42, 32412), (44, -176352), (50, -85482), (52, 108480), (63, 30130), (66, 190410), (70, 224442), (75, 6750), (78, 56857), (98, -40850), (99, -6750), (105, -17310), (110, 50147), (117, -30130), (130, -22237), (154, -78248), (175, 10203), (182, -108480), (195, 17310), (231, -10203), (245, 6800), (273, -36930), (325, -27513), (338, 54240), (385, -36930), (429, 10203), (455, 47440), (507, 36930), (715, 36930), (845, -54240)] := by
  change add (mul [(1, 8655)] (minor tbl 0x6316310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x5316310, [(1, -17310)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 165503), (12, -17019), (18, -98081), (20, -230143), (28, -29692), (30, -26676), (42, -2208), (44, -176352), (50, -68172), (52, 108480), (63, 30130), (66, 190410), (70, 189822), (75, 6750), (78, 56857), (98, -40850), (99, -6750), (110, 50147), (117, -30130), (130, -39547), (154, -78248), (170, 69240), (175, 10203), (182, -108480), (231, -10203), (245, 6800), (273, -36930), (325, -10203), (338, 54240), (385, -36930), (425, -17310), (429, 10203), (455, 47440), (507, 36930), (715, 36930), (845, -54240)] := by
  change add (mul [(1, -17310)] (minor tbl 0x5316310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x4316310, [(1, 17310)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 165503), (12, 17601), (18, -98081), (20, -212833), (28, -64312), (30, -9366), (42, -2208), (44, -176352), (50, -85482), (52, 108480), (63, 30130), (66, 155790), (70, 224442), (75, 6750), (78, 56857), (98, -40850), (99, -6750), (110, 67457), (117, -30130), (130, -22237), (154, -43628), (175, 10203), (182, -108480), (231, -10203), (245, 6800), (273, -36930), (325, -27513), (338, 54240), (385, -54240), (429, 10203), (455, 47440), (507, 36930), (715, 54240), (845, -54240)] := by
  change add (mul [(1, 17310)] (minor tbl 0x4316310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x6216310, [(1, -54240)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 111263), (12, 71841), (18, -152321), (20, -158593), (28, 44168), (30, -9366), (42, -164928), (44, -176352), (50, -85482), (52, 216960), (63, 84370), (66, 264270), (70, 170202), (75, 6750), (78, -51623), (98, 13390), (99, -6750), (110, 13217), (117, -84370), (130, -130717), (154, -152108), (175, 10203), (195, 108480), (231, -10203), (245, 6800), (273, -91170), (325, -27513), (429, 10203), (455, -6800), (507, 91170)] := by
  change add (mul [(1, -54240)] (minor tbl 0x6216310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x5216310, [(1, 84370)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 26893), (12, 71841), (18, -67951), (20, -74223), (28, -208942), (30, -93736), (42, 172552), (44, -7612), (50, -85482), (52, 132590), (66, 95530), (68, 168740), (70, 170202), (75, 6750), (78, -51623), (98, 13390), (99, -6750), (102, -168740), (110, 97587), (130, -46347), (154, -152108), (170, -168740), (175, 10203), (195, 24110), (231, -10203), (245, 6800), (255, 84370), (273, -91170), (325, -27513), (429, 10203), (455, -6800), (507, 91170)] := by
  change add (mul [(1, 84370)] (minor tbl 0x5216310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4216310, [(1, -101373)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 128266), (12, 71841), (18, -67951), (20, -175596), (28, 95177), (30, 7637), (42, -30194), (44, -210358), (50, -85482), (52, 233963), (66, -5843), (68, -34006), (70, 170202), (75, 6750), (78, -51623), (98, 13390), (99, -6750), (102, 34006), (110, -3786), (130, -147720), (154, -354854), (170, 34006), (175, 10203), (195, 125483), (231, 91170), (242, 202746), (245, 6800), (255, -17003), (273, -91170), (325, -27513), (429, -91170), (455, -6800), (507, 91170)] := by
  change add (mul [(1, -101373)] (minor tbl 0x4216310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4315310, [(1, 17310)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 93646), (12, 106461), (18, -67951), (20, -106356), (28, 95177), (30, 24947), (42, -30194), (44, -175738), (50, -120102), (52, 233963), (66, -40463), (68, -34006), (70, 170202), (75, 6750), (78, -51623), (98, 13390), (99, -6750), (102, 34006), (110, 13524), (130, -216960), (154, -354854), (170, 34006), (175, 10203), (195, 125483), (231, 91170), (242, 202746), (245, 6800), (255, -17003), (273, -91170), (325, -10203), (429, -91170), (455, -6800), (507, 91170)] := by
  change add (mul [(1, 17310)] (minor tbl 0x4315310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x6215310, [(1, 6800)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 86846), (12, 126861), (18, -61151), (20, -106356), (28, 74777), (30, 18147), (42, -43794), (44, -175738), (50, -120102), (52, 227163), (66, -40463), (68, -20406), (70, 190602), (75, 6750), (78, -44823), (98, 26990), (99, -6750), (102, 20406), (110, 13524), (130, -216960), (154, -354854), (170, 20406), (175, 10203), (195, 118683), (231, 91170), (242, 202746), (255, -10203), (273, -91170), (325, -10203), (429, -91170), (507, 91170)] := by
  change add (mul [(1, 6800)] (minor tbl 0x6215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x5215310, [(1, 37183)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, -99069), (12, 275593), (18, -23968), (20, -31990), (28, 149143), (30, -56219), (42, -118160), (44, -175738), (50, -120102), (52, 227163), (66, -40463), (68, -20406), (70, 227785), (75, 6750), (78, -44823), (98, 26990), (99, -6750), (102, 20406), (110, 13524), (130, -216960), (154, -354854), (170, 20406), (175, 10203), (195, 118683), (231, 91170), (242, 202746), (255, -10203), (273, -91170), (325, -10203), (429, -91170), (507, 91170)] := by
  change add (mul [(1, 37183)] (minor tbl 0x5215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4215310, [(1, -86257)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 332216), (12, 103079), (18, -23968), (20, -204504), (28, -23371), (30, 116295), (42, -118160), (44, -348252), (50, -120102), (52, 54649), (66, -126720), (68, -20406), (70, 141528), (75, 6750), (78, 127691), (98, 26990), (99, -6750), (102, 20406), (110, 13524), (130, -44446), (154, -182340), (170, 20406), (175, 10203), (195, 32426), (231, 91170), (242, 202746), (255, -10203), (273, -91170), (325, -10203), (429, -91170), (507, 91170)] := by
  change add (mul [(1, -86257)] (minor tbl 0x4215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4314310, [(1, 55788)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 220640), (12, 103079), (18, -23968), (20, 18648), (28, -23371), (30, 116295), (42, -118160), (44, -125100), (50, -231678), (52, 54649), (66, -126720), (68, -20406), (70, 141528), (75, 6750), (78, 127691), (98, 26990), (99, -6750), (102, 20406), (110, 125100), (130, -44446), (154, -182340), (170, 20406), (175, 10203), (195, 32426), (231, 91170), (242, 91170), (255, -10203), (273, -91170), (325, -10203), (429, -91170), (507, 91170)] := by
  change add (mul [(1, 55788)] (minor tbl 0x4314310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x6214310, [(1, 10203)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 210437), (12, 133688), (18, -13765), (20, 18648), (28, -53980), (30, 85686), (42, -118160), (44, -125100), (50, -221475), (52, 44446), (66, -126720), (70, 182340), (75, 6750), (78, 137894), (98, 26990), (99, -6750), (110, 125100), (130, -44446), (154, -182340), (195, 22223), (231, 91170), (242, 91170), (273, -91170), (429, -91170), (507, 91170)] := by
  change add (mul [(1, 10203)] (minor tbl 0x6214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x5214310, [(1, -22223)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 321552), (12, 44796), (18, -35988), (20, -70244), (28, -53980), (30, 174578), (42, -118160), (44, -125100), (50, -243698), (66, -126720), (70, 182340), (75, 6750), (78, 182340), (98, 26990), (99, -6750), (110, 125100), (154, -182340), (231, 91170), (242, 91170), (273, -91170), (429, -91170), (507, 91170)] := by
  change add (mul [(1, -22223)] (minor tbl 0x5214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4214310, [(1, 62550)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 8802), (12, 169896), (18, -35988), (20, 179956), (28, -53980), (30, 49478), (42, -118160), (50, -181148), (66, -64170), (70, 182340), (75, 6750), (78, 182340), (98, 26990), (99, -6750), (154, -182340), (231, 91170), (242, 91170), (273, -91170), (429, -91170), (507, 91170)] := by
  change add (mul [(1, 62550)] (minor tbl 0x4214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x6216210, [(1, 45585)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 8802), (12, 78726), (18, -35988), (20, 179956), (28, -53980), (30, 49478), (42, -26990), (50, -181148), (66, 27000), (70, 182340), (75, 6750), (78, 364680), (98, -64180), (99, -6750), (117, -91170)] := by
  change add (mul [(1, 45585)] (minor tbl 0x6216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x5215210, [(1, -32090)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 72982), (12, -49634), (18, 28192), (20, 179956), (28, -182340), (30, 49478), (42, -91170), (50, -181148), (66, 27000), (70, 182340), (75, 6750), (78, 364680), (99, -6750), (117, -91170)] := by
  change add (mul [(1, -32090)] (minor tbl 0x5215210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x4215210, [(1, 91170)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -109358), (12, 315046), (18, -154148), (20, 362296), (30, 140648), (50, -181148), (66, 27000), (75, 6750), (99, -6750)] := by
  change add (mul [(1, 91170)] (minor tbl 0x4215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, 6750)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, -95858), (12, 335296), (18, -167648), (20, 335296), (30, 167648), (50, -167648)] := by
  change add (mul [(1, 6750)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -83824)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 71790)] := by
  change add (mul [(1, -83824)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x6d4991a0c0468000, scale := 71790,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 71790) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes534166

#print axioms Core4Spokes534166.all_checked
#print axioms Core4Spokes534166.no_realization

namespace Core4Spokes534266

private abbrev tbl := table 7 7 0x6d5191a0c0468000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x6216210 = [(12, -2), (42, 2), (66, 2), (78, 4), (98, -2), (117, -2), (154, 4), (231, -2), (242, -2), (273, 2), (429, 2), (507, -2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x3214310 = [(8, -2), (12, 2), (20, -3), (30, -2), (44, 2), (50, 6), (66, -2), (110, -2), (125, -1), (165, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x6214310 = [(8, -1), (12, 1), (20, 2), (28, -3), (50, -1), (52, -1), (68, 2), (70, 4), (78, 1), (102, -2), (170, -2), (175, -1), (195, -1), (255, 1), (325, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x6215310 = [(8, -1), (12, 1), (20, 2), (28, -3), (52, -1), (68, 2), (70, 1), (78, 1), (98, 2), (102, -2), (170, -2), (195, -1), (245, -1), (255, 1), (455, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4216310 = [(8, -1), (20, 1), (28, -3), (30, -1), (42, 2), (44, 2), (52, -1), (66, 1), (68, 2), (102, -2), (110, 1), (130, 1), (154, 2), (170, -2), (195, -1), (231, -1), (242, -2), (255, 1), (429, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x5216310 = [(8, -1), (18, 1), (20, 1), (28, -3), (30, -1), (42, 4), (44, 2), (52, -1), (63, -1), (66, -2), (68, 2), (102, -2), (110, 1), (117, 1), (130, 1), (170, -2), (195, -1), (255, 1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x4316310 = [(20, 3), (28, -2), (70, 2), (110, -1), (130, 1), (154, 2), (170, -4), (325, -1), (385, -1), (425, 1), (715, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x5316310 = [(20, 3), (28, -2), (30, -1), (42, 2), (70, 2), (105, -1), (130, 1), (170, -4), (195, 1), (325, -1), (425, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x6316310 = [(20, -2), (70, 6), (98, -2), (130, 4), (175, -2), (455, 2), (845, -2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x6315410 = [(12, 1), (42, 1), (44, -1), (78, 1), (102, -2), (154, -1), (286, -1), (374, 2)] := by decide +kernel
private theorem minor_23 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x4216410 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, 2), (44, 3), (52, 1), (68, -2), (70, -1), (78, -1), (102, -1), (130, -1), (170, 2)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5216410 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, 2), (44, 3), (52, 1), (68, -2), (70, -1), (102, -1), (130, -1), (170, 2), (182, 2), (273, -1), (286, -2), (507, 1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x4316410 = [(8, 1), (20, 2), (28, -2), (44, -1), (52, 1), (68, -2), (70, 2), (130, -1), (154, -1), (170, -1), (286, -1), (374, 2)] := by decide +kernel
private theorem minor_27 : minor tbl 0x5316410 = [(8, 1), (20, 2), (28, -2), (44, -1), (52, 1), (68, -2), (70, 2), (130, -2), (154, -1), (170, -1), (182, 2), (286, -1), (374, 2), (455, -1), (845, 1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x4314320 = [(8, 2), (20, -4), (44, 3), (50, 2), (66, -4), (110, 4), (242, -2), (275, -1), (363, 1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x5314320 = [(8, 2), (12, 3), (18, -2), (20, -2), (28, -2), (52, -2), (66, -4), (70, 2), (78, 2), (99, 1), (110, 2), (130, -1), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x6314320 = [(8, 1), (20, 2), (30, -2), (44, -2), (52, 1), (66, -1), (68, -2), (102, 2), (110, 1), (130, -1), (165, 1), (170, -1), (242, 2), (429, -1), (605, -1), (715, 1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x5414320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, 2), (130, -4), (154, -1), (286, 2), (325, 1), (429, -1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x6414320 = [(20, 3), (30, -2), (44, -3), (66, 1), (102, 2), (110, 2), (130, 1), (170, -4), (242, -1), (286, -1), (325, -1), (374, 2), (425, 1), (429, 1), (561, -1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x4215320 = [(8, -2), (12, 2), (20, -3), (42, -2), (44, 2), (50, 2), (52, 2), (66, -2), (70, 4), (78, 1), (130, -2), (154, -2), (175, -1), (231, 1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x5215320 = [(8, -2), (12, 4), (18, -2), (28, -3), (42, -4), (63, 1), (70, 4), (98, 2), (245, -1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x6215320 = [(8, -1), (12, 1), (20, 2), (30, -2), (42, -1), (44, -3), (52, -1), (68, 2), (70, -1), (78, 1), (102, 1), (105, 1), (110, 2), (154, 2), (170, -2), (273, -1), (385, -1), (455, 1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x5415320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, -4), (117, 1), (130, 2), (154, -1), (182, 2), (455, -1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x6415320 = [(20, 3), (30, -2), (44, -3), (66, 1), (78, -1), (102, 2), (110, 2), (170, -4), (195, 1), (242, -1), (286, 1), (325, -1), (374, 2), (425, 1), (429, 1), (507, -1), (561, -1), (715, -1), (845, 1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x4325320 = [(8, -2), (12, 2), (20, 2), (28, 2), (30, 1), (44, 2), (52, -3), (66, -2), (70, -2), (154, 1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x3216320 = [(8, -1), (12, 1), (20, 3), (28, -3), (30, 1), (44, 2), (50, -2), (52, -1), (66, -2), (78, 1), (110, 1), (130, 1)] := by decide +kernel
private theorem minor_40 : minor tbl 0x4216320 = [(12, 1), (20, -1), (28, -2), (50, 1), (66, -3), (68, 2), (70, -1), (78, 1), (102, 1), (110, 4), (130, -1), (154, 2), (170, -2), (242, -2), (275, -1), (325, 1), (363, 1), (429, -1)] := by decide +kernel
private theorem minor_41 : minor tbl 0x5216320 = [(12, 1), (18, -1), (28, -3), (42, 2), (66, -4), (68, 2), (70, 1), (78, 1), (98, -1), (99, 1), (102, 1), (110, 2), (117, -1), (154, 2), (170, -2), (182, -1), (385, -1), (455, 1)] := by decide +kernel
private theorem minor_42 : minor tbl 0x6216320 = [(8, 1), (12, 1), (20, -1), (28, -1), (30, -1), (44, -1), (52, -2), (66, -1), (70, 2), (130, 2), (154, -1), (165, 1), (182, -1), (195, -1), (242, 2), (286, -1), (338, 1), (429, -1), (507, 1), (605, -1), (715, 2), (845, -1)] := by decide +kernel
private theorem minor_43 : minor tbl 0x4316320 = [(20, -1), (28, 2), (30, -2), (44, 1), (50, 5), (66, -1), (68, -2), (70, -2), (102, 2), (110, -2), (125, -1), (130, -1), (154, 1), (165, 1), (170, -1), (286, 1), (325, 1), (429, -1)] := by decide +kernel

private def tail_44 : List WeightedMinor := []
private theorem value_44 : sumTerms tbl tail_44 = [] := rfl
private def tail_43 : List WeightedMinor := (0x4316320, [(1, -1970)]) :: tail_44
private theorem value_43 : sumTerms tbl tail_43 = [(20, 1970), (28, -3940), (30, 3940), (44, -1970), (50, -9850), (66, 1970), (68, 3940), (70, 3940), (102, -3940), (110, 3940), (125, 1970), (130, 1970), (154, -1970), (165, -1970), (170, 1970), (286, -1970), (325, -1970), (429, 1970)] := by
  change add (mul [(1, -1970)] (minor tbl 0x4316320)) (sumTerms tbl tail_44) = _
  rw [minor_43, value_44] <;> decide +kernel
private def tail_42 : List WeightedMinor := (0x6216320, [(1, 5850)]) :: tail_43
private theorem value_42 : sumTerms tbl tail_42 = [(8, 5850), (12, 5850), (20, -3880), (28, -9790), (30, -1910), (44, -7820), (50, -9850), (52, -11700), (66, -3880), (68, 3940), (70, 15640), (102, -3940), (110, 3940), (125, 1970), (130, 13670), (154, -7820), (165, 3880), (170, 1970), (182, -5850), (195, -5850), (242, 11700), (286, -7820), (325, -1970), (338, 5850), (429, -3880), (507, 5850), (605, -5850), (715, 11700), (845, -5850)] := by
  change add (mul [(1, 5850)] (minor tbl 0x6216320)) (sumTerms tbl tail_43) = _
  rw [minor_42, value_43] <;> decide +kernel
private def tail_41 : List WeightedMinor := (0x5216320, [(1, -8250)]) :: tail_42
private theorem value_41 : sumTerms tbl tail_41 = [(8, 5850), (12, -2400), (18, 8250), (20, -3880), (28, 14960), (30, -1910), (42, -16500), (44, -7820), (50, -9850), (52, -11700), (66, 29120), (68, -12560), (70, 7390), (78, -8250), (98, 8250), (99, -8250), (102, -12190), (110, -12560), (117, 8250), (125, 1970), (130, 13670), (154, -24320), (165, 3880), (170, 18470), (182, 2400), (195, -5850), (242, 11700), (286, -7820), (325, -1970), (338, 5850), (385, 8250), (429, -3880), (455, -8250), (507, 5850), (605, -5850), (715, 11700), (845, -5850)] := by
  change add (mul [(1, -8250)] (minor tbl 0x5216320)) (sumTerms tbl tail_42) = _
  rw [minor_41, value_42] <;> decide +kernel
private def tail_40 : List WeightedMinor := (0x4216320, [(1, 4107)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(8, 5850), (12, 1707), (18, 8250), (20, -7987), (28, 6746), (30, -1910), (42, -16500), (44, -7820), (50, -5743), (52, -11700), (66, 16799), (68, -4346), (70, 3283), (78, -4143), (98, 8250), (99, -8250), (102, -8083), (110, 3868), (117, 8250), (125, 1970), (130, 9563), (154, -16106), (165, 3880), (170, 10256), (182, 2400), (195, -5850), (242, 3486), (275, -4107), (286, -7820), (325, 2137), (338, 5850), (363, 4107), (385, 8250), (429, -7987), (455, -8250), (507, 5850), (605, -5850), (715, 11700), (845, -5850)] := by
  change add (mul [(1, 4107)] (minor tbl 0x4216320)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x3216320, [(1, 4668)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(8, 1182), (12, 6375), (18, 8250), (20, 6017), (28, -7258), (30, 2758), (42, -16500), (44, 1516), (50, -15079), (52, -16368), (66, 7463), (68, -4346), (70, 3283), (78, 525), (98, 8250), (99, -8250), (102, -8083), (110, 8536), (117, 8250), (125, 1970), (130, 14231), (154, -16106), (165, 3880), (170, 10256), (182, 2400), (195, -5850), (242, 3486), (275, -4107), (286, -7820), (325, 2137), (338, 5850), (363, 4107), (385, 8250), (429, -7987), (455, -8250), (507, 5850), (605, -5850), (715, 11700), (845, -5850)] := by
  change add (mul [(1, 4668)] (minor tbl 0x3216320)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x4325320, [(1, 1591)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, -2000), (12, 9557), (18, 8250), (20, 9199), (28, -4076), (30, 4349), (42, -16500), (44, 4698), (50, -15079), (52, -21141), (66, 4281), (68, -4346), (70, 101), (78, 525), (98, 8250), (99, -8250), (102, -8083), (110, 8536), (117, 8250), (125, 1970), (130, 14231), (154, -14515), (165, 3880), (170, 10256), (182, 2400), (195, -5850), (242, 3486), (275, -4107), (286, -7820), (325, 2137), (338, 5850), (363, 4107), (385, 8250), (429, -7987), (455, -8250), (507, 5850), (605, -5850), (715, 11700), (845, -5850)] := by
  change add (mul [(1, 1591)] (minor tbl 0x4325320)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x6415320, [(1, 900)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, -2000), (12, 9557), (18, 8250), (20, 11899), (28, -4076), (30, 2549), (42, -16500), (44, 1998), (50, -15079), (52, -21141), (66, 5181), (68, -4346), (70, 101), (78, -375), (98, 8250), (99, -8250), (102, -6283), (110, 10336), (117, 8250), (125, 1970), (130, 14231), (154, -14515), (165, 3880), (170, 6656), (182, 2400), (195, -4950), (242, 2586), (275, -4107), (286, -6920), (325, 1237), (338, 5850), (363, 4107), (374, 1800), (385, 8250), (425, 900), (429, -7087), (455, -8250), (507, 4950), (561, -900), (605, -5850), (715, 10800), (845, -4950)] := by
  change add (mul [(1, 900)] (minor tbl 0x6415320)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x5415320, [(1, 15)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, -2000), (12, 9587), (18, 8220), (20, 11929), (28, -4106), (30, 2564), (42, -16500), (44, 1968), (50, -15109), (52, -21141), (66, 5211), (68, -4346), (70, 131), (78, -435), (98, 8250), (99, -8250), (102, -6283), (110, 10336), (117, 8265), (125, 1970), (130, 14261), (154, -14530), (165, 3880), (170, 6656), (182, 2430), (195, -4950), (242, 2586), (275, -4107), (286, -6920), (325, 1237), (338, 5850), (363, 4107), (374, 1800), (385, 8250), (425, 900), (429, -7087), (455, -8265), (507, 4950), (561, -900), (605, -5850), (715, 10800), (845, -4950)] := by
  change add (mul [(1, 15)] (minor tbl 0x5415320)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x6215320, [(1, 4950)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, -6950), (12, 14537), (18, 8220), (20, 21829), (28, -4106), (30, -7336), (42, -21450), (44, -12882), (50, -15109), (52, -26091), (66, 5211), (68, 5554), (70, -4819), (78, 4515), (98, 8250), (99, -8250), (102, -1333), (105, 4950), (110, 20236), (117, 8265), (125, 1970), (130, 14261), (154, -4630), (165, 3880), (170, -3244), (182, 2430), (195, -4950), (242, 2586), (273, -4950), (275, -4107), (286, -6920), (325, 1237), (338, 5850), (363, 4107), (374, 1800), (385, 3300), (425, 900), (429, -7087), (455, -3315), (507, 4950), (561, -900), (605, -5850), (715, 10800), (845, -4950)] := by
  change add (mul [(1, 4950)] (minor tbl 0x6215320)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x5215320, [(1, -8265)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 9580), (12, -18523), (18, 24750), (20, 21829), (28, 20689), (30, -7336), (42, 11610), (44, -12882), (50, -15109), (52, -26091), (63, -8265), (66, 5211), (68, 5554), (70, -37879), (78, 4515), (98, -8280), (99, -8250), (102, -1333), (105, 4950), (110, 20236), (117, 8265), (125, 1970), (130, 14261), (154, -4630), (165, 3880), (170, -3244), (182, 2430), (195, -4950), (242, 2586), (245, 8265), (273, -4950), (275, -4107), (286, -6920), (325, 1237), (338, 5850), (363, 4107), (374, 1800), (385, 3300), (425, 900), (429, -7087), (455, -3315), (507, 4950), (561, -900), (605, -5850), (715, 10800), (845, -4950)] := by
  change add (mul [(1, -8265)] (minor tbl 0x5215320)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x4215320, [(1, 543)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 8494), (12, -17437), (18, 24750), (20, 20200), (28, 20689), (30, -7336), (42, 10524), (44, -11796), (50, -14023), (52, -25005), (63, -8265), (66, 4125), (68, 5554), (70, -35707), (78, 5058), (98, -8280), (99, -8250), (102, -1333), (105, 4950), (110, 20236), (117, 8265), (125, 1970), (130, 13175), (154, -5716), (165, 3880), (170, -3244), (175, -543), (182, 2430), (195, -4950), (231, 543), (242, 2586), (245, 8265), (273, -4950), (275, -4107), (286, -6920), (325, 1237), (338, 5850), (363, 4107), (374, 1800), (385, 3300), (425, 900), (429, -7087), (455, -3315), (507, 4950), (561, -900), (605, -5850), (715, 10800), (845, -4950)] := by
  change add (mul [(1, 543)] (minor tbl 0x4215320)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x6414320, [(1, -900)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 8494), (12, -17437), (18, 24750), (20, 17500), (28, 20689), (30, -5536), (42, 10524), (44, -9096), (50, -14023), (52, -25005), (63, -8265), (66, 3225), (68, 5554), (70, -35707), (78, 5058), (98, -8280), (99, -8250), (102, -3133), (105, 4950), (110, 18436), (117, 8265), (125, 1970), (130, 12275), (154, -5716), (165, 3880), (170, 356), (175, -543), (182, 2430), (195, -4950), (231, 543), (242, 3486), (245, 8265), (273, -4950), (275, -4107), (286, -6020), (325, 2137), (338, 5850), (363, 4107), (385, 3300), (429, -7987), (455, -3315), (507, 4950), (605, -5850), (715, 10800), (845, -4950)] := by
  change add (mul [(1, -900)] (minor tbl 0x6414320)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x5414320, [(1, -1594)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, 8494), (12, -20625), (18, 27938), (20, 14312), (28, 23877), (30, -7130), (42, 10524), (44, -5908), (50, -10835), (52, -25005), (63, -8265), (66, 37), (68, 5554), (70, -38895), (78, 1870), (98, -8280), (99, -8250), (102, -3133), (105, 4950), (110, 18436), (117, 8265), (125, 1970), (130, 18651), (154, -4122), (165, 3880), (170, 356), (175, -543), (182, 2430), (195, -4950), (231, 543), (242, 3486), (245, 8265), (273, -4950), (275, -4107), (286, -9208), (325, 543), (338, 5850), (363, 4107), (385, 3300), (429, -6393), (455, -3315), (507, 4950), (605, -5850), (715, 10800), (845, -4950)] := by
  change add (mul [(1, -1594)] (minor tbl 0x5414320)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x6314320, [(1, -5850)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 2644), (12, -20625), (18, 27938), (20, 2612), (28, 23877), (30, 4570), (42, 10524), (44, 5792), (50, -10835), (52, -30855), (63, -8265), (66, 5887), (68, 17254), (70, -38895), (78, 1870), (98, -8280), (99, -8250), (102, -14833), (105, 4950), (110, 12586), (117, 8265), (125, 1970), (130, 24501), (154, -4122), (165, -1970), (170, 6206), (175, -543), (182, 2430), (195, -4950), (231, 543), (242, -8214), (245, 8265), (273, -4950), (275, -4107), (286, -9208), (325, 543), (338, 5850), (363, 4107), (385, 3300), (429, -543), (455, -3315), (507, 4950), (715, 4950), (845, -4950)] := by
  change add (mul [(1, -5850)] (minor tbl 0x6314320)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x5314320, [(1, 8250)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 19144), (12, 4125), (18, 11438), (20, -13888), (28, 7377), (30, 4570), (42, 10524), (44, 5792), (50, -10835), (52, -47355), (63, -8265), (66, -27113), (68, 17254), (70, -22395), (78, 18370), (98, -8280), (102, -14833), (105, 4950), (110, 29086), (117, 8265), (125, 1970), (130, 16251), (154, 12378), (165, -1970), (170, 6206), (175, -543), (182, 2430), (195, -4950), (231, 543), (242, -8214), (245, 8265), (273, -4950), (275, -4107), (286, -9208), (325, 543), (338, 5850), (363, 4107), (385, -4950), (429, -543), (455, -3315), (507, 4950), (715, 4950), (845, -4950)] := by
  change add (mul [(1, 8250)] (minor tbl 0x5314320)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x4314320, [(1, -4107)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 10930), (12, 4125), (18, 11438), (20, 2540), (28, 7377), (30, 4570), (42, 10524), (44, -6529), (50, -19049), (52, -47355), (63, -8265), (66, -10685), (68, 17254), (70, -22395), (78, 18370), (98, -8280), (102, -14833), (105, 4950), (110, 12658), (117, 8265), (125, 1970), (130, 16251), (154, 12378), (165, -1970), (170, 6206), (175, -543), (182, 2430), (195, -4950), (231, 543), (245, 8265), (273, -4950), (286, -9208), (325, 543), (338, 5850), (385, -4950), (429, -543), (455, -3315), (507, 4950), (715, 4950), (845, -4950)] := by
  change add (mul [(1, -4107)] (minor tbl 0x4314320)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x5316410, [(1, 9390)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 20320), (12, 4125), (18, 11438), (20, 21320), (28, -11403), (30, 4570), (42, 10524), (44, -15919), (50, -19049), (52, -37965), (63, -8265), (66, -10685), (68, -1526), (70, -3615), (78, 18370), (98, -8280), (102, -14833), (105, 4950), (110, 12658), (117, 8265), (125, 1970), (130, -2529), (154, 2988), (165, -1970), (170, -3184), (175, -543), (182, 21210), (195, -4950), (231, 543), (245, 8265), (273, -4950), (286, -18598), (325, 543), (338, 5850), (374, 18780), (385, -4950), (429, -543), (455, -12705), (507, 4950), (715, 4950), (845, 4440)] := by
  change add (mul [(1, 9390)] (minor tbl 0x5316410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x4316410, [(1, -1570)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 18750), (12, 4125), (18, 11438), (20, 18180), (28, -8263), (30, 4570), (42, 10524), (44, -14349), (50, -19049), (52, -39535), (63, -8265), (66, -10685), (68, 1614), (70, -6755), (78, 18370), (98, -8280), (102, -14833), (105, 4950), (110, 12658), (117, 8265), (125, 1970), (130, -959), (154, 4558), (165, -1970), (170, -1614), (175, -543), (182, 21210), (195, -4950), (231, 543), (245, 8265), (273, -4950), (286, -17028), (325, 543), (338, 5850), (374, 15640), (385, -4950), (429, -543), (455, -12705), (507, 4950), (715, 4950), (845, 4440)] := by
  change add (mul [(1, -1570)] (minor tbl 0x4316410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5216410, [(1, -9390)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 9360), (12, 13515), (18, 11438), (20, 27570), (28, 10517), (30, 4570), (42, -8256), (44, -42519), (50, -19049), (52, -48925), (63, -8265), (66, -10685), (68, 20394), (70, 2635), (78, 18370), (98, -8280), (102, -5443), (105, 4950), (110, 12658), (117, 8265), (125, 1970), (130, 8431), (154, 4558), (165, -1970), (170, -20394), (175, -543), (182, 2430), (195, -4950), (231, 543), (245, 8265), (273, 4440), (286, 1752), (325, 543), (338, 5850), (374, 15640), (385, -4950), (429, -543), (455, -12705), (507, -4440), (715, 4950), (845, 4440)] := by
  change add (mul [(1, -9390)] (minor tbl 0x5216410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x4216410, [(1, 10197)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 19557), (12, 3318), (18, 11438), (20, 17373), (28, -9877), (30, 4570), (42, 12138), (44, -11928), (50, -19049), (52, -38728), (63, -8265), (66, -10685), (70, -7562), (78, 8173), (98, -8280), (102, -15640), (105, 4950), (110, 12658), (117, 8265), (125, 1970), (130, -1766), (154, 4558), (165, -1970), (175, -543), (182, 2430), (195, -4950), (231, 543), (245, 8265), (273, 4440), (286, 1752), (325, 543), (338, 5850), (374, 15640), (385, -4950), (429, -543), (455, -12705), (507, -4440), (715, 4950), (845, 4440)] := by
  change add (mul [(1, 10197)] (minor tbl 0x4216410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x5415410, [(1, 2925)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 19557), (12, 3318), (18, 11438), (20, 17373), (28, -9877), (30, 4570), (42, 12138), (44, -11928), (50, -19049), (52, -21178), (63, -8265), (66, -10685), (70, -7562), (78, 8173), (98, -8280), (102, -15640), (105, 4950), (110, 12658), (117, 8265), (125, 1970), (130, -1766), (154, 4558), (165, -1970), (175, -543), (182, 2430), (195, -4950), (231, 543), (245, 8265), (273, 4440), (286, 1752), (325, 543), (374, 15640), (385, -4950), (429, -543), (455, -12705), (507, -4440), (715, 4950), (845, 4440)] := by
  change add (mul [(1, 2925)] (minor tbl 0x5415410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x6315410, [(1, -7820)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 19557), (12, -4502), (18, 11438), (20, 17373), (28, -9877), (30, 4570), (42, 4318), (44, -4108), (50, -19049), (52, -21178), (63, -8265), (66, -10685), (70, -7562), (78, 353), (98, -8280), (105, 4950), (110, 12658), (117, 8265), (125, 1970), (130, -1766), (154, 12378), (165, -1970), (175, -543), (182, 2430), (195, -4950), (231, 543), (245, 8265), (273, 4440), (286, 9572), (325, 543), (385, -4950), (429, -543), (455, -12705), (507, -4440), (715, 4950), (845, 4440)] := by
  change add (mul [(1, -7820)] (minor tbl 0x6315410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x5315410, [(1, 6106)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 19557), (12, 13816), (18, 11438), (20, 17373), (28, -9877), (30, 4570), (42, 4318), (44, -22426), (50, -19049), (52, -8966), (63, -8265), (66, -10685), (70, -7562), (78, -11859), (98, -8280), (105, 4950), (110, 12658), (117, 8265), (125, 1970), (130, 4340), (154, 12378), (165, -1970), (175, -543), (182, 2430), (195, -4950), (231, 543), (245, 8265), (273, 4440), (286, 9572), (325, 543), (385, -4950), (429, -543), (455, -12705), (507, -4440), (715, 4950), (845, 4440)] := by
  change add (mul [(1, 6106)] (minor tbl 0x5315410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x4315410, [(1, -4786)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 19557), (12, -542), (18, 11438), (20, 17373), (28, -9877), (30, 4570), (42, 4318), (44, -8068), (50, -19049), (52, 606), (63, -8265), (66, -10685), (70, -7562), (78, -11859), (98, -8280), (105, 4950), (110, 12658), (117, 8265), (125, 1970), (130, 9126), (154, 12378), (165, -1970), (175, -543), (182, 2430), (195, -4950), (231, 543), (245, 8265), (273, 4440), (325, 543), (385, -4950), (429, -543), (455, -12705), (507, -4440), (715, 4950), (845, 4440)] := by
  change add (mul [(1, -4786)] (minor tbl 0x4315410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x5215410, [(1, 1215)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 19557), (12, -542), (18, 11438), (20, 13728), (28, -6232), (30, 4570), (42, 4318), (44, -8068), (50, -19049), (52, 3036), (63, -8265), (66, -10685), (70, -7562), (78, -10644), (98, -8280), (105, 4950), (110, 12658), (117, 8265), (125, 1970), (130, 9126), (154, 12378), (165, -1970), (175, -543), (195, -4950), (231, 543), (245, 8265), (273, 4440), (325, 543), (385, -4950), (429, -543), (455, -12705), (507, -4440), (715, 4950), (845, 4440)] := by
  change add (mul [(1, 1215)] (minor tbl 0x5215410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x4215410, [(1, 1518)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 19557), (12, -542), (18, 11438), (20, 9174), (28, -1678), (30, 4570), (42, 4318), (44, -8068), (50, -19049), (63, -8265), (66, -10685), (70, -7562), (78, -12162), (98, -8280), (105, 4950), (110, 12658), (117, 8265), (125, 1970), (130, 12162), (154, 12378), (165, -1970), (175, -543), (195, -4950), (231, 543), (245, 8265), (273, 4440), (325, 543), (385, -4950), (429, -543), (455, -12705), (507, -4440), (715, 4950), (845, 4440)] := by
  change add (mul [(1, 1518)] (minor tbl 0x4215410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x6316310, [(1, 2220)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 19557), (12, -542), (18, 11438), (20, 4734), (28, -1678), (30, 4570), (42, 4318), (44, -8068), (50, -19049), (63, -8265), (66, -10685), (70, 5758), (78, -12162), (98, -12720), (105, 4950), (110, 12658), (117, 8265), (125, 1970), (130, 21042), (154, 12378), (165, -1970), (175, -4983), (195, -4950), (231, 543), (245, 8265), (273, 4440), (325, 543), (385, -4950), (429, -543), (455, -8265), (507, -4440), (715, 4950)] := by
  change add (mul [(1, 2220)] (minor tbl 0x6316310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x5316310, [(1, 4950)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 19557), (12, -542), (18, 11438), (20, 19584), (28, -11578), (30, -380), (42, 14218), (44, -8068), (50, -19049), (63, -8265), (66, -10685), (70, 15658), (78, -12162), (98, -12720), (110, 12658), (117, 8265), (125, 1970), (130, 25992), (154, 12378), (165, -1970), (170, -19800), (175, -4983), (231, 543), (245, 8265), (273, 4440), (325, -4407), (385, -4950), (425, 4950), (429, -543), (455, -8265), (507, -4440), (715, 4950)] := by
  change add (mul [(1, 4950)] (minor tbl 0x5316310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x4316310, [(1, -4950)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 19557), (12, -542), (18, 11438), (20, 4734), (28, -1678), (30, -380), (42, 14218), (44, -8068), (50, -19049), (63, -8265), (66, -10685), (70, 5758), (78, -12162), (98, -12720), (110, 17608), (117, 8265), (125, 1970), (130, 21042), (154, 2478), (165, -1970), (175, -4983), (231, 543), (245, 8265), (273, 4440), (325, 543), (429, -543), (455, -8265), (507, -4440)] := by
  change add (mul [(1, -4950)] (minor tbl 0x4316310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x5216310, [(1, -8265)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 27822), (12, -542), (18, 3173), (20, -3531), (28, 23117), (30, 7885), (42, -18842), (44, -24598), (50, -19049), (52, 8265), (66, 5845), (68, -16530), (70, 5758), (78, -12162), (98, -12720), (102, 16530), (110, 9343), (125, 1970), (130, 12777), (154, 2478), (165, -1970), (170, 16530), (175, -4983), (195, 8265), (231, 543), (245, 8265), (255, -8265), (273, 4440), (325, 543), (429, -543), (455, -8265), (507, -4440)] := by
  change add (mul [(1, -8265)] (minor tbl 0x5216310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4216310, [(1, 4983)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 22839), (12, -542), (18, 3173), (20, 1452), (28, 8168), (30, 2902), (42, -8876), (44, -14632), (50, -19049), (52, 3282), (66, 10828), (68, -6564), (70, 5758), (78, -12162), (98, -12720), (102, 6564), (110, 14326), (125, 1970), (130, 17760), (154, 12444), (165, -1970), (170, 6564), (175, -4983), (195, 3282), (231, -4440), (242, -9966), (245, 8265), (255, -3282), (273, 4440), (325, 543), (429, 4440), (455, -8265), (507, -4440)] := by
  change add (mul [(1, 4983)] (minor tbl 0x4216310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4315310, [(1, 4440)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 13959), (12, 8338), (18, 3173), (20, 19212), (28, 8168), (30, 7342), (42, -8876), (44, -5752), (50, -27929), (52, 3282), (66, 1948), (68, -6564), (70, 5758), (78, -12162), (98, -12720), (102, 6564), (110, 18766), (125, 1970), (154, 12444), (165, -1970), (170, 6564), (175, -4983), (195, 3282), (231, -4440), (242, -9966), (245, 8265), (255, -3282), (273, 4440), (325, 4983), (429, 4440), (455, -8265), (507, -4440)] := by
  change add (mul [(1, 4440)] (minor tbl 0x4315310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x6215310, [(1, 8265)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 5694), (12, 16603), (18, 3173), (20, 35742), (28, -16627), (30, 7342), (42, -8876), (44, -5752), (50, -27929), (52, -4983), (66, 1948), (68, 9966), (70, 14023), (78, -3897), (98, 3810), (102, -9966), (110, 18766), (125, 1970), (154, 12444), (165, -1970), (170, -9966), (175, -4983), (195, -4983), (231, -4440), (242, -9966), (255, 4983), (273, 4440), (325, 4983), (429, 4440), (507, -4440)] := by
  change add (mul [(1, 8265)] (minor tbl 0x6215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x5215310, [(1, -4753)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 29459), (12, -2409), (18, -1580), (20, 26236), (28, -26133), (30, 16848), (42, 630), (44, -5752), (50, -27929), (52, -4983), (66, 1948), (68, 9966), (70, 9270), (78, -3897), (98, 3810), (102, -9966), (110, 18766), (125, 1970), (154, 12444), (165, -1970), (170, -9966), (175, -4983), (195, -4983), (231, -4440), (242, -9966), (255, 4983), (273, 4440), (325, 4983), (429, 4440), (507, -4440)] := by
  change add (mul [(1, -4753)] (minor tbl 0x5215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4215310, [(1, 1782)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 20549), (12, 1155), (18, -1580), (20, 29800), (28, -22569), (30, 13284), (42, 630), (44, -2188), (50, -27929), (52, -1419), (66, 3730), (68, 9966), (70, 11052), (78, -7461), (98, 3810), (102, -9966), (110, 18766), (125, 1970), (130, -3564), (154, 8880), (165, -1970), (170, -9966), (175, -4983), (195, -3201), (231, -4440), (242, -9966), (255, 4983), (273, 4440), (325, 4983), (429, 4440), (507, -4440)] := by
  change add (mul [(1, 1782)] (minor tbl 0x4215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4314310, [(1, -2763)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 26075), (12, 1155), (18, -1580), (20, 18748), (28, -22569), (30, 13284), (42, 630), (44, -13240), (50, -22403), (52, -1419), (66, 3730), (68, 9966), (70, 11052), (78, -7461), (98, 3810), (102, -9966), (110, 13240), (125, 1970), (130, -3564), (154, 8880), (165, -1970), (170, -9966), (175, -4983), (195, -3201), (231, -4440), (242, -4440), (255, 4983), (273, 4440), (325, 4983), (429, 4440), (507, -4440)] := by
  change add (mul [(1, -2763)] (minor tbl 0x4314310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x6214310, [(1, -4983)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 31058), (12, -3828), (18, -1580), (20, 8782), (28, -7620), (30, 13284), (42, 630), (44, -13240), (50, -17420), (52, 3564), (66, 3730), (70, -8880), (78, -12444), (98, 3810), (110, 13240), (125, 1970), (130, -3564), (154, 8880), (165, -1970), (195, 1782), (231, -4440), (242, -4440), (273, 4440), (429, 4440), (507, -4440)] := by
  change add (mul [(1, -4983)] (minor tbl 0x6214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x5214310, [(1, -1782)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 39968), (12, -10956), (18, -3362), (20, 1654), (28, -7620), (30, 20412), (42, 630), (44, -13240), (50, -19202), (66, 3730), (70, -8880), (78, -8880), (98, 3810), (110, 13240), (125, 1970), (154, 8880), (165, -1970), (231, -4440), (242, -4440), (273, 4440), (429, 4440), (507, -4440)] := by
  change add (mul [(1, -1782)] (minor tbl 0x5214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4214310, [(1, 4650)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 16718), (12, -1656), (18, -3362), (20, 20254), (28, -7620), (30, 11112), (42, 630), (44, -3940), (50, -14552), (66, 8380), (70, -8880), (78, -8880), (98, 3810), (110, 3940), (125, 1970), (154, 8880), (165, -1970), (231, -4440), (242, -4440), (273, 4440), (429, 4440), (507, -4440)] := by
  change add (mul [(1, 4650)] (minor tbl 0x4214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x3214310, [(1, 1970)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 12778), (12, 2284), (18, -3362), (20, 14344), (28, -7620), (30, 7172), (42, 630), (50, -2732), (66, 4440), (70, -8880), (78, -8880), (98, 3810), (154, 8880), (231, -4440), (242, -4440), (273, 4440), (429, 4440), (507, -4440)] := by
  change add (mul [(1, 1970)] (minor tbl 0x3214310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x6216210, [(1, -2220)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 12778), (12, 6724), (18, -3362), (20, 14344), (28, -7620), (30, 7172), (42, -3810), (50, -2732), (70, -8880), (78, -17760), (98, 8250), (117, 4440)] := by
  change add (mul [(1, -2220)] (minor tbl 0x6216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, 4125)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 4528), (12, 23224), (18, -11612), (20, 14344), (28, 8880), (30, 7172), (42, 4440), (50, -2732), (70, -8880), (78, -17760), (117, 4440)] := by
  change add (mul [(1, 4125)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x4215210, [(1, -4440)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 13408), (12, 5464), (18, -2732), (20, 5464), (30, 2732), (50, -2732)] := by
  change add (mul [(1, -4440)] (minor tbl 0x4215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -1366)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 16140)] := by
  change add (mul [(1, -1366)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x6d5191a0c0468000, scale := 16140,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 16140) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes534266

#print axioms Core4Spokes534266.all_checked
#print axioms Core4Spokes534266.no_realization

namespace Core4Spokes534364

private abbrev tbl := table 7 7 0x4d5991a0c0468000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_2 : minor tbl 0x3216210 = [(12, 1), (18, -1), (28, 2), (30, 1), (42, -3), (44, -2), (63, 1), (66, 2), (70, -2), (78, 1), (110, 2), (117, -1), (165, -1), (195, 1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x5216210 = [(12, 1), (18, -1), (28, -2), (42, 3), (44, 2), (66, -3), (78, 1), (98, 2), (99, 1), (117, -1), (147, -1), (154, -2), (273, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x6214310 = [(8, -1), (12, 1), (28, -1), (30, -1), (42, 1), (50, 1), (52, -1), (68, 2), (70, 2), (78, 1), (102, -2), (170, -2), (175, -1), (195, -1), (255, 1), (325, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x6215310 = [(8, -1), (12, 1), (28, -1), (30, -1), (42, 1), (44, 2), (52, -1), (66, -2), (70, 3), (78, 1), (110, -2), (165, 1), (195, -1), (245, -1), (455, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x4216310 = [(8, -1), (20, 1), (28, -3), (30, -1), (42, 2), (44, 2), (52, -1), (66, 1), (68, 2), (102, -2), (110, 1), (130, 1), (154, 2), (170, -2), (195, -1), (231, -1), (242, -2), (255, 1), (429, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x5216310 = [(8, -1), (18, 1), (20, 1), (28, -3), (30, -1), (42, 4), (44, 4), (52, -1), (63, -1), (66, -4), (110, -1), (117, 1), (130, 1), (165, 1), (195, -1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_14 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_15 : minor tbl 0x6215410 = [(20, -1), (28, 1), (44, -2), (66, -1), (68, 2), (70, -1), (98, 1), (102, 1), (110, 2), (130, -1), (182, 1), (238, -2)] := by decide +kernel
private theorem minor_16 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_17 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x6315410 = [(12, 1), (42, 1), (44, -3), (68, 2), (78, 1), (102, -2), (110, -1), (154, -1), (170, 1), (242, 2), (286, -1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x4216410 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, 2), (44, 3), (52, 1), (68, -2), (70, -1), (78, -1), (102, -1), (130, -1), (170, 2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x5216510 = [(8, 1), (12, -1), (28, -3), (42, 2), (44, 1), (52, 1), (66, -1), (78, -1), (98, -1), (154, 2), (182, -1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x6216510 = [(8, -1), (12, -1), (28, 2), (42, 1), (44, 1), (52, 2), (66, 1), (98, -4), (154, 3), (182, -1), (231, -1), (242, -2), (273, 1), (286, 1), (338, -1), (343, 1), (429, 1), (507, -1), (637, -2), (1183, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x6316510 = [(8, -1), (12, 1), (20, -1), (28, 2), (42, -2), (52, 2), (70, 1), (78, -2), (98, -1), (110, 1), (147, 1), (182, 2), (273, -2), (338, -1), (385, -1), (455, 1), (507, 1), (715, 1), (845, -1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x6516510 = [(8, -2), (28, 2), (44, 2), (52, 2), (98, -2), (154, 2), (182, 2), (242, -2), (286, 2), (338, -2)] := by decide +kernel
private theorem minor_25 : minor tbl 0x4314320 = [(8, 2), (20, -4), (44, 3), (50, 2), (66, -4), (110, 4), (242, -2), (275, -1), (363, 1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x5314320 = [(8, 2), (12, 3), (18, -2), (20, -2), (28, -2), (52, -2), (66, -4), (70, 2), (78, 2), (99, 1), (110, 2), (130, -1), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x6314320 = [(8, 1), (20, -1), (28, 3), (42, -2), (44, -2), (52, 1), (66, -1), (68, -2), (102, 2), (110, 3), (130, -1), (154, -2), (170, -1), (231, 1), (242, 2), (429, -1), (605, -1), (715, 1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x5414320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, 2), (130, -4), (154, -1), (286, 2), (325, 1), (429, -1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x4215320 = [(8, -2), (12, 2), (20, -3), (42, -2), (44, 2), (50, 2), (52, 2), (66, -2), (70, 4), (78, 1), (130, -2), (154, -2), (175, -1), (231, 1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5215320 = [(8, -2), (12, 4), (18, -2), (28, -3), (42, -4), (63, 1), (70, 4), (98, 2), (245, -1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x6215320 = [(8, -1), (12, 1), (28, 2), (42, -3), (44, -1), (52, -1), (66, 1), (70, 1), (78, 1), (98, -2), (147, 1), (154, 2), (273, -1), (385, -1), (455, 1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x5415320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, -4), (117, 1), (130, 2), (154, -1), (182, 2), (455, -1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x6415320 = [(20, 1), (28, 2), (42, -2), (44, -3), (50, -1), (66, 3), (70, 1), (78, -1), (110, -2), (130, 2), (182, -2), (242, 1), (273, 1), (275, 1), (286, 1), (325, -1), (363, -1), (429, 1), (507, -1), (715, -1), (845, 1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x4216320 = [(12, 1), (20, -1), (28, -2), (50, 1), (66, -3), (68, 2), (70, -1), (78, 1), (102, 1), (110, 4), (130, -1), (154, 2), (170, -2), (242, -2), (275, -1), (325, 1), (363, 1), (429, -1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x6216320 = [(8, 1), (12, 1), (20, -1), (28, -1), (42, -1), (44, -1), (52, -2), (66, -1), (98, 2), (110, 2), (130, 2), (154, -3), (182, -1), (231, 1), (242, 2), (273, -1), (286, -1), (338, 1), (429, -1), (507, 1), (605, -1), (715, 2), (845, -1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x5216520 = [(28, 1), (42, 1), (98, -5), (154, 3), (182, 1), (231, -1), (273, 1), (343, 1), (637, -1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x5416520 = [(20, -1), (28, 1), (44, -2), (66, 2), (68, 2), (70, 2), (78, 1), (98, -2), (102, -2), (110, -1), (130, -1), (182, -2), (238, 1), (286, 2), (429, -1), (507, 1), (637, 1), (1183, -1)] := by decide +kernel

private def tail_38 : List WeightedMinor := []
private theorem value_38 : sumTerms tbl tail_38 = [] := rfl
private def tail_37 : List WeightedMinor := (0x5416520, [(1, -5286)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(20, 5286), (28, -5286), (44, 10572), (66, -10572), (68, -10572), (70, -10572), (78, -5286), (98, 10572), (102, 10572), (110, 5286), (130, 5286), (182, 10572), (238, -5286), (286, -10572), (429, 5286), (507, -5286), (637, -5286), (1183, 5286)] := by
  change add (mul [(1, -5286)] (minor tbl 0x5416520)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x5216520, [(1, 5286)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(20, 5286), (42, 5286), (44, 10572), (66, -10572), (68, -10572), (70, -10572), (78, -5286), (98, -15858), (102, 10572), (110, 5286), (130, 5286), (154, 15858), (182, 15858), (231, -5286), (238, -5286), (273, 5286), (286, -10572), (343, 5286), (429, 5286), (507, -5286), (637, -10572), (1183, 5286)] := by
  change add (mul [(1, 5286)] (minor tbl 0x5216520)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x6216320, [(1, 4770)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, 4770), (12, 4770), (20, 516), (28, -4770), (42, 516), (44, 5802), (52, -9540), (66, -15342), (68, -10572), (70, -10572), (78, -5286), (98, -6318), (102, 10572), (110, 14826), (130, 14826), (154, 1548), (182, 11088), (231, -516), (238, -5286), (242, 9540), (273, 516), (286, -15342), (338, 4770), (343, 5286), (429, 516), (507, -516), (605, -4770), (637, -10572), (715, 9540), (845, -4770), (1183, 5286)] := by
  change add (mul [(1, 4770)] (minor tbl 0x6216320)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x4216320, [(1, 1683)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 4770), (12, 6453), (20, -1167), (28, -8136), (42, 516), (44, 5802), (50, 1683), (52, -9540), (66, -20391), (68, -7206), (70, -12255), (78, -3603), (98, -6318), (102, 12255), (110, 21558), (130, 13143), (154, 4914), (170, -3366), (182, 11088), (231, -516), (238, -5286), (242, 6174), (273, 516), (275, -1683), (286, -15342), (325, 1683), (338, 4770), (343, 5286), (363, 1683), (429, -1167), (507, -516), (605, -4770), (637, -10572), (715, 9540), (845, -4770), (1183, 5286)] := by
  change add (mul [(1, 1683)] (minor tbl 0x4216320)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x6415320, [(1, 5262)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 4770), (12, 6453), (20, 4095), (28, 2388), (42, -10008), (44, -9984), (50, -3579), (52, -9540), (66, -4605), (68, -7206), (70, -6993), (78, -8865), (98, -6318), (102, 12255), (110, 11034), (130, 23667), (154, 4914), (170, -3366), (182, 564), (231, -516), (238, -5286), (242, 11436), (273, 5778), (275, 3579), (286, -10080), (325, -3579), (338, 4770), (343, 5286), (363, -3579), (429, 4095), (507, -5778), (605, -4770), (637, -10572), (715, 4278), (845, 492), (1183, 5286)] := by
  change add (mul [(1, 5262)] (minor tbl 0x6415320)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x5415320, [(1, -2590)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 4770), (12, 1273), (18, 5180), (20, -1085), (28, 7568), (30, -2590), (42, -10008), (44, -4804), (50, 1601), (52, -9540), (66, -9785), (68, -7206), (70, -12173), (78, 1495), (98, -6318), (102, 12255), (110, 11034), (117, -2590), (130, 18487), (154, 7504), (170, -3366), (182, -4616), (231, -516), (238, -5286), (242, 11436), (273, 5778), (275, 3579), (286, -10080), (325, -3579), (338, 4770), (343, 5286), (363, -3579), (429, 4095), (455, 2590), (507, -5778), (605, -4770), (637, -10572), (715, 4278), (845, 492), (1183, 5286)] := by
  change add (mul [(1, -2590)] (minor tbl 0x5415320)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x6215320, [(1, -19203)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, 23973), (12, -17930), (18, 5180), (20, -1085), (28, -30838), (30, -2590), (42, 47601), (44, 14399), (50, 1601), (52, 9663), (66, -28988), (68, -7206), (70, -31376), (78, -17708), (98, 32088), (102, 12255), (110, 11034), (117, -2590), (130, 18487), (147, -19203), (154, -30902), (170, -3366), (182, -4616), (231, -516), (238, -5286), (242, 11436), (273, 24981), (275, 3579), (286, -10080), (325, -3579), (338, 4770), (343, 5286), (363, -3579), (385, 19203), (429, 4095), (455, -16613), (507, -5778), (605, -4770), (637, -10572), (715, 4278), (845, 492), (1183, 5286)] := by
  change add (mul [(1, -19203)] (minor tbl 0x6215320)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5215320, [(1, -16121)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 56215), (12, -82414), (18, 37422), (20, -1085), (28, 17525), (30, -2590), (42, 112085), (44, 14399), (50, 1601), (52, 9663), (63, -16121), (66, -28988), (68, -7206), (70, -95860), (78, -17708), (98, -154), (102, 12255), (110, 11034), (117, -2590), (130, 18487), (147, -19203), (154, -30902), (170, -3366), (182, -4616), (231, -516), (238, -5286), (242, 11436), (245, 16121), (273, 24981), (275, 3579), (286, -10080), (325, -3579), (338, 4770), (343, 5286), (363, -3579), (385, 19203), (429, 4095), (455, -16613), (507, -5778), (605, -4770), (637, -10572), (715, 4278), (845, 492), (1183, 5286)] := by
  change add (mul [(1, -16121)] (minor tbl 0x5215320)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x4215320, [(1, -321)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 56857), (12, -83056), (18, 37422), (20, -122), (28, 17525), (30, -2590), (42, 112727), (44, 13757), (50, 959), (52, 9021), (63, -16121), (66, -28346), (68, -7206), (70, -97144), (78, -18029), (98, -154), (102, 12255), (110, 11034), (117, -2590), (130, 19129), (147, -19203), (154, -30260), (170, -3366), (175, 321), (182, -4616), (231, -837), (238, -5286), (242, 11436), (245, 16121), (273, 24981), (275, 3579), (286, -10080), (325, -3579), (338, 4770), (343, 5286), (363, -3579), (385, 19203), (429, 4095), (455, -16613), (507, -5778), (605, -4770), (637, -10572), (715, 4278), (845, 492), (1183, 5286)] := by
  change add (mul [(1, -321)] (minor tbl 0x4215320)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x5414320, [(1, 3258)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 56857), (12, -76540), (18, 30906), (20, 6394), (28, 11009), (30, 668), (42, 112727), (44, 7241), (50, -5557), (52, 9021), (63, -16121), (66, -21830), (68, -7206), (70, -90628), (78, -11513), (98, -154), (102, 12255), (110, 11034), (117, -2590), (130, 6097), (147, -19203), (154, -33518), (170, -3366), (175, 321), (182, -4616), (231, -837), (238, -5286), (242, 11436), (245, 16121), (273, 24981), (275, 3579), (286, -3564), (325, -321), (338, 4770), (343, 5286), (363, -3579), (385, 19203), (429, 837), (455, -16613), (507, -5778), (605, -4770), (637, -10572), (715, 4278), (845, 492), (1183, 5286)] := by
  change add (mul [(1, 3258)] (minor tbl 0x5414320)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x6314320, [(1, -4770)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 52087), (12, -76540), (18, 30906), (20, 11164), (28, -3301), (30, 668), (42, 122267), (44, 16781), (50, -5557), (52, 4251), (63, -16121), (66, -17060), (68, 2334), (70, -90628), (78, -11513), (98, -154), (102, 2715), (110, -3276), (117, -2590), (130, 10867), (147, -19203), (154, -23978), (170, 1404), (175, 321), (182, -4616), (231, -5607), (238, -5286), (242, 1896), (245, 16121), (273, 24981), (275, 3579), (286, -3564), (325, -321), (338, 4770), (343, 5286), (363, -3579), (385, 19203), (429, 5607), (455, -16613), (507, -5778), (637, -10572), (715, -492), (845, 492), (1183, 5286)] := by
  change add (mul [(1, -4770)] (minor tbl 0x6314320)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x5314320, [(1, 18711)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 89509), (12, -20407), (18, -6516), (20, -26258), (28, -40723), (30, 668), (42, 122267), (44, 16781), (50, -5557), (52, -33171), (63, -16121), (66, -91904), (68, 2334), (70, -53206), (78, 25909), (98, -154), (99, 18711), (102, 2715), (110, 34146), (117, -2590), (130, -7844), (147, -19203), (154, 13444), (170, 1404), (175, 321), (182, -4616), (231, -5607), (238, -5286), (242, 1896), (245, 16121), (273, 24981), (275, 3579), (286, -3564), (325, -321), (338, 4770), (343, 5286), (363, -3579), (385, 492), (429, 5607), (455, -16613), (507, -5778), (637, -10572), (715, -492), (845, 492), (1183, 5286)] := by
  change add (mul [(1, 18711)] (minor tbl 0x5314320)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x4314320, [(1, 3579)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 96667), (12, -20407), (18, -6516), (20, -40574), (28, -40723), (30, 668), (42, 122267), (44, 27518), (50, 1601), (52, -33171), (63, -16121), (66, -106220), (68, 2334), (70, -53206), (78, 25909), (98, -154), (99, 18711), (102, 2715), (110, 48462), (117, -2590), (130, -7844), (147, -19203), (154, 13444), (170, 1404), (175, 321), (182, -4616), (231, -5607), (238, -5286), (242, -5262), (245, 16121), (273, 24981), (286, -3564), (325, -321), (338, 4770), (343, 5286), (385, 492), (429, 5607), (455, -16613), (507, -5778), (637, -10572), (715, -492), (845, 492), (1183, 5286)] := by
  change add (mul [(1, 3579)] (minor tbl 0x4314320)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x6516510, [(1, 1248)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 94171), (12, -20407), (18, -6516), (20, -40574), (28, -38227), (30, 668), (42, 122267), (44, 30014), (50, 1601), (52, -30675), (63, -16121), (66, -106220), (68, 2334), (70, -53206), (78, 25909), (98, -2650), (99, 18711), (102, 2715), (110, 48462), (117, -2590), (130, -7844), (147, -19203), (154, 15940), (170, 1404), (175, 321), (182, -2120), (231, -5607), (238, -5286), (242, -7758), (245, 16121), (273, 24981), (286, -1068), (325, -321), (338, 2274), (343, 5286), (385, 492), (429, 5607), (455, -16613), (507, -5778), (637, -10572), (715, -492), (845, 492), (1183, 5286)] := by
  change add (mul [(1, 1248)] (minor tbl 0x6516510)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x6316510, [(1, 492)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 93679), (12, -19915), (18, -6516), (20, -41066), (28, -37243), (30, 668), (42, 121283), (44, 30014), (50, 1601), (52, -29691), (63, -16121), (66, -106220), (68, 2334), (70, -52714), (78, 24925), (98, -3142), (99, 18711), (102, 2715), (110, 48954), (117, -2590), (130, -7844), (147, -18711), (154, 15940), (170, 1404), (175, 321), (182, -1136), (231, -5607), (238, -5286), (242, -7758), (245, 16121), (273, 23997), (286, -1068), (325, -321), (338, 1782), (343, 5286), (429, 5607), (455, -16121), (507, -5286), (637, -10572), (1183, 5286)] := by
  change add (mul [(1, 492)] (minor tbl 0x6316510)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x6216510, [(1, -5286)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 98965), (12, -14629), (18, -6516), (20, -41066), (28, -47815), (30, 668), (42, 115997), (44, 24728), (50, 1601), (52, -40263), (63, -16121), (66, -111506), (68, 2334), (70, -52714), (78, 24925), (98, 18002), (99, 18711), (102, 2715), (110, 48954), (117, -2590), (130, -7844), (147, -18711), (154, 82), (170, 1404), (175, 321), (182, 4150), (231, -321), (238, -5286), (242, 2814), (245, 16121), (273, 18711), (286, -6354), (325, -321), (338, 7068), (429, 321), (455, -16121)] := by
  change add (mul [(1, -5286)] (minor tbl 0x6216510)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x5216510, [(1, 693)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 99658), (12, -15322), (18, -6516), (20, -41066), (28, -49894), (30, 668), (42, 117383), (44, 25421), (50, 1601), (52, -39570), (63, -16121), (66, -112199), (68, 2334), (70, -52714), (78, 24232), (98, 17309), (99, 18711), (102, 2715), (110, 48954), (117, -2590), (130, -7844), (147, -18711), (154, 1468), (170, 1404), (175, 321), (182, 3457), (231, -321), (238, -5286), (242, 2814), (245, 16121), (273, 18711), (286, -6354), (325, -321), (338, 7068), (429, 321), (455, -16121)] := by
  change add (mul [(1, 693)] (minor tbl 0x5216510)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x4216410, [(1, -960)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 98698), (12, -14362), (18, -6516), (20, -40106), (28, -47974), (30, 668), (42, 115463), (44, 22541), (50, 1601), (52, -40530), (63, -16121), (66, -112199), (68, 4254), (70, -51754), (78, 25192), (98, 17309), (99, 18711), (102, 3675), (110, 48954), (117, -2590), (130, -6884), (147, -18711), (154, 1468), (170, -516), (175, 321), (182, 3457), (231, -321), (238, -5286), (242, 2814), (245, 16121), (273, 18711), (286, -6354), (325, -321), (338, 7068), (429, 321), (455, -16121)] := by
  change add (mul [(1, -960)] (minor tbl 0x4216410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x5415410, [(1, 3534)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 98698), (12, -14362), (18, -6516), (20, -40106), (28, -47974), (30, 668), (42, 115463), (44, 22541), (50, 1601), (52, -19326), (63, -16121), (66, -112199), (68, 4254), (70, -51754), (78, 25192), (98, 17309), (99, 18711), (102, 3675), (110, 48954), (117, -2590), (130, -6884), (147, -18711), (154, 1468), (170, -516), (175, 321), (182, 3457), (231, -321), (238, -5286), (242, 2814), (245, 16121), (273, 18711), (286, -6354), (325, -321), (429, 321), (455, -16121)] := by
  change add (mul [(1, 3534)] (minor tbl 0x5415410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x6315410, [(1, 516)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 98698), (12, -13846), (18, -6516), (20, -40106), (28, -47974), (30, 668), (42, 115979), (44, 20993), (50, 1601), (52, -19326), (63, -16121), (66, -112199), (68, 5286), (70, -51754), (78, 25708), (98, 17309), (99, 18711), (102, 2643), (110, 48438), (117, -2590), (130, -6884), (147, -18711), (154, 952), (175, 321), (182, 3457), (231, -321), (238, -5286), (242, 3846), (245, 16121), (273, 18711), (286, -6870), (325, -321), (429, 321), (455, -16121)] := by
  change add (mul [(1, 516)] (minor tbl 0x6315410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x5315410, [(1, 16500)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 98698), (12, 35654), (18, -6516), (20, -40106), (28, -47974), (30, 668), (42, 115979), (44, -28507), (50, 1601), (52, 13674), (63, -16121), (66, -112199), (68, 5286), (70, -51754), (78, -7292), (98, 17309), (99, 18711), (102, 2643), (110, 48438), (117, -2590), (130, 9616), (147, -18711), (154, 952), (175, 321), (182, 3457), (231, -321), (238, -5286), (242, 3846), (245, 16121), (273, 18711), (286, -6870), (325, -321), (429, 321), (455, -16121)] := by
  change add (mul [(1, 16500)] (minor tbl 0x5315410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x4315410, [(1, 3435)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 98698), (12, 45959), (18, -6516), (20, -40106), (28, -47974), (30, 668), (42, 115979), (44, -38812), (50, 1601), (52, 6804), (63, -16121), (66, -112199), (68, 5286), (70, -51754), (78, -7292), (98, 17309), (99, 18711), (102, 2643), (110, 48438), (117, -2590), (130, 6181), (147, -18711), (154, 952), (175, 321), (182, 3457), (231, -321), (238, -5286), (242, 3846), (245, 16121), (273, 18711), (325, -321), (429, 321), (455, -16121)] := by
  change add (mul [(1, 3435)] (minor tbl 0x4315410)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x6215410, [(1, -2643)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 98698), (12, 45959), (18, -6516), (20, -37463), (28, -50617), (30, 668), (42, 115979), (44, -33526), (50, 1601), (52, 6804), (63, -16121), (66, -109556), (70, -49111), (78, -7292), (98, 14666), (99, 18711), (110, 43152), (117, -2590), (130, 8824), (147, -18711), (154, 952), (175, 321), (182, 814), (231, -321), (242, 3846), (245, 16121), (273, 18711), (325, -321), (429, 321), (455, -16121)] := by
  change add (mul [(1, -2643)] (minor tbl 0x6215410)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x5215410, [(1, 407)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 98698), (12, 45959), (18, -6516), (20, -38684), (28, -49396), (30, 668), (42, 115979), (44, -33526), (50, 1601), (52, 7618), (63, -16121), (66, -109556), (70, -49111), (78, -6885), (98, 14666), (99, 18711), (110, 43152), (117, -2590), (130, 8824), (147, -18711), (154, 952), (175, 321), (231, -321), (242, 3846), (245, 16121), (273, 18711), (325, -321), (429, 321), (455, -16121)] := by
  change add (mul [(1, 407)] (minor tbl 0x5215410)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4215410, [(1, -512)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 98698), (12, 45959), (18, -6516), (20, -37148), (28, -50932), (30, 668), (42, 115979), (44, -33526), (50, 1601), (52, 8642), (63, -16121), (66, -109556), (70, -49111), (78, -6373), (98, 14666), (99, 18711), (110, 43152), (117, -2590), (130, 7800), (147, -18711), (154, 952), (175, 321), (231, -321), (242, 3846), (245, 16121), (273, 18711), (325, -321), (429, 321), (455, -16121)] := by
  change add (mul [(1, -512)] (minor tbl 0x4215410)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x5216310, [(1, -7479)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 106177), (12, 45959), (18, -13995), (20, -44627), (28, -28495), (30, 8147), (42, 86063), (44, -63442), (50, 1601), (52, 16121), (63, -8642), (66, -79640), (70, -49111), (78, -6373), (98, 14666), (99, 18711), (110, 50631), (117, -10069), (130, 321), (147, -18711), (154, 952), (165, -7479), (175, 321), (195, 7479), (231, -321), (242, 3846), (245, 16121), (273, 18711), (325, -321), (429, 321), (455, -16121)] := by
  change add (mul [(1, -7479)] (minor tbl 0x5216310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x4216310, [(1, -321)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 106498), (12, 45959), (18, -13995), (20, -44948), (28, -27532), (30, 8468), (42, 85421), (44, -64084), (50, 1601), (52, 16442), (63, -8642), (66, -79961), (68, -642), (70, -49111), (78, -6373), (98, 14666), (99, 18711), (102, 642), (110, 50310), (117, -10069), (147, -18711), (154, 310), (165, -7479), (170, 642), (175, 321), (195, 7800), (242, 4488), (245, 16121), (255, -321), (273, 18711), (325, -321), (455, -16121)] := by
  change add (mul [(1, -321)] (minor tbl 0x4216310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x6215310, [(1, 16121)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 90377), (12, 62080), (18, -13995), (20, -44948), (28, -43653), (30, -7653), (42, 101542), (44, -31842), (50, 1601), (52, 321), (63, -8642), (66, -112203), (68, -642), (70, -748), (78, 9748), (98, 14666), (99, 18711), (102, 642), (110, 18068), (117, -10069), (147, -18711), (154, 310), (165, 8642), (170, 642), (175, 321), (195, -8321), (242, 4488), (255, -321), (273, 18711), (325, -321)] := by
  change add (mul [(1, 16121)] (minor tbl 0x6215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x5215310, [(1, -1476)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 97757), (12, 56176), (18, -15471), (20, -47900), (28, -46605), (30, -4701), (42, 104494), (44, -31842), (50, 1601), (52, 321), (63, -8642), (66, -112203), (68, -642), (70, -2224), (78, 9748), (98, 14666), (99, 18711), (102, 642), (110, 18068), (117, -10069), (147, -18711), (154, 310), (165, 8642), (170, 642), (175, 321), (195, -8321), (242, 4488), (255, -321), (273, 18711), (325, -321)] := by
  change add (mul [(1, -1476)] (minor tbl 0x5215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4215310, [(1, 18866)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 3427), (12, 93908), (18, -15471), (20, -10168), (28, -8873), (30, -42433), (42, 104494), (44, 5890), (50, 1601), (52, 38053), (63, -8642), (66, -93337), (68, -642), (70, 16642), (78, -27984), (98, 14666), (99, 18711), (102, 642), (110, 18068), (117, -10069), (130, -37732), (147, -18711), (154, -37422), (165, 8642), (170, 642), (175, 321), (195, 10545), (242, 4488), (255, -321), (273, 18711), (325, -321)] := by
  change add (mul [(1, 18866)] (minor tbl 0x4215310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x4314310, [(1, 2244)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, -1061), (12, 93908), (18, -15471), (20, -1192), (28, -8873), (30, -42433), (42, 104494), (44, 14866), (50, -2887), (52, 38053), (63, -8642), (66, -93337), (68, -642), (70, 16642), (78, -27984), (98, 14666), (99, 18711), (102, 642), (110, 22556), (117, -10069), (130, -37732), (147, -18711), (154, -37422), (165, 8642), (170, 642), (175, 321), (195, 10545), (255, -321), (273, 18711), (325, -321)] := by
  change add (mul [(1, 2244)] (minor tbl 0x4314310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x6214310, [(1, 321)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, -1382), (12, 94229), (18, -15471), (20, -1192), (28, -9194), (30, -42754), (42, 104815), (44, 14866), (50, -2566), (52, 37732), (63, -8642), (66, -93337), (70, 17284), (78, -27663), (98, 14666), (99, 18711), (110, 22556), (117, -10069), (130, -37732), (147, -18711), (154, -37422), (165, 8642), (195, 10224), (273, 18711)] := by
  change add (mul [(1, 321)] (minor tbl 0x6214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x5214310, [(1, -18866)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 92948), (12, 18765), (18, -34337), (20, -76656), (28, -9194), (30, 32710), (42, 104815), (44, 14866), (50, -21432), (63, -8642), (66, -93337), (70, 17284), (78, 10069), (98, 14666), (99, 18711), (110, 22556), (117, -10069), (147, -18711), (154, -37422), (165, 8642), (195, -8642), (273, 18711)] := by
  change add (mul [(1, -18866)] (minor tbl 0x5214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x4214310, [(1, 19920)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -6652), (12, 58605), (18, -34337), (20, 3024), (28, -9194), (30, -7130), (42, 104815), (44, 54706), (50, -1512), (63, -8642), (66, -73417), (70, 17284), (78, 10069), (98, 14666), (99, 18711), (110, -17284), (117, -10069), (147, -18711), (154, -37422), (165, 8642), (195, -8642), (273, 18711)] := by
  change add (mul [(1, 19920)] (minor tbl 0x4214310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x5216210, [(1, -18711)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, -6652), (12, 39894), (18, -15626), (20, 3024), (28, 28228), (30, -7130), (42, 48682), (44, 17284), (50, -1512), (63, -8642), (66, -17284), (70, 17284), (78, -8642), (98, -22756), (110, -17284), (117, 8642), (165, 8642), (195, -8642)] := by
  change add (mul [(1, -18711)] (minor tbl 0x5216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x3216210, [(1, 8642)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -6652), (12, 48536), (18, -24268), (20, 3024), (28, 45512), (30, 1512), (42, 22756), (50, -1512), (98, -22756)] := by
  change add (mul [(1, 8642)] (minor tbl 0x3216210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x5215210, [(1, -11378)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 16104), (12, 3024), (18, -1512), (20, 3024), (30, 1512), (50, -1512)] := by
  change add (mul [(1, -11378)] (minor tbl 0x5215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -756)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 17616)] := by
  change add (mul [(1, -756)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x4d5991a0c0468000, scale := 17616,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 17616) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes534364

#print axioms Core4Spokes534364.all_checked
#print axioms Core4Spokes534364.no_realization

namespace Core4Spokes534366

private abbrev tbl := table 7 7 0x6d5991a0c0468000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x4216210 = [(12, 1), (18, -1), (28, -2), (30, 1), (42, 2), (44, 2), (66, 1), (70, 2), (78, 1), (102, -4), (105, -1), (110, -2), (117, -1), (153, 1), (195, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x5216210 = [(12, 1), (18, -1), (28, -2), (42, 3), (44, 2), (66, 1), (78, 1), (98, 2), (102, -4), (117, -1), (147, -1), (153, 1), (154, -2), (273, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x6216210 = [(12, -2), (42, 2), (66, 2), (78, 4), (98, -2), (117, -2), (154, 4), (231, -2), (242, -2), (273, 2), (429, 2), (507, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x6214310 = [(8, -1), (12, 1), (28, -1), (30, -1), (42, 1), (50, 1), (52, -1), (68, 2), (70, 2), (78, 1), (102, -2), (170, -2), (175, -1), (195, -1), (255, 1), (325, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x6215310 = [(8, -1), (12, 1), (28, -1), (30, -1), (42, 1), (52, -1), (68, 2), (70, 3), (78, 1), (102, -2), (170, -2), (195, -1), (245, -1), (255, 1), (455, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4216310 = [(8, -1), (20, 1), (28, -3), (30, -1), (42, 2), (44, 2), (52, -1), (66, 1), (68, 2), (102, -2), (110, 1), (130, 1), (154, 2), (170, -2), (195, -1), (231, -1), (242, -2), (255, 1), (429, 1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x5216310 = [(8, -1), (18, 1), (20, 1), (28, -3), (30, -1), (42, 4), (44, 2), (52, -1), (63, -1), (66, -2), (68, 2), (102, -2), (110, 1), (117, 1), (130, 1), (170, -2), (195, -1), (255, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x4316310 = [(20, 1), (50, -1), (70, 3), (110, 1), (130, 1), (170, -4), (325, -1), (385, -1), (425, 1), (715, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x5316310 = [(20, 1), (30, 1), (50, -1), (70, 3), (105, -1), (130, 1), (170, -4), (195, 1), (325, -1), (425, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x6316310 = [(20, -2), (70, 4), (130, 4), (245, -2), (325, -2), (455, 4), (845, -2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x6315410 = [(12, 1), (42, 1), (44, -1), (78, 1), (102, -2), (154, -1), (286, -1), (374, 2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_25 : minor tbl 0x4216410 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, 2), (44, 3), (52, 1), (68, -2), (70, -1), (78, -1), (102, -1), (130, -1), (170, 2)] := by decide +kernel
private theorem minor_26 : minor tbl 0x5216410 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, 2), (44, 3), (52, 1), (68, -2), (70, -1), (102, -1), (130, -1), (170, 2), (182, 2), (273, -1), (286, -2), (507, 1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x4316410 = [(8, 1), (20, -1), (28, 1), (44, -1), (52, 1), (68, -2), (70, 2), (130, -1), (154, -1), (170, -1), (286, -1), (374, 2)] := by decide +kernel
private theorem minor_28 : minor tbl 0x5316410 = [(8, 1), (20, -1), (28, 1), (44, -1), (52, 1), (68, -2), (70, 2), (154, -1), (170, -1), (286, -1), (374, 2), (455, -1), (845, 1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x4314320 = [(8, 2), (20, -4), (44, 3), (50, 2), (66, -4), (110, 4), (242, -2), (275, -1), (363, 1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5314320 = [(8, 2), (12, 3), (18, -2), (20, -2), (28, -2), (52, -2), (66, -4), (70, 2), (78, 2), (99, 1), (110, 2), (130, -1), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x6314320 = [(8, 1), (20, -1), (28, 3), (42, -2), (44, -2), (52, 1), (66, -1), (68, -2), (102, 2), (110, 3), (130, -1), (154, -2), (170, -1), (231, 1), (242, 2), (429, -1), (605, -1), (715, 1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x5414320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, 2), (130, -4), (154, -1), (286, 2), (325, 1), (429, -1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x6414320 = [(20, 1), (28, 2), (42, -2), (44, -3), (50, -1), (66, 1), (70, 1), (102, 2), (110, 2), (130, 1), (170, -4), (242, -1), (286, -1), (325, -1), (374, 2), (425, 1), (429, 1), (561, -1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x4215320 = [(8, -2), (12, 2), (20, -3), (42, -2), (44, 2), (50, 2), (52, 2), (66, -2), (70, 4), (78, 1), (130, -2), (154, -2), (175, -1), (231, 1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x5215320 = [(8, -2), (12, 4), (18, -2), (28, -3), (42, -4), (63, 1), (70, 4), (98, 2), (245, -1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x6215320 = [(8, -1), (12, 1), (28, 2), (42, -3), (44, -3), (52, -1), (68, 2), (70, 1), (78, 1), (98, -2), (102, 1), (110, 2), (147, 1), (154, 2), (170, -2), (273, -1), (385, -1), (455, 1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x5415320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, -4), (117, 1), (130, 2), (154, -1), (182, 2), (455, -1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x6415320 = [(20, 1), (28, 2), (42, -2), (44, -3), (50, -1), (66, 1), (70, 1), (78, -1), (102, 2), (110, 2), (130, 2), (170, -4), (182, -2), (242, -1), (273, 1), (286, 1), (325, -1), (374, 2), (425, 1), (429, 1), (507, -1), (561, -1), (715, -1), (845, 1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x4325320 = [(8, -2), (12, 2), (20, 2), (28, 2), (30, 1), (44, 2), (52, -3), (66, -2), (70, -2), (154, 1)] := by decide +kernel
private theorem minor_40 : minor tbl 0x3216320 = [(8, -1), (12, 1), (20, 1), (28, -1), (42, 1), (44, 2), (52, -1), (66, -2), (70, -2), (78, 1), (110, 1), (130, 1)] := by decide +kernel
private theorem minor_41 : minor tbl 0x4216320 = [(12, 1), (20, -1), (28, -2), (50, 1), (66, -3), (68, 2), (70, -1), (78, 1), (102, 1), (110, 4), (130, -1), (154, 2), (170, -2), (242, -2), (275, -1), (325, 1), (363, 1), (429, -1)] := by decide +kernel
private theorem minor_42 : minor tbl 0x5216320 = [(12, 1), (18, -1), (28, -3), (42, 2), (66, -4), (68, 2), (70, 1), (78, 1), (98, -1), (99, 1), (102, 1), (110, 2), (117, -1), (154, 2), (170, -2), (182, -1), (385, -1), (455, 1)] := by decide +kernel
private theorem minor_43 : minor tbl 0x6216320 = [(8, 1), (12, 1), (20, -1), (28, -1), (42, -1), (44, -1), (52, -2), (66, -1), (98, 2), (110, 2), (130, 2), (154, -3), (182, -1), (231, 1), (242, 2), (273, -1), (286, -1), (338, 1), (429, -1), (507, 1), (605, -1), (715, 2), (845, -1)] := by decide +kernel
private theorem minor_44 : minor tbl 0x4316320 = [(20, -1), (28, 2), (42, -2), (44, 1), (50, 1), (66, -1), (68, -2), (70, 2), (102, 2), (130, -1), (154, -1), (170, -1), (175, -1), (231, 1), (286, 1), (325, 1), (429, -1)] := by decide +kernel

private def tail_45 : List WeightedMinor := []
private theorem value_45 : sumTerms tbl tail_45 = [] := rfl
private def tail_44 : List WeightedMinor := (0x4316320, [(1, -8050)]) :: tail_45
private theorem value_44 : sumTerms tbl tail_44 = [(20, 8050), (28, -16100), (42, 16100), (44, -8050), (50, -8050), (66, 8050), (68, 16100), (70, -16100), (102, -16100), (130, 8050), (154, 8050), (170, 8050), (175, 8050), (231, -8050), (286, -8050), (325, -8050), (429, 8050)] := by
  change add (mul [(1, -8050)] (minor tbl 0x4316320)) (sumTerms tbl tail_45) = _
  rw [minor_44, value_45] <;> decide +kernel
private def tail_43 : List WeightedMinor := (0x6216320, [(1, -1260)]) :: tail_44
private theorem value_43 : sumTerms tbl tail_43 = [(8, -1260), (12, -1260), (20, 9310), (28, -14840), (42, 17360), (44, -6790), (50, -8050), (52, 2520), (66, 9310), (68, 16100), (70, -16100), (98, -2520), (102, -16100), (110, -2520), (130, 5530), (154, 11830), (170, 8050), (175, 8050), (182, 1260), (231, -9310), (242, -2520), (273, 1260), (286, -6790), (325, -8050), (338, -1260), (429, 9310), (507, -1260), (605, 1260), (715, -2520), (845, 1260)] := by
  change add (mul [(1, -1260)] (minor tbl 0x6216320)) (sumTerms tbl tail_44) = _
  rw [minor_43, value_44] <;> decide +kernel
private def tail_42 : List WeightedMinor := (0x5216320, [(1, -9900)]) :: tail_43
private theorem value_42 : sumTerms tbl tail_42 = [(8, -1260), (12, -11160), (18, 9900), (20, 9310), (28, 14860), (42, -2440), (44, -6790), (50, -8050), (52, 2520), (66, 48910), (68, -3700), (70, -26000), (78, -9900), (98, 7380), (99, -9900), (102, -26000), (110, -22320), (117, 9900), (130, 5530), (154, -7970), (170, 27850), (175, 8050), (182, 11160), (231, -9310), (242, -2520), (273, 1260), (286, -6790), (325, -8050), (338, -1260), (385, 9900), (429, 9310), (455, -9900), (507, -1260), (605, 1260), (715, -2520), (845, 1260)] := by
  change add (mul [(1, -9900)] (minor tbl 0x5216320)) (sumTerms tbl tail_43) = _
  rw [minor_42, value_43] <;> decide +kernel
private def tail_41 : List WeightedMinor := (0x4216320, [(1, 5169)]) :: tail_42
private theorem value_41 : sumTerms tbl tail_41 = [(8, -1260), (12, -5991), (18, 9900), (20, 4141), (28, 4522), (42, -2440), (44, -6790), (50, -2881), (52, 2520), (66, 33403), (68, 6638), (70, -31169), (78, -4731), (98, 7380), (99, -9900), (102, -20831), (110, -1644), (117, 9900), (130, 361), (154, 2368), (170, 17512), (175, 8050), (182, 11160), (231, -9310), (242, -12858), (273, 1260), (275, -5169), (286, -6790), (325, -2881), (338, -1260), (363, 5169), (385, 9900), (429, 4141), (455, -9900), (507, -1260), (605, 1260), (715, -2520), (845, 1260)] := by
  change add (mul [(1, 5169)] (minor tbl 0x4216320)) (sumTerms tbl tail_42) = _
  rw [minor_41, value_42] <;> decide +kernel
private def tail_40 : List WeightedMinor := (0x3216320, [(1, 4266)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(8, -5526), (12, -1725), (18, 9900), (20, 8407), (28, 256), (42, 1826), (44, 1742), (50, -2881), (52, -1746), (66, 24871), (68, 6638), (70, -39701), (78, -465), (98, 7380), (99, -9900), (102, -20831), (110, 2622), (117, 9900), (130, 4627), (154, 2368), (170, 17512), (175, 8050), (182, 11160), (231, -9310), (242, -12858), (273, 1260), (275, -5169), (286, -6790), (325, -2881), (338, -1260), (363, 5169), (385, 9900), (429, 4141), (455, -9900), (507, -1260), (605, 1260), (715, -2520), (845, 1260)] := by
  change add (mul [(1, 4266)] (minor tbl 0x3216320)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x4325320, [(1, -2573)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(8, -380), (12, -6871), (18, 9900), (20, 3261), (28, -4890), (30, -2573), (42, 1826), (44, -3404), (50, -2881), (52, 5973), (66, 30017), (68, 6638), (70, -34555), (78, -465), (98, 7380), (99, -9900), (102, -20831), (110, 2622), (117, 9900), (130, 4627), (154, -205), (170, 17512), (175, 8050), (182, 11160), (231, -9310), (242, -12858), (273, 1260), (275, -5169), (286, -6790), (325, -2881), (338, -1260), (363, 5169), (385, 9900), (429, 4141), (455, -9900), (507, -1260), (605, 1260), (715, -2520), (845, 1260)] := by
  change add (mul [(1, -2573)] (minor tbl 0x4325320)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x6415320, [(1, -7170)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, -380), (12, -6871), (18, 9900), (20, -3909), (28, -19230), (30, -2573), (42, 16166), (44, 18106), (50, 4289), (52, 5973), (66, 22847), (68, 6638), (70, -41725), (78, 6705), (98, 7380), (99, -9900), (102, -35171), (110, -11718), (117, 9900), (130, -9713), (154, -205), (170, 46192), (175, 8050), (182, 25500), (231, -9310), (242, -5688), (273, -5910), (275, -5169), (286, -13960), (325, 4289), (338, -1260), (363, 5169), (374, -14340), (385, 9900), (425, -7170), (429, -3029), (455, -9900), (507, 5910), (561, 7170), (605, 1260), (715, 4650), (845, -5910)] := by
  change add (mul [(1, -7170)] (minor tbl 0x6415320)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x5415320, [(1, -3480)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, -380), (12, -13831), (18, 16860), (20, -10869), (28, -12270), (30, -6053), (42, 16166), (44, 25066), (50, 11249), (52, 5973), (66, 15887), (68, 6638), (70, -48685), (78, 20625), (98, 7380), (99, -9900), (102, -35171), (110, -11718), (117, 6420), (130, -16673), (154, 3275), (170, 46192), (175, 8050), (182, 18540), (231, -9310), (242, -5688), (273, -5910), (275, -5169), (286, -13960), (325, 4289), (338, -1260), (363, 5169), (374, -14340), (385, 9900), (425, -7170), (429, -3029), (455, -6420), (507, 5910), (561, 7170), (605, 1260), (715, 4650), (845, -5910)] := by
  change add (mul [(1, -3480)] (minor tbl 0x5415320)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x6215320, [(1, 5910)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, -6290), (12, -7921), (18, 16860), (20, -10869), (28, -450), (30, -6053), (42, -1564), (44, 7336), (50, 11249), (52, 63), (66, 15887), (68, 18458), (70, -42775), (78, 26535), (98, -4440), (99, -9900), (102, -29261), (110, 102), (117, 6420), (130, -16673), (147, 5910), (154, 15095), (170, 34372), (175, 8050), (182, 18540), (231, -9310), (242, -5688), (273, -11820), (275, -5169), (286, -13960), (325, 4289), (338, -1260), (363, 5169), (374, -14340), (385, 3990), (425, -7170), (429, -3029), (455, -510), (507, 5910), (561, 7170), (605, 1260), (715, 4650), (845, -5910)] := by
  change add (mul [(1, 5910)] (minor tbl 0x6215320)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x5215320, [(1, -6420)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, 6550), (12, -33601), (18, 29700), (20, -10869), (28, 18810), (30, -6053), (42, 24116), (44, 7336), (50, 11249), (52, 63), (63, -6420), (66, 15887), (68, 18458), (70, -68455), (78, 26535), (98, -17280), (99, -9900), (102, -29261), (110, 102), (117, 6420), (130, -16673), (147, 5910), (154, 15095), (170, 34372), (175, 8050), (182, 18540), (231, -9310), (242, -5688), (245, 6420), (273, -11820), (275, -5169), (286, -13960), (325, 4289), (338, -1260), (363, 5169), (374, -14340), (385, 3990), (425, -7170), (429, -3029), (455, -510), (507, 5910), (561, 7170), (605, 1260), (715, 4650), (845, -5910)] := by
  change add (mul [(1, -6420)] (minor tbl 0x5215320)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x4215320, [(1, 4456)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, -2362), (12, -24689), (18, 29700), (20, -24237), (28, 18810), (30, -6053), (42, 15204), (44, 16248), (50, 20161), (52, 8975), (63, -6420), (66, 6975), (68, 18458), (70, -50631), (78, 30991), (98, -17280), (99, -9900), (102, -29261), (110, 102), (117, 6420), (130, -25585), (147, 5910), (154, 6183), (170, 34372), (175, 3594), (182, 18540), (231, -4854), (242, -5688), (245, 6420), (273, -11820), (275, -5169), (286, -13960), (325, 4289), (338, -1260), (363, 5169), (374, -14340), (385, 3990), (425, -7170), (429, -3029), (455, -510), (507, 5910), (561, 7170), (605, 1260), (715, 4650), (845, -5910)] := by
  change add (mul [(1, 4456)] (minor tbl 0x4215320)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x6414320, [(1, 7170)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, -2362), (12, -24689), (18, 29700), (20, -17067), (28, 33150), (30, -6053), (42, 864), (44, -5262), (50, 12991), (52, 8975), (63, -6420), (66, 14145), (68, 18458), (70, -43461), (78, 30991), (98, -17280), (99, -9900), (102, -14921), (110, 14442), (117, 6420), (130, -18415), (147, 5910), (154, 6183), (170, 5692), (175, 3594), (182, 18540), (231, -4854), (242, -12858), (245, 6420), (273, -11820), (275, -5169), (286, -21130), (325, -2881), (338, -1260), (363, 5169), (385, 3990), (429, 4141), (455, -510), (507, 5910), (605, 1260), (715, 4650), (845, -5910)] := by
  change add (mul [(1, 7170)] (minor tbl 0x6414320)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x5414320, [(1, -713)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, -2362), (12, -26115), (18, 31126), (20, -18493), (28, 34576), (30, -6766), (42, 864), (44, -3836), (50, 14417), (52, 8975), (63, -6420), (66, 12719), (68, 18458), (70, -44887), (78, 29565), (98, -17280), (99, -9900), (102, -14921), (110, 14442), (117, 6420), (130, -15563), (147, 5910), (154, 6896), (170, 5692), (175, 3594), (182, 18540), (231, -4854), (242, -12858), (245, 6420), (273, -11820), (275, -5169), (286, -22556), (325, -3594), (338, -1260), (363, 5169), (385, 3990), (429, 4854), (455, -510), (507, 5910), (605, 1260), (715, 4650), (845, -5910)] := by
  change add (mul [(1, -713)] (minor tbl 0x5414320)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x6314320, [(1, 1260)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -1102), (12, -26115), (18, 31126), (20, -19753), (28, 38356), (30, -6766), (42, -1656), (44, -6356), (50, 14417), (52, 10235), (63, -6420), (66, 11459), (68, 15938), (70, -44887), (78, 29565), (98, -17280), (99, -9900), (102, -12401), (110, 18222), (117, 6420), (130, -16823), (147, 5910), (154, 4376), (170, 4432), (175, 3594), (182, 18540), (231, -3594), (242, -10338), (245, 6420), (273, -11820), (275, -5169), (286, -22556), (325, -3594), (338, -1260), (363, 5169), (385, 3990), (429, 3594), (455, -510), (507, 5910), (715, 5910), (845, -5910)] := by
  change add (mul [(1, 1260)] (minor tbl 0x6314320)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5314320, [(1, 9900)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 18698), (12, 3585), (18, 11326), (20, -39553), (28, 18556), (30, -6766), (42, -1656), (44, -6356), (50, 14417), (52, -9565), (63, -6420), (66, -28141), (68, 15938), (70, -25087), (78, 49365), (98, -17280), (102, -12401), (110, 38022), (117, 6420), (130, -26723), (147, 5910), (154, 24176), (170, 4432), (175, 3594), (182, 18540), (231, -3594), (242, -10338), (245, 6420), (273, -11820), (275, -5169), (286, -22556), (325, -3594), (338, -1260), (363, 5169), (385, -5910), (429, 3594), (455, -510), (507, 5910), (715, 5910), (845, -5910)] := by
  change add (mul [(1, 9900)] (minor tbl 0x5314320)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x4314320, [(1, -5169)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 8360), (12, 3585), (18, 11326), (20, -18877), (28, 18556), (30, -6766), (42, -1656), (44, -21863), (50, 4079), (52, -9565), (63, -6420), (66, -7465), (68, 15938), (70, -25087), (78, 49365), (98, -17280), (102, -12401), (110, 17346), (117, 6420), (130, -26723), (147, 5910), (154, 24176), (170, 4432), (175, 3594), (182, 18540), (231, -3594), (245, 6420), (273, -11820), (286, -22556), (325, -3594), (338, -1260), (385, -5910), (429, 3594), (455, -510), (507, 5910), (715, 5910), (845, -5910)] := by
  change add (mul [(1, -5169)] (minor tbl 0x4314320)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x5316410, [(1, 15630)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 23990), (12, 3585), (18, 11326), (20, -34507), (28, 34186), (30, -6766), (42, -1656), (44, -37493), (50, 4079), (52, 6065), (63, -6420), (66, -7465), (68, -15322), (70, 6173), (78, 49365), (98, -17280), (102, -12401), (110, 17346), (117, 6420), (130, -26723), (147, 5910), (154, 8546), (170, -11198), (175, 3594), (182, 18540), (231, -3594), (245, 6420), (273, -11820), (286, -38186), (325, -3594), (338, -1260), (374, 31260), (385, -5910), (429, 3594), (455, -16140), (507, 5910), (715, 5910), (845, 9720)] := by
  change add (mul [(1, 15630)] (minor tbl 0x5316410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x4316410, [(1, -8840)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 15150), (12, 3585), (18, 11326), (20, -25667), (28, 25346), (30, -6766), (42, -1656), (44, -28653), (50, 4079), (52, -2775), (63, -6420), (66, -7465), (68, 2358), (70, -11507), (78, 49365), (98, -17280), (102, -12401), (110, 17346), (117, 6420), (130, -17883), (147, 5910), (154, 17386), (170, -2358), (175, 3594), (182, 18540), (231, -3594), (245, 6420), (273, -11820), (286, -29346), (325, -3594), (338, -1260), (374, 13580), (385, -5910), (429, 3594), (455, -16140), (507, 5910), (715, 5910), (845, 9720)] := by
  change add (mul [(1, -8840)] (minor tbl 0x4316410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x5216410, [(1, -15630)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -480), (12, 19215), (18, 11326), (20, -10037), (28, 56606), (30, -6766), (42, -32916), (44, -75543), (50, 4079), (52, -18405), (63, -6420), (66, -7465), (68, 33618), (70, 4123), (78, 49365), (98, -17280), (102, 3229), (110, 17346), (117, 6420), (130, -2253), (147, 5910), (154, 17386), (170, -33618), (175, 3594), (182, -12720), (231, -3594), (245, 6420), (273, 3810), (286, 1914), (325, -3594), (338, -1260), (374, 13580), (385, -5910), (429, 3594), (455, -16140), (507, -9720), (715, 5910), (845, 9720)] := by
  change add (mul [(1, -15630)] (minor tbl 0x5216410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x4216410, [(1, 16809)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 16329), (12, 2406), (18, 11326), (20, -26846), (28, 22988), (30, -6766), (42, 702), (44, -25116), (50, 4079), (52, -1596), (63, -6420), (66, -7465), (70, -12686), (78, 32556), (98, -17280), (102, -13580), (110, 17346), (117, 6420), (130, -19062), (147, 5910), (154, 17386), (175, 3594), (182, -12720), (231, -3594), (245, 6420), (273, 3810), (286, 1914), (325, -3594), (338, -1260), (374, 13580), (385, -5910), (429, 3594), (455, -16140), (507, -9720), (715, 5910), (845, 9720)] := by
  change add (mul [(1, 16809)] (minor tbl 0x4216410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5415410, [(1, -630)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 16329), (12, 2406), (18, 11326), (20, -26846), (28, 22988), (30, -6766), (42, 702), (44, -25116), (50, 4079), (52, -5376), (63, -6420), (66, -7465), (70, -12686), (78, 32556), (98, -17280), (102, -13580), (110, 17346), (117, 6420), (130, -19062), (147, 5910), (154, 17386), (175, 3594), (182, -12720), (231, -3594), (245, 6420), (273, 3810), (286, 1914), (325, -3594), (374, 13580), (385, -5910), (429, 3594), (455, -16140), (507, -9720), (715, 5910), (845, 9720)] := by
  change add (mul [(1, -630)] (minor tbl 0x5415410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x6315410, [(1, -6790)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 16329), (12, -4384), (18, 11326), (20, -26846), (28, 22988), (30, -6766), (42, -6088), (44, -18326), (50, 4079), (52, -5376), (63, -6420), (66, -7465), (70, -12686), (78, 25766), (98, -17280), (110, 17346), (117, 6420), (130, -19062), (147, 5910), (154, 24176), (175, 3594), (182, -12720), (231, -3594), (245, 6420), (273, 3810), (286, 8704), (325, -3594), (385, -5910), (429, 3594), (455, -16140), (507, -9720), (715, 5910), (845, 9720)] := by
  change add (mul [(1, -6790)] (minor tbl 0x6315410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5315410, [(1, 14612)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 16329), (12, 39452), (18, 11326), (20, -26846), (28, 22988), (30, -6766), (42, -6088), (44, -62162), (50, 4079), (52, 23848), (63, -6420), (66, -7465), (70, -12686), (78, -3458), (98, -17280), (110, 17346), (117, 6420), (130, -4450), (147, 5910), (154, 24176), (175, 3594), (182, -12720), (231, -3594), (245, 6420), (273, 3810), (286, 8704), (325, -3594), (385, -5910), (429, 3594), (455, -16140), (507, -9720), (715, 5910), (845, 9720)] := by
  change add (mul [(1, 14612)] (minor tbl 0x5315410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x4315410, [(1, -4352)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 16329), (12, 26396), (18, 11326), (20, -26846), (28, 22988), (30, -6766), (42, -6088), (44, -49106), (50, 4079), (52, 32552), (63, -6420), (66, -7465), (70, -12686), (78, -3458), (98, -17280), (110, 17346), (117, 6420), (130, -98), (147, 5910), (154, 24176), (175, 3594), (182, -12720), (231, -3594), (245, 6420), (273, 3810), (325, -3594), (385, -5910), (429, 3594), (455, -16140), (507, -9720), (715, 5910), (845, 9720)] := by
  change add (mul [(1, -4352)] (minor tbl 0x4315410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x5215410, [(1, -6360)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 16329), (12, 26396), (18, 11326), (20, -7766), (28, 3908), (30, -6766), (42, -6088), (44, -49106), (50, 4079), (52, 19832), (63, -6420), (66, -7465), (70, -12686), (78, -9818), (98, -17280), (110, 17346), (117, 6420), (130, -98), (147, 5910), (154, 24176), (175, 3594), (231, -3594), (245, 6420), (273, 3810), (325, -3594), (385, -5910), (429, 3594), (455, -16140), (507, -9720), (715, 5910), (845, 9720)] := by
  change add (mul [(1, -6360)] (minor tbl 0x5215410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x4215410, [(1, 9916)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 16329), (12, 26396), (18, 11326), (20, -37514), (28, 33656), (30, -6766), (42, -6088), (44, -49106), (50, 4079), (63, -6420), (66, -7465), (70, -12686), (78, -19734), (98, -17280), (110, 17346), (117, 6420), (130, 19734), (147, 5910), (154, 24176), (175, 3594), (231, -3594), (245, 6420), (273, 3810), (325, -3594), (385, -5910), (429, 3594), (455, -16140), (507, -9720), (715, 5910), (845, 9720)] := by
  change add (mul [(1, 9916)] (minor tbl 0x4215410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x6316310, [(1, 4860)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 16329), (12, 26396), (18, 11326), (20, -47234), (28, 33656), (30, -6766), (42, -6088), (44, -49106), (50, 4079), (63, -6420), (66, -7465), (70, 6754), (78, -19734), (98, -17280), (110, 17346), (117, 6420), (130, 39174), (147, 5910), (154, 24176), (175, 3594), (231, -3594), (245, -3300), (273, 3810), (325, -13314), (385, -5910), (429, 3594), (455, 3300), (507, -9720), (715, 5910)] := by
  change add (mul [(1, 4860)] (minor tbl 0x6316310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x5316310, [(1, 5910)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 16329), (12, 26396), (18, 11326), (20, -41324), (28, 33656), (30, -856), (42, -6088), (44, -49106), (50, -1831), (63, -6420), (66, -7465), (70, 24484), (78, -19734), (98, -17280), (105, -5910), (110, 17346), (117, 6420), (130, 45084), (147, 5910), (154, 24176), (170, -23640), (175, 3594), (195, 5910), (231, -3594), (245, -3300), (273, 3810), (325, -19224), (385, -5910), (425, 5910), (429, 3594), (455, 3300), (507, -9720), (715, 5910)] := by
  change add (mul [(1, 5910)] (minor tbl 0x5316310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x4316310, [(1, -5910)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 16329), (12, 26396), (18, 11326), (20, -47234), (28, 33656), (30, -856), (42, -6088), (44, -49106), (50, 4079), (63, -6420), (66, -7465), (70, 6754), (78, -19734), (98, -17280), (105, -5910), (110, 11436), (117, 6420), (130, 39174), (147, 5910), (154, 24176), (175, 3594), (195, 5910), (231, -3594), (245, -3300), (273, 3810), (325, -13314), (429, 3594), (455, 3300), (507, -9720)] := by
  change add (mul [(1, -5910)] (minor tbl 0x4316310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x5216310, [(1, -6420)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 22749), (12, 26396), (18, 4906), (20, -53654), (28, 52916), (30, 5564), (42, -31768), (44, -61946), (50, 4079), (52, 6420), (66, 5375), (68, -12840), (70, 6754), (78, -19734), (98, -17280), (102, 12840), (105, -5910), (110, 5016), (130, 32754), (147, 5910), (154, 24176), (170, 12840), (175, 3594), (195, 12330), (231, -3594), (245, -3300), (255, -6420), (273, 3810), (325, -13314), (429, 3594), (455, 3300), (507, -9720)] := by
  change add (mul [(1, -6420)] (minor tbl 0x5216310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4216310, [(1, 6126)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 16623), (12, 26396), (18, 4906), (20, -47528), (28, 34538), (30, -562), (42, -19516), (44, -49694), (50, 4079), (52, 294), (66, 11501), (68, -588), (70, 6754), (78, -19734), (98, -17280), (102, 588), (105, -5910), (110, 11142), (130, 38880), (147, 5910), (154, 36428), (170, 588), (175, 3594), (195, 6204), (231, -9720), (242, -12252), (245, -3300), (255, -294), (273, 3810), (325, -13314), (429, 9720), (455, 3300), (507, -9720)] := by
  change add (mul [(1, 6126)] (minor tbl 0x4216310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4315310, [(1, 9720)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, -2817), (12, 45836), (18, 4906), (20, -8648), (28, 34538), (30, 9158), (42, -19516), (44, -30254), (50, -15361), (52, 294), (66, -7939), (68, -588), (70, 6754), (78, -19734), (98, -17280), (102, 588), (105, -5910), (110, 20862), (147, 5910), (154, 36428), (170, 588), (175, 3594), (195, 6204), (231, -9720), (242, -12252), (245, -3300), (255, -294), (273, 3810), (325, -3594), (429, 9720), (455, 3300), (507, -9720)] := by
  change add (mul [(1, 9720)] (minor tbl 0x4315310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x6215310, [(1, -3300)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 483), (12, 42536), (18, 4906), (20, -8648), (28, 37838), (30, 12458), (42, -22816), (44, -30254), (50, -15361), (52, 3594), (66, -7939), (68, -7188), (70, -3146), (78, -23034), (98, -17280), (102, 7188), (105, -5910), (110, 20862), (147, 5910), (154, 36428), (170, 7188), (175, 3594), (195, 9504), (231, -9720), (242, -12252), (255, -3594), (273, 3810), (325, -3594), (429, 9720), (507, -9720)] := by
  change add (mul [(1, -3300)] (minor tbl 0x6215310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x5215310, [(1, -14246)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 71713), (12, -14448), (18, -9340), (20, -37140), (28, 9346), (30, 40950), (42, 5676), (44, -30254), (50, -15361), (52, 3594), (66, -7939), (68, -7188), (70, -17392), (78, -23034), (98, -17280), (102, 7188), (105, -5910), (110, 20862), (147, 5910), (154, 36428), (170, 7188), (175, 3594), (195, 9504), (231, -9720), (242, -12252), (255, -3594), (273, 3810), (325, -3594), (429, 9720), (507, -9720)] := by
  change add (mul [(1, -14246)] (minor tbl 0x5215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4215310, [(1, 2584)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 58793), (12, -9280), (18, -9340), (20, -31972), (28, 14514), (30, 35782), (42, 5676), (44, -25086), (50, -15361), (52, 8762), (66, -5355), (68, -7188), (70, -14808), (78, -28202), (98, -17280), (102, 7188), (105, -5910), (110, 20862), (130, -5168), (147, 5910), (154, 31260), (170, 7188), (175, 3594), (195, 12088), (231, -9720), (242, -12252), (255, -3594), (273, 3810), (325, -3594), (429, 9720), (507, -9720)] := by
  change add (mul [(1, 2584)] (minor tbl 0x4215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4314310, [(1, -1266)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 61325), (12, -9280), (18, -9340), (20, -37036), (28, 14514), (30, 35782), (42, 5676), (44, -30150), (50, -12829), (52, 8762), (66, -5355), (68, -7188), (70, -14808), (78, -28202), (98, -17280), (102, 7188), (105, -5910), (110, 18330), (130, -5168), (147, 5910), (154, 31260), (170, 7188), (175, 3594), (195, 12088), (231, -9720), (242, -9720), (255, -3594), (273, 3810), (325, -3594), (429, 9720), (507, -9720)] := by
  change add (mul [(1, -1266)] (minor tbl 0x4314310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x6214310, [(1, 3594)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 57731), (12, -5686), (18, -9340), (20, -37036), (28, 10920), (30, 32188), (42, 9270), (44, -30150), (50, -9235), (52, 5168), (66, -5355), (70, -7620), (78, -24608), (98, -17280), (105, -5910), (110, 18330), (130, -5168), (147, 5910), (154, 31260), (195, 8494), (231, -9720), (242, -9720), (273, 3810), (429, 9720), (507, -9720)] := by
  change add (mul [(1, 3594)] (minor tbl 0x6214310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x5214310, [(1, -2584)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 70651), (12, -16022), (18, -11924), (20, -47372), (28, 10920), (30, 42524), (42, 9270), (44, -30150), (50, -11819), (66, -5355), (70, -7620), (78, -19440), (98, -17280), (105, -5910), (110, 18330), (147, 5910), (154, 31260), (195, 5910), (231, -9720), (242, -9720), (273, 3810), (429, 9720), (507, -9720)] := by
  change add (mul [(1, -2584)] (minor tbl 0x5214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x4214310, [(1, 15075)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, -4724), (12, 14128), (18, -11924), (20, 12928), (28, 10920), (30, 12374), (42, 9270), (50, 3256), (66, 9720), (70, -7620), (78, -19440), (98, -17280), (105, -5910), (110, -11820), (147, 5910), (154, 31260), (195, 5910), (231, -9720), (242, -9720), (273, 3810), (429, 9720), (507, -9720)] := by
  change add (mul [(1, 15075)] (minor tbl 0x4214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x6216210, [(1, -4860)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -4724), (12, 23848), (18, -11924), (20, 12928), (28, 10920), (30, 12374), (42, -450), (50, 3256), (70, -7620), (78, -38880), (98, -7560), (105, -5910), (110, -11820), (117, 9720), (147, 5910), (154, 11820), (195, 5910), (273, -5910)] := by
  change add (mul [(1, -4860)] (minor tbl 0x6216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x5216210, [(1, 5910)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -4724), (12, 29758), (18, -17834), (20, 12928), (28, -900), (30, 12374), (42, 17280), (44, 11820), (50, 3256), (66, 5910), (70, -7620), (78, -32970), (98, 4260), (102, -23640), (105, -5910), (110, -11820), (117, 3810), (153, 5910), (195, 5910)] := by
  change add (mul [(1, 5910)] (minor tbl 0x5216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x4216210, [(1, -5910)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, -4724), (12, 23848), (18, -11924), (20, 12928), (28, 10920), (30, 6464), (42, 5460), (50, 3256), (70, -19440), (78, -38880), (98, 4260), (117, 9720)] := by
  change add (mul [(1, -5910)] (minor tbl 0x4216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, 2130)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -8984), (12, 32368), (18, -16184), (20, 12928), (28, 19440), (30, 6464), (42, 9720), (50, 3256), (70, -19440), (78, -38880), (117, 9720)] := by
  change add (mul [(1, 2130)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x4215210, [(1, -9720)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 10456), (12, -6512), (18, 3256), (20, -6512), (30, -3256), (50, 3256)] := by
  change add (mul [(1, -9720)] (minor tbl 0x4215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 1628)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 7200)] := by
  change add (mul [(1, 1628)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x6d5991a0c0468000, scale := 7200,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 7200) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes534366

#print axioms Core4Spokes534366.all_checked
#print axioms Core4Spokes534366.no_realization

namespace Core4Spokes534466

private abbrev tbl := table 7 7 0x6d6191a0c0468000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x6216210 = [(12, -2), (42, 2), (66, 2), (78, 4), (98, -2), (117, -2), (154, 4), (231, -2), (242, -2), (273, 2), (429, 2), (507, -2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x6214310 = [(8, -1), (12, 1), (28, -3), (30, -1), (44, 2), (50, 1), (52, -1), (66, 1), (68, 2), (70, 4), (78, 1), (102, -2), (110, -2), (170, -2), (175, -1), (195, -1), (255, 1), (325, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x6215310 = [(8, -1), (12, 1), (28, -3), (30, -1), (44, 2), (52, -1), (66, 1), (68, 2), (70, 3), (78, 1), (98, 2), (102, -2), (154, -2), (170, -2), (195, -1), (245, -1), (255, 1), (455, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4216310 = [(8, -1), (20, 1), (28, -3), (30, -1), (42, 2), (44, 2), (52, -1), (66, 1), (68, 2), (102, -2), (110, 1), (130, 1), (154, 2), (170, -2), (195, -1), (231, -1), (242, -2), (255, 1), (429, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x5216310 = [(8, -1), (18, 1), (20, 1), (28, -3), (30, -1), (42, 4), (44, 2), (52, -1), (63, -1), (66, -2), (68, 2), (102, -2), (110, 1), (117, 1), (130, 1), (170, -2), (195, -1), (255, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x6216310 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, 1), (52, -2), (66, 1), (70, 1), (78, 2), (98, -1), (110, 1), (130, 2), (154, 4), (182, -2), (195, -2), (231, -1), (242, -2), (273, 1), (338, 1), (385, -1), (429, 1), (455, 1), (507, -1), (715, 1), (845, -1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x6316310 = [(20, -2), (70, 2), (98, -2), (110, 2), (130, 4), (154, 4), (242, -2), (325, -2), (385, -2), (455, 2), (715, 2), (845, -2)] := by decide +kernel
private theorem minor_16 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_17 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x6315410 = [(12, 1), (42, 1), (44, -1), (78, 1), (102, -2), (154, -1), (286, -1), (374, 2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_22 : minor tbl 0x4216410 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, 2), (44, 3), (52, 1), (68, -2), (70, -1), (78, -1), (102, -1), (130, -1), (170, 2)] := by decide +kernel
private theorem minor_23 : minor tbl 0x4316410 = [(8, 1), (20, -1), (28, -2), (44, 2), (52, 1), (68, -2), (70, 2), (130, -1), (154, -1), (170, -1), (286, -1), (374, 2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x4314320 = [(8, 2), (20, -4), (44, 3), (50, 2), (66, -4), (110, 4), (242, -2), (275, -1), (363, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5314320 = [(8, 2), (12, 3), (18, -2), (20, -2), (28, -2), (52, -2), (66, -4), (70, 2), (78, 2), (99, 1), (110, 2), (130, -1), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x6314320 = [(8, 1), (20, -1), (44, 1), (52, 1), (66, -3), (68, -2), (102, 2), (110, 3), (130, -1), (170, -1), (363, 1), (429, -1), (605, -1), (715, 1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x5414320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, 2), (130, -4), (154, -1), (286, 2), (325, 1), (429, -1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x6414320 = [(20, 1), (44, -1), (50, -1), (66, -1), (102, 2), (110, 3), (130, 1), (170, -4), (242, -1), (286, -1), (325, -1), (374, 2), (425, 1), (429, 1), (561, -1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x4215320 = [(8, -2), (12, 2), (20, -3), (42, -2), (44, 2), (50, 2), (52, 2), (66, -2), (70, 4), (78, 1), (130, -2), (154, -2), (175, -1), (231, 1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5215320 = [(8, -2), (12, 4), (18, -2), (28, -3), (42, -4), (63, 1), (70, 4), (98, 2), (245, -1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x6215320 = [(8, -1), (12, 1), (42, -1), (44, -1), (52, -1), (66, -2), (68, 2), (70, 1), (78, 1), (102, 1), (110, 2), (170, -2), (231, 1), (273, -1), (385, -1), (455, 1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x5415320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, -4), (117, 1), (130, 2), (154, -1), (182, 2), (455, -1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x6415320 = [(20, 1), (44, -1), (50, -1), (66, -1), (78, -1), (102, 2), (110, 3), (130, 2), (170, -4), (242, -1), (286, -1), (325, -1), (374, 2), (425, 1), (429, 2), (507, -1), (561, -1), (715, -1), (845, 1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x4325320 = [(8, -2), (12, 2), (20, 2), (28, 2), (30, 1), (44, 2), (52, -3), (66, -2), (70, -2), (154, 1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x3216320 = [(8, -1), (12, 1), (20, 1), (28, -3), (44, 4), (52, -1), (66, -1), (78, 1), (110, -1), (130, 1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x4216320 = [(12, 1), (20, -1), (28, -2), (50, 1), (66, -3), (68, 2), (70, -1), (78, 1), (102, 1), (110, 4), (130, -1), (154, 2), (170, -2), (242, -2), (275, -1), (325, 1), (363, 1), (429, -1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x5216320 = [(12, 1), (18, -1), (28, -3), (42, 2), (66, -4), (68, 2), (70, 1), (78, 1), (98, -1), (99, 1), (102, 1), (110, 2), (117, -1), (154, 2), (170, -2), (182, -1), (385, -1), (455, 1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x6216320 = [(8, 1), (12, 1), (20, -1), (28, -1), (44, -1), (52, -2), (66, -2), (110, 2), (130, 2), (154, 1), (182, -1), (286, -1), (338, 1), (363, 1), (429, -2), (507, 1), (605, -1), (715, 2), (845, -1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x4316320 = [(20, -1), (28, 2), (44, 1), (50, 1), (66, -3), (68, -2), (70, -2), (102, 2), (110, 4), (130, -1), (154, 1), (170, -1), (242, -2), (275, -1), (286, 1), (325, 1), (363, 1), (429, -1)] := by decide +kernel

private def tail_40 : List WeightedMinor := []
private theorem value_40 : sumTerms tbl tail_40 = [] := rfl
private def tail_39 : List WeightedMinor := (0x4316320, [(1, -42450)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(20, 42450), (28, -84900), (44, -42450), (50, -42450), (66, 127350), (68, 84900), (70, 84900), (102, -84900), (110, -169800), (130, 42450), (154, -42450), (170, 42450), (242, 84900), (275, 42450), (286, -42450), (325, -42450), (363, -42450), (429, 42450)] := by
  change add (mul [(1, -42450)] (minor tbl 0x4316320)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x6216320, [(1, -25980)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, -25980), (12, -25980), (20, 68430), (28, -58920), (44, -16470), (50, -42450), (52, 51960), (66, 179310), (68, 84900), (70, 84900), (102, -84900), (110, -221760), (130, -9510), (154, -68430), (170, 42450), (182, 25980), (242, 84900), (275, 42450), (286, -16470), (325, -42450), (338, -25980), (363, -68430), (429, 94410), (507, -25980), (605, 25980), (715, -51960), (845, 25980)] := by
  change add (mul [(1, -25980)] (minor tbl 0x6216320)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x5216320, [(1, -16640)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, -25980), (12, -42620), (18, 16640), (20, 68430), (28, -9000), (42, -33280), (44, -16470), (50, -42450), (52, 51960), (66, 245870), (68, 51620), (70, 68260), (78, -16640), (98, 16640), (99, -16640), (102, -101540), (110, -255040), (117, 16640), (130, -9510), (154, -101710), (170, 75730), (182, 42620), (242, 84900), (275, 42450), (286, -16470), (325, -42450), (338, -25980), (363, -68430), (385, 16640), (429, 94410), (455, -16640), (507, -25980), (605, 25980), (715, -51960), (845, 25980)] := by
  change add (mul [(1, -16640)] (minor tbl 0x5216320)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x4216320, [(1, -8454)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, -25980), (12, -51074), (18, 16640), (20, 76884), (28, 7908), (42, -33280), (44, -16470), (50, -50904), (52, 51960), (66, 271232), (68, 34712), (70, 76714), (78, -25094), (98, 16640), (99, -16640), (102, -109994), (110, -288856), (117, 16640), (130, -1056), (154, -118618), (170, 92638), (182, 42620), (242, 101808), (275, 50904), (286, -16470), (325, -50904), (338, -25980), (363, -76884), (385, 16640), (429, 102864), (455, -16640), (507, -25980), (605, 25980), (715, -51960), (845, 25980)] := by
  change add (mul [(1, -8454)] (minor tbl 0x4216320)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x3216320, [(1, -17836)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, -8144), (12, -68910), (18, 16640), (20, 59048), (28, 61416), (42, -33280), (44, -87814), (50, -50904), (52, 69796), (66, 289068), (68, 34712), (70, 76714), (78, -42930), (98, 16640), (99, -16640), (102, -109994), (110, -271020), (117, 16640), (130, -18892), (154, -118618), (170, 92638), (182, 42620), (242, 101808), (275, 50904), (286, -16470), (325, -50904), (338, -25980), (363, -76884), (385, 16640), (429, 102864), (455, -16640), (507, -25980), (605, 25980), (715, -51960), (845, 25980)] := by
  change add (mul [(1, -17836)] (minor tbl 0x3216320)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x4325320, [(1, -66282)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 124420), (12, -201474), (18, 16640), (20, -73516), (28, -71148), (30, -66282), (42, -33280), (44, -220378), (50, -50904), (52, 268642), (66, 421632), (68, 34712), (70, 209278), (78, -42930), (98, 16640), (99, -16640), (102, -109994), (110, -271020), (117, 16640), (130, -18892), (154, -184900), (170, 92638), (182, 42620), (242, 101808), (275, 50904), (286, -16470), (325, -50904), (338, -25980), (363, -76884), (385, 16640), (429, 102864), (455, -16640), (507, -25980), (605, 25980), (715, -51960), (845, 25980)] := by
  change add (mul [(1, -66282)] (minor tbl 0x4325320)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x6415320, [(1, -71190)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 124420), (12, -201474), (18, 16640), (20, -144706), (28, -71148), (30, -66282), (42, -33280), (44, -149188), (50, 20286), (52, 268642), (66, 492822), (68, 34712), (70, 209278), (78, 28260), (98, 16640), (99, -16640), (102, -252374), (110, -484590), (117, 16640), (130, -161272), (154, -184900), (170, 377398), (182, 42620), (242, 172998), (275, 50904), (286, 54720), (325, 20286), (338, -25980), (363, -76884), (374, -142380), (385, 16640), (425, -71190), (429, -39516), (455, -16640), (507, 45210), (561, 71190), (605, 25980), (715, 19230), (845, -45210)] := by
  change add (mul [(1, -71190)] (minor tbl 0x6415320)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x5415320, [(1, -40965)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 124420), (12, -283404), (18, 98570), (20, -226636), (28, 10782), (30, -107247), (42, -33280), (44, -67258), (50, 102216), (52, 268642), (66, 410892), (68, 34712), (70, 127348), (78, 192120), (98, 16640), (99, -16640), (102, -252374), (110, -484590), (117, -24325), (130, -243202), (154, -143935), (170, 377398), (182, -39310), (242, 172998), (275, 50904), (286, 54720), (325, 20286), (338, -25980), (363, -76884), (374, -142380), (385, 16640), (425, -71190), (429, -39516), (455, 24325), (507, 45210), (561, 71190), (605, 25980), (715, 19230), (845, -45210)] := by
  change add (mul [(1, -40965)] (minor tbl 0x5415320)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x6215320, [(1, 45210)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, 79210), (12, -238194), (18, 98570), (20, -226636), (28, 10782), (30, -107247), (42, -78490), (44, -112468), (50, 102216), (52, 223432), (66, 320472), (68, 125132), (70, 172558), (78, 237330), (98, 16640), (99, -16640), (102, -207164), (110, -394170), (117, -24325), (130, -243202), (154, -143935), (170, 286978), (182, -39310), (231, 45210), (242, 172998), (273, -45210), (275, 50904), (286, 54720), (325, 20286), (338, -25980), (363, -76884), (374, -142380), (385, -28570), (425, -71190), (429, -39516), (455, 69535), (507, 45210), (561, 71190), (605, 25980), (715, 19230), (845, -45210)] := by
  change add (mul [(1, 45210)] (minor tbl 0x6215320)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5215320, [(1, 24325)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 30560), (12, -140894), (18, 49920), (20, -226636), (28, -62193), (30, -107247), (42, -175790), (44, -112468), (50, 102216), (52, 223432), (63, 24325), (66, 320472), (68, 125132), (70, 269858), (78, 237330), (98, 65290), (99, -16640), (102, -207164), (110, -394170), (117, -24325), (130, -243202), (154, -143935), (170, 286978), (182, -39310), (231, 45210), (242, 172998), (245, -24325), (273, -45210), (275, 50904), (286, 54720), (325, 20286), (338, -25980), (363, -76884), (374, -142380), (385, -28570), (425, -71190), (429, -39516), (455, 69535), (507, 45210), (561, 71190), (605, 25980), (715, 19230), (845, -45210)] := by
  change add (mul [(1, 24325)] (minor tbl 0x5215320)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x4215320, [(1, -80811)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 192182), (12, -302516), (18, 49920), (20, 15797), (28, -62193), (30, -107247), (42, -14168), (44, -274090), (50, -59406), (52, 61810), (63, 24325), (66, 482094), (68, 125132), (70, -53386), (78, 156519), (98, 65290), (99, -16640), (102, -207164), (110, -394170), (117, -24325), (130, -81580), (154, 17687), (170, 286978), (175, 80811), (182, -39310), (231, -35601), (242, 172998), (245, -24325), (273, -45210), (275, 50904), (286, 54720), (325, 20286), (338, -25980), (363, -76884), (374, -142380), (385, -28570), (425, -71190), (429, -39516), (455, 69535), (507, 45210), (561, 71190), (605, 25980), (715, 19230), (845, -45210)] := by
  change add (mul [(1, -80811)] (minor tbl 0x4215320)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x6414320, [(1, 71190)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 192182), (12, -302516), (18, 49920), (20, 86987), (28, -62193), (30, -107247), (42, -14168), (44, -345280), (50, -130596), (52, 61810), (63, 24325), (66, 410904), (68, 125132), (70, -53386), (78, 156519), (98, 65290), (99, -16640), (102, -64784), (110, -180600), (117, -24325), (130, -10390), (154, 17687), (170, 2218), (175, 80811), (182, -39310), (231, -35601), (242, 101808), (245, -24325), (273, -45210), (275, 50904), (286, -16470), (325, -50904), (338, -25980), (363, -76884), (385, -28570), (429, 31674), (455, 69535), (507, 45210), (605, 25980), (715, 19230), (845, -45210)] := by
  change add (mul [(1, 71190)] (minor tbl 0x6414320)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x5414320, [(1, -29907)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 192182), (12, -362330), (18, 109734), (20, 27173), (28, -2379), (30, -137154), (42, -14168), (44, -285466), (50, -70782), (52, 61810), (63, 24325), (66, 351090), (68, 125132), (70, -113200), (78, 96705), (98, 65290), (99, -16640), (102, -64784), (110, -180600), (117, -24325), (130, 109238), (154, 47594), (170, 2218), (175, 80811), (182, -39310), (231, -35601), (242, 101808), (245, -24325), (273, -45210), (275, 50904), (286, -76284), (325, -80811), (338, -25980), (363, -76884), (385, -28570), (429, 61581), (455, 69535), (507, 45210), (605, 25980), (715, 19230), (845, -45210)] := by
  change add (mul [(1, -29907)] (minor tbl 0x5414320)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x6314320, [(1, 25980)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 218162), (12, -362330), (18, 109734), (20, 1193), (28, -2379), (30, -137154), (42, -14168), (44, -259486), (50, -70782), (52, 87790), (63, 24325), (66, 273150), (68, 73172), (70, -113200), (78, 96705), (98, 65290), (99, -16640), (102, -12824), (110, -102660), (117, -24325), (130, 83258), (154, 47594), (170, -23762), (175, 80811), (182, -39310), (231, -35601), (242, 101808), (245, -24325), (273, -45210), (275, 50904), (286, -76284), (325, -80811), (338, -25980), (363, -50904), (385, -28570), (429, 35601), (455, 69535), (507, 45210), (715, 45210), (845, -45210)] := by
  change add (mul [(1, 25980)] (minor tbl 0x6314320)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5314320, [(1, 16640)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 251442), (12, -312410), (18, 76454), (20, -32087), (28, -35659), (30, -137154), (42, -14168), (44, -259486), (50, -70782), (52, 54510), (63, 24325), (66, 206590), (68, 73172), (70, -79920), (78, 129985), (98, 65290), (102, -12824), (110, -69380), (117, -24325), (130, 66618), (154, 80874), (170, -23762), (175, 80811), (182, -39310), (231, -35601), (242, 101808), (245, -24325), (273, -45210), (275, 50904), (286, -76284), (325, -80811), (338, -25980), (363, -50904), (385, -45210), (429, 35601), (455, 69535), (507, 45210), (715, 45210), (845, -45210)] := by
  change add (mul [(1, 16640)] (minor tbl 0x5314320)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x4314320, [(1, 50904)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 353250), (12, -312410), (18, 76454), (20, -235703), (28, -35659), (30, -137154), (42, -14168), (44, -106774), (50, 31026), (52, 54510), (63, 24325), (66, 2974), (68, 73172), (70, -79920), (78, 129985), (98, 65290), (102, -12824), (110, 134236), (117, -24325), (130, 66618), (154, 80874), (170, -23762), (175, 80811), (182, -39310), (231, -35601), (245, -24325), (273, -45210), (286, -76284), (325, -80811), (338, -25980), (385, -45210), (429, 35601), (455, 69535), (507, 45210), (715, 45210), (845, -45210)] := by
  change add (mul [(1, 50904)] (minor tbl 0x4314320)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x4316410, [(1, 16470)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 369720), (12, -312410), (18, 76454), (20, -252173), (28, -68599), (30, -137154), (42, -14168), (44, -73834), (50, 31026), (52, 70980), (63, 24325), (66, 2974), (68, 40232), (70, -46980), (78, 129985), (98, 65290), (102, -12824), (110, 134236), (117, -24325), (130, 50148), (154, 64404), (170, -40232), (175, 80811), (182, -39310), (231, -35601), (245, -24325), (273, -45210), (286, -92754), (325, -80811), (338, -25980), (374, 32940), (385, -45210), (429, 35601), (455, 69535), (507, 45210), (715, 45210), (845, -45210)] := by
  change add (mul [(1, 16470)] (minor tbl 0x4316410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x4216410, [(1, 20116)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 389836), (12, -332526), (18, 76454), (20, -272289), (28, -108831), (30, -137154), (42, 26064), (44, -13486), (50, 31026), (52, 91096), (63, 24325), (66, 2974), (70, -67096), (78, 109869), (98, 65290), (102, -32940), (110, 134236), (117, -24325), (130, 30032), (154, 64404), (175, 80811), (182, -39310), (231, -35601), (245, -24325), (273, -45210), (286, -92754), (325, -80811), (338, -25980), (374, 32940), (385, -45210), (429, 35601), (455, 69535), (507, 45210), (715, 45210), (845, -45210)] := by
  change add (mul [(1, 20116)] (minor tbl 0x4216410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x5415410, [(1, -27405)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 389836), (12, -332526), (18, 76454), (20, -272289), (28, -108831), (30, -137154), (42, 26064), (44, -13486), (50, 31026), (52, -73334), (63, 24325), (66, 2974), (70, -67096), (78, 109869), (98, 65290), (102, -32940), (110, 134236), (117, -24325), (130, 30032), (154, 64404), (175, 80811), (182, -39310), (231, -35601), (245, -24325), (273, -45210), (286, -92754), (325, -80811), (338, 28830), (374, 32940), (385, -45210), (429, 35601), (455, 69535), (507, 45210), (715, 45210), (845, -45210)] := by
  change add (mul [(1, -27405)] (minor tbl 0x5415410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x6315410, [(1, -16470)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 389836), (12, -348996), (18, 76454), (20, -272289), (28, -108831), (30, -137154), (42, 9594), (44, 2984), (50, 31026), (52, -73334), (63, 24325), (66, 2974), (70, -67096), (78, 93399), (98, 65290), (110, 134236), (117, -24325), (130, 30032), (154, 80874), (175, 80811), (182, -39310), (231, -35601), (245, -24325), (273, -45210), (286, -76284), (325, -80811), (338, 28830), (385, -45210), (429, 35601), (455, 69535), (507, 45210), (715, 45210), (845, -45210)] := by
  change add (mul [(1, -16470)] (minor tbl 0x6315410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x5315410, [(1, 54368)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 389836), (12, -185892), (18, 76454), (20, -272289), (28, -108831), (30, -137154), (42, 9594), (44, -160120), (50, 31026), (52, 35402), (63, 24325), (66, 2974), (70, -67096), (78, -15337), (98, 65290), (110, 134236), (117, -24325), (130, 84400), (154, 80874), (175, 80811), (182, -39310), (231, -35601), (245, -24325), (273, -45210), (286, -76284), (325, -80811), (338, 28830), (385, -45210), (429, 35601), (455, 69535), (507, 45210), (715, 45210), (845, -45210)] := by
  change add (mul [(1, 54368)] (minor tbl 0x5315410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x4315410, [(1, 38142)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 389836), (12, -71466), (18, 76454), (20, -272289), (28, -108831), (30, -137154), (42, 9594), (44, -274546), (50, 31026), (52, -40882), (63, 24325), (66, 2974), (70, -67096), (78, -15337), (98, 65290), (110, 134236), (117, -24325), (130, 46258), (154, 80874), (175, 80811), (182, -39310), (231, -35601), (245, -24325), (273, -45210), (325, -80811), (338, 28830), (385, -45210), (429, 35601), (455, 69535), (507, 45210), (715, 45210), (845, -45210)] := by
  change add (mul [(1, 38142)] (minor tbl 0x4315410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x5215410, [(1, 9175)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 389836), (12, -71466), (18, 76454), (20, -299814), (28, -81306), (30, -137154), (42, 9594), (44, -274546), (50, 31026), (52, -22532), (63, 24325), (66, 2974), (70, -67096), (78, -6162), (98, 65290), (110, 134236), (117, -24325), (130, 46258), (154, 80874), (175, 80811), (182, -57660), (231, -35601), (245, -24325), (273, -45210), (325, -80811), (338, 28830), (385, -45210), (429, 35601), (455, 69535), (507, 45210), (715, 45210), (845, -45210)] := by
  change add (mul [(1, 9175)] (minor tbl 0x5215410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x4215410, [(1, -40096)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 389836), (12, -71466), (18, 76454), (20, -179526), (28, -201594), (30, -137154), (42, 9594), (44, -274546), (50, 31026), (52, 57660), (63, 24325), (66, 2974), (70, -67096), (78, 33934), (98, 65290), (110, 134236), (117, -24325), (130, -33934), (154, 80874), (175, 80811), (182, -57660), (231, -35601), (245, -24325), (273, -45210), (325, -80811), (338, 28830), (385, -45210), (429, 35601), (455, 69535), (507, 45210), (715, 45210), (845, -45210)] := by
  change add (mul [(1, -40096)] (minor tbl 0x4215410)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x6316310, [(1, -8190)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 389836), (12, -71466), (18, 76454), (20, -163146), (28, -201594), (30, -137154), (42, 9594), (44, -274546), (50, 31026), (52, 57660), (63, 24325), (66, 2974), (70, -83476), (78, 33934), (98, 81670), (110, 117856), (117, -24325), (130, -66694), (154, 48114), (175, 80811), (182, -57660), (231, -35601), (242, 16380), (245, -24325), (273, -45210), (325, -64431), (338, 28830), (385, -28830), (429, 35601), (455, 53155), (507, 45210), (715, 28830), (845, -28830)] := by
  change add (mul [(1, -8190)] (minor tbl 0x6316310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x6216310, [(1, -28830)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 361006), (12, -42636), (18, 76454), (20, -134316), (28, -143934), (30, -137154), (42, -19236), (44, -274546), (50, 31026), (52, 115320), (63, 24325), (66, -25856), (70, -112306), (78, -23726), (98, 110500), (110, 89026), (117, -24325), (130, -124354), (154, -67206), (175, 80811), (195, 57660), (231, -6771), (242, 74040), (245, -24325), (273, -74040), (325, -64431), (429, 6771), (455, 24325), (507, 74040)] := by
  change add (mul [(1, -28830)] (minor tbl 0x6216310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x5216310, [(1, 24325)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 336681), (12, -42636), (18, 100779), (20, -109991), (28, -216909), (30, -161479), (42, 78064), (44, -225896), (50, 31026), (52, 90995), (66, -74506), (68, 48650), (70, -112306), (78, -23726), (98, 110500), (102, -48650), (110, 113351), (130, -100029), (154, -67206), (170, -48650), (175, 80811), (195, 33335), (231, -6771), (242, 74040), (245, -24325), (255, 24325), (273, -74040), (325, -64431), (429, 6771), (455, 24325), (507, 74040)] := by
  change add (mul [(1, 24325)] (minor tbl 0x5216310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4216310, [(1, -80811)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 417492), (12, -42636), (18, 100779), (20, -190802), (28, 25524), (30, -80668), (42, -83558), (44, -387518), (50, 31026), (52, 171806), (66, -155317), (68, -112972), (70, -112306), (78, -23726), (98, 110500), (102, 112972), (110, 32540), (130, -180840), (154, -228828), (170, 112972), (175, 80811), (195, 114146), (231, 74040), (242, 235662), (245, -24325), (255, -56486), (273, -74040), (325, -64431), (429, -74040), (455, 24325), (507, 74040)] := by
  change add (mul [(1, -80811)] (minor tbl 0x4216310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x4315310, [(1, -16380)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 450252), (12, -75396), (18, 100779), (20, -256322), (28, 25524), (30, -97048), (42, -83558), (44, -420278), (50, 63786), (52, 171806), (66, -122557), (68, -112972), (70, -112306), (78, -23726), (98, 110500), (102, 112972), (110, 16160), (130, -115320), (154, -228828), (170, 112972), (175, 80811), (195, 114146), (231, 74040), (242, 235662), (245, -24325), (255, -56486), (273, -74040), (325, -80811), (429, -74040), (455, 24325), (507, 74040)] := by
  change add (mul [(1, -16380)] (minor tbl 0x4315310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x6215310, [(1, -24325)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 474577), (12, -99721), (18, 100779), (20, -256322), (28, 98499), (30, -72723), (42, -83558), (44, -468928), (50, 63786), (52, 196131), (66, -146882), (68, -161622), (70, -185281), (78, -48051), (98, 61850), (102, 161622), (110, 16160), (130, -115320), (154, -180178), (170, 161622), (175, 80811), (195, 138471), (231, 74040), (242, 235662), (255, -80811), (273, -74040), (325, -80811), (429, -74040), (507, 74040)] := by
  change add (mul [(1, -24325)] (minor tbl 0x6215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x5215310, [(1, 26166)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 343747), (12, 4943), (18, 126945), (20, -203990), (28, 150831), (30, -125055), (42, -135890), (44, -468928), (50, 63786), (52, 196131), (66, -146882), (68, -161622), (70, -159115), (78, -48051), (98, 61850), (102, 161622), (110, 16160), (130, -115320), (154, -180178), (170, 161622), (175, 80811), (195, 138471), (231, 74040), (242, 235662), (255, -80811), (273, -74040), (325, -80811), (429, -74040), (507, 74040)] := by
  change add (mul [(1, 26166)] (minor tbl 0x5215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4215310, [(1, -16049)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 423992), (12, -27155), (18, 126945), (20, -236088), (28, 118733), (30, -92957), (42, -135890), (44, -501026), (50, 63786), (52, 164033), (66, -162931), (68, -161622), (70, -175164), (78, -15953), (98, 61850), (102, 161622), (110, 16160), (130, -83222), (154, -148080), (170, 161622), (175, 80811), (195, 122422), (231, 74040), (242, 235662), (255, -80811), (273, -74040), (325, -80811), (429, -74040), (507, 74040)] := by
  change add (mul [(1, -16049)] (minor tbl 0x4215310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x4314310, [(1, 80811)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 262370), (12, -27155), (18, 126945), (20, 87156), (28, 118733), (30, -92957), (42, -135890), (44, -177782), (50, -97836), (52, 164033), (66, -162931), (68, -161622), (70, -175164), (78, -15953), (98, 61850), (102, 161622), (110, 177782), (130, -83222), (154, -148080), (170, 161622), (175, 80811), (195, 122422), (231, 74040), (242, 74040), (255, -80811), (273, -74040), (325, -80811), (429, -74040), (507, 74040)] := by
  change add (mul [(1, 80811)] (minor tbl 0x4314310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x6214310, [(1, 80811)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 181559), (12, 53656), (18, 126945), (20, 87156), (28, -123700), (30, -173768), (42, -135890), (44, -16160), (50, -17025), (52, 83222), (66, -82120), (70, 148080), (78, 64858), (98, 61850), (110, 16160), (130, -83222), (154, -148080), (195, 41611), (231, 74040), (242, 74040), (273, -74040), (429, -74040), (507, 74040)] := by
  change add (mul [(1, 80811)] (minor tbl 0x6214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x5214310, [(1, -41611)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 389614), (12, -112788), (18, 85334), (20, -79288), (28, -123700), (30, -7324), (42, -135890), (44, -16160), (50, -58636), (66, -82120), (70, 148080), (78, 148080), (98, 61850), (110, 16160), (154, -148080), (231, 74040), (242, 74040), (273, -74040), (429, -74040), (507, 74040)] := by
  change add (mul [(1, -41611)] (minor tbl 0x5214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x4214310, [(1, 8080)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 349214), (12, -96628), (18, 85334), (20, -46968), (28, -123700), (30, -23484), (42, -135890), (50, -50556), (66, -74040), (70, 148080), (78, 148080), (98, 61850), (154, -148080), (231, 74040), (242, 74040), (273, -74040), (429, -74040), (507, 74040)] := by
  change add (mul [(1, 8080)] (minor tbl 0x4214310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x6216210, [(1, 37020)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 349214), (12, -170668), (18, 85334), (20, -46968), (28, -123700), (30, -23484), (42, -61850), (50, -50556), (70, 148080), (78, 296160), (98, -12190), (117, -74040)] := by
  change add (mul [(1, 37020)] (minor tbl 0x6216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, -6095)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 361404), (12, -195048), (18, 97524), (20, -46968), (28, -148080), (30, -23484), (42, -74040), (50, -50556), (70, 148080), (78, 296160), (117, -74040)] := by
  change add (mul [(1, -6095)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x4215210, [(1, 74040)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 213324), (12, 101112), (18, -50556), (20, 101112), (30, 50556), (50, -50556)] := by
  change add (mul [(1, 74040)] (minor tbl 0x4215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -25278)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 263880)] := by
  change add (mul [(1, -25278)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x6d6191a0c0468000, scale := 263880,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 263880) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes534466

#print axioms Core4Spokes534466.all_checked
#print axioms Core4Spokes534466.no_realization

namespace Core4Spokes534566

private abbrev tbl := table 7 7 0x6d6991a0c0468000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_2 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x6214310 = [(8, -1), (12, 1), (28, -3), (30, -1), (50, 1), (52, 1), (68, 2), (70, 4), (78, 2), (102, -2), (130, -2), (170, -2), (175, -1), (195, -1), (255, 1), (325, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x6215310 = [(8, -1), (12, 1), (28, -3), (30, -1), (52, 1), (68, 2), (70, 3), (78, 2), (98, 2), (102, -2), (170, -2), (182, -2), (195, -1), (245, -1), (255, 1), (455, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4216310 = [(8, -1), (20, 1), (28, -3), (30, -1), (42, 2), (44, 2), (52, -1), (66, 1), (68, 2), (102, -2), (110, 1), (130, 1), (154, 2), (170, -2), (195, -1), (231, -1), (242, -2), (255, 1), (429, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x5216310 = [(8, -1), (18, 1), (20, 1), (28, -3), (30, -1), (42, 4), (44, 2), (52, -1), (63, -1), (66, -2), (68, 2), (102, -2), (110, 1), (117, 1), (130, 1), (170, -2), (195, -1), (255, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x6216310 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, 1), (52, -2), (70, 1), (78, 3), (98, -1), (110, 1), (130, 2), (154, 2), (195, -2), (286, -2), (338, 1), (385, -1), (455, 1), (715, 1), (845, -1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x6316310 = [(20, -2), (70, 2), (98, -2), (130, 6), (182, 4), (325, -2), (338, -2)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_15 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_16 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_17 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x6315410 = [(12, 1), (42, 1), (44, -1), (78, 1), (102, -2), (154, -1), (286, -1), (374, 2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x4216410 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, 2), (44, 3), (52, 1), (68, -2), (70, -1), (78, -1), (102, -1), (130, -1), (170, 2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x4316410 = [(8, 1), (20, -1), (28, -2), (44, -1), (52, 4), (68, -2), (70, 2), (130, -1), (154, -1), (170, -1), (286, -1), (374, 2)] := by decide +kernel
private theorem minor_22 : minor tbl 0x4314320 = [(8, 2), (20, -4), (44, 3), (50, 2), (66, -4), (110, 4), (242, -2), (275, -1), (363, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x5314320 = [(8, 2), (12, 3), (18, -2), (20, -2), (28, -2), (52, -2), (66, -4), (70, 2), (78, 2), (99, 1), (110, 2), (130, -1), (154, 2), (385, -1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x6314320 = [(8, 1), (20, -1), (44, -2), (52, 4), (66, -1), (68, -2), (78, -2), (102, 2), (110, 3), (130, -1), (170, -1), (242, 2), (286, -2), (605, -1), (715, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5414320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, 2), (130, -4), (154, -1), (286, 2), (325, 1), (429, -1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x6414320 = [(20, 1), (44, -3), (50, -1), (52, 2), (66, 1), (78, -2), (102, 2), (110, 2), (130, 2), (170, -4), (242, -1), (286, -1), (325, -1), (374, 2), (425, 1), (429, 1), (561, -1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x4215320 = [(8, -2), (12, 2), (20, -3), (42, -2), (44, 2), (50, 2), (52, 2), (66, -2), (70, 4), (78, 1), (130, -2), (154, -2), (175, -1), (231, 1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x5215320 = [(8, -2), (12, 4), (18, -2), (28, -3), (42, -4), (63, 1), (70, 4), (98, 2), (245, -1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x6215320 = [(8, -1), (12, 1), (42, -1), (44, -3), (52, 1), (68, 2), (70, 1), (78, -1), (102, 1), (110, 2), (154, 2), (170, -2), (182, -2), (385, -1), (455, 1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5415320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, -4), (117, 1), (130, 2), (154, -1), (182, 2), (455, -1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x6415320 = [(20, 1), (44, -3), (50, -1), (52, 2), (66, 1), (78, -3), (102, 2), (110, 2), (130, 3), (170, -4), (242, -1), (286, 1), (325, -1), (338, -2), (374, 2), (425, 1), (429, 1), (561, -1), (715, -1), (845, 1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x4325320 = [(8, -2), (12, 2), (20, 2), (28, 2), (30, 1), (44, 2), (52, -3), (66, -2), (70, -2), (154, 1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x3216320 = [(8, -1), (12, 1), (20, 1), (28, -3), (44, 2), (52, 1), (66, -2), (78, 2), (110, 1), (130, -1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x4216320 = [(12, 1), (20, -1), (28, -2), (50, 1), (66, -3), (68, 2), (70, -1), (78, 1), (102, 1), (110, 4), (130, -1), (154, 2), (170, -2), (242, -2), (275, -1), (325, 1), (363, 1), (429, -1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x5216320 = [(12, 1), (18, -1), (28, -3), (42, 2), (66, -4), (68, 2), (70, 1), (78, 1), (98, -1), (99, 1), (102, 1), (110, 2), (117, -1), (154, 2), (170, -2), (182, -1), (385, -1), (455, 1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x6216320 = [(8, 1), (12, 1), (20, -1), (28, -1), (44, -1), (52, -2), (66, -1), (78, -1), (110, 2), (130, 2), (154, -1), (182, 1), (242, 2), (286, -3), (338, 1), (605, -1), (715, 2), (845, -1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x4316320 = [(20, -1), (28, 2), (44, 1), (50, 1), (66, -1), (68, -2), (70, -2), (78, -2), (102, 2), (130, 3), (154, 1), (170, -1), (286, -1)] := by decide +kernel

private def tail_38 : List WeightedMinor := []
private theorem value_38 : sumTerms tbl tail_38 = [] := rfl
private def tail_37 : List WeightedMinor := (0x4316320, [(1, -16655)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(20, 16655), (28, -33310), (44, -16655), (50, -16655), (66, 16655), (68, 33310), (70, 33310), (78, 33310), (102, -33310), (130, -49965), (154, -16655), (170, 16655), (286, 16655)] := by
  change add (mul [(1, -16655)] (minor tbl 0x4316320)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x6216320, [(1, 3225)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, 3225), (12, 3225), (20, 13430), (28, -36535), (44, -19880), (50, -16655), (52, -6450), (66, 13430), (68, 33310), (70, 33310), (78, 30085), (102, -33310), (110, 6450), (130, -43515), (154, -19880), (170, 16655), (182, 3225), (242, 6450), (286, 6980), (338, 3225), (605, -3225), (715, 6450), (845, -3225)] := by
  change add (mul [(1, 3225)] (minor tbl 0x6216320)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x5216320, [(1, -4515)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, 3225), (12, -1290), (18, 4515), (20, 13430), (28, -22990), (42, -9030), (44, -19880), (50, -16655), (52, -6450), (66, 31490), (68, 24280), (70, 28795), (78, 25570), (98, 4515), (99, -4515), (102, -37825), (110, -2580), (117, 4515), (130, -43515), (154, -28910), (170, 25685), (182, 7740), (242, 6450), (286, 6980), (338, 3225), (385, 4515), (455, -4515), (605, -3225), (715, 6450), (845, -3225)] := by
  change add (mul [(1, -4515)] (minor tbl 0x5216320)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x4216320, [(1, 7339)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 3225), (12, 6049), (18, 4515), (20, 6091), (28, -37668), (42, -9030), (44, -19880), (50, -9316), (52, -6450), (66, 9473), (68, 38958), (70, 21456), (78, 32909), (98, 4515), (99, -4515), (102, -30486), (110, 26776), (117, 4515), (130, -50854), (154, -14232), (170, 11007), (182, 7740), (242, -8228), (275, -7339), (286, 6980), (325, 7339), (338, 3225), (363, 7339), (385, 4515), (429, -7339), (455, -4515), (605, -3225), (715, 6450), (845, -3225)] := by
  change add (mul [(1, 7339)] (minor tbl 0x4216320)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x3216320, [(1, 10276)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, -7051), (12, 16325), (18, 4515), (20, 16367), (28, -68496), (42, -9030), (44, 672), (50, -9316), (52, 3826), (66, -11079), (68, 38958), (70, 21456), (78, 53461), (98, 4515), (99, -4515), (102, -30486), (110, 37052), (117, 4515), (130, -61130), (154, -14232), (170, 11007), (182, 7740), (242, -8228), (275, -7339), (286, 6980), (325, 7339), (338, 3225), (363, 7339), (385, 4515), (429, -7339), (455, -4515), (605, -3225), (715, 6450), (845, -3225)] := by
  change add (mul [(1, 10276)] (minor tbl 0x3216320)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x4325320, [(1, 17572)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, -42195), (12, 51469), (18, 4515), (20, 51511), (28, -33352), (30, 17572), (42, -9030), (44, 35816), (50, -9316), (52, -48890), (66, -46223), (68, 38958), (70, -13688), (78, 53461), (98, 4515), (99, -4515), (102, -30486), (110, 37052), (117, 4515), (130, -61130), (154, 3340), (170, 11007), (182, 7740), (242, -8228), (275, -7339), (286, 6980), (325, 7339), (338, 3225), (363, 7339), (385, 4515), (429, -7339), (455, -4515), (605, -3225), (715, 6450), (845, -3225)] := by
  change add (mul [(1, 17572)] (minor tbl 0x4325320)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x6415320, [(1, 8190)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -42195), (12, 51469), (18, 4515), (20, 59701), (28, -33352), (30, 17572), (42, -9030), (44, 11246), (50, -17506), (52, -32510), (66, -38033), (68, 38958), (70, -13688), (78, 28891), (98, 4515), (99, -4515), (102, -14106), (110, 53432), (117, 4515), (130, -36560), (154, 3340), (170, -21753), (182, 7740), (242, -16418), (275, -7339), (286, 15170), (325, -851), (338, -13155), (363, 7339), (374, 16380), (385, 4515), (425, 8190), (429, 851), (455, -4515), (561, -8190), (605, -3225), (715, -1740), (845, 4965)] := by
  change add (mul [(1, 8190)] (minor tbl 0x6415320)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5415320, [(1, 1710)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, -42195), (12, 54889), (18, 1095), (20, 63121), (28, -36772), (30, 19282), (42, -9030), (44, 7826), (50, -20926), (52, -32510), (66, -34613), (68, 38958), (70, -10268), (78, 22051), (98, 4515), (99, -4515), (102, -14106), (110, 53432), (117, 6225), (130, -33140), (154, 1630), (170, -21753), (182, 11160), (242, -16418), (275, -7339), (286, 15170), (325, -851), (338, -13155), (363, 7339), (374, 16380), (385, 4515), (425, 8190), (429, 851), (455, -6225), (561, -8190), (605, -3225), (715, -1740), (845, 4965)] := by
  change add (mul [(1, 1710)] (minor tbl 0x5415320)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x6215320, [(1, -4965)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -37230), (12, 49924), (18, 1095), (20, 63121), (28, -36772), (30, 19282), (42, -4065), (44, 22721), (50, -20926), (52, -37475), (66, -34613), (68, 29028), (70, -15233), (78, 27016), (98, 4515), (99, -4515), (102, -19071), (110, 43502), (117, 6225), (130, -33140), (154, -8300), (170, -11823), (182, 21090), (242, -16418), (275, -7339), (286, 15170), (325, -851), (338, -13155), (363, 7339), (374, 16380), (385, 9480), (425, 8190), (429, 851), (455, -11190), (561, -8190), (605, -3225), (715, -1740), (845, 4965)] := by
  change add (mul [(1, -4965)] (minor tbl 0x6215320)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x5215320, [(1, -6225)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -24780), (12, 25024), (18, 13545), (20, 63121), (28, -18097), (30, 19282), (42, 20835), (44, 22721), (50, -20926), (52, -37475), (63, -6225), (66, -34613), (68, 29028), (70, -40133), (78, 27016), (98, -7935), (99, -4515), (102, -19071), (110, 43502), (117, 6225), (130, -33140), (154, -8300), (170, -11823), (182, 21090), (242, -16418), (245, 6225), (275, -7339), (286, 15170), (325, -851), (338, -13155), (363, 7339), (374, 16380), (385, 9480), (425, 8190), (429, 851), (455, -11190), (561, -8190), (605, -3225), (715, -1740), (845, 4965)] := by
  change add (mul [(1, -6225)] (minor tbl 0x5215320)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x4215320, [(1, -6029)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -12722), (12, 12966), (18, 13545), (20, 81208), (28, -18097), (30, 19282), (42, 32893), (44, 10663), (50, -32984), (52, -49533), (63, -6225), (66, -22555), (68, 29028), (70, -64249), (78, 20987), (98, -7935), (99, -4515), (102, -19071), (110, 43502), (117, 6225), (130, -21082), (154, 3758), (170, -11823), (175, 6029), (182, 21090), (231, -6029), (242, -16418), (245, 6225), (275, -7339), (286, 15170), (325, -851), (338, -13155), (363, 7339), (374, 16380), (385, 9480), (425, 8190), (429, 851), (455, -11190), (561, -8190), (605, -3225), (715, -1740), (845, 4965)] := by
  change add (mul [(1, -6029)] (minor tbl 0x4215320)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x6414320, [(1, -8190)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -12722), (12, 12966), (18, 13545), (20, 73018), (28, -18097), (30, 19282), (42, 32893), (44, 35233), (50, -24794), (52, -65913), (63, -6225), (66, -30745), (68, 29028), (70, -64249), (78, 37367), (98, -7935), (99, -4515), (102, -35451), (110, 27122), (117, 6225), (130, -37462), (154, 3758), (170, 20937), (175, 6029), (182, 21090), (231, -6029), (242, -8228), (245, 6225), (275, -7339), (286, 23360), (325, 7339), (338, -13155), (363, 7339), (385, 9480), (429, -7339), (455, -11190), (605, -3225), (715, -1740), (845, 4965)] := by
  change add (mul [(1, -8190)] (minor tbl 0x6414320)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5414320, [(1, -13368)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, -12722), (12, -13770), (18, 40281), (20, 46282), (28, 8639), (30, 5914), (42, 32893), (44, 61969), (50, 1942), (52, -65913), (63, -6225), (66, -57481), (68, 29028), (70, -90985), (78, 10631), (98, -7935), (99, -4515), (102, -35451), (110, 27122), (117, 6225), (130, 16010), (154, 17126), (170, 20937), (175, 6029), (182, 21090), (231, -6029), (242, -8228), (245, 6225), (275, -7339), (286, -3376), (325, -6029), (338, -13155), (363, 7339), (385, 9480), (429, 6029), (455, -11190), (605, -3225), (715, -1740), (845, 4965)] := by
  change add (mul [(1, -13368)] (minor tbl 0x5414320)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x6314320, [(1, -3225)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, -15947), (12, -13770), (18, 40281), (20, 49507), (28, 8639), (30, 5914), (42, 32893), (44, 68419), (50, 1942), (52, -78813), (63, -6225), (66, -54256), (68, 35478), (70, -90985), (78, 17081), (98, -7935), (99, -4515), (102, -41901), (110, 17447), (117, 6225), (130, 19235), (154, 17126), (170, 24162), (175, 6029), (182, 21090), (231, -6029), (242, -14678), (245, 6225), (275, -7339), (286, 3074), (325, -6029), (338, -13155), (363, 7339), (385, 9480), (429, 6029), (455, -11190), (715, -4965), (845, 4965)] := by
  change add (mul [(1, -3225)] (minor tbl 0x6314320)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x5314320, [(1, 4515)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, -6917), (12, -225), (18, 31251), (20, 40477), (28, -391), (30, 5914), (42, 32893), (44, 68419), (50, 1942), (52, -87843), (63, -6225), (66, -72316), (68, 35478), (70, -81955), (78, 26111), (98, -7935), (102, -41901), (110, 26477), (117, 6225), (130, 14720), (154, 26156), (170, 24162), (175, 6029), (182, 21090), (231, -6029), (242, -14678), (245, 6225), (275, -7339), (286, 3074), (325, -6029), (338, -13155), (363, 7339), (385, 4965), (429, 6029), (455, -11190), (715, -4965), (845, 4965)] := by
  change add (mul [(1, 4515)] (minor tbl 0x5314320)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x4314320, [(1, -7339)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, -21595), (12, -225), (18, 31251), (20, 69833), (28, -391), (30, 5914), (42, 32893), (44, 46402), (50, -12736), (52, -87843), (63, -6225), (66, -42960), (68, 35478), (70, -81955), (78, 26111), (98, -7935), (102, -41901), (110, -2879), (117, 6225), (130, 14720), (154, 26156), (170, 24162), (175, 6029), (182, 21090), (231, -6029), (245, 6225), (286, 3074), (325, -6029), (338, -13155), (385, 4965), (429, 6029), (455, -11190), (715, -4965), (845, 4965)] := by
  change add (mul [(1, -7339)] (minor tbl 0x4314320)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x4316410, [(1, 19880)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, -1715), (12, -225), (18, 31251), (20, 49953), (28, -40151), (30, 5914), (42, 32893), (44, 26522), (50, -12736), (52, -8323), (63, -6225), (66, -42960), (68, -4282), (70, -42195), (78, 26111), (98, -7935), (102, -41901), (110, -2879), (117, 6225), (130, -5160), (154, 6276), (170, 4282), (175, 6029), (182, 21090), (231, -6029), (245, 6225), (286, -16806), (325, -6029), (338, -13155), (374, 39760), (385, 4965), (429, 6029), (455, -11190), (715, -4965), (845, 4965)] := by
  change add (mul [(1, 19880)] (minor tbl 0x4316410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x4216410, [(1, -2141)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, -3856), (12, 1916), (18, 31251), (20, 52094), (28, -35869), (30, 5914), (42, 28611), (44, 20099), (50, -12736), (52, -10464), (63, -6225), (66, -42960), (70, -40054), (78, 28252), (98, -7935), (102, -39760), (110, -2879), (117, 6225), (130, -3019), (154, 6276), (175, 6029), (182, 21090), (231, -6029), (245, 6225), (286, -16806), (325, -6029), (338, -13155), (374, 39760), (385, 4965), (429, 6029), (455, -11190), (715, -4965), (845, 4965)] := by
  change add (mul [(1, -2141)] (minor tbl 0x4216410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x5415410, [(1, 3765)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, -3856), (12, 1916), (18, 31251), (20, 52094), (28, -35869), (30, 5914), (42, 28611), (44, 20099), (50, -12736), (52, 12126), (63, -6225), (66, -42960), (70, -40054), (78, 28252), (98, -7935), (102, -39760), (110, -2879), (117, 6225), (130, -3019), (154, 6276), (175, 6029), (182, 21090), (231, -6029), (245, 6225), (286, -16806), (325, -6029), (338, -20685), (374, 39760), (385, 4965), (429, 6029), (455, -11190), (715, -4965), (845, 4965)] := by
  change add (mul [(1, 3765)] (minor tbl 0x5415410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x6315410, [(1, -19880)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, -3856), (12, -17964), (18, 31251), (20, 52094), (28, -35869), (30, 5914), (42, 8731), (44, 39979), (50, -12736), (52, 12126), (63, -6225), (66, -42960), (70, -40054), (78, 8372), (98, -7935), (110, -2879), (117, 6225), (130, -3019), (154, 26156), (175, 6029), (182, 21090), (231, -6029), (245, 6225), (286, 3074), (325, -6029), (338, -20685), (385, 4965), (429, 6029), (455, -11190), (715, -4965), (845, 4965)] := by
  change add (mul [(1, -19880)] (minor tbl 0x6315410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x5315410, [(1, 2687)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, -3856), (12, -9903), (18, 31251), (20, 52094), (28, -35869), (30, 5914), (42, 8731), (44, 31918), (50, -12736), (52, 17500), (63, -6225), (66, -42960), (70, -40054), (78, 2998), (98, -7935), (110, -2879), (117, 6225), (130, -332), (154, 26156), (175, 6029), (182, 21090), (231, -6029), (245, 6225), (286, 3074), (325, -6029), (338, -20685), (385, 4965), (429, 6029), (455, -11190), (715, -4965), (845, 4965)] := by
  change add (mul [(1, 2687)] (minor tbl 0x5315410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x4315410, [(1, 3428)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, -3856), (12, 381), (18, 31251), (20, 52094), (28, -35869), (30, 5914), (42, 8731), (44, 21634), (50, -12736), (52, 10644), (63, -6225), (66, -42960), (70, -40054), (78, 2998), (98, -7935), (110, -2879), (117, 6225), (130, -3760), (154, 26156), (175, 6029), (182, 21090), (231, -6029), (245, 6225), (286, 9930), (325, -6029), (338, -20685), (385, 4965), (429, 6029), (455, -11190), (715, -4965), (845, 4965)] := by
  change add (mul [(1, 3428)] (minor tbl 0x4315410)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x5215410, [(1, -11400)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, -3856), (12, 381), (18, 31251), (20, 86294), (28, -70069), (30, 5914), (42, 8731), (44, 21634), (50, -12736), (52, -12156), (63, -6225), (66, -42960), (70, -40054), (78, -8402), (98, -7935), (110, -2879), (117, 6225), (130, -3760), (154, 26156), (175, 6029), (182, 43890), (231, -6029), (245, 6225), (286, 9930), (325, -6029), (338, -20685), (385, 4965), (429, 6029), (455, -11190), (715, -4965), (845, 4965)] := by
  change add (mul [(1, -11400)] (minor tbl 0x5215410)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4215410, [(1, 11141)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -3856), (12, 381), (18, 31251), (20, 52871), (28, -36646), (30, 5914), (42, 8731), (44, 21634), (50, -12736), (52, -34438), (63, -6225), (66, -42960), (70, -40054), (78, -19543), (98, -7935), (110, -2879), (117, 6225), (130, 18522), (154, 26156), (175, 6029), (182, 43890), (231, -6029), (245, 6225), (286, 9930), (325, -6029), (338, -20685), (385, 4965), (429, 6029), (455, -11190), (715, -4965), (845, 4965)] := by
  change add (mul [(1, 11141)] (minor tbl 0x4215410)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x6316310, [(1, -7860)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, -3856), (12, 381), (18, 31251), (20, 68591), (28, -36646), (30, 5914), (42, 8731), (44, 21634), (50, -12736), (52, -34438), (63, -6225), (66, -42960), (70, -55774), (78, -19543), (98, 7785), (110, -2879), (117, 6225), (130, -28638), (154, 26156), (175, 6029), (182, 12450), (231, -6029), (245, 6225), (286, 9930), (325, 9691), (338, -4965), (385, 4965), (429, 6029), (455, -11190), (715, -4965), (845, 4965)] := by
  change add (mul [(1, -7860)] (minor tbl 0x6316310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x6216310, [(1, 4965)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 1109), (12, -4584), (18, 31251), (20, 63626), (28, -46576), (30, 5914), (42, 13696), (44, 21634), (50, -12736), (52, -44368), (63, -6225), (66, -42960), (70, -50809), (78, -4648), (98, 2820), (110, 2086), (117, 6225), (130, -18708), (154, 36086), (175, 6029), (182, 12450), (195, -9930), (231, -6029), (245, 6225), (325, 9691), (429, 6029), (455, -6225)] := by
  change add (mul [(1, 4965)] (minor tbl 0x6216310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x5216310, [(1, -6225)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 7334), (12, -4584), (18, 25026), (20, 57401), (28, -27901), (30, 12139), (42, -11204), (44, 9184), (50, -12736), (52, -38143), (66, -30510), (68, -12450), (70, -50809), (78, -4648), (98, 2820), (102, 12450), (110, -4139), (130, -24933), (154, 36086), (170, 12450), (175, 6029), (182, 12450), (195, -3705), (231, -6029), (245, 6225), (255, -6225), (325, 9691), (429, 6029), (455, -6225)] := by
  change add (mul [(1, -6225)] (minor tbl 0x5216310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4216310, [(1, -6029)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 13363), (12, -4584), (18, 25026), (20, 51372), (28, -9814), (30, 18168), (42, -23262), (44, -2874), (50, -12736), (52, -32114), (66, -36539), (68, -24508), (70, -50809), (78, -4648), (98, 2820), (102, 24508), (110, -10168), (130, -30962), (154, 24028), (170, 24508), (175, 6029), (182, 12450), (195, 2324), (242, 12058), (245, 6225), (255, -12254), (325, 9691), (455, -6225)] := by
  change add (mul [(1, -6029)] (minor tbl 0x4216310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4315310, [(1, -15720)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 44803), (12, -36024), (18, 25026), (20, -11508), (28, -9814), (30, 2448), (42, -23262), (44, -34314), (50, 18704), (52, -32114), (66, -5099), (68, -24508), (70, -50809), (78, -4648), (98, 2820), (102, 24508), (110, -25888), (130, 31918), (154, 24028), (170, 24508), (175, 6029), (182, 12450), (195, 2324), (242, 12058), (245, 6225), (255, -12254), (325, -6029), (455, -6225)] := by
  change add (mul [(1, -15720)] (minor tbl 0x4315310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x6215310, [(1, 6225)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 38578), (12, -29799), (18, 25026), (20, -11508), (28, -28489), (30, -3777), (42, -23262), (44, -34314), (50, 18704), (52, -25889), (66, -5099), (68, -12058), (70, -32134), (78, 7802), (98, 15270), (102, 12058), (110, -25888), (130, 31918), (154, 24028), (170, 12058), (175, 6029), (195, -3901), (242, 12058), (255, -6029), (325, -6029)] := by
  change add (mul [(1, 6225)] (minor tbl 0x6215310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x5215310, [(1, -3996)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 58558), (12, -45783), (18, 21030), (20, -19500), (28, -36481), (30, 4215), (42, -15270), (44, -34314), (50, 18704), (52, -25889), (66, -5099), (68, -12058), (70, -36130), (78, 7802), (98, 15270), (102, 12058), (110, -25888), (130, 31918), (154, 24028), (170, 12058), (175, 6029), (195, -3901), (242, 12058), (255, -6029), (325, -6029)] := by
  change add (mul [(1, -3996)] (minor tbl 0x5215310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x4215310, [(1, 12014)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, -1512), (12, -21755), (18, 21030), (20, 4528), (28, -12453), (30, -19813), (42, -15270), (44, -10286), (50, 18704), (52, -1861), (66, 6915), (68, -12058), (70, -24116), (78, -16226), (98, 15270), (102, 12058), (110, -25888), (130, 7890), (170, 12058), (175, 6029), (195, 8113), (242, 12058), (255, -6029), (325, -6029)] := by
  change add (mul [(1, 12014)] (minor tbl 0x4215310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4314310, [(1, 6029)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -13570), (12, -21755), (18, 21030), (20, 28644), (28, -12453), (30, -19813), (42, -15270), (44, 13830), (50, 6646), (52, -1861), (66, 6915), (68, -12058), (70, -24116), (78, -16226), (98, 15270), (102, 12058), (110, -13830), (130, 7890), (170, 12058), (175, 6029), (195, 8113), (255, -6029), (325, -6029)] := by
  change add (mul [(1, 6029)] (minor tbl 0x4314310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x6214310, [(1, 6029)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -19599), (12, -15726), (18, 21030), (20, 28644), (28, -30540), (30, -25842), (42, -15270), (44, 13830), (50, 12675), (52, 4168), (66, 6915), (78, -4168), (98, 15270), (110, -13830), (130, -4168), (195, 2084)] := by
  change add (mul [(1, 6029)] (minor tbl 0x6214310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x5214310, [(1, -2084)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, -9179), (12, -24062), (18, 18946), (20, 20308), (28, -30540), (30, -17506), (42, -15270), (44, 13830), (50, 10591), (66, 6915), (98, 15270), (110, -13830)] := by
  change add (mul [(1, -2084)] (minor tbl 0x5214310)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x4214310, [(1, -6915)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 25396), (12, -37892), (18, 18946), (20, -7352), (28, -30540), (30, -3676), (42, -15270), (50, 3676), (98, 15270)] := by
  change add (mul [(1, -6915)] (minor tbl 0x4214310)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x5215210, [(1, 7635)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 10126), (12, -7352), (18, 3676), (20, -7352), (30, -3676), (50, 3676)] := by
  change add (mul [(1, 7635)] (minor tbl 0x5215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 1838)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 6450)] := by
  change add (mul [(1, 1838)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x6d6991a0c0468000, scale := 6450,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 6450) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes534566

#print axioms Core4Spokes534566.all_checked
#print axioms Core4Spokes534566.no_realization

namespace Core4Spokes534606

private abbrev tbl := table 7 7 0x617191a0c0468000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x6216210 = [(12, -2), (42, 2), (66, 2), (78, 4), (98, -2), (117, -2), (154, 4), (231, -2), (242, -2), (273, 2), (429, 2), (507, -2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x6214310 = [(8, 1), (12, -1), (20, -2), (28, -3), (50, 1), (52, -1), (68, 2), (70, 4), (78, 1), (102, 1), (170, -2), (175, -1), (195, -1), (325, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x6215310 = [(8, -1), (12, 1), (28, -3), (30, -1), (52, -1), (68, 4), (70, 3), (78, 1), (98, 2), (102, -1), (170, -2), (195, -1), (238, -2), (245, -1), (255, 1), (455, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4216310 = [(8, 1), (12, -2), (20, -1), (28, -3), (42, 2), (44, 2), (52, -1), (66, 1), (110, 1), (130, 1), (154, 2), (195, -1), (231, -1), (242, -2), (429, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x5216310 = [(8, -1), (18, 1), (20, 1), (28, -3), (30, -1), (42, 4), (44, 2), (52, -1), (63, -1), (66, -2), (68, 2), (102, -2), (110, 1), (117, 1), (130, 1), (170, -2), (195, -1), (255, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x6216310 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, 1), (52, -2), (70, 1), (78, 2), (98, -1), (102, 1), (110, 1), (130, 2), (154, 2), (182, -2), (195, -2), (238, 2), (273, 1), (338, 1), (357, -1), (374, -2), (385, -1), (455, 1), (507, -1), (663, 1), (715, 1), (845, -1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x4316310 = [(20, -3), (28, -2), (68, 2), (70, 2), (110, 1), (130, 1), (154, 2), (170, 1), (325, -1), (374, -2), (385, -1), (715, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_17 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x6215410 = [(8, 2), (12, 1), (20, -1), (28, -1), (68, -2), (70, -1), (98, 1), (102, -1), (130, -1), (170, 2), (182, 1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x6315410 = [(8, 2), (12, -1), (20, 1), (42, 1), (44, -1), (68, -2), (78, 1), (154, -1), (170, -1), (286, -1), (374, 2)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_23 : minor tbl 0x4216410 = [(8, -1), (12, -2), (20, 1), (28, -2), (42, 2), (44, 3), (52, 1), (70, -1), (78, -1), (130, -1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5216410 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, 2), (44, 3), (52, 1), (68, -2), (70, -1), (102, -1), (130, -1), (170, 2), (182, 2), (273, -1), (286, -2), (507, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x4316410 = [(8, -1), (20, -2), (28, -2), (44, 1), (52, 1), (68, 3), (70, 2), (130, -1), (154, -1), (286, -1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x5316410 = [(8, 1), (20, -1), (28, -2), (44, -1), (52, 1), (68, 1), (70, 2), (154, -1), (170, -1), (182, 2), (286, -1), (374, 2), (442, -2), (455, -1), (845, 1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x5416410 = [(8, 3), (52, -1), (68, -3), (182, 1), (338, 1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x6416410 = [(8, -2), (28, 4), (52, 4), (98, -2), (182, 2), (338, -2)] := by decide +kernel
private theorem minor_29 : minor tbl 0x5216510 = [(8, 1), (12, -1), (28, -3), (42, 2), (44, 3), (52, 1), (68, -2), (78, -1), (98, -1), (102, -1), (182, -1), (238, 2)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5316510 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, -1), (52, 1), (68, 1), (70, 2), (78, -1), (102, 2), (130, -1), (170, -1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x5416510 = [(8, 3), (52, -1), (68, -3), (182, -1), (338, -1), (442, 2)] := by decide +kernel
private theorem minor_32 : minor tbl 0x5414320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, 2), (130, -4), (154, -1), (286, 2), (325, 1), (429, -1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x6414320 = [(12, 2), (20, -3), (44, -1), (68, 2), (102, -2), (110, 2), (130, 1), (170, 1), (242, -1), (286, -1), (325, -1), (429, 1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x6514320 = [(12, 3), (20, -2), (28, -1), (44, -2), (66, -1), (68, 2), (78, -2), (102, -2), (110, 2), (117, 1), (130, 1), (182, 1), (238, 1), (286, 2), (442, -2), (455, -1), (507, -1), (663, 1), (715, -1), (845, 1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x4215320 = [(8, -2), (12, 2), (20, -3), (42, -2), (44, 2), (50, 2), (52, 2), (66, -2), (70, 4), (78, 1), (130, -2), (154, -2), (175, -1), (231, 1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x5215320 = [(8, -2), (12, 4), (18, -2), (28, -3), (42, -4), (63, 1), (70, 4), (98, 2), (245, -1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x6215320 = [(8, -1), (12, 1), (42, -1), (44, -3), (52, -1), (68, 4), (70, 1), (78, 1), (102, -1), (110, 2), (154, 2), (170, -2), (238, -2), (273, -1), (357, 1), (385, -1), (455, 1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x5415320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, -4), (117, 1), (130, 2), (154, -1), (182, 2), (455, -1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x4325320 = [(8, -2), (12, 2), (20, 2), (28, 2), (30, 1), (44, 2), (52, -3), (66, -2), (70, -2), (154, 1)] := by decide +kernel
private theorem minor_40 : minor tbl 0x3216320 = [(8, -1), (12, 1), (20, 1), (28, -3), (44, 2), (52, -1), (66, -2), (68, 2), (78, 1), (102, 1), (110, 1), (130, 1), (170, -2)] := by decide +kernel

private def tail_41 : List WeightedMinor := []
private theorem value_41 : sumTerms tbl tail_41 = [] := rfl
private def tail_40 : List WeightedMinor := (0x3216320, [(1, 17934)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(8, -17934), (12, 17934), (20, 17934), (28, -53802), (44, 35868), (52, -17934), (66, -35868), (68, 35868), (78, 17934), (102, 17934), (110, 17934), (130, 17934), (170, -35868)] := by
  change add (mul [(1, 17934)] (minor tbl 0x3216320)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x4325320, [(1, 13000)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(8, -43934), (12, 43934), (20, 43934), (28, -27802), (30, 13000), (44, 61868), (52, -56934), (66, -61868), (68, 35868), (70, -26000), (78, 17934), (102, 17934), (110, 17934), (130, 17934), (154, 13000), (170, -35868)] := by
  change add (mul [(1, 13000)] (minor tbl 0x4325320)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x5415320, [(1, 3723)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, -43934), (12, 51380), (18, -7446), (20, 51380), (28, -35248), (30, 16723), (44, 54422), (50, -7446), (52, -56934), (66, -54422), (68, 35868), (70, -18554), (78, 3042), (102, 17934), (110, 17934), (117, 3723), (130, 25380), (154, 9277), (170, -35868), (182, 7446), (455, -3723)] := by
  change add (mul [(1, 3723)] (minor tbl 0x5415320)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x6215320, [(1, -11970)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, -31964), (12, 39410), (18, -7446), (20, 51380), (28, -35248), (30, 16723), (42, 11970), (44, 90332), (50, -7446), (52, -44964), (66, -54422), (68, -12012), (70, -30524), (78, -8928), (102, 29904), (110, -6006), (117, 3723), (130, 25380), (154, -14663), (170, -11928), (182, 7446), (238, 23940), (273, 11970), (357, -11970), (385, 11970), (455, -15693)] := by
  change add (mul [(1, -11970)] (minor tbl 0x6215320)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x5215320, [(1, -15693)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, -578), (12, -23362), (18, 23940), (20, 51380), (28, 11831), (30, 16723), (42, 74742), (44, 90332), (50, -7446), (52, -44964), (63, -15693), (66, -54422), (68, -12012), (70, -93296), (78, -8928), (98, -31386), (102, 29904), (110, -6006), (117, 3723), (130, 25380), (154, -14663), (170, -11928), (182, 7446), (238, 23940), (245, 15693), (273, 11970), (357, -11970), (385, 11970), (455, -15693)] := by
  change add (mul [(1, -15693)] (minor tbl 0x5215320)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x4215320, [(1, -75)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, -428), (12, -23512), (18, 23940), (20, 51605), (28, 11831), (30, 16723), (42, 74892), (44, 90182), (50, -7596), (52, -45114), (63, -15693), (66, -54272), (68, -12012), (70, -93596), (78, -9003), (98, -31386), (102, 29904), (110, -6006), (117, 3723), (130, 25530), (154, -14513), (170, -11928), (175, 75), (182, 7446), (231, -75), (238, 23940), (245, 15693), (273, 11970), (357, -11970), (385, 11970), (455, -15693)] := by
  change add (mul [(1, -75)] (minor tbl 0x4215320)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x6514320, [(1, 11970)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, -428), (12, 12398), (18, 23940), (20, 27665), (28, -139), (30, 16723), (42, 74892), (44, 66242), (50, -7596), (52, -45114), (63, -15693), (66, -66242), (68, 11928), (70, -93596), (78, -32943), (98, -31386), (102, 5964), (110, 17934), (117, 15693), (130, 37500), (154, -14513), (170, -11928), (175, 75), (182, 19416), (231, -75), (238, 35910), (245, 15693), (273, 11970), (286, 23940), (357, -11970), (385, 11970), (442, -23940), (455, -27663), (507, -11970), (663, 11970), (715, -11970), (845, 11970)] := by
  change add (mul [(1, 11970)] (minor tbl 0x6514320)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x6414320, [(1, 23334)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, -428), (12, 59066), (18, 23940), (20, -42337), (28, -139), (30, 16723), (42, 74892), (44, 42908), (50, -7596), (52, -45114), (63, -15693), (66, -66242), (68, 58596), (70, -93596), (78, -32943), (98, -31386), (102, -40704), (110, 64602), (117, 15693), (130, 60834), (154, -14513), (170, 11406), (175, 75), (182, 19416), (231, -75), (238, 35910), (242, -23334), (245, 15693), (273, 11970), (286, 606), (325, -23334), (357, -11970), (385, 11970), (429, 23334), (442, -23940), (455, -27663), (507, -11970), (663, 11970), (715, -11970), (845, 11970)] := by
  change add (mul [(1, 23334)] (minor tbl 0x6414320)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x5414320, [(1, 23259)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, -428), (12, 105584), (18, -22578), (20, 4181), (28, -46657), (30, 39982), (42, 74892), (44, -3610), (50, -54114), (52, -45114), (63, -15693), (66, -19724), (68, 58596), (70, -47078), (78, 13575), (98, -31386), (102, -40704), (110, 64602), (117, 15693), (130, -32202), (154, -37772), (170, 11406), (175, 75), (182, 19416), (231, -75), (238, 35910), (242, -23334), (245, 15693), (273, 11970), (286, 47124), (325, -75), (357, -11970), (385, 11970), (429, 75), (442, -23940), (455, -27663), (507, -11970), (663, 11970), (715, -11970), (845, 11970)] := by
  change add (mul [(1, 23259)] (minor tbl 0x5414320)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x5416510, [(1, -11970)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -36338), (12, 105584), (18, -22578), (20, 4181), (28, -46657), (30, 39982), (42, 74892), (44, -3610), (50, -54114), (52, -33144), (63, -15693), (66, -19724), (68, 94506), (70, -47078), (78, 13575), (98, -31386), (102, -40704), (110, 64602), (117, 15693), (130, -32202), (154, -37772), (170, 11406), (175, 75), (182, 31386), (231, -75), (238, 35910), (242, -23334), (245, 15693), (273, 11970), (286, 47124), (325, -75), (338, 11970), (357, -11970), (385, 11970), (429, 75), (442, -47880), (455, -27663), (507, -11970), (663, 11970), (715, -11970), (845, 11970)] := by
  change add (mul [(1, -11970)] (minor tbl 0x5416510)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5316510, [(1, 23334)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, -13004), (12, 82250), (18, -22578), (20, -19153), (28, -93325), (30, 39982), (42, 51558), (44, -3610), (50, -54114), (52, -9810), (63, -15693), (66, -19724), (68, 117840), (70, -410), (78, -9759), (98, -31386), (102, 5964), (110, 64602), (117, 15693), (130, -55536), (154, -37772), (170, -11928), (175, 75), (182, 31386), (231, -75), (238, 35910), (242, -23334), (245, 15693), (273, 11970), (286, 47124), (325, -75), (338, 11970), (357, -11970), (385, 11970), (429, 75), (442, -47880), (455, -27663), (507, -11970), (663, 11970), (715, -11970), (845, 11970)] := by
  change add (mul [(1, 23334)] (minor tbl 0x5316510)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x5216510, [(1, 9708)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -3296), (12, 72542), (18, -22578), (20, -19153), (28, -122449), (30, 39982), (42, 70974), (44, 25514), (50, -54114), (52, -102), (63, -15693), (66, -19724), (68, 98424), (70, -410), (78, -19467), (98, -41094), (102, -3744), (110, 64602), (117, 15693), (130, -55536), (154, -37772), (170, -11928), (175, 75), (182, 21678), (231, -75), (238, 55326), (242, -23334), (245, 15693), (273, 11970), (286, 47124), (325, -75), (338, 11970), (357, -11970), (385, 11970), (429, 75), (442, -47880), (455, -27663), (507, -11970), (663, 11970), (715, -11970), (845, 11970)] := by
  change add (mul [(1, 9708)] (minor tbl 0x5216510)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x6416410, [(1, -3744)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 4192), (12, 72542), (18, -22578), (20, -19153), (28, -137425), (30, 39982), (42, 70974), (44, 25514), (50, -54114), (52, -15078), (63, -15693), (66, -19724), (68, 98424), (70, -410), (78, -19467), (98, -33606), (102, -3744), (110, 64602), (117, 15693), (130, -55536), (154, -37772), (170, -11928), (175, 75), (182, 14190), (231, -75), (238, 55326), (242, -23334), (245, 15693), (273, 11970), (286, 47124), (325, -75), (338, 19458), (357, -11970), (385, 11970), (429, 75), (442, -47880), (455, -27663), (507, -11970), (663, 11970), (715, -11970), (845, 11970)] := by
  change add (mul [(1, -3744)] (minor tbl 0x6416410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x5416410, [(1, -9654)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -24770), (12, 72542), (18, -22578), (20, -19153), (28, -137425), (30, 39982), (42, 70974), (44, 25514), (50, -54114), (52, -5424), (63, -15693), (66, -19724), (68, 127386), (70, -410), (78, -19467), (98, -33606), (102, -3744), (110, 64602), (117, 15693), (130, -55536), (154, -37772), (170, -11928), (175, 75), (182, 4536), (231, -75), (238, 55326), (242, -23334), (245, 15693), (273, 11970), (286, 47124), (325, -75), (338, 9804), (357, -11970), (385, 11970), (429, 75), (442, -47880), (455, -27663), (507, -11970), (663, 11970), (715, -11970), (845, 11970)] := by
  change add (mul [(1, -9654)] (minor tbl 0x5416410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x5316410, [(1, -23940)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -48710), (12, 72542), (18, -22578), (20, 4787), (28, -89545), (30, 39982), (42, 70974), (44, 49454), (50, -54114), (52, -29364), (63, -15693), (66, -19724), (68, 103446), (70, -48290), (78, -19467), (98, -33606), (102, -3744), (110, 64602), (117, 15693), (130, -55536), (154, -13832), (170, 12012), (175, 75), (182, -43344), (231, -75), (238, 55326), (242, -23334), (245, 15693), (273, 11970), (286, 71064), (325, -75), (338, 9804), (357, -11970), (374, -47880), (385, 11970), (429, 75), (455, -3723), (507, -11970), (663, 11970), (715, -11970), (845, -11970)] := by
  change add (mul [(1, -23940)] (minor tbl 0x5316410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x4316410, [(1, -36978)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, -11732), (12, 72542), (18, -22578), (20, 78743), (28, -15589), (30, 39982), (42, 70974), (44, 12476), (50, -54114), (52, -66342), (63, -15693), (66, -19724), (68, -7488), (70, -122246), (78, -19467), (98, -33606), (102, -3744), (110, 64602), (117, 15693), (130, -18558), (154, 23146), (170, 12012), (175, 75), (182, -43344), (231, -75), (238, 55326), (242, -23334), (245, 15693), (273, 11970), (286, 108042), (325, -75), (338, 9804), (357, -11970), (374, -47880), (385, 11970), (429, 75), (455, -3723), (507, -11970), (663, 11970), (715, -11970), (845, -11970)] := by
  change add (mul [(1, -36978)] (minor tbl 0x4316410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5216410, [(1, -6300)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, -18032), (12, 78842), (18, -22578), (20, 85043), (28, -2989), (30, 39982), (42, 58374), (44, -6424), (50, -54114), (52, -72642), (63, -15693), (66, -19724), (68, 5112), (70, -115946), (78, -19467), (98, -33606), (102, 2556), (110, 64602), (117, 15693), (130, -12258), (154, 23146), (170, -588), (175, 75), (182, -55944), (231, -75), (238, 55326), (242, -23334), (245, 15693), (273, 18270), (286, 120642), (325, -75), (338, 9804), (357, -11970), (374, -47880), (385, 11970), (429, 75), (455, -3723), (507, -18270), (663, 11970), (715, -11970), (845, -11970)] := by
  change add (mul [(1, -6300)] (minor tbl 0x5216410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x4216410, [(1, -14478)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, -3554), (12, 107798), (18, -22578), (20, 70565), (28, 25967), (30, 39982), (42, 29418), (44, -49858), (50, -54114), (52, -87120), (63, -15693), (66, -19724), (68, 5112), (70, -101468), (78, -4989), (98, -33606), (102, 2556), (110, 64602), (117, 15693), (130, 2220), (154, 23146), (170, -588), (175, 75), (182, -55944), (231, -75), (238, 55326), (242, -23334), (245, 15693), (273, 18270), (286, 120642), (325, -75), (338, 9804), (357, -11970), (374, -47880), (385, 11970), (429, 75), (455, -3723), (507, -18270), (663, 11970), (715, -11970), (845, -11970)] := by
  change add (mul [(1, -14478)] (minor tbl 0x4216410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5415410, [(1, -1083)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, -3554), (12, 107798), (18, -22578), (20, 70565), (28, 25967), (30, 39982), (42, 29418), (44, -49858), (50, -54114), (52, -93618), (63, -15693), (66, -19724), (68, 5112), (70, -101468), (78, -4989), (98, -33606), (102, 2556), (110, 64602), (117, 15693), (130, 2220), (154, 23146), (170, -588), (175, 75), (182, -55944), (231, -75), (238, 55326), (242, -23334), (245, 15693), (273, 18270), (286, 120642), (325, -75), (338, 11970), (357, -11970), (374, -47880), (385, 11970), (429, 75), (455, -3723), (507, -18270), (663, 11970), (715, -11970), (845, -11970)] := by
  change add (mul [(1, -1083)] (minor tbl 0x5415410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x6315410, [(1, 35910)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 68266), (12, 71888), (18, -22578), (20, 106475), (28, 25967), (30, 39982), (42, 65328), (44, -85768), (50, -54114), (52, -93618), (63, -15693), (66, -19724), (68, -66708), (70, -101468), (78, 30921), (98, -33606), (102, 2556), (110, 64602), (117, 15693), (130, 2220), (154, -12764), (170, -36498), (175, 75), (182, -55944), (231, -75), (238, 55326), (242, -23334), (245, 15693), (273, 18270), (286, 84732), (325, -75), (338, 11970), (357, -11970), (374, 23940), (385, 11970), (429, 75), (455, -3723), (507, -18270), (663, 11970), (715, -11970), (845, -11970)] := by
  change add (mul [(1, 35910)] (minor tbl 0x6315410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x5315410, [(1, 27964)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 68266), (12, 155780), (18, -22578), (20, 106475), (28, 25967), (30, 39982), (42, 65328), (44, -169660), (50, -54114), (52, -37690), (63, -15693), (66, -19724), (68, -66708), (70, -101468), (78, -25007), (98, -33606), (102, 2556), (110, 64602), (117, 15693), (130, 30184), (154, -12764), (170, -36498), (175, 75), (182, -55944), (231, -75), (238, 55326), (242, -23334), (245, 15693), (273, 18270), (286, 84732), (325, -75), (338, 11970), (357, -11970), (374, 23940), (385, 11970), (429, 75), (455, -3723), (507, -18270), (663, 11970), (715, -11970), (845, -11970)] := by
  change add (mul [(1, 27964)] (minor tbl 0x5315410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x4315410, [(1, -42366)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 68266), (12, 28682), (18, -22578), (20, 106475), (28, 25967), (30, 39982), (42, 65328), (44, -42562), (50, -54114), (52, 47042), (63, -15693), (66, -19724), (68, -66708), (70, -101468), (78, -25007), (98, -33606), (102, 2556), (110, 64602), (117, 15693), (130, 72550), (154, -12764), (170, -36498), (175, 75), (182, -55944), (231, -75), (238, 55326), (242, -23334), (245, 15693), (273, 18270), (325, -75), (338, 11970), (357, -11970), (374, 23940), (385, 11970), (429, 75), (455, -3723), (507, -18270), (663, 11970), (715, -11970), (845, -11970)] := by
  change add (mul [(1, -42366)] (minor tbl 0x4315410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x6215410, [(1, 6354)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 80974), (12, 35036), (18, -22578), (20, 100121), (28, 19613), (30, 39982), (42, 65328), (44, -42562), (50, -54114), (52, 47042), (63, -15693), (66, -19724), (68, -79416), (70, -107822), (78, -25007), (98, -27252), (102, -3798), (110, 64602), (117, 15693), (130, 66196), (154, -12764), (170, -23790), (175, 75), (182, -49590), (231, -75), (238, 55326), (242, -23334), (245, 15693), (273, 18270), (325, -75), (338, 11970), (357, -11970), (374, 23940), (385, 11970), (429, 75), (455, -3723), (507, -18270), (663, 11970), (715, -11970), (845, -11970)] := by
  change add (mul [(1, 6354)] (minor tbl 0x6215410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x5215410, [(1, -12825)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 80974), (12, 35036), (18, -22578), (20, 138596), (28, -18862), (30, 39982), (42, 65328), (44, -42562), (50, -54114), (52, 21392), (63, -15693), (66, -19724), (68, -79416), (70, -107822), (78, -37832), (98, -27252), (102, -3798), (110, 64602), (117, 15693), (130, 66196), (154, -12764), (170, -23790), (175, 75), (182, -23940), (231, -75), (238, 55326), (242, -23334), (245, 15693), (273, 18270), (325, -75), (338, 11970), (357, -11970), (374, 23940), (385, 11970), (429, 75), (455, -3723), (507, -18270), (663, 11970), (715, -11970), (845, -11970)] := by
  change add (mul [(1, -12825)] (minor tbl 0x5215410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x4215410, [(1, 1876)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 80974), (12, 35036), (18, -22578), (20, 132968), (28, -13234), (30, 39982), (42, 65328), (44, -42562), (50, -54114), (52, 17640), (63, -15693), (66, -19724), (68, -79416), (70, -107822), (78, -39708), (98, -27252), (102, -3798), (110, 64602), (117, 15693), (130, 69948), (154, -12764), (170, -23790), (175, 75), (182, -23940), (231, -75), (238, 55326), (242, -23334), (245, 15693), (273, 18270), (325, -75), (338, 11970), (357, -11970), (374, 23940), (385, 11970), (429, 75), (455, -3723), (507, -18270), (663, 11970), (715, -11970), (845, -11970)] := by
  change add (mul [(1, 1876)] (minor tbl 0x4215410)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x4316310, [(1, 23940)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 80974), (12, 35036), (18, -22578), (20, 61148), (28, -61114), (30, 39982), (42, 65328), (44, -42562), (50, -54114), (52, 17640), (63, -15693), (66, -19724), (68, -31536), (70, -59942), (78, -39708), (98, -27252), (102, -3798), (110, 88542), (117, 15693), (130, 93888), (154, 35116), (170, 150), (175, 75), (182, -23940), (231, -75), (238, 55326), (242, -23334), (245, 15693), (273, 18270), (325, -24015), (338, 11970), (357, -11970), (374, -23940), (385, -11970), (429, 75), (455, -3723), (507, -18270), (663, 11970), (715, 11970), (845, -11970)] := by
  change add (mul [(1, 23940)] (minor tbl 0x4316310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x6216310, [(1, -11970)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 69004), (12, 47006), (18, -22578), (20, 73118), (28, -37174), (30, 39982), (42, 53358), (44, -42562), (50, -54114), (52, 41580), (63, -15693), (66, -19724), (68, -31536), (70, -71912), (78, -63648), (98, -15282), (102, -15768), (110, 76572), (117, 15693), (130, 69948), (154, 11176), (170, 150), (175, 75), (195, 23940), (231, -75), (238, 31386), (242, -23334), (245, 15693), (273, 6300), (325, -24015), (429, 75), (455, -15693), (507, -6300)] := by
  change add (mul [(1, -11970)] (minor tbl 0x6216310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x5216310, [(1, -15693)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 84697), (12, 47006), (18, -38271), (20, 57425), (28, 9905), (30, 55675), (42, -9414), (44, -73948), (50, -54114), (52, 57273), (66, 11662), (68, -62922), (70, -71912), (78, -63648), (98, -15282), (102, 15618), (110, 60879), (130, 54255), (154, 11176), (170, 31536), (175, 75), (195, 39633), (231, -75), (238, 31386), (242, -23334), (245, 15693), (255, -15693), (273, 6300), (325, -24015), (429, 75), (455, -15693), (507, -6300)] := by
  change add (mul [(1, -15693)] (minor tbl 0x5216310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4216310, [(1, 6225)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 90922), (12, 34556), (18, -38271), (20, 51200), (28, -8770), (30, 55675), (42, 3036), (44, -61498), (50, -54114), (52, 51048), (66, 17887), (68, -62922), (70, -71912), (78, -63648), (98, -15282), (102, 15618), (110, 67104), (130, 60480), (154, 23626), (170, 31536), (175, 75), (195, 33408), (231, -6300), (238, 31386), (242, -35784), (245, 15693), (255, -15693), (273, 6300), (325, -24015), (429, 6300), (455, -15693), (507, -6300)] := by
  change add (mul [(1, 6225)] (minor tbl 0x4216310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x4315310, [(1, 23940)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 43042), (12, 82436), (18, -38271), (20, 146960), (28, -8770), (30, 79615), (42, 3036), (44, -13618), (50, -101994), (52, 51048), (66, -29993), (68, -62922), (70, -71912), (78, -63648), (98, -15282), (102, 15618), (110, 91044), (130, -35280), (154, 23626), (170, 31536), (175, 75), (195, 33408), (231, -6300), (238, 31386), (242, -35784), (245, 15693), (255, -15693), (273, 6300), (325, -75), (429, 6300), (455, -15693), (507, -6300)] := by
  change add (mul [(1, 23940)] (minor tbl 0x4315310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x6215310, [(1, 15693)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 27349), (12, 98129), (18, -38271), (20, 146960), (28, -55849), (30, 63922), (42, 3036), (44, -13618), (50, -101994), (52, 35355), (66, -29993), (68, -150), (70, -24833), (78, -47955), (98, 16104), (102, -75), (110, 91044), (130, -35280), (154, 23626), (170, 150), (175, 75), (195, 17715), (231, -6300), (242, -35784), (273, 6300), (325, -75), (429, 6300), (507, -6300)] := by
  change add (mul [(1, 15693)] (minor tbl 0x6215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x5215310, [(1, 6420)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, -4751), (12, 123809), (18, -31851), (20, 159800), (28, -43009), (30, 51082), (42, -9804), (44, -13618), (50, -101994), (52, 35355), (66, -29993), (68, -150), (70, -18413), (78, -47955), (98, 16104), (102, -75), (110, 91044), (130, -35280), (154, 23626), (170, 150), (175, 75), (195, 17715), (231, -6300), (242, -35784), (273, 6300), (325, -75), (429, 6300), (507, -6300)] := by
  change add (mul [(1, 6420)] (minor tbl 0x5215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4215310, [(1, 5513)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, -32316), (12, 134835), (18, -31851), (20, 170826), (28, -31983), (30, 40056), (42, -9804), (44, -2592), (50, -101994), (52, 46381), (66, -24480), (68, -150), (70, -12900), (78, -58981), (98, 16104), (102, -75), (110, 91044), (130, -46306), (154, 12600), (170, 150), (175, 75), (195, 23228), (231, -6300), (242, -35784), (273, 6300), (325, -75), (429, 6300), (507, -6300)] := by
  change add (mul [(1, 5513)] (minor tbl 0x4215310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x4314310, [(1, -14742)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, -2832), (12, 134835), (18, -31851), (20, 111858), (28, -31983), (30, 40056), (42, -9804), (44, -61560), (50, -72510), (52, 46381), (66, -24480), (68, -150), (70, -12900), (78, -58981), (98, 16104), (102, -75), (110, 61560), (130, -46306), (154, 12600), (170, 150), (175, 75), (195, 23228), (231, -6300), (242, -6300), (273, 6300), (325, -75), (429, 6300), (507, -6300)] := by
  change add (mul [(1, -14742)] (minor tbl 0x4314310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x6214310, [(1, 75)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, -2757), (12, 134760), (18, -31851), (20, 111708), (28, -32208), (30, 40056), (42, -9804), (44, -61560), (50, -72435), (52, 46306), (66, -24480), (70, -12600), (78, -58906), (98, 16104), (110, 61560), (130, -46306), (154, 12600), (195, 23153), (231, -6300), (242, -6300), (273, 6300), (429, 6300), (507, -6300)] := by
  change add (mul [(1, 75)] (minor tbl 0x6214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x5214310, [(1, -23153)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 113008), (12, 42148), (18, -55004), (20, 19096), (28, -32208), (30, 132668), (42, -9804), (44, -61560), (50, -95588), (66, -24480), (70, -12600), (78, -12600), (98, 16104), (110, 61560), (154, 12600), (231, -6300), (242, -6300), (273, 6300), (429, 6300), (507, -6300)] := by
  change add (mul [(1, -23153)] (minor tbl 0x5214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x4214310, [(1, 30780)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -40892), (12, 103708), (18, -55004), (20, 142216), (28, -32208), (30, 71108), (42, -9804), (50, -64808), (66, 6300), (70, -12600), (78, -12600), (98, 16104), (154, 12600), (231, -6300), (242, -6300), (273, 6300), (429, 6300), (507, -6300)] := by
  change add (mul [(1, 30780)] (minor tbl 0x4214310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x6216210, [(1, -3150)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, -40892), (12, 110008), (18, -55004), (20, 142216), (28, -32208), (30, 71108), (42, -16104), (50, -64808), (70, -12600), (78, -25200), (98, 22404), (117, 6300)] := by
  change add (mul [(1, -3150)] (minor tbl 0x6216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, 11202)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -63296), (12, 154816), (18, -77408), (20, 142216), (28, 12600), (30, 71108), (42, 6300), (50, -64808), (70, -12600), (78, -25200), (117, 6300)] := by
  change add (mul [(1, 11202)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x4215210, [(1, -6300)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, -50696), (12, 129616), (18, -64808), (20, 129616), (30, 64808), (50, -64808)] := by
  change add (mul [(1, -6300)] (minor tbl 0x4215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -32404)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 14112)] := by
  change add (mul [(1, -32404)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x617191a0c0468000, scale := 14112,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 14112) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes534606

#print axioms Core4Spokes534606.all_checked
#print axioms Core4Spokes534606.no_realization

namespace Core4Spokes534616

private abbrev tbl := table 7 7 0x637191a0c0468000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(8, 2), (12, 3), (18, -2), (20, -4), (30, 4), (50, 2), (66, -4), (75, -1), (99, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x3215210 = [(8, 2), (12, 3), (18, -6), (20, -2), (27, 1), (28, -2), (30, 2), (42, 2), (70, 2), (105, -1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4216210 = [(12, 1), (18, -5), (27, 1), (28, -2), (30, 1), (42, 2), (44, 2), (66, 1), (70, 2), (78, 1), (105, -1), (110, -2), (117, -1), (195, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x6214310 = [(8, -1), (12, 3), (18, -2), (28, -3), (30, -3), (45, 1), (50, 1), (52, -1), (68, 2), (70, 4), (78, 1), (102, 1), (170, -2), (175, -1), (195, -1), (325, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_10 : minor tbl 0x3215310 = [(8, -2), (12, 4), (18, -2), (20, -3), (30, -4), (45, 1), (50, 2), (70, 4), (175, -1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x6215310 = [(8, -1), (12, 1), (28, -3), (30, -1), (52, -1), (68, 4), (70, 3), (78, 1), (98, 2), (102, -1), (170, -2), (195, -1), (238, -2), (245, -1), (255, 1), (455, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x4216310 = [(8, -1), (12, 2), (18, -2), (20, 1), (28, -3), (30, -3), (42, 2), (44, 2), (45, 1), (52, -1), (66, 1), (110, 1), (130, 1), (154, 2), (195, -1), (231, -1), (242, -2), (429, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x5216310 = [(8, -1), (18, 1), (20, 1), (28, -3), (30, -1), (42, 4), (44, 2), (52, -1), (63, -1), (66, -2), (68, 2), (102, -2), (110, 1), (117, 1), (130, 1), (170, -2), (195, -1), (255, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x6215410 = [(12, 2), (18, 1), (20, -1), (28, 1), (42, -2), (68, -2), (70, -1), (98, 1), (102, -1), (130, -1), (170, 2), (182, 1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x6315410 = [(12, 3), (18, -2), (30, 1), (42, 1), (44, -1), (68, -2), (78, 1), (154, -1), (170, -1), (286, -1), (374, 2)] := by decide +kernel
private theorem minor_23 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x4216410 = [(8, 1), (12, -3), (18, -1), (20, -1), (28, -2), (30, 2), (42, 2), (44, 3), (52, 1), (70, -1), (78, -1), (130, -1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5216410 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, 2), (44, 3), (52, 1), (68, -2), (70, -1), (102, -1), (130, -1), (170, 2), (182, 2), (273, -1), (286, -2), (507, 1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x6216410 = [(8, -1), (12, -1), (18, 1), (20, 1), (28, 1), (42, 3), (44, 1), (52, 2), (63, -1), (66, -2), (70, -2), (98, -2), (117, 1), (130, -2), (154, 1), (182, 1), (245, 1), (273, 1), (286, 1), (338, -1), (455, -2), (507, -1), (845, 1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x4316410 = [(8, 1), (12, -2), (20, -1), (28, -2), (30, -1), (44, -1), (52, 1), (66, 2), (68, 3), (70, 2), (130, -1), (154, -1), (286, -1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x5316410 = [(8, 1), (20, -1), (28, -2), (44, -1), (52, 1), (68, 1), (70, 2), (154, -1), (170, -1), (182, 2), (286, -1), (374, 2), (442, -2), (455, -1), (845, 1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x5416410 = [(12, 3), (52, 1), (68, -3), (78, -2), (182, 1), (338, 1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x6416410 = [(8, -2), (12, 2), (18, -2), (28, 2), (42, 2), (52, 2), (78, 2), (98, -2), (182, 2), (338, -2)] := by decide +kernel
private theorem minor_31 : minor tbl 0x5216510 = [(8, 1), (12, -1), (28, -3), (42, 2), (44, 3), (52, 1), (68, -2), (78, -1), (98, -1), (102, -1), (182, -1), (238, 2)] := by decide +kernel
private theorem minor_32 : minor tbl 0x5316510 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, -1), (52, 1), (68, 1), (70, 2), (78, -1), (102, 2), (130, -1), (170, -1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x5416510 = [(12, 3), (52, -1), (68, -3), (182, -1), (338, -1), (442, 2)] := by decide +kernel
private theorem minor_34 : minor tbl 0x5414320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, 2), (130, -4), (154, -1), (286, 2), (325, 1), (429, -1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x6414320 = [(18, 2), (20, 1), (30, -4), (44, -3), (50, -1), (66, 3), (68, 2), (75, 1), (99, -1), (102, -2), (110, 2), (130, 1), (170, 1), (242, -1), (286, -1), (325, -1), (429, 1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x4215320 = [(8, -2), (12, 2), (20, -3), (42, -2), (44, 2), (50, 2), (52, 2), (66, -2), (70, 4), (78, 1), (130, -2), (154, -2), (175, -1), (231, 1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x5215320 = [(8, -2), (12, 4), (18, -2), (28, -3), (42, -4), (63, 1), (70, 4), (98, 2), (245, -1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x5415320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, -4), (117, 1), (130, 2), (154, -1), (182, 2), (455, -1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x4325320 = [(8, -2), (12, 2), (20, 2), (28, 2), (30, 1), (44, 2), (52, -3), (66, -2), (70, -2), (154, 1)] := by decide +kernel

private def tail_40 : List WeightedMinor := []
private theorem value_40 : sumTerms tbl tail_40 = [] := rfl
private def tail_39 : List WeightedMinor := (0x4325320, [(1, -14632)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(8, 29264), (12, -29264), (20, -29264), (28, -29264), (30, -14632), (44, -29264), (52, 43896), (66, 29264), (70, 29264), (154, -14632)] := by
  change add (mul [(1, -14632)] (minor tbl 0x4325320)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x5415320, [(1, 6240)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, 29264), (12, -16784), (18, -12480), (20, -16784), (28, -41744), (30, -8392), (44, -41744), (50, -12480), (52, 43896), (66, 41744), (70, 41744), (78, -24960), (117, 6240), (130, 12480), (154, -20872), (182, 12480), (455, -6240)] := by
  change add (mul [(1, 6240)] (minor tbl 0x5415320)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x5215320, [(1, -6240)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, 41744), (12, -41744), (20, -16784), (28, -23024), (30, -8392), (42, 24960), (44, -41744), (50, -12480), (52, 43896), (63, -6240), (66, 41744), (70, 16784), (78, -24960), (98, -12480), (117, 6240), (130, 12480), (154, -20872), (182, 12480), (245, 6240), (455, -6240)] := by
  change add (mul [(1, -6240)] (minor tbl 0x5215320)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x4215320, [(1, -24234)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, 90212), (12, -90212), (20, 55918), (28, -23024), (30, -8392), (42, 73428), (44, -90212), (50, -60948), (52, -4572), (63, -6240), (66, 90212), (70, -80152), (78, -49194), (98, -12480), (117, 6240), (130, 60948), (154, 27596), (175, 24234), (182, 12480), (231, -24234), (245, 6240), (455, -6240)] := by
  change add (mul [(1, -24234)] (minor tbl 0x4215320)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x6414320, [(1, 24150)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, 90212), (12, -90212), (18, 48300), (20, 80068), (28, -23024), (30, -104992), (42, 73428), (44, -162662), (50, -85098), (52, -4572), (63, -6240), (66, 162662), (68, 48300), (70, -80152), (75, 24150), (78, -49194), (98, -12480), (99, -24150), (102, -48300), (110, 48300), (117, 6240), (130, 85098), (154, 27596), (170, 24150), (175, 24234), (182, 12480), (231, -24234), (242, -24150), (245, 6240), (286, -24150), (325, -24150), (429, 24150), (455, -6240)] := by
  change add (mul [(1, 24150)] (minor tbl 0x6414320)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x5414320, [(1, -84)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 90212), (12, -90380), (18, 48468), (20, 79900), (28, -22856), (30, -105076), (42, 73428), (44, -162494), (50, -84930), (52, -4572), (63, -6240), (66, 162494), (68, 48300), (70, -80320), (75, 24150), (78, -49362), (98, -12480), (99, -24150), (102, -48300), (110, 48300), (117, 6240), (130, 85434), (154, 27680), (170, 24150), (175, 24234), (182, 12480), (231, -24234), (242, -24150), (245, 6240), (286, -24318), (325, -24234), (429, 24234), (455, -6240)] := by
  change add (mul [(1, -84)] (minor tbl 0x5414320)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x5416510, [(1, -108)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 90212), (12, -90704), (18, 48468), (20, 79900), (28, -22856), (30, -105076), (42, 73428), (44, -162494), (50, -84930), (52, -4464), (63, -6240), (66, 162494), (68, 48624), (70, -80320), (75, 24150), (78, -49362), (98, -12480), (99, -24150), (102, -48300), (110, 48300), (117, 6240), (130, 85434), (154, 27680), (170, 24150), (175, 24234), (182, 12588), (231, -24234), (242, -24150), (245, 6240), (286, -24318), (325, -24234), (338, 108), (429, 24234), (442, -216), (455, -6240)] := by
  change add (mul [(1, -108)] (minor tbl 0x5416510)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x5316510, [(1, 24150)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 114362), (12, -114854), (18, 48468), (20, 55750), (28, -71156), (30, -105076), (42, 49278), (44, -162494), (50, -84930), (52, 19686), (63, -6240), (66, 162494), (68, 72774), (70, -32020), (75, 24150), (78, -73512), (98, -12480), (99, -24150), (110, 48300), (117, 6240), (130, 61284), (154, 27680), (175, 24234), (182, 12588), (231, -24234), (242, -24150), (245, 6240), (286, -24318), (325, -24234), (338, 108), (429, 24234), (442, -216), (455, -6240)] := by
  change add (mul [(1, 24150)] (minor tbl 0x5316510)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x5216510, [(1, 6348)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, 120710), (12, -121202), (18, 48468), (20, 55750), (28, -90200), (30, -105076), (42, 61974), (44, -143450), (50, -84930), (52, 26034), (63, -6240), (66, 162494), (68, 60078), (70, -32020), (75, 24150), (78, -79860), (98, -18828), (99, -24150), (102, -6348), (110, 48300), (117, 6240), (130, 61284), (154, 27680), (175, 24234), (182, 6240), (231, -24234), (238, 12696), (242, -24150), (245, 6240), (286, -24318), (325, -24234), (338, 108), (429, 24234), (442, -216), (455, -6240)] := by
  change add (mul [(1, 6348)] (minor tbl 0x5216510)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x6416410, [(1, 7200)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 106310), (12, -106802), (18, 34068), (20, 55750), (28, -75800), (30, -105076), (42, 76374), (44, -143450), (50, -84930), (52, 40434), (63, -6240), (66, 162494), (68, 60078), (70, -32020), (75, 24150), (78, -65460), (98, -33228), (99, -24150), (102, -6348), (110, 48300), (117, 6240), (130, 61284), (154, 27680), (175, 24234), (182, 20640), (231, -24234), (238, 12696), (242, -24150), (245, 6240), (286, -24318), (325, -24234), (338, -14292), (429, 24234), (442, -216), (455, -6240)] := by
  change add (mul [(1, 7200)] (minor tbl 0x6416410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x5416410, [(1, -10392)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 106310), (12, -137978), (18, 34068), (20, 55750), (28, -75800), (30, -105076), (42, 76374), (44, -143450), (50, -84930), (52, 30042), (63, -6240), (66, 162494), (68, 91254), (70, -32020), (75, 24150), (78, -44676), (98, -33228), (99, -24150), (102, -6348), (110, 48300), (117, 6240), (130, 61284), (154, 27680), (175, 24234), (182, 10248), (231, -24234), (238, 12696), (242, -24150), (245, 6240), (286, -24318), (325, -24234), (338, -24684), (429, 24234), (442, -216), (455, -6240)] := by
  change add (mul [(1, -10392)] (minor tbl 0x5416410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x5316410, [(1, -108)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 106202), (12, -137978), (18, 34068), (20, 55858), (28, -75584), (30, -105076), (42, 76374), (44, -143342), (50, -84930), (52, 29934), (63, -6240), (66, 162494), (68, 91146), (70, -32236), (75, 24150), (78, -44676), (98, -33228), (99, -24150), (102, -6348), (110, 48300), (117, 6240), (130, 61284), (154, 27788), (170, 108), (175, 24234), (182, 10032), (231, -24234), (238, 12696), (242, -24150), (245, 6240), (286, -24210), (325, -24234), (338, -24684), (374, -216), (429, 24234), (455, -6132), (845, -108)] := by
  change add (mul [(1, -108)] (minor tbl 0x5316410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x4316410, [(1, -34542)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 71660), (12, -68894), (18, 34068), (20, 90400), (28, -6500), (30, -70534), (42, 76374), (44, -108800), (50, -84930), (52, -4608), (63, -6240), (66, 93410), (68, -12480), (70, -101320), (75, 24150), (78, -44676), (98, -33228), (99, -24150), (102, -6348), (110, 48300), (117, 6240), (130, 95826), (154, 62330), (170, 108), (175, 24234), (182, 10032), (231, -24234), (238, 12696), (242, -24150), (245, 6240), (286, 10332), (325, -24234), (338, -24684), (374, -216), (429, 24234), (455, -6132), (845, -108)] := by
  change add (mul [(1, -34542)] (minor tbl 0x4316410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x6216410, [(1, 108)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 71552), (12, -69002), (18, 34176), (20, 90508), (28, -6392), (30, -70534), (42, 76698), (44, -108692), (50, -84930), (52, -4392), (63, -6348), (66, 93194), (68, -12480), (70, -101536), (75, 24150), (78, -44676), (98, -33444), (99, -24150), (102, -6348), (110, 48300), (117, 6348), (130, 95610), (154, 62438), (170, 108), (175, 24234), (182, 10140), (231, -24234), (238, 12696), (242, -24150), (245, 6348), (273, 108), (286, 10440), (325, -24234), (338, -24792), (374, -216), (429, 24234), (455, -6348), (507, -108)] := by
  change add (mul [(1, 108)] (minor tbl 0x6216410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5216410, [(1, 108)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 71660), (12, -69110), (18, 34176), (20, 90400), (28, -6608), (30, -70534), (42, 76914), (44, -108368), (50, -84930), (52, -4284), (63, -6348), (66, 93194), (68, -12696), (70, -101644), (75, 24150), (78, -44676), (98, -33444), (99, -24150), (102, -6456), (110, 48300), (117, 6348), (130, 95502), (154, 62438), (170, 324), (175, 24234), (182, 10356), (231, -24234), (238, 12696), (242, -24150), (245, 6348), (286, 10224), (325, -24234), (338, -24792), (374, -216), (429, 24234), (455, -6348)] := by
  change add (mul [(1, 108)] (minor tbl 0x5216410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x4216410, [(1, 12714)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 84374), (12, -107252), (18, 21462), (20, 77686), (28, -32036), (30, -45106), (42, 102342), (44, -70226), (50, -84930), (52, 8430), (63, -6348), (66, 93194), (68, -12696), (70, -114358), (75, 24150), (78, -57390), (98, -33444), (99, -24150), (102, -6456), (110, 48300), (117, 6348), (130, 82788), (154, 62438), (170, 324), (175, 24234), (182, 10356), (231, -24234), (238, 12696), (242, -24150), (245, 6348), (286, 10224), (325, -24234), (338, -24792), (374, -216), (429, 24234), (455, -6348)] := by
  change add (mul [(1, 12714)] (minor tbl 0x4216410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x5415410, [(1, -12396)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 84374), (12, -107252), (18, 21462), (20, 77686), (28, -32036), (30, -45106), (42, 102342), (44, -70226), (50, -84930), (52, -65946), (63, -6348), (66, 93194), (68, -12696), (70, -114358), (75, 24150), (78, -57390), (98, -33444), (99, -24150), (102, -6456), (110, 48300), (117, 6348), (130, 82788), (154, 62438), (170, 324), (175, 24234), (182, 10356), (231, -24234), (238, 12696), (242, -24150), (245, 6348), (286, 10224), (325, -24234), (374, -216), (429, 24234), (455, -6348)] := by
  change add (mul [(1, -12396)] (minor tbl 0x5415410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x6315410, [(1, 108)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 84374), (12, -106928), (18, 21246), (20, 77686), (28, -32036), (30, -44998), (42, 102450), (44, -70334), (50, -84930), (52, -65946), (63, -6348), (66, 93194), (68, -12912), (70, -114358), (75, 24150), (78, -57282), (98, -33444), (99, -24150), (102, -6456), (110, 48300), (117, 6348), (130, 82788), (154, 62330), (170, 216), (175, 24234), (182, 10356), (231, -24234), (238, 12696), (242, -24150), (245, 6348), (286, 10116), (325, -24234), (429, 24234), (455, -6348)] := by
  change add (mul [(1, 108)] (minor tbl 0x6315410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x5315410, [(1, 4740)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 84374), (12, -92708), (18, 21246), (20, 77686), (28, -32036), (30, -44998), (42, 102450), (44, -84554), (50, -84930), (52, -56466), (63, -6348), (66, 93194), (68, -12912), (70, -114358), (75, 24150), (78, -66762), (98, -33444), (99, -24150), (102, -6456), (110, 48300), (117, 6348), (130, 87528), (154, 62330), (170, 216), (175, 24234), (182, 10356), (231, -24234), (238, 12696), (242, -24150), (245, 6348), (286, 10116), (325, -24234), (429, 24234), (455, -6348)] := by
  change add (mul [(1, 4740)] (minor tbl 0x5315410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x4315410, [(1, -5058)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 84374), (12, -107882), (18, 21246), (20, 77686), (28, -32036), (30, -44998), (42, 102450), (44, -69380), (50, -84930), (52, -46350), (63, -6348), (66, 93194), (68, -12912), (70, -114358), (75, 24150), (78, -66762), (98, -33444), (99, -24150), (102, -6456), (110, 48300), (117, 6348), (130, 92586), (154, 62330), (170, 216), (175, 24234), (182, 10356), (231, -24234), (238, 12696), (242, -24150), (245, 6348), (325, -24234), (429, 24234), (455, -6348)] := by
  change add (mul [(1, -5058)] (minor tbl 0x4315410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x6215410, [(1, 15456)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 84374), (12, -76970), (18, 36702), (20, 62230), (28, -16580), (30, -44998), (42, 71538), (44, -69380), (50, -84930), (52, -46350), (63, -6348), (66, 93194), (68, -43824), (70, -129814), (75, 24150), (78, -66762), (98, -17988), (99, -24150), (102, -21912), (110, 48300), (117, 6348), (130, 77130), (154, 62330), (170, 31128), (175, 24234), (182, 25812), (231, -24234), (238, 12696), (242, -24150), (245, 6348), (325, -24234), (429, 24234), (455, -6348)] := by
  change add (mul [(1, 15456)] (minor tbl 0x6215410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x5215410, [(1, 12906)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 84374), (12, -76970), (18, 36702), (20, 23512), (28, 22138), (30, -44998), (42, 71538), (44, -69380), (50, -84930), (52, -20538), (63, -6348), (66, 93194), (68, -43824), (70, -129814), (75, 24150), (78, -53856), (98, -17988), (99, -24150), (102, -21912), (110, 48300), (117, 6348), (130, 77130), (154, 62330), (170, 31128), (175, 24234), (231, -24234), (238, 12696), (242, -24150), (245, 6348), (325, -24234), (429, 24234), (455, -6348)] := by
  change add (mul [(1, 12906)] (minor tbl 0x5215410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x4215410, [(1, -7464)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 84374), (12, -76970), (18, 36702), (20, 45904), (28, -254), (30, -44998), (42, 71538), (44, -69380), (50, -84930), (52, -5610), (63, -6348), (66, 93194), (68, -43824), (70, -129814), (75, 24150), (78, -46392), (98, -17988), (99, -24150), (102, -21912), (110, 48300), (117, 6348), (130, 62202), (154, 62330), (170, 31128), (175, 24234), (231, -24234), (238, 12696), (242, -24150), (245, 6348), (325, -24234), (429, 24234), (455, -6348)] := by
  change add (mul [(1, -7464)] (minor tbl 0x4215410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x5216310, [(1, -6348)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 90722), (12, -76970), (18, 30354), (20, 39556), (28, 18790), (30, -38650), (42, 46146), (44, -82076), (50, -84930), (52, 738), (66, 105890), (68, -56520), (70, -129814), (75, 24150), (78, -46392), (98, -17988), (99, -24150), (102, -9216), (110, 41952), (130, 55854), (154, 62330), (170, 43824), (175, 24234), (195, 6348), (231, -24234), (238, 12696), (242, -24150), (245, 6348), (255, -6348), (325, -24234), (429, 24234), (455, -6348)] := by
  change add (mul [(1, -6348)] (minor tbl 0x5216310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x4216310, [(1, -24234)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 114956), (12, -125438), (18, 78822), (20, 15322), (28, 91492), (30, 34052), (42, -2322), (44, -130544), (45, -24234), (50, -84930), (52, 24972), (66, 81656), (68, -56520), (70, -129814), (75, 24150), (78, -46392), (98, -17988), (99, -24150), (102, -9216), (110, 17718), (130, 31620), (154, 13862), (170, 43824), (175, 24234), (195, 30582), (238, 12696), (242, 24318), (245, 6348), (255, -6348), (325, -24234), (455, -6348)] := by
  change add (mul [(1, -24234)] (minor tbl 0x4216310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4315310, [(1, 8670)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 97616), (12, -108098), (18, 78822), (20, 50002), (28, 91492), (30, 42722), (42, -2322), (44, -113204), (45, -24234), (50, -102270), (52, 24972), (66, 64316), (68, -56520), (70, -129814), (75, 24150), (78, -46392), (98, -17988), (99, -24150), (102, -9216), (110, 26388), (130, -3060), (154, 13862), (170, 43824), (175, 24234), (195, 30582), (238, 12696), (242, 24318), (245, 6348), (255, -6348), (325, -15564), (455, -6348)] := by
  change add (mul [(1, 8670)] (minor tbl 0x4315310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x6215310, [(1, 6348)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 91268), (12, -101750), (18, 78822), (20, 50002), (28, 72448), (30, 36374), (42, -2322), (44, -113204), (45, -24234), (50, -102270), (52, 18624), (66, 64316), (68, -31128), (70, -110770), (75, 24150), (78, -40044), (98, -5292), (99, -24150), (102, -15564), (110, 26388), (130, -3060), (154, 13862), (170, 31128), (175, 24234), (195, 24234), (242, 24318), (325, -15564)] := by
  change add (mul [(1, 6348)] (minor tbl 0x6215310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x5215310, [(1, -7377)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 128153), (12, -131258), (18, 71445), (20, 35248), (28, 57694), (30, 51128), (42, 12432), (44, -113204), (45, -24234), (50, -102270), (52, 18624), (66, 64316), (68, -31128), (70, -118147), (75, 24150), (78, -40044), (98, -5292), (99, -24150), (102, -15564), (110, 26388), (130, -3060), (154, 13862), (170, 31128), (175, 24234), (195, 24234), (242, 24318), (325, -15564)] := by
  change add (mul [(1, -7377)] (minor tbl 0x5215310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x4215310, [(1, 6931)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 93498), (12, -117396), (18, 71445), (20, 49110), (28, 71556), (30, 37266), (42, 12432), (44, -99342), (45, -24234), (50, -102270), (52, 32486), (66, 71247), (68, -31128), (70, -111216), (75, 24150), (78, -53906), (98, -5292), (99, -24150), (102, -15564), (110, 26388), (130, -16922), (170, 31128), (175, 24234), (195, 31165), (242, 24318), (325, -15564)] := by
  change add (mul [(1, 6931)] (minor tbl 0x4215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x3215310, [(1, 8670)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 76158), (12, -82716), (18, 54105), (20, 23100), (28, 71556), (30, 2586), (42, 12432), (44, -99342), (45, -15564), (50, -84930), (52, 32486), (66, 71247), (68, -31128), (70, -76536), (75, 24150), (78, -53906), (98, -5292), (99, -24150), (102, -15564), (110, 26388), (130, -16922), (170, 31128), (175, 15564), (195, 31165), (242, 24318), (325, -15564)] := by
  change add (mul [(1, 8670)] (minor tbl 0x3215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4314310, [(1, 12159)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 51840), (12, -82716), (18, 54105), (20, 71736), (28, 71556), (30, 2586), (42, 12432), (44, -50706), (45, -15564), (50, -109248), (52, 32486), (66, 71247), (68, -31128), (70, -76536), (75, 24150), (78, -53906), (98, -5292), (99, -24150), (102, -15564), (110, 50706), (130, -16922), (170, 31128), (175, 15564), (195, 31165), (325, -15564)] := by
  change add (mul [(1, 12159)] (minor tbl 0x4314310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x6214310, [(1, 15564)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 36276), (12, -36024), (18, 22977), (20, 71736), (28, 24864), (30, -44106), (42, 12432), (44, -50706), (50, -93684), (52, 16922), (66, 71247), (70, -14280), (75, 24150), (78, -38342), (98, -5292), (99, -24150), (110, 50706), (130, -16922), (195, 15601)] := by
  change add (mul [(1, 15564)] (minor tbl 0x6214310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x5214310, [(1, -8461)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 78581), (12, -69868), (18, 14516), (20, 37892), (28, 24864), (30, -10262), (42, 12432), (44, -50706), (50, -102145), (66, 71247), (70, -14280), (75, 24150), (78, -21420), (98, -5292), (99, -24150), (110, 50706), (195, 7140)] := by
  change add (mul [(1, -8461)] (minor tbl 0x5214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x4214310, [(1, 32493)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, -83884), (12, -4882), (18, 14516), (20, 167864), (28, 24864), (30, -75248), (42, 12432), (44, 14280), (50, -69652), (66, 103740), (70, -14280), (75, 24150), (78, -21420), (98, -5292), (99, -24150), (110, -14280), (195, 7140)] := by
  change add (mul [(1, 32493)] (minor tbl 0x4214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4216210, [(1, -7140)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -83884), (12, -12022), (18, 50216), (20, 167864), (27, -7140), (28, 39144), (30, -82388), (42, -1848), (50, -69652), (66, 96600), (70, -28560), (75, 24150), (78, -28560), (98, -5292), (99, -24150), (105, 7140), (117, 7140)] := by
  change add (mul [(1, -7140)] (minor tbl 0x4216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x5215210, [(1, -2646)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -78592), (12, -22606), (18, 55508), (20, 167864), (27, -7140), (28, 28560), (30, -82388), (42, -7140), (50, -69652), (66, 96600), (70, -28560), (75, 24150), (78, -28560), (99, -24150), (105, 7140), (117, 7140)] := by
  change add (mul [(1, -2646)] (minor tbl 0x5215210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x4215210, [(1, -7140)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, -64312), (12, -51166), (18, 69788), (20, 153584), (27, -7140), (28, 14280), (30, -89528), (42, -14280), (50, -69652), (66, 96600), (70, -14280), (75, 24150), (99, -24150), (105, 7140)] := by
  change add (mul [(1, -7140)] (minor tbl 0x4215210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x3215210, [(1, 7140)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -50032), (12, -29746), (18, 26948), (20, 139304), (30, -75248), (50, -69652), (66, 96600), (75, 24150), (99, -24150)] := by
  change add (mul [(1, 7140)] (minor tbl 0x3215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, 24150)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, -1732), (12, 42704), (18, -21352), (20, 42704), (30, 21352), (50, -21352)] := by
  change add (mul [(1, 24150)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -10676)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 19620)] := by
  change add (mul [(1, -10676)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x637191a0c0468000, scale := 19620,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 19620) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes534616

#print axioms Core4Spokes534616.all_checked
#print axioms Core4Spokes534616.no_realization

namespace Core4Spokes534626

private abbrev tbl := table 7 7 0x657191a0c0468000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_2 : minor tbl 0x3216210 = [(12, 1), (18, -1), (28, 2), (30, 1), (42, 1), (44, -2), (66, 2), (70, -2), (78, 1), (102, -4), (110, 2), (117, -1), (153, 1), (165, -1), (195, 1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x5216210 = [(12, 1), (18, -1), (28, -2), (42, 3), (44, 2), (66, 1), (78, 1), (98, 2), (102, -4), (117, -1), (147, -1), (153, 1), (154, -2), (273, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x3214310 = [(8, -2), (12, 2), (20, -3), (30, -2), (44, 2), (50, 6), (66, -2), (110, -2), (125, -1), (165, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x6214310 = [(8, -1), (12, 1), (20, 2), (28, -3), (30, -3), (50, -1), (52, -1), (68, 2), (70, 4), (75, 1), (78, 1), (102, 1), (170, -2), (175, -1), (195, -1), (325, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_9 : minor tbl 0x3215310 = [(8, -2), (12, 4), (18, -2), (20, -3), (30, -4), (45, 1), (50, 2), (70, 4), (175, -1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x6215310 = [(8, -1), (12, 1), (28, -3), (30, -1), (52, -1), (68, 4), (70, 3), (78, 1), (98, 2), (102, -1), (170, -2), (195, -1), (238, -2), (245, -1), (255, 1), (455, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4216310 = [(8, -1), (20, 3), (28, -3), (30, -3), (42, 2), (44, 2), (50, -2), (52, -1), (66, 1), (75, 1), (110, 1), (130, 1), (154, 2), (195, -1), (231, -1), (242, -2), (429, 1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x5216310 = [(8, -1), (18, 1), (20, 1), (28, -3), (30, -1), (42, 4), (44, 2), (52, -1), (63, -1), (66, -2), (68, 2), (102, -2), (110, 1), (117, 1), (130, 1), (170, -2), (195, -1), (255, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x6216310 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, 1), (52, -2), (70, 1), (78, 2), (98, -1), (102, 1), (110, 1), (130, 2), (154, 2), (182, -2), (195, -2), (238, 2), (273, 1), (338, 1), (357, -1), (374, -2), (385, -1), (455, 1), (507, -1), (663, 1), (715, 1), (845, -1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x4316310 = [(20, 1), (28, -2), (50, -5), (68, 2), (70, 2), (110, 1), (125, 1), (130, 1), (154, 2), (170, 1), (325, -1), (374, -2), (385, -1), (715, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x6316310 = [(20, -2), (70, 2), (98, -2), (130, 4), (170, 2), (238, 4), (325, -2), (455, 2), (578, -2), (595, -2), (845, -2), (1105, 2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x6215410 = [(20, 1), (28, 1), (30, 1), (68, -2), (70, -3), (98, 1), (102, -1), (130, -1), (170, 2), (182, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_23 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x6315410 = [(12, 1), (20, 2), (30, -2), (42, 1), (44, -1), (50, 1), (68, -2), (78, 1), (154, -1), (170, -1), (286, -1), (374, 2)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_26 : minor tbl 0x4216410 = [(8, 1), (12, -1), (20, -3), (28, -2), (30, -1), (42, 2), (44, 3), (50, 2), (52, 1), (70, -1), (78, -1), (130, -1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x5216410 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, 2), (44, 3), (52, 1), (68, -2), (70, -1), (102, -1), (130, -1), (170, 2), (182, 2), (273, -1), (286, -2), (507, 1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x4316410 = [(8, 1), (20, -3), (28, -2), (44, -1), (50, -1), (52, 1), (68, 3), (70, 2), (110, 2), (130, -1), (154, -1), (286, -1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x5316410 = [(8, 1), (20, -1), (28, -2), (44, -1), (52, 1), (68, 1), (70, 2), (154, -1), (170, -1), (182, 2), (286, -1), (374, 2), (442, -2), (455, -1), (845, 1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5416410 = [(20, 3), (52, 1), (68, -3), (130, -2), (182, 1), (338, 1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x6416410 = [(8, -2), (20, 2), (28, 2), (50, -2), (52, 2), (70, 2), (98, -2), (130, 2), (182, 2), (338, -2)] := by decide +kernel
private theorem minor_32 : minor tbl 0x5216510 = [(8, 1), (12, -1), (28, -3), (42, 2), (44, 3), (52, 1), (68, -2), (78, -1), (98, -1), (102, -1), (182, -1), (238, 2)] := by decide +kernel
private theorem minor_33 : minor tbl 0x5316510 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, -1), (52, 1), (68, 1), (70, 2), (78, -1), (102, 2), (130, -1), (170, -1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x6316510 = [(8, -1), (12, 1), (20, -1), (28, 1), (42, -2), (52, 2), (68, 1), (70, 1), (78, -2), (98, -2), (147, 1), (170, 1), (182, 1), (238, 3), (273, -2), (338, -1), (442, 1), (455, 1), (507, 1), (578, -2), (595, -1), (845, -1), (1105, 1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x5416510 = [(20, 3), (52, -1), (68, -3), (182, -1), (338, -1), (442, 2)] := by decide +kernel
private theorem minor_36 : minor tbl 0x6516510 = [(8, -2), (28, 2), (52, 2), (68, 2), (98, -2), (182, 2), (238, 2), (338, -2), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_37 : minor tbl 0x4314320 = [(8, 2), (20, -4), (44, 3), (50, 2), (66, -4), (110, 4), (242, -2), (275, -1), (363, 1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x5414320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, 2), (130, -4), (154, -1), (286, 2), (325, 1), (429, -1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x6414320 = [(20, 1), (30, 2), (44, -3), (50, -5), (66, 1), (68, 2), (102, -2), (110, 4), (125, 1), (130, 1), (165, -1), (170, 1), (242, -1), (286, -1), (325, -1), (429, 1)] := by decide +kernel
private theorem minor_40 : minor tbl 0x6514320 = [(12, -1), (18, 1), (28, 1), (30, 4), (44, -2), (45, -1), (50, -2), (66, -1), (68, 2), (70, -3), (78, -2), (102, -2), (110, 2), (117, 1), (130, 1), (175, 1), (182, 1), (238, 1), (286, 2), (442, -2), (455, -1), (507, -1), (663, 1), (715, -1), (845, 1)] := by decide +kernel
private theorem minor_41 : minor tbl 0x4215320 = [(8, -2), (12, 2), (20, -3), (42, -2), (44, 2), (50, 2), (52, 2), (66, -2), (70, 4), (78, 1), (130, -2), (154, -2), (175, -1), (231, 1)] := by decide +kernel
private theorem minor_42 : minor tbl 0x5215320 = [(8, -2), (12, 4), (18, -2), (28, -3), (42, -4), (63, 1), (70, 4), (98, 2), (245, -1)] := by decide +kernel
private theorem minor_43 : minor tbl 0x6215320 = [(8, -1), (12, 1), (42, -1), (44, -3), (52, -1), (68, 4), (70, 1), (78, 1), (102, -1), (110, 2), (154, 2), (170, -2), (238, -2), (273, -1), (357, 1), (385, -1), (455, 1)] := by decide +kernel
private theorem minor_44 : minor tbl 0x5415320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, -4), (117, 1), (130, 2), (154, -1), (182, 2), (455, -1)] := by decide +kernel
private theorem minor_45 : minor tbl 0x4325320 = [(8, -2), (12, 2), (20, 2), (28, 2), (30, 1), (44, 2), (52, -3), (66, -2), (70, -2), (154, 1)] := by decide +kernel
private theorem minor_46 : minor tbl 0x3216320 = [(8, -1), (12, 1), (20, 1), (28, -3), (44, 2), (52, -1), (66, -2), (68, 2), (78, 1), (102, 1), (110, 1), (130, 1), (170, -2)] := by decide +kernel
private theorem minor_47 : minor tbl 0x4216320 = [(12, 1), (20, 1), (28, -2), (30, 1), (50, -1), (66, -3), (70, -1), (78, 1), (110, 4), (130, -1), (154, 2), (242, -2), (275, -1), (325, 1), (363, 1), (429, -1)] := by decide +kernel

private def tail_48 : List WeightedMinor := []
private theorem value_48 : sumTerms tbl tail_48 = [] := rfl
private def tail_47 : List WeightedMinor := (0x4216320, [(1, -4208)]) :: tail_48
private theorem value_47 : sumTerms tbl tail_47 = [(12, -4208), (20, -4208), (28, 8416), (30, -4208), (50, 4208), (66, 12624), (70, 4208), (78, -4208), (110, -16832), (130, 4208), (154, -8416), (242, 8416), (275, 4208), (325, -4208), (363, -4208), (429, 4208)] := by
  change add (mul [(1, -4208)] (minor tbl 0x4216320)) (sumTerms tbl tail_48) = _
  rw [minor_47, value_48] <;> decide +kernel
private def tail_46 : List WeightedMinor := (0x3216320, [(1, 138)]) :: tail_47
private theorem value_46 : sumTerms tbl tail_46 = [(8, -138), (12, -4070), (20, -4070), (28, 8002), (30, -4208), (44, 276), (50, 4208), (52, -138), (66, 12348), (68, 276), (70, 4208), (78, -4070), (102, 138), (110, -16694), (130, 4346), (154, -8416), (170, -276), (242, 8416), (275, 4208), (325, -4208), (363, -4208), (429, 4208)] := by
  change add (mul [(1, 138)] (minor tbl 0x3216320)) (sumTerms tbl tail_47) = _
  rw [minor_46, value_47] <;> decide +kernel
private def tail_45 : List WeightedMinor := (0x4325320, [(1, -4504)]) :: tail_46
private theorem value_45 : sumTerms tbl tail_45 = [(8, 8870), (12, -13078), (20, -13078), (28, -1006), (30, -8712), (44, -8732), (50, 4208), (52, 13374), (66, 21356), (68, 276), (70, 13216), (78, -4070), (102, 138), (110, -16694), (130, 4346), (154, -12920), (170, -276), (242, 8416), (275, 4208), (325, -4208), (363, -4208), (429, 4208)] := by
  change add (mul [(1, -4504)] (minor tbl 0x4325320)) (sumTerms tbl tail_46) = _
  rw [minor_45, value_46] <;> decide +kernel
private def tail_44 : List WeightedMinor := (0x5415320, [(1, 3325)]) :: tail_45
private theorem value_44 : sumTerms tbl tail_44 = [(8, 8870), (12, -6428), (18, -6650), (20, -6428), (28, -7656), (30, -5387), (44, -15382), (50, -2442), (52, 13374), (66, 28006), (68, 276), (70, 19866), (78, -17370), (102, 138), (110, -16694), (117, 3325), (130, 10996), (154, -16245), (170, -276), (182, 6650), (242, 8416), (275, 4208), (325, -4208), (363, -4208), (429, 4208), (455, -3325)] := by
  change add (mul [(1, 3325)] (minor tbl 0x5415320)) (sumTerms tbl tail_45) = _
  rw [minor_44, value_45] <;> decide +kernel
private def tail_43 : List WeightedMinor := (0x6215320, [(1, -2550)]) :: tail_44
private theorem value_43 : sumTerms tbl tail_43 = [(8, 11420), (12, -8978), (18, -6650), (20, -6428), (28, -7656), (30, -5387), (42, 2550), (44, -7732), (50, -2442), (52, 15924), (66, 28006), (68, -9924), (70, 17316), (78, -19920), (102, 2688), (110, -21794), (117, 3325), (130, 10996), (154, -21345), (170, 4824), (182, 6650), (238, 5100), (242, 8416), (273, 2550), (275, 4208), (325, -4208), (357, -2550), (363, -4208), (385, 2550), (429, 4208), (455, -5875)] := by
  change add (mul [(1, -2550)] (minor tbl 0x6215320)) (sumTerms tbl tail_44) = _
  rw [minor_43, value_44] <;> decide +kernel
private def tail_42 : List WeightedMinor := (0x5215320, [(1, -5875)]) :: tail_43
private theorem value_42 : sumTerms tbl tail_42 = [(8, 23170), (12, -32478), (18, 5100), (20, -6428), (28, 9969), (30, -5387), (42, 26050), (44, -7732), (50, -2442), (52, 15924), (63, -5875), (66, 28006), (68, -9924), (70, -6184), (78, -19920), (98, -11750), (102, 2688), (110, -21794), (117, 3325), (130, 10996), (154, -21345), (170, 4824), (182, 6650), (238, 5100), (242, 8416), (245, 5875), (273, 2550), (275, 4208), (325, -4208), (357, -2550), (363, -4208), (385, 2550), (429, 4208), (455, -5875)] := by
  change add (mul [(1, -5875)] (minor tbl 0x5215320)) (sumTerms tbl tail_43) = _
  rw [minor_42, value_43] <;> decide +kernel
private def tail_41 : List WeightedMinor := (0x4215320, [(1, -5017)]) :: tail_42
private theorem value_41 : sumTerms tbl tail_41 = [(8, 33204), (12, -42512), (18, 5100), (20, 8623), (28, 9969), (30, -5387), (42, 36084), (44, -17766), (50, -12476), (52, 5890), (63, -5875), (66, 38040), (68, -9924), (70, -26252), (78, -24937), (98, -11750), (102, 2688), (110, -21794), (117, 3325), (130, 21030), (154, -11311), (170, 4824), (175, 5017), (182, 6650), (231, -5017), (238, 5100), (242, 8416), (245, 5875), (273, 2550), (275, 4208), (325, -4208), (357, -2550), (363, -4208), (385, 2550), (429, 4208), (455, -5875)] := by
  change add (mul [(1, -5017)] (minor tbl 0x4215320)) (sumTerms tbl tail_42) = _
  rw [minor_41, value_42] <;> decide +kernel
private def tail_40 : List WeightedMinor := (0x6514320, [(1, 2550)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(8, 33204), (12, -45062), (18, 7650), (20, 8623), (28, 12519), (30, 4813), (42, 36084), (44, -22866), (45, -2550), (50, -17576), (52, 5890), (63, -5875), (66, 35490), (68, -4824), (70, -33902), (78, -30037), (98, -11750), (102, -2412), (110, -16694), (117, 5875), (130, 23580), (154, -11311), (170, 4824), (175, 7567), (182, 9200), (231, -5017), (238, 7650), (242, 8416), (245, 5875), (273, 2550), (275, 4208), (286, 5100), (325, -4208), (357, -2550), (363, -4208), (385, 2550), (429, 4208), (442, -5100), (455, -8425), (507, -2550), (663, 2550), (715, -2550), (845, 2550)] := by
  change add (mul [(1, 2550)] (minor tbl 0x6514320)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x6414320, [(1, 3750)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(8, 33204), (12, -45062), (18, 7650), (20, 12373), (28, 12519), (30, 12313), (42, 36084), (44, -34116), (45, -2550), (50, -36326), (52, 5890), (63, -5875), (66, 39240), (68, 2676), (70, -33902), (78, -30037), (98, -11750), (102, -9912), (110, -1694), (117, 5875), (125, 3750), (130, 27330), (154, -11311), (165, -3750), (170, 8574), (175, 7567), (182, 9200), (231, -5017), (238, 7650), (242, 4666), (245, 5875), (273, 2550), (275, 4208), (286, 1350), (325, -7958), (357, -2550), (363, -4208), (385, 2550), (429, 7958), (442, -5100), (455, -8425), (507, -2550), (663, 2550), (715, -2550), (845, 2550)] := by
  change add (mul [(1, 3750)] (minor tbl 0x6414320)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x5414320, [(1, 2941)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, 33204), (12, -39180), (18, 1768), (20, 18255), (28, 6637), (30, 15254), (42, 36084), (44, -39998), (45, -2550), (50, -42208), (52, 5890), (63, -5875), (66, 45122), (68, 2676), (70, -28020), (78, -24155), (98, -11750), (102, -9912), (110, -1694), (117, 5875), (125, 3750), (130, 15566), (154, -14252), (165, -3750), (170, 8574), (175, 7567), (182, 9200), (231, -5017), (238, 7650), (242, 4666), (245, 5875), (273, 2550), (275, 4208), (286, 7232), (325, -5017), (357, -2550), (363, -4208), (385, 2550), (429, 5017), (442, -5100), (455, -8425), (507, -2550), (663, 2550), (715, -2550), (845, 2550)] := by
  change add (mul [(1, 2941)] (minor tbl 0x5414320)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x4314320, [(1, 4208)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, 41620), (12, -39180), (18, 1768), (20, 1423), (28, 6637), (30, 15254), (42, 36084), (44, -27374), (45, -2550), (50, -33792), (52, 5890), (63, -5875), (66, 28290), (68, 2676), (70, -28020), (78, -24155), (98, -11750), (102, -9912), (110, 15138), (117, 5875), (125, 3750), (130, 15566), (154, -14252), (165, -3750), (170, 8574), (175, 7567), (182, 9200), (231, -5017), (238, 7650), (242, -3750), (245, 5875), (273, 2550), (286, 7232), (325, -5017), (357, -2550), (385, 2550), (429, 5017), (442, -5100), (455, -8425), (507, -2550), (663, 2550), (715, -2550), (845, 2550)] := by
  change add (mul [(1, 4208)] (minor tbl 0x4314320)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x6516510, [(1, 2550)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, 36520), (12, -39180), (18, 1768), (20, 1423), (28, 11737), (30, 15254), (42, 36084), (44, -27374), (45, -2550), (50, -33792), (52, 10990), (63, -5875), (66, 28290), (68, 7776), (70, -28020), (78, -24155), (98, -16850), (102, -9912), (110, 15138), (117, 5875), (125, 3750), (130, 15566), (154, -14252), (165, -3750), (170, 8574), (175, 7567), (182, 14300), (231, -5017), (238, 12750), (242, -3750), (245, 5875), (273, 2550), (286, 7232), (325, -5017), (338, -5100), (357, -2550), (385, 2550), (429, 5017), (455, -8425), (507, -2550), (578, -5100), (663, 2550), (715, -2550), (845, 2550)] := by
  change add (mul [(1, 2550)] (minor tbl 0x6516510)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x5416510, [(1, -2550)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, 36520), (12, -39180), (18, 1768), (20, -6227), (28, 11737), (30, 15254), (42, 36084), (44, -27374), (45, -2550), (50, -33792), (52, 13540), (63, -5875), (66, 28290), (68, 15426), (70, -28020), (78, -24155), (98, -16850), (102, -9912), (110, 15138), (117, 5875), (125, 3750), (130, 15566), (154, -14252), (165, -3750), (170, 8574), (175, 7567), (182, 16850), (231, -5017), (238, 12750), (242, -3750), (245, 5875), (273, 2550), (286, 7232), (325, -5017), (338, -2550), (357, -2550), (385, 2550), (429, 5017), (442, -5100), (455, -8425), (507, -2550), (578, -5100), (663, 2550), (715, -2550), (845, 2550)] := by
  change add (mul [(1, -2550)] (minor tbl 0x5416510)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x6316510, [(1, -5100)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 41620), (12, -44280), (18, 1768), (20, -1127), (28, 6637), (30, 15254), (42, 46284), (44, -27374), (45, -2550), (50, -33792), (52, 3340), (63, -5875), (66, 28290), (68, 10326), (70, -33120), (78, -13955), (98, -6650), (102, -9912), (110, 15138), (117, 5875), (125, 3750), (130, 15566), (147, -5100), (154, -14252), (165, -3750), (170, 3474), (175, 7567), (182, 11750), (231, -5017), (238, -2550), (242, -3750), (245, 5875), (273, 12750), (286, 7232), (325, -5017), (338, 2550), (357, -2550), (385, 2550), (429, 5017), (442, -10200), (455, -13525), (507, -7650), (578, 5100), (595, 5100), (663, 2550), (715, -2550), (845, 7650), (1105, -5100)] := by
  change add (mul [(1, -5100)] (minor tbl 0x6316510)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x5316510, [(1, 3750)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 45370), (12, -48030), (18, 1768), (20, -4877), (28, -863), (30, 15254), (42, 42534), (44, -27374), (45, -2550), (50, -33792), (52, 7090), (63, -5875), (66, 28290), (68, 14076), (70, -25620), (78, -17705), (98, -6650), (102, -2412), (110, 15138), (117, 5875), (125, 3750), (130, 11816), (147, -5100), (154, -14252), (165, -3750), (170, -276), (175, 7567), (182, 11750), (231, -5017), (238, -2550), (242, -3750), (245, 5875), (273, 12750), (286, 7232), (325, -5017), (338, 2550), (357, -2550), (385, 2550), (429, 5017), (442, -10200), (455, -13525), (507, -7650), (578, 5100), (595, 5100), (663, 2550), (715, -2550), (845, 7650), (1105, -5100)] := by
  change add (mul [(1, 3750)] (minor tbl 0x5316510)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x5216510, [(1, 4600)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 49970), (12, -52630), (18, 1768), (20, -4877), (28, -14663), (30, 15254), (42, 51734), (44, -13574), (45, -2550), (50, -33792), (52, 11690), (63, -5875), (66, 28290), (68, 4876), (70, -25620), (78, -22305), (98, -11250), (102, -7012), (110, 15138), (117, 5875), (125, 3750), (130, 11816), (147, -5100), (154, -14252), (165, -3750), (170, -276), (175, 7567), (182, 7150), (231, -5017), (238, 6650), (242, -3750), (245, 5875), (273, 12750), (286, 7232), (325, -5017), (338, 2550), (357, -2550), (385, 2550), (429, 5017), (442, -10200), (455, -13525), (507, -7650), (578, 5100), (595, 5100), (663, 2550), (715, -2550), (845, 7650), (1105, -5100)] := by
  change add (mul [(1, 4600)] (minor tbl 0x5216510)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x6416410, [(1, -6270)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, 62510), (12, -52630), (18, 1768), (20, -17417), (28, -27203), (30, 15254), (42, 51734), (44, -13574), (45, -2550), (50, -21252), (52, -850), (63, -5875), (66, 28290), (68, 4876), (70, -38160), (78, -22305), (98, 1290), (102, -7012), (110, 15138), (117, 5875), (125, 3750), (130, -724), (147, -5100), (154, -14252), (165, -3750), (170, -276), (175, 7567), (182, -5390), (231, -5017), (238, 6650), (242, -3750), (245, 5875), (273, 12750), (286, 7232), (325, -5017), (338, 15090), (357, -2550), (385, 2550), (429, 5017), (442, -10200), (455, -13525), (507, -7650), (578, 5100), (595, 5100), (663, 2550), (715, -2550), (845, 7650), (1105, -5100)] := by
  change add (mul [(1, -6270)] (minor tbl 0x6416410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5416410, [(1, -3690)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 62510), (12, -52630), (18, 1768), (20, -28487), (28, -27203), (30, 15254), (42, 51734), (44, -13574), (45, -2550), (50, -21252), (52, -4540), (63, -5875), (66, 28290), (68, 15946), (70, -38160), (78, -22305), (98, 1290), (102, -7012), (110, 15138), (117, 5875), (125, 3750), (130, 6656), (147, -5100), (154, -14252), (165, -3750), (170, -276), (175, 7567), (182, -9080), (231, -5017), (238, 6650), (242, -3750), (245, 5875), (273, 12750), (286, 7232), (325, -5017), (338, 11400), (357, -2550), (385, 2550), (429, 5017), (442, -10200), (455, -13525), (507, -7650), (578, 5100), (595, 5100), (663, 2550), (715, -2550), (845, 7650), (1105, -5100)] := by
  change add (mul [(1, -3690)] (minor tbl 0x5416410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x5316410, [(1, -5100)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 57410), (12, -52630), (18, 1768), (20, -23387), (28, -17003), (30, 15254), (42, 51734), (44, -8474), (45, -2550), (50, -21252), (52, -9640), (63, -5875), (66, 28290), (68, 10846), (70, -48360), (78, -22305), (98, 1290), (102, -7012), (110, 15138), (117, 5875), (125, 3750), (130, 6656), (147, -5100), (154, -9152), (165, -3750), (170, 4824), (175, 7567), (182, -19280), (231, -5017), (238, 6650), (242, -3750), (245, 5875), (273, 12750), (286, 12332), (325, -5017), (338, 11400), (357, -2550), (374, -10200), (385, 2550), (429, 5017), (455, -8425), (507, -7650), (578, 5100), (595, 5100), (663, 2550), (715, -2550), (845, 2550), (1105, -5100)] := by
  change add (mul [(1, -5100)] (minor tbl 0x5316410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x4316410, [(1, -8290)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 49120), (12, -52630), (18, 1768), (20, 1483), (28, -423), (30, 15254), (42, 51734), (44, -184), (45, -2550), (50, -12962), (52, -17930), (63, -5875), (66, 28290), (68, -14024), (70, -64940), (78, -22305), (98, 1290), (102, -7012), (110, -1442), (117, 5875), (125, 3750), (130, 14946), (147, -5100), (154, -862), (165, -3750), (170, 4824), (175, 7567), (182, -19280), (231, -5017), (238, 6650), (242, -3750), (245, 5875), (273, 12750), (286, 20622), (325, -5017), (338, 11400), (357, -2550), (374, -10200), (385, 2550), (429, 5017), (455, -8425), (507, -7650), (578, 5100), (595, 5100), (663, 2550), (715, -2550), (845, 2550), (1105, -5100)] := by
  change add (mul [(1, -8290)] (minor tbl 0x4316410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x5216410, [(1, 5100)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 54220), (12, -57730), (18, 1768), (20, -3617), (28, -10623), (30, 15254), (42, 61934), (44, 15116), (45, -2550), (50, -12962), (52, -12830), (63, -5875), (66, 28290), (68, -24224), (70, -70040), (78, -22305), (98, 1290), (102, -12112), (110, -1442), (117, 5875), (125, 3750), (130, 9846), (147, -5100), (154, -862), (165, -3750), (170, 15024), (175, 7567), (182, -9080), (231, -5017), (238, 6650), (242, -3750), (245, 5875), (273, 7650), (286, 10422), (325, -5017), (338, 11400), (357, -2550), (374, -10200), (385, 2550), (429, 5017), (455, -8425), (507, -2550), (578, 5100), (595, 5100), (663, 2550), (715, -2550), (845, 2550), (1105, -5100)] := by
  change add (mul [(1, 5100)] (minor tbl 0x5216410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x4216410, [(1, -1138)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 53082), (12, -56592), (18, 1768), (20, -203), (28, -8347), (30, 16392), (42, 59658), (44, 11702), (45, -2550), (50, -15238), (52, -13968), (63, -5875), (66, 28290), (68, -24224), (70, -68902), (78, -21167), (98, 1290), (102, -12112), (110, -1442), (117, 5875), (125, 3750), (130, 10984), (147, -5100), (154, -862), (165, -3750), (170, 15024), (175, 7567), (182, -9080), (231, -5017), (238, 6650), (242, -3750), (245, 5875), (273, 7650), (286, 10422), (325, -5017), (338, 11400), (357, -2550), (374, -10200), (385, 2550), (429, 5017), (455, -8425), (507, -2550), (578, 5100), (595, 5100), (663, 2550), (715, -2550), (845, 2550), (1105, -5100)] := by
  change add (mul [(1, -1138)] (minor tbl 0x4216410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5415410, [(1, 4425)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 53082), (12, -56592), (18, 1768), (20, -203), (28, -8347), (30, 16392), (42, 59658), (44, 11702), (45, -2550), (50, -15238), (52, 12582), (63, -5875), (66, 28290), (68, -24224), (70, -68902), (78, -21167), (98, 1290), (102, -12112), (110, -1442), (117, 5875), (125, 3750), (130, 10984), (147, -5100), (154, -862), (165, -3750), (170, 15024), (175, 7567), (182, -9080), (231, -5017), (238, 6650), (242, -3750), (245, 5875), (273, 7650), (286, 10422), (325, -5017), (338, 2550), (357, -2550), (374, -10200), (385, 2550), (429, 5017), (455, -8425), (507, -2550), (578, 5100), (595, 5100), (663, 2550), (715, -2550), (845, 2550), (1105, -5100)] := by
  change add (mul [(1, 4425)] (minor tbl 0x5415410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x6315410, [(1, 7650)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 53082), (12, -48942), (18, 1768), (20, 15097), (28, -8347), (30, 1092), (42, 67308), (44, 4052), (45, -2550), (50, -7588), (52, 12582), (63, -5875), (66, 28290), (68, -39524), (70, -68902), (78, -13517), (98, 1290), (102, -12112), (110, -1442), (117, 5875), (125, 3750), (130, 10984), (147, -5100), (154, -8512), (165, -3750), (170, 7374), (175, 7567), (182, -9080), (231, -5017), (238, 6650), (242, -3750), (245, 5875), (273, 7650), (286, 2772), (325, -5017), (338, 2550), (357, -2550), (374, 5100), (385, 2550), (429, 5017), (455, -8425), (507, -2550), (578, 5100), (595, 5100), (663, 2550), (715, -2550), (845, 2550), (1105, -5100)] := by
  change add (mul [(1, 7650)] (minor tbl 0x6315410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x5315410, [(1, 4216)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 53082), (12, -36294), (18, 1768), (20, 15097), (28, -8347), (30, 1092), (42, 67308), (44, -8596), (45, -2550), (50, -7588), (52, 21014), (63, -5875), (66, 28290), (68, -39524), (70, -68902), (78, -21949), (98, 1290), (102, -12112), (110, -1442), (117, 5875), (125, 3750), (130, 15200), (147, -5100), (154, -8512), (165, -3750), (170, 7374), (175, 7567), (182, -9080), (231, -5017), (238, 6650), (242, -3750), (245, 5875), (273, 7650), (286, 2772), (325, -5017), (338, 2550), (357, -2550), (374, 5100), (385, 2550), (429, 5017), (455, -8425), (507, -2550), (578, 5100), (595, 5100), (663, 2550), (715, -2550), (845, 2550), (1105, -5100)] := by
  change add (mul [(1, 4216)] (minor tbl 0x5315410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x4315410, [(1, -1386)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 53082), (12, -40452), (18, 1768), (20, 15097), (28, -8347), (30, 1092), (42, 67308), (44, -4438), (45, -2550), (50, -7588), (52, 23786), (63, -5875), (66, 28290), (68, -39524), (70, -68902), (78, -21949), (98, 1290), (102, -12112), (110, -1442), (117, 5875), (125, 3750), (130, 16586), (147, -5100), (154, -8512), (165, -3750), (170, 7374), (175, 7567), (182, -9080), (231, -5017), (238, 6650), (242, -3750), (245, 5875), (273, 7650), (325, -5017), (338, 2550), (357, -2550), (374, 5100), (385, 2550), (429, 5017), (455, -8425), (507, -2550), (578, 5100), (595, 5100), (663, 2550), (715, -2550), (845, 2550), (1105, -5100)] := by
  change add (mul [(1, -1386)] (minor tbl 0x4315410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x6215410, [(1, -3770)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 53082), (12, -40452), (18, 1768), (20, 11327), (28, -12117), (30, -2678), (42, 67308), (44, -4438), (45, -2550), (50, -7588), (52, 23786), (63, -5875), (66, 28290), (68, -31984), (70, -57592), (78, -21949), (98, -2480), (102, -8342), (110, -1442), (117, 5875), (125, 3750), (130, 20356), (147, -5100), (154, -8512), (165, -3750), (170, -166), (175, 7567), (182, -12850), (231, -5017), (238, 6650), (242, -3750), (245, 5875), (273, 7650), (325, -5017), (338, 2550), (357, -2550), (374, 5100), (385, 2550), (429, 5017), (455, -8425), (507, -2550), (578, 5100), (595, 5100), (663, 2550), (715, -2550), (845, 2550), (1105, -5100)] := by
  change add (mul [(1, -3770)] (minor tbl 0x6215410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x5215410, [(1, -3875)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 53082), (12, -40452), (18, 1768), (20, 22952), (28, -23742), (30, -2678), (42, 67308), (44, -4438), (45, -2550), (50, -7588), (52, 16036), (63, -5875), (66, 28290), (68, -31984), (70, -57592), (78, -25824), (98, -2480), (102, -8342), (110, -1442), (117, 5875), (125, 3750), (130, 20356), (147, -5100), (154, -8512), (165, -3750), (170, -166), (175, 7567), (182, -5100), (231, -5017), (238, 6650), (242, -3750), (245, 5875), (273, 7650), (325, -5017), (338, 2550), (357, -2550), (374, 5100), (385, 2550), (429, 5017), (455, -8425), (507, -2550), (578, 5100), (595, 5100), (663, 2550), (715, -2550), (845, 2550), (1105, -5100)] := by
  change add (mul [(1, -3875)] (minor tbl 0x5215410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x4215410, [(1, 368)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 53082), (12, -40452), (18, 1768), (20, 21848), (28, -22638), (30, -2678), (42, 67308), (44, -4438), (45, -2550), (50, -7588), (52, 15300), (63, -5875), (66, 28290), (68, -31984), (70, -57592), (78, -26192), (98, -2480), (102, -8342), (110, -1442), (117, 5875), (125, 3750), (130, 21092), (147, -5100), (154, -8512), (165, -3750), (170, -166), (175, 7567), (182, -5100), (231, -5017), (238, 6650), (242, -3750), (245, 5875), (273, 7650), (325, -5017), (338, 2550), (357, -2550), (374, 5100), (385, 2550), (429, 5017), (455, -8425), (507, -2550), (578, 5100), (595, 5100), (663, 2550), (715, -2550), (845, 2550), (1105, -5100)] := by
  change add (mul [(1, 368)] (minor tbl 0x4215410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x6316310, [(1, 2550)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 53082), (12, -40452), (18, 1768), (20, 16748), (28, -22638), (30, -2678), (42, 67308), (44, -4438), (45, -2550), (50, -7588), (52, 15300), (63, -5875), (66, 28290), (68, -31984), (70, -52492), (78, -26192), (98, -7580), (102, -8342), (110, -1442), (117, 5875), (125, 3750), (130, 31292), (147, -5100), (154, -8512), (165, -3750), (170, 4934), (175, 7567), (182, -5100), (231, -5017), (238, 16850), (242, -3750), (245, 5875), (273, 7650), (325, -10117), (338, 2550), (357, -2550), (374, 5100), (385, 2550), (429, 5017), (455, -3325), (507, -2550), (663, 2550), (715, -2550), (845, -2550)] := by
  change add (mul [(1, 2550)] (minor tbl 0x6316310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x4316310, [(1, 5100)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 53082), (12, -40452), (18, 1768), (20, 21848), (28, -32838), (30, -2678), (42, 67308), (44, -4438), (45, -2550), (50, -33088), (52, 15300), (63, -5875), (66, 28290), (68, -21784), (70, -42292), (78, -26192), (98, -7580), (102, -8342), (110, 3658), (117, 5875), (125, 8850), (130, 36392), (147, -5100), (154, 1688), (165, -3750), (170, 10034), (175, 7567), (182, -5100), (231, -5017), (238, 16850), (242, -3750), (245, 5875), (273, 7650), (325, -15217), (338, 2550), (357, -2550), (374, -5100), (385, -2550), (429, 5017), (455, -3325), (507, -2550), (663, 2550), (715, 2550), (845, -2550)] := by
  change add (mul [(1, 5100)] (minor tbl 0x4316310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x6216310, [(1, -2550)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 50532), (12, -37902), (18, 1768), (20, 24398), (28, -27738), (30, -2678), (42, 64758), (44, -4438), (45, -2550), (50, -33088), (52, 20400), (63, -5875), (66, 28290), (68, -21784), (70, -44842), (78, -31292), (98, -5030), (102, -10892), (110, 1108), (117, 5875), (125, 8850), (130, 31292), (147, -5100), (154, -3412), (165, -3750), (170, 10034), (175, 7567), (195, 5100), (231, -5017), (238, 11750), (242, -3750), (245, 5875), (273, 5100), (325, -15217), (429, 5017), (455, -5875)] := by
  change add (mul [(1, -2550)] (minor tbl 0x6216310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x5216310, [(1, -5875)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 56407), (12, -37902), (18, -4107), (20, 18523), (28, -10113), (30, 3197), (42, 41258), (44, -16188), (45, -2550), (50, -33088), (52, 26275), (66, 40040), (68, -33534), (70, -44842), (78, -31292), (98, -5030), (102, 858), (110, -4767), (125, 8850), (130, 25417), (147, -5100), (154, -3412), (165, -3750), (170, 21784), (175, 7567), (195, 10975), (231, -5017), (238, 11750), (242, -3750), (245, 5875), (255, -5875), (273, 5100), (325, -15217), (429, 5017), (455, -5875)] := by
  change add (mul [(1, -5875)] (minor tbl 0x5216310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4216310, [(1, -5017)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 61424), (12, -37902), (18, -4107), (20, 3472), (28, 4938), (30, 18248), (42, 31224), (44, -26222), (45, -2550), (50, -23054), (52, 31292), (66, 35023), (68, -33534), (70, -44842), (75, -5017), (78, -31292), (98, -5030), (102, 858), (110, -9784), (125, 8850), (130, 20400), (147, -5100), (154, -13446), (165, -3750), (170, 21784), (175, 7567), (195, 15992), (238, 11750), (242, 6284), (245, 5875), (255, -5875), (273, 5100), (325, -15217), (455, -5875)] := by
  change add (mul [(1, -5017)] (minor tbl 0x4216310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4315310, [(1, 10200)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 41024), (12, -17502), (18, -4107), (20, 44272), (28, 4938), (30, 28448), (42, 31224), (44, -5822), (45, -2550), (50, -43454), (52, 31292), (66, 14623), (68, -33534), (70, -44842), (75, -5017), (78, -31292), (98, -5030), (102, 858), (110, 416), (125, 8850), (130, -20400), (147, -5100), (154, -13446), (165, -3750), (170, 21784), (175, 7567), (195, 15992), (238, 11750), (242, 6284), (245, 5875), (255, -5875), (273, 5100), (325, -5017), (455, -5875)] := by
  change add (mul [(1, 10200)] (minor tbl 0x4315310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x6215310, [(1, 5875)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 35149), (12, -11627), (18, -4107), (20, 44272), (28, -12687), (30, 22573), (42, 31224), (44, -5822), (45, -2550), (50, -43454), (52, 25417), (66, 14623), (68, -10034), (70, -27217), (75, -5017), (78, -25417), (98, 6720), (102, -5017), (110, 416), (125, 8850), (130, -20400), (147, -5100), (154, -13446), (165, -3750), (170, 10034), (175, 7567), (195, 10117), (242, 6284), (273, 5100), (325, -5017)] := by
  change add (mul [(1, 5875)] (minor tbl 0x6215310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x5215310, [(1, 8772)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, -8711), (12, 23461), (18, 4665), (20, 61816), (28, 4857), (30, 5029), (42, 13680), (44, -5822), (45, -2550), (50, -43454), (52, 25417), (66, 14623), (68, -10034), (70, -18445), (75, -5017), (78, -25417), (98, 6720), (102, -5017), (110, 416), (125, 8850), (130, -20400), (147, -5100), (154, -13446), (165, -3750), (170, 10034), (175, 7567), (195, 10117), (242, 6284), (273, 5100), (325, -5017)] := by
  change add (mul [(1, 8772)] (minor tbl 0x5215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4215310, [(1, -1623)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, -596), (12, 20215), (18, 4665), (20, 58570), (28, 1611), (30, 8275), (42, 13680), (44, -9068), (45, -2550), (50, -43454), (52, 22171), (66, 13000), (68, -10034), (70, -20068), (75, -5017), (78, -22171), (98, 6720), (102, -5017), (110, 416), (125, 8850), (130, -17154), (147, -5100), (154, -10200), (165, -3750), (170, 10034), (175, 7567), (195, 8494), (242, 6284), (273, 5100), (325, -5017)] := by
  change add (mul [(1, -1623)] (minor tbl 0x4215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x3215310, [(1, 2550)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, -5696), (12, 30415), (18, -435), (20, 50920), (28, 1611), (30, -1925), (42, 13680), (44, -9068), (50, -38354), (52, 22171), (66, 13000), (68, -10034), (70, -9868), (75, -5017), (78, -22171), (98, 6720), (102, -5017), (110, 416), (125, 8850), (130, -17154), (147, -5100), (154, -10200), (165, -3750), (170, 10034), (175, 5017), (195, 8494), (242, 6284), (273, 5100), (325, -5017)] := by
  change add (mul [(1, 2550)] (minor tbl 0x3215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4314310, [(1, 3142)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, -11980), (12, 30415), (18, -435), (20, 63488), (28, 1611), (30, -1925), (42, 13680), (44, 3500), (50, -44638), (52, 22171), (66, 13000), (68, -10034), (70, -9868), (75, -5017), (78, -22171), (98, 6720), (102, -5017), (110, 6700), (125, 8850), (130, -17154), (147, -5100), (154, -10200), (165, -3750), (170, 10034), (175, 5017), (195, 8494), (273, 5100), (325, -5017)] := by
  change add (mul [(1, 3142)] (minor tbl 0x4314310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x6214310, [(1, 5017)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, -16997), (12, 35432), (18, -435), (20, 73522), (28, -13440), (30, -16976), (42, 13680), (44, 3500), (50, -49655), (52, 17154), (66, 13000), (70, 10200), (78, -17154), (98, 6720), (110, 6700), (125, 8850), (130, -17154), (147, -5100), (154, -10200), (165, -3750), (195, 3477), (273, 5100)] := by
  change add (mul [(1, 5017)] (minor tbl 0x6214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x5214310, [(1, -8577)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 25888), (12, 1124), (18, -9012), (20, 39214), (28, -13440), (30, 17332), (42, 13680), (44, 3500), (50, -58232), (66, 13000), (70, 10200), (98, 6720), (110, 6700), (125, 8850), (147, -5100), (154, -10200), (165, -3750), (195, -5100), (273, 5100)] := by
  change add (mul [(1, -8577)] (minor tbl 0x5214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4214310, [(1, -400)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 27888), (12, 324), (18, -9012), (20, 37614), (28, -13440), (30, 18132), (42, 13680), (44, 2700), (50, -58632), (66, 12600), (70, 10200), (98, 6720), (110, 7500), (125, 8850), (147, -5100), (154, -10200), (165, -3750), (195, -5100), (273, 5100)] := by
  change add (mul [(1, -400)] (minor tbl 0x4214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x3214310, [(1, 8850)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 10188), (12, 18024), (18, -9012), (20, 11064), (28, -13440), (30, 432), (42, 13680), (44, 20400), (50, -5532), (66, -5100), (70, 10200), (98, 6720), (110, -10200), (147, -5100), (154, -10200), (165, 5100), (195, -5100), (273, 5100)] := by
  change add (mul [(1, 8850)] (minor tbl 0x3214310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x5216210, [(1, -5100)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 10188), (12, 12924), (18, -3912), (20, 11064), (28, -3240), (30, 432), (42, -1620), (44, 10200), (50, -5532), (66, -10200), (70, 10200), (78, -5100), (98, -3480), (102, 20400), (110, -10200), (117, 5100), (153, -5100), (165, 5100), (195, -5100)] := by
  change add (mul [(1, -5100)] (minor tbl 0x5216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x3216210, [(1, 5100)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 10188), (12, 18024), (18, -9012), (20, 11064), (28, 6960), (30, 5532), (42, 3480), (50, -5532), (98, -3480)] := by
  change add (mul [(1, 5100)] (minor tbl 0x3216210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x5215210, [(1, -1740)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 13668), (12, 11064), (18, -5532), (20, 11064), (30, 5532), (50, -5532)] := by
  change add (mul [(1, -1740)] (minor tbl 0x5215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -2766)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 19200)] := by
  change add (mul [(1, -2766)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x657191a0c0468000, scale := 19200,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 19200) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes534626

#print axioms Core4Spokes534626.all_checked
#print axioms Core4Spokes534626.no_realization

namespace Core4Spokes534636

private abbrev tbl := table 7 7 0x677191a0c0468000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x4216210 = [(12, 1), (18, -1), (28, -2), (30, 1), (42, -2), (44, 2), (63, 1), (66, 1), (70, 2), (78, 1), (105, -1), (110, -2), (117, -1), (195, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x6216210 = [(12, -2), (42, 2), (66, 2), (78, 4), (98, -2), (117, -2), (154, 4), (231, -2), (242, -2), (273, 2), (429, 2), (507, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x6214310 = [(8, -1), (12, 1), (28, -1), (30, -1), (42, -2), (50, 1), (52, -1), (68, 2), (70, 2), (78, 1), (102, 1), (105, 1), (170, -2), (175, -1), (195, -1), (325, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x6215310 = [(8, -1), (12, 1), (28, -3), (30, -1), (52, -1), (68, 4), (70, 3), (78, 1), (98, 2), (102, -1), (170, -2), (195, -1), (238, -2), (245, -1), (255, 1), (455, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4216310 = [(8, -1), (20, 1), (28, -1), (30, -1), (44, 2), (52, -1), (66, 1), (70, -2), (105, 1), (110, 1), (130, 1), (154, 2), (195, -1), (231, -1), (242, -2), (429, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x5216310 = [(8, -1), (18, 1), (20, 1), (28, -3), (30, -1), (42, 4), (44, 2), (52, -1), (63, -1), (66, -2), (68, 2), (102, -2), (110, 1), (117, 1), (130, 1), (170, -2), (195, -1), (255, 1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x6216310 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, 1), (52, -2), (70, 1), (78, 2), (98, -1), (102, 1), (110, 1), (130, 2), (154, 2), (182, -2), (195, -2), (238, 2), (273, 1), (338, 1), (357, -1), (374, -2), (385, -1), (455, 1), (507, -1), (663, 1), (715, 1), (845, -1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x4316310 = [(20, 1), (28, -2), (50, -1), (68, 2), (70, -2), (110, 1), (130, 1), (154, 2), (170, 1), (175, 1), (325, -1), (374, -2), (385, -1), (715, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x6316310 = [(20, -2), (70, 2), (98, -2), (130, 4), (170, 2), (238, 4), (325, -2), (455, 2), (578, -2), (595, -2), (845, -2), (1105, 2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x6215410 = [(20, -1), (28, 3), (42, 1), (68, -2), (70, -1), (98, -1), (102, -1), (130, -1), (170, 2), (182, 1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x6315410 = [(12, 1), (28, 2), (42, -1), (44, -1), (68, -2), (70, 1), (78, 1), (154, -1), (170, -1), (286, -1), (374, 2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_25 : minor tbl 0x4216410 = [(8, 1), (12, -1), (20, -1), (28, -4), (42, 1), (44, 3), (52, 1), (70, 1), (78, -1), (130, -1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x5216410 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, 2), (44, 3), (52, 1), (68, -2), (70, -1), (102, -1), (130, -1), (170, 2), (182, 2), (273, -1), (286, -2), (507, 1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x6216410 = [(8, -1), (12, -1), (20, 1), (28, 1), (42, 2), (44, 1), (52, 2), (70, -2), (130, -2), (147, -1), (154, -1), (182, 1), (245, 1), (273, 2), (286, 1), (338, -1), (455, -2), (507, -1), (845, 1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x4316410 = [(8, 1), (20, -1), (28, -4), (44, -1), (52, 1), (68, 3), (70, 1), (130, -1), (154, 1), (286, -1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x5316410 = [(8, 1), (20, -1), (28, -2), (44, -1), (52, 1), (68, 1), (70, 2), (154, -1), (170, -1), (182, 2), (286, -1), (374, 2), (442, -2), (455, -1), (845, 1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5416410 = [(28, 3), (52, 1), (68, -3), (182, -1), (338, 1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x6416410 = [(8, -2), (28, 4), (52, 2), (98, -2), (182, 4), (338, -2)] := by decide +kernel
private theorem minor_32 : minor tbl 0x5216510 = [(8, 1), (12, -1), (28, -3), (42, 2), (44, 3), (52, 1), (68, -2), (78, -1), (98, -1), (102, -1), (182, -1), (238, 2)] := by decide +kernel
private theorem minor_33 : minor tbl 0x5316510 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, -1), (52, 1), (68, 1), (70, 2), (78, -1), (102, 2), (130, -1), (170, -1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x6316510 = [(8, -1), (12, 1), (20, -1), (28, 1), (42, -2), (52, 2), (68, 1), (70, 1), (78, -2), (98, -2), (147, 1), (170, 1), (182, 1), (238, 3), (273, -2), (338, -1), (442, 1), (455, 1), (507, 1), (578, -2), (595, -1), (845, -1), (1105, 1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x5416510 = [(28, 3), (52, -1), (68, -3), (182, -1), (338, -1), (442, 2)] := by decide +kernel
private theorem minor_36 : minor tbl 0x6516510 = [(8, -2), (28, 2), (52, 2), (68, 2), (98, -2), (182, 2), (238, 2), (338, -2), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_37 : minor tbl 0x5414320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, 2), (130, -4), (154, -1), (286, 2), (325, 1), (429, -1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x6414320 = [(20, 1), (42, 2), (44, -3), (50, -1), (66, 1), (68, 2), (70, -4), (102, -2), (110, 2), (130, 1), (154, 2), (170, 1), (175, 1), (231, -1), (242, -1), (286, -1), (325, -1), (429, 1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x6514320 = [(12, -1), (18, 1), (28, 1), (42, 4), (44, -2), (63, -1), (66, -1), (68, 2), (70, -3), (78, -2), (98, -2), (102, -2), (110, 2), (117, 1), (130, 1), (182, 1), (238, 1), (245, 1), (286, 2), (442, -2), (455, -1), (507, -1), (663, 1), (715, -1), (845, 1)] := by decide +kernel
private theorem minor_40 : minor tbl 0x4215320 = [(8, -2), (12, 2), (20, -3), (42, -2), (44, 2), (50, 2), (52, 2), (66, -2), (70, 4), (78, 1), (130, -2), (154, -2), (175, -1), (231, 1)] := by decide +kernel
private theorem minor_41 : minor tbl 0x5215320 = [(8, -2), (12, 4), (18, -2), (28, -3), (42, -4), (63, 1), (70, 4), (98, 2), (245, -1)] := by decide +kernel
private theorem minor_42 : minor tbl 0x6215320 = [(8, -1), (12, 1), (42, -1), (44, -3), (52, -1), (68, 4), (70, 1), (78, 1), (102, -1), (110, 2), (154, 2), (170, -2), (238, -2), (273, -1), (357, 1), (385, -1), (455, 1)] := by decide +kernel
private theorem minor_43 : minor tbl 0x5415320 = [(12, 2), (18, -2), (20, 2), (28, -2), (30, 1), (44, -2), (50, -2), (66, 2), (70, 2), (78, -4), (117, 1), (130, 2), (154, -1), (182, 2), (455, -1)] := by decide +kernel
private theorem minor_44 : minor tbl 0x4325320 = [(8, -2), (12, 2), (20, 2), (28, 2), (30, 1), (44, 2), (52, -3), (66, -2), (70, -2), (154, 1)] := by decide +kernel
private theorem minor_45 : minor tbl 0x3216320 = [(8, -1), (12, 1), (20, 1), (28, -3), (44, 2), (52, -1), (66, -2), (68, 2), (78, 1), (102, 1), (110, 1), (130, 1), (170, -2)] := by decide +kernel

private def tail_46 : List WeightedMinor := []
private theorem value_46 : sumTerms tbl tail_46 = [] := rfl
private def tail_45 : List WeightedMinor := (0x3216320, [(1, -3333)]) :: tail_46
private theorem value_45 : sumTerms tbl tail_45 = [(8, 3333), (12, -3333), (20, -3333), (28, 9999), (44, -6666), (52, 3333), (66, 6666), (68, -6666), (78, -3333), (102, -3333), (110, -3333), (130, -3333), (170, 6666)] := by
  change add (mul [(1, -3333)] (minor tbl 0x3216320)) (sumTerms tbl tail_46) = _
  rw [minor_45, value_46] <;> decide +kernel
private def tail_44 : List WeightedMinor := (0x4325320, [(1, -2053)]) :: tail_45
private theorem value_44 : sumTerms tbl tail_44 = [(8, 7439), (12, -7439), (20, -7439), (28, 5893), (30, -2053), (44, -10772), (52, 9492), (66, 10772), (68, -6666), (70, 4106), (78, -3333), (102, -3333), (110, -3333), (130, -3333), (154, -2053), (170, 6666)] := by
  change add (mul [(1, -2053)] (minor tbl 0x4325320)) (sumTerms tbl tail_45) = _
  rw [minor_44, value_45] <;> decide +kernel
private def tail_43 : List WeightedMinor := (0x5415320, [(1, -2406)]) :: tail_44
private theorem value_43 : sumTerms tbl tail_43 = [(8, 7439), (12, -12251), (18, 4812), (20, -12251), (28, 10705), (30, -4459), (44, -5960), (50, 4812), (52, 9492), (66, 5960), (68, -6666), (70, -706), (78, 6291), (102, -3333), (110, -3333), (117, -2406), (130, -8145), (154, 353), (170, 6666), (182, -4812), (455, 2406)] := by
  change add (mul [(1, -2406)] (minor tbl 0x5415320)) (sumTerms tbl tail_44) = _
  rw [minor_43, value_44] <;> decide +kernel
private def tail_42 : List WeightedMinor := (0x6215320, [(1, 1242)]) :: tail_43
private theorem value_42 : sumTerms tbl tail_42 = [(8, 6197), (12, -11009), (18, 4812), (20, -12251), (28, 10705), (30, -4459), (42, -1242), (44, -9686), (50, 4812), (52, 8250), (66, 5960), (68, -1698), (70, 536), (78, 7533), (102, -4575), (110, -849), (117, -2406), (130, -8145), (154, 2837), (170, 4182), (182, -4812), (238, -2484), (273, -1242), (357, 1242), (385, -1242), (455, 3648)] := by
  change add (mul [(1, 1242)] (minor tbl 0x6215320)) (sumTerms tbl tail_43) = _
  rw [minor_42, value_43] <;> decide +kernel
private def tail_41 : List WeightedMinor := (0x5215320, [(1, 2406)]) :: tail_42
private theorem value_41 : sumTerms tbl tail_41 = [(8, 1385), (12, -1385), (20, -12251), (28, 3487), (30, -4459), (42, -10866), (44, -9686), (50, 4812), (52, 8250), (63, 2406), (66, 5960), (68, -1698), (70, 10160), (78, 7533), (98, 4812), (102, -4575), (110, -849), (117, -2406), (130, -8145), (154, 2837), (170, 4182), (182, -4812), (238, -2484), (245, -2406), (273, -1242), (357, 1242), (385, -1242), (455, 3648)] := by
  change add (mul [(1, 2406)] (minor tbl 0x5215320)) (sumTerms tbl tail_42) = _
  rw [minor_41, value_42] <;> decide +kernel
private def tail_40 : List WeightedMinor := (0x4215320, [(1, -2919)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(8, 7223), (12, -7223), (20, -3494), (28, 3487), (30, -4459), (42, -5028), (44, -15524), (50, -1026), (52, 2412), (63, 2406), (66, 11798), (68, -1698), (70, -1516), (78, 4614), (98, 4812), (102, -4575), (110, -849), (117, -2406), (130, -2307), (154, 8675), (170, 4182), (175, 2919), (182, -4812), (231, -2919), (238, -2484), (245, -2406), (273, -1242), (357, 1242), (385, -1242), (455, 3648)] := by
  change add (mul [(1, -2919)] (minor tbl 0x4215320)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x6514320, [(1, -1242)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(8, 7223), (12, -5981), (18, -1242), (20, -3494), (28, 2245), (30, -4459), (42, -9996), (44, -13040), (50, -1026), (52, 2412), (63, 3648), (66, 13040), (68, -4182), (70, 2210), (78, 7098), (98, 7296), (102, -2091), (110, -3333), (117, -3648), (130, -3549), (154, 8675), (170, 4182), (175, 2919), (182, -6054), (231, -2919), (238, -3726), (245, -3648), (273, -1242), (286, -2484), (357, 1242), (385, -1242), (442, 2484), (455, 4890), (507, 1242), (663, -1242), (715, 1242), (845, -1242)] := by
  change add (mul [(1, -1242)] (minor tbl 0x6514320)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x6414320, [(1, -5478)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, 7223), (12, -5981), (18, -1242), (20, -8972), (28, 2245), (30, -4459), (42, -20952), (44, 3394), (50, 4452), (52, 2412), (63, 3648), (66, 7562), (68, -15138), (70, 24122), (78, 7098), (98, 7296), (102, 8865), (110, -14289), (117, -3648), (130, -9027), (154, -2281), (170, -1296), (175, -2559), (182, -6054), (231, 2559), (238, -3726), (242, 5478), (245, -3648), (273, -1242), (286, 2994), (325, 5478), (357, 1242), (385, -1242), (429, -5478), (442, 2484), (455, 4890), (507, 1242), (663, -1242), (715, 1242), (845, -1242)] := by
  change add (mul [(1, -5478)] (minor tbl 0x6414320)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x5414320, [(1, -2919)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, 7223), (12, -11819), (18, 4596), (20, -14810), (28, 8083), (30, -7378), (42, -20952), (44, 9232), (50, 10290), (52, 2412), (63, 3648), (66, 1724), (68, -15138), (70, 18284), (78, 1260), (98, 7296), (102, 8865), (110, -14289), (117, -3648), (130, 2649), (154, 638), (170, -1296), (175, -2559), (182, -6054), (231, 2559), (238, -3726), (242, 5478), (245, -3648), (273, -1242), (286, -2844), (325, 2559), (357, 1242), (385, -1242), (429, -2559), (442, 2484), (455, 4890), (507, 1242), (663, -1242), (715, 1242), (845, -1242)] := by
  change add (mul [(1, -2919)] (minor tbl 0x5414320)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x6516510, [(1, -711)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, 8645), (12, -11819), (18, 4596), (20, -14810), (28, 6661), (30, -7378), (42, -20952), (44, 9232), (50, 10290), (52, 990), (63, 3648), (66, 1724), (68, -16560), (70, 18284), (78, 1260), (98, 8718), (102, 8865), (110, -14289), (117, -3648), (130, 2649), (154, 638), (170, -1296), (175, -2559), (182, -7476), (231, 2559), (238, -5148), (242, 5478), (245, -3648), (273, -1242), (286, -2844), (325, 2559), (338, 1422), (357, 1242), (385, -1242), (429, -2559), (442, 1062), (455, 4890), (507, 1242), (578, 1422), (663, -1242), (715, 1242), (845, -1242)] := by
  change add (mul [(1, -711)] (minor tbl 0x6516510)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x5416510, [(1, -180)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, 8645), (12, -11819), (18, 4596), (20, -14810), (28, 6121), (30, -7378), (42, -20952), (44, 9232), (50, 10290), (52, 1170), (63, 3648), (66, 1724), (68, -16020), (70, 18284), (78, 1260), (98, 8718), (102, 8865), (110, -14289), (117, -3648), (130, 2649), (154, 638), (170, -1296), (175, -2559), (182, -7296), (231, 2559), (238, -5148), (242, 5478), (245, -3648), (273, -1242), (286, -2844), (325, 2559), (338, 1602), (357, 1242), (385, -1242), (429, -2559), (442, 702), (455, 4890), (507, 1242), (578, 1422), (663, -1242), (715, 1242), (845, -1242)] := by
  change add (mul [(1, -180)] (minor tbl 0x5416510)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x6316510, [(1, 1422)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 7223), (12, -10397), (18, 4596), (20, -16232), (28, 7543), (30, -7378), (42, -23796), (44, 9232), (50, 10290), (52, 4014), (63, 3648), (66, 1724), (68, -14598), (70, 19706), (78, -1584), (98, 5874), (102, 8865), (110, -14289), (117, -3648), (130, 2649), (147, 1422), (154, 638), (170, 126), (175, -2559), (182, -5874), (231, 2559), (238, -882), (242, 5478), (245, -3648), (273, -4086), (286, -2844), (325, 2559), (338, 180), (357, 1242), (385, -1242), (429, -2559), (442, 2124), (455, 6312), (507, 2664), (578, -1422), (595, -1422), (663, -1242), (715, 1242), (845, -2664), (1105, 1422)] := by
  change add (mul [(1, 1422)] (minor tbl 0x6316510)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x5316510, [(1, -5478)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 1745), (12, -4919), (18, 4596), (20, -10754), (28, 18499), (30, -7378), (42, -18318), (44, 9232), (50, 10290), (52, -1464), (63, 3648), (66, 1724), (68, -20076), (70, 8750), (78, 3894), (98, 5874), (102, -2091), (110, -14289), (117, -3648), (130, 8127), (147, 1422), (154, 638), (170, 5604), (175, -2559), (182, -5874), (231, 2559), (238, -882), (242, 5478), (245, -3648), (273, -4086), (286, -2844), (325, 2559), (338, 180), (357, 1242), (385, -1242), (429, -2559), (442, 2124), (455, 6312), (507, 2664), (578, -1422), (595, -1422), (663, -1242), (715, 1242), (845, -2664), (1105, 1422)] := by
  change add (mul [(1, -5478)] (minor tbl 0x5316510)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x5216510, [(1, -1605)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 140), (12, -3314), (18, 4596), (20, -10754), (28, 23314), (30, -7378), (42, -21528), (44, 4417), (50, 10290), (52, -3069), (63, 3648), (66, 1724), (68, -16866), (70, 8750), (78, 5499), (98, 7479), (102, -486), (110, -14289), (117, -3648), (130, 8127), (147, 1422), (154, 638), (170, 5604), (175, -2559), (182, -4269), (231, 2559), (238, -4092), (242, 5478), (245, -3648), (273, -4086), (286, -2844), (325, 2559), (338, 180), (357, 1242), (385, -1242), (429, -2559), (442, 2124), (455, 6312), (507, 2664), (578, -1422), (595, -1422), (663, -1242), (715, 1242), (845, -2664), (1105, 1422)] := by
  change add (mul [(1, -1605)] (minor tbl 0x5216510)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x6416410, [(1, 2655)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -5170), (12, -3314), (18, 4596), (20, -10754), (28, 33934), (30, -7378), (42, -21528), (44, 4417), (50, 10290), (52, 2241), (63, 3648), (66, 1724), (68, -16866), (70, 8750), (78, 5499), (98, 2169), (102, -486), (110, -14289), (117, -3648), (130, 8127), (147, 1422), (154, 638), (170, 5604), (175, -2559), (182, 6351), (231, 2559), (238, -4092), (242, 5478), (245, -3648), (273, -4086), (286, -2844), (325, 2559), (338, -5130), (357, 1242), (385, -1242), (429, -2559), (442, 2124), (455, 6312), (507, 2664), (578, -1422), (595, -1422), (663, -1242), (715, 1242), (845, -2664), (1105, 1422)] := by
  change add (mul [(1, 2655)] (minor tbl 0x6416410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5416410, [(1, -2526)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, -5170), (12, -3314), (18, 4596), (20, -10754), (28, 26356), (30, -7378), (42, -21528), (44, 4417), (50, 10290), (52, -285), (63, 3648), (66, 1724), (68, -9288), (70, 8750), (78, 5499), (98, 2169), (102, -486), (110, -14289), (117, -3648), (130, 8127), (147, 1422), (154, 638), (170, 5604), (175, -2559), (182, 8877), (231, 2559), (238, -4092), (242, 5478), (245, -3648), (273, -4086), (286, -2844), (325, 2559), (338, -7656), (357, 1242), (385, -1242), (429, -2559), (442, 2124), (455, 6312), (507, 2664), (578, -1422), (595, -1422), (663, -1242), (715, 1242), (845, -2664), (1105, 1422)] := by
  change add (mul [(1, -2526)] (minor tbl 0x5416410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x5316410, [(1, 1062)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -4108), (12, -3314), (18, 4596), (20, -11816), (28, 24232), (30, -7378), (42, -21528), (44, 3355), (50, 10290), (52, 777), (63, 3648), (66, 1724), (68, -8226), (70, 10874), (78, 5499), (98, 2169), (102, -486), (110, -14289), (117, -3648), (130, 8127), (147, 1422), (154, -424), (170, 4542), (175, -2559), (182, 11001), (231, 2559), (238, -4092), (242, 5478), (245, -3648), (273, -4086), (286, -3906), (325, 2559), (338, -7656), (357, 1242), (374, 2124), (385, -1242), (429, -2559), (455, 5250), (507, 2664), (578, -1422), (595, -1422), (663, -1242), (715, 1242), (845, -1602), (1105, 1422)] := by
  change add (mul [(1, 1062)] (minor tbl 0x5316410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x4316410, [(1, 3366)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -742), (12, -3314), (18, 4596), (20, -15182), (28, 10768), (30, -7378), (42, -21528), (44, -11), (50, 10290), (52, 4143), (63, 3648), (66, 1724), (68, 1872), (70, 14240), (78, 5499), (98, 2169), (102, -486), (110, -14289), (117, -3648), (130, 4761), (147, 1422), (154, 2942), (170, 4542), (175, -2559), (182, 11001), (231, 2559), (238, -4092), (242, 5478), (245, -3648), (273, -4086), (286, -7272), (325, 2559), (338, -7656), (357, 1242), (374, 2124), (385, -1242), (429, -2559), (455, 5250), (507, 2664), (578, -1422), (595, -1422), (663, -1242), (715, 1242), (845, -1602), (1105, 1422)] := by
  change add (mul [(1, 3366)] (minor tbl 0x4316410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x6216410, [(1, 1422)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -2164), (12, -4736), (18, 4596), (20, -13760), (28, 12190), (30, -7378), (42, -18684), (44, 1411), (50, 10290), (52, 6987), (63, 3648), (66, 1724), (68, 1872), (70, 11396), (78, 5499), (98, 2169), (102, -486), (110, -14289), (117, -3648), (130, 1917), (154, 1520), (170, 4542), (175, -2559), (182, 12423), (231, 2559), (238, -4092), (242, 5478), (245, -2226), (273, -1242), (286, -5850), (325, 2559), (338, -9078), (357, 1242), (374, 2124), (385, -1242), (429, -2559), (455, 2406), (507, 1242), (578, -1422), (595, -1422), (663, -1242), (715, 1242), (845, -180), (1105, 1422)] := by
  change add (mul [(1, 1422)] (minor tbl 0x6216410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x5216410, [(1, -1062)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -3226), (12, -3674), (18, 4596), (20, -12698), (28, 14314), (30, -7378), (42, -20808), (44, -1775), (50, 10290), (52, 5925), (63, 3648), (66, 1724), (68, 3996), (70, 12458), (78, 5499), (98, 2169), (102, 576), (110, -14289), (117, -3648), (130, 2979), (154, 1520), (170, 2418), (175, -2559), (182, 10299), (231, 2559), (238, -4092), (242, 5478), (245, -2226), (273, -180), (286, -3726), (325, 2559), (338, -9078), (357, 1242), (374, 2124), (385, -1242), (429, -2559), (455, 2406), (507, 180), (578, -1422), (595, -1422), (663, -1242), (715, 1242), (845, -180), (1105, 1422)] := by
  change add (mul [(1, -1062)] (minor tbl 0x5216410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x4216410, [(1, 267)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, -2959), (12, -3941), (18, 4596), (20, -12965), (28, 13246), (30, -7378), (42, -20541), (44, -974), (50, 10290), (52, 6192), (63, 3648), (66, 1724), (68, 3996), (70, 12725), (78, 5232), (98, 2169), (102, 576), (110, -14289), (117, -3648), (130, 2712), (154, 1520), (170, 2418), (175, -2559), (182, 10299), (231, 2559), (238, -4092), (242, 5478), (245, -2226), (273, -180), (286, -3726), (325, 2559), (338, -9078), (357, 1242), (374, 2124), (385, -1242), (429, -2559), (455, 2406), (507, 180), (578, -1422), (595, -1422), (663, -1242), (715, 1242), (845, -180), (1105, 1422)] := by
  change add (mul [(1, 267)] (minor tbl 0x4216410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5415410, [(1, -3918)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, -2959), (12, -3941), (18, 4596), (20, -12965), (28, 13246), (30, -7378), (42, -20541), (44, -974), (50, 10290), (52, -17316), (63, 3648), (66, 1724), (68, 3996), (70, 12725), (78, 5232), (98, 2169), (102, 576), (110, -14289), (117, -3648), (130, 2712), (154, 1520), (170, 2418), (175, -2559), (182, 10299), (231, 2559), (238, -4092), (242, 5478), (245, -2226), (273, -180), (286, -3726), (325, 2559), (338, -1242), (357, 1242), (374, 2124), (385, -1242), (429, -2559), (455, 2406), (507, 180), (578, -1422), (595, -1422), (663, -1242), (715, 1242), (845, -180), (1105, 1422)] := by
  change add (mul [(1, -3918)] (minor tbl 0x5415410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x6315410, [(1, -2304)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, -2959), (12, -6245), (18, 4596), (20, -12965), (28, 8638), (30, -7378), (42, -18237), (44, 1330), (50, 10290), (52, -17316), (63, 3648), (66, 1724), (68, 8604), (70, 10421), (78, 2928), (98, 2169), (102, 576), (110, -14289), (117, -3648), (130, 2712), (154, 3824), (170, 4722), (175, -2559), (182, 10299), (231, 2559), (238, -4092), (242, 5478), (245, -2226), (273, -180), (286, -1422), (325, 2559), (338, -1242), (357, 1242), (374, -2484), (385, -1242), (429, -2559), (455, 2406), (507, 180), (578, -1422), (595, -1422), (663, -1242), (715, 1242), (845, -180), (1105, 1422)] := by
  change add (mul [(1, -2304)] (minor tbl 0x6315410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5315410, [(1, 431)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, -2959), (12, -4952), (18, 4596), (20, -12965), (28, 8638), (30, -7378), (42, -18237), (44, 37), (50, 10290), (52, -16454), (63, 3648), (66, 1724), (68, 8604), (70, 10421), (78, 2066), (98, 2169), (102, 576), (110, -14289), (117, -3648), (130, 3143), (154, 3824), (170, 4722), (175, -2559), (182, 10299), (231, 2559), (238, -4092), (242, 5478), (245, -2226), (273, -180), (286, -1422), (325, 2559), (338, -1242), (357, 1242), (374, -2484), (385, -1242), (429, -2559), (455, 2406), (507, 180), (578, -1422), (595, -1422), (663, -1242), (715, 1242), (845, -180), (1105, 1422)] := by
  change add (mul [(1, 431)] (minor tbl 0x5315410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x4315410, [(1, 711)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, -2959), (12, -2819), (18, 4596), (20, -12965), (28, 8638), (30, -7378), (42, -18237), (44, -2096), (50, 10290), (52, -17876), (63, 3648), (66, 1724), (68, 8604), (70, 10421), (78, 2066), (98, 2169), (102, 576), (110, -14289), (117, -3648), (130, 2432), (154, 3824), (170, 4722), (175, -2559), (182, 10299), (231, 2559), (238, -4092), (242, 5478), (245, -2226), (273, -180), (325, 2559), (338, -1242), (357, 1242), (374, -2484), (385, -1242), (429, -2559), (455, 2406), (507, 180), (578, -1422), (595, -1422), (663, -1242), (715, 1242), (845, -180), (1105, 1422)] := by
  change add (mul [(1, 711)] (minor tbl 0x4315410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x6215410, [(1, -5451)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, -2959), (12, -2819), (18, 4596), (20, -7514), (28, -7715), (30, -7378), (42, -23688), (44, -2096), (50, 10290), (52, -17876), (63, 3648), (66, 1724), (68, 19506), (70, 15872), (78, 2066), (98, 7620), (102, 6027), (110, -14289), (117, -3648), (130, 7883), (154, 3824), (170, -6180), (175, -2559), (182, 4848), (231, 2559), (238, -4092), (242, 5478), (245, -2226), (273, -180), (325, 2559), (338, -1242), (357, 1242), (374, -2484), (385, -1242), (429, -2559), (455, 2406), (507, 180), (578, -1422), (595, -1422), (663, -1242), (715, 1242), (845, -180), (1105, 1422)] := by
  change add (mul [(1, -5451)] (minor tbl 0x6215410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x5215410, [(1, 1182)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, -2959), (12, -2819), (18, 4596), (20, -11060), (28, -4169), (30, -7378), (42, -23688), (44, -2096), (50, 10290), (52, -15512), (63, 3648), (66, 1724), (68, 19506), (70, 15872), (78, 3248), (98, 7620), (102, 6027), (110, -14289), (117, -3648), (130, 7883), (154, 3824), (170, -6180), (175, -2559), (182, 2484), (231, 2559), (238, -4092), (242, 5478), (245, -2226), (273, -180), (325, 2559), (338, -1242), (357, 1242), (374, -2484), (385, -1242), (429, -2559), (455, 2406), (507, 180), (578, -1422), (595, -1422), (663, -1242), (715, 1242), (845, -180), (1105, 1422)] := by
  change add (mul [(1, 1182)] (minor tbl 0x5215410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x4215410, [(1, -5803)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, -2959), (12, -2819), (18, 4596), (20, 6349), (28, -21578), (30, -7378), (42, -23688), (44, -2096), (50, 10290), (52, -3906), (63, 3648), (66, 1724), (68, 19506), (70, 15872), (78, 9051), (98, 7620), (102, 6027), (110, -14289), (117, -3648), (130, -3723), (154, 3824), (170, -6180), (175, -2559), (182, 2484), (231, 2559), (238, -4092), (242, 5478), (245, -2226), (273, -180), (325, 2559), (338, -1242), (357, 1242), (374, -2484), (385, -1242), (429, -2559), (455, 2406), (507, 180), (578, -1422), (595, -1422), (663, -1242), (715, 1242), (845, -180), (1105, 1422)] := by
  change add (mul [(1, -5803)] (minor tbl 0x4215410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x6316310, [(1, -711)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, -2959), (12, -2819), (18, 4596), (20, 7771), (28, -21578), (30, -7378), (42, -23688), (44, -2096), (50, 10290), (52, -3906), (63, 3648), (66, 1724), (68, 19506), (70, 14450), (78, 9051), (98, 9042), (102, 6027), (110, -14289), (117, -3648), (130, -6567), (154, 3824), (170, -7602), (175, -2559), (182, 2484), (231, 2559), (238, -6936), (242, 5478), (245, -2226), (273, -180), (325, 3981), (338, -1242), (357, 1242), (374, -2484), (385, -1242), (429, -2559), (455, 984), (507, 180), (663, -1242), (715, 1242), (845, 1242)] := by
  change add (mul [(1, -711)] (minor tbl 0x6316310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x4316310, [(1, -2484)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, -2959), (12, -2819), (18, 4596), (20, 5287), (28, -16610), (30, -7378), (42, -23688), (44, -2096), (50, 12774), (52, -3906), (63, 3648), (66, 1724), (68, 14538), (70, 19418), (78, 9051), (98, 9042), (102, 6027), (110, -16773), (117, -3648), (130, -9051), (154, -1144), (170, -10086), (175, -5043), (182, 2484), (231, 2559), (238, -6936), (242, 5478), (245, -2226), (273, -180), (325, 6465), (338, -1242), (357, 1242), (374, 2484), (385, 1242), (429, -2559), (455, 984), (507, 180), (663, -1242), (715, -1242), (845, 1242)] := by
  change add (mul [(1, -2484)] (minor tbl 0x4316310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x6216310, [(1, 1242)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, -1717), (12, -4061), (18, 4596), (20, 4045), (28, -19094), (30, -7378), (42, -22446), (44, -2096), (50, 12774), (52, -6390), (63, 3648), (66, 1724), (68, 14538), (70, 20660), (78, 11535), (98, 7800), (102, 7269), (110, -15531), (117, -3648), (130, -6567), (154, 1340), (170, -10086), (175, -5043), (195, -2484), (231, 2559), (238, -4452), (242, 5478), (245, -2226), (273, 1062), (325, 6465), (429, -2559), (455, 2226), (507, -1062)] := by
  change add (mul [(1, 1242)] (minor tbl 0x6216310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x5216310, [(1, 2226)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -3943), (12, -4061), (18, 6822), (20, 6271), (28, -25772), (30, -9604), (42, -13542), (44, 2356), (50, 12774), (52, -8616), (63, 1422), (66, -2728), (68, 18990), (70, 20660), (78, 11535), (98, 7800), (102, 2817), (110, -13305), (117, -1422), (130, -4341), (154, 1340), (170, -14538), (175, -5043), (195, -4710), (231, 2559), (238, -4452), (242, 5478), (245, -2226), (255, 2226), (273, 1062), (325, 6465), (429, -2559), (455, 2226), (507, -1062)] := by
  change add (mul [(1, 2226)] (minor tbl 0x5216310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4216310, [(1, 3621)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, -7564), (12, -4061), (18, 6822), (20, 9892), (28, -29393), (30, -13225), (42, -13542), (44, 9598), (50, 12774), (52, -12237), (63, 1422), (66, 893), (68, 18990), (70, 13418), (78, 11535), (98, 7800), (102, 2817), (105, 3621), (110, -9684), (117, -1422), (130, -720), (154, 8582), (170, -14538), (175, -5043), (195, -8331), (231, -1062), (238, -4452), (242, -1764), (245, -2226), (255, 2226), (273, 1062), (325, 6465), (429, 1062), (455, 2226), (507, -1062)] := by
  change add (mul [(1, 3621)] (minor tbl 0x4216310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4315310, [(1, -1422)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, -4720), (12, -6905), (18, 6822), (20, 4204), (28, -29393), (30, -14647), (42, -13542), (44, 6754), (50, 15618), (52, -12237), (63, 1422), (66, 3737), (68, 18990), (70, 13418), (78, 11535), (98, 7800), (102, 2817), (105, 3621), (110, -11106), (117, -1422), (130, 4968), (154, 8582), (170, -14538), (175, -5043), (195, -8331), (231, -1062), (238, -4452), (242, -1764), (245, -2226), (255, 2226), (273, 1062), (325, 5043), (429, 1062), (455, 2226), (507, -1062)] := by
  change add (mul [(1, -1422)] (minor tbl 0x4315310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x6215310, [(1, -2226)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, -2494), (12, -9131), (18, 6822), (20, 4204), (28, -22715), (30, -12421), (42, -13542), (44, 6754), (50, 15618), (52, -10011), (63, 1422), (66, 3737), (68, 10086), (70, 6740), (78, 9309), (98, 3348), (102, 5043), (105, 3621), (110, -11106), (117, -1422), (130, 4968), (154, 8582), (170, -10086), (175, -5043), (195, -6105), (231, -1062), (242, -1764), (273, 1062), (325, 5043), (429, 1062), (507, -1062)] := by
  change add (mul [(1, -2226)] (minor tbl 0x6215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x5215310, [(1, 837)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, -6679), (12, -5783), (18, 7659), (20, 5878), (28, -21041), (30, -14095), (42, -15216), (44, 6754), (50, 15618), (52, -10011), (63, 1422), (66, 3737), (68, 10086), (70, 7577), (78, 9309), (98, 3348), (102, 5043), (105, 3621), (110, -11106), (117, -1422), (130, 4968), (154, 8582), (170, -10086), (175, -5043), (195, -6105), (231, -1062), (242, -1764), (273, 1062), (325, 5043), (429, 1062), (507, -1062)] := by
  change add (mul [(1, 837)] (minor tbl 0x5215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4215310, [(1, 3229)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, -22824), (12, 675), (18, 7659), (20, 12336), (28, -14583), (30, -20553), (42, -15216), (44, 13212), (50, 15618), (52, -3553), (63, 1422), (66, 6966), (68, 10086), (70, 10806), (78, 2851), (98, 3348), (102, 5043), (105, 3621), (110, -11106), (117, -1422), (130, -1490), (154, 2124), (170, -10086), (175, -5043), (195, -2876), (231, -1062), (242, -1764), (273, 1062), (325, 5043), (429, 1062), (507, -1062)] := by
  change add (mul [(1, 3229)] (minor tbl 0x4215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4314310, [(1, -351)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, -22122), (12, 675), (18, 7659), (20, 10932), (28, -14583), (30, -20553), (42, -15216), (44, 11808), (50, 16320), (52, -3553), (63, 1422), (66, 6966), (68, 10086), (70, 10806), (78, 2851), (98, 3348), (102, 5043), (105, 3621), (110, -11808), (117, -1422), (130, -1490), (154, 2124), (170, -10086), (175, -5043), (195, -2876), (231, -1062), (242, -1062), (273, 1062), (325, 5043), (429, 1062), (507, -1062)] := by
  change add (mul [(1, -351)] (minor tbl 0x4314310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x6214310, [(1, -5043)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, -17079), (12, -4368), (18, 7659), (20, 10932), (28, -9540), (30, -15510), (42, -5130), (44, 11808), (50, 11277), (52, 1490), (63, 1422), (66, 6966), (70, 720), (78, -2192), (98, 3348), (105, -1422), (110, -11808), (117, -1422), (130, -1490), (154, 2124), (195, 2167), (231, -1062), (242, -1062), (273, 1062), (429, 1062), (507, -1062)] := by
  change add (mul [(1, -5043)] (minor tbl 0x6214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x5214310, [(1, -745)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, -13354), (12, -7348), (18, 6914), (20, 7952), (28, -9540), (30, -12530), (42, -5130), (44, 11808), (50, 10532), (63, 1422), (66, 6966), (70, 720), (78, -702), (98, 3348), (105, -1422), (110, -11808), (117, -1422), (154, 2124), (195, 1422), (231, -1062), (242, -1062), (273, 1062), (429, 1062), (507, -1062)] := by
  change add (mul [(1, -745)] (minor tbl 0x5214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4214310, [(1, -4482)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 9056), (12, -16312), (18, 6914), (20, -9976), (28, -9540), (30, -3566), (42, -5130), (44, 2844), (50, 6050), (63, 1422), (66, 2484), (70, 720), (78, -702), (98, 3348), (105, -1422), (110, -2844), (117, -1422), (154, 2124), (195, 1422), (231, -1062), (242, -1062), (273, 1062), (429, 1062), (507, -1062)] := by
  change add (mul [(1, -4482)] (minor tbl 0x4214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x6216210, [(1, -531)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 9056), (12, -15250), (18, 6914), (20, -9976), (28, -9540), (30, -3566), (42, -6192), (44, 2844), (50, 6050), (63, 1422), (66, 1422), (70, 720), (78, -2826), (98, 4410), (105, -1422), (110, -2844), (117, -360), (195, 1422)] := by
  change add (mul [(1, -531)] (minor tbl 0x6216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x4216210, [(1, -1422)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 9056), (12, -16672), (18, 8336), (20, -9976), (28, -6696), (30, -4988), (42, -3348), (50, 6050), (70, -2124), (78, -4248), (98, 4410), (117, 1062)] := by
  change add (mul [(1, -1422)] (minor tbl 0x4216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, 2205)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 4646), (12, -7852), (18, 3926), (20, -9976), (28, 2124), (30, -4988), (42, 1062), (50, 6050), (70, -2124), (78, -4248), (117, 1062)] := by
  change add (mul [(1, 2205)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x4215210, [(1, -1062)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 6770), (12, -12100), (18, 6050), (20, -12100), (30, -6050), (50, 6050)] := by
  change add (mul [(1, -1062)] (minor tbl 0x4215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 3025)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 720)] := by
  change add (mul [(1, 3025)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x677191a0c0468000, scale := 720,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 720) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes534636

#print axioms Core4Spokes534636.all_checked
#print axioms Core4Spokes534636.no_realization

end Erdos132.CoreFourSingleGram
