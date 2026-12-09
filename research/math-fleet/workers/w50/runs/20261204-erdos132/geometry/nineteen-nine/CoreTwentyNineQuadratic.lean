import SpectrumGeometry

namespace Erdos132.CoreTwentyNineQuadratic

open Erdos132.ReflectedSparse Erdos132.ReflectedPattern Erdos132.ReflectedSpectrum
open Erdos132.PlanarGram

set_option maxHeartbeats 0
set_option maxRecDepth 150000

namespace Length1

private abbrev tbl := table 7 7 0x6449b61663281000
private def codes : List Nat := [0x3213210, 0x3216210, 0x6216210, 0x3214310, 0x4314310, 0x3215310, 0x5215310, 0x6215310, 0x4315310, 0x5315310, 0x3216310, 0x4216310, 0x6216310, 0x4316310, 0x5316310, 0x5215410, 0x5315410, 0x6315410, 0x5415410, 0x6216410, 0x5316410, 0x5216510, 0x6216510, 0x5316510, 0x6516510, 0x6314320, 0x6514320, 0x5315320, 0x6315320, 0x6515320, 0x5416320, 0x5216520, 0x6216520, 0x6526520, 0x4315430, 0x6515430, 0x5435430, 0x5416530]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (add (mul (constant (1)) (indeterminate (primeKey 1))) (mul (constant (-3)) (indeterminate (primeKey 0))))

private theorem minor_0 : bank.getD 0 [] = [(18, -2), (30, 4), (42, 4), (50, -2), (70, 4), (98, -2), (105, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, -2), (42, 2), (50, -2), (70, 2), (75, 1), (78, 2), (105, -1), (130, 2), (182, -2), (195, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -2), (30, 4), (50, -2), (78, 4), (130, 4), (195, -2), (338, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, 6), (27, -1), (30, -2), (42, -4), (70, 2), (78, -2), (98, -2), (130, -2), (147, 1), (182, 2), (195, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(18, -2), (42, 4), (78, 4), (98, -2), (182, 4), (273, -2), (338, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(18, -1), (27, 1), (30, -3), (42, 1), (63, -1), (66, 2), (99, -1), (110, 2), (154, -2), (231, 1)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(12, -1), (18, 2), (20, -1), (27, -1), (28, 1), (30, 3), (42, -2), (45, -2), (63, 1), (66, 2), (99, 2), (110, 1), (154, -2), (231, -2), (363, -1), (847, 1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(18, 1), (27, 1), (42, -1), (63, -1), (66, 2), (99, -1), (102, -2), (110, 2), (154, -2), (165, -1), (170, -2), (231, 1), (238, 2), (255, 1)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(18, -3), (42, 3), (66, 2), (78, -1), (117, 1), (154, -2), (286, 2), (429, -1)] := by decide +kernel
private theorem minor_9 : bank.getD 9 [] = [(12, -2), (18, 4), (27, -2), (66, 6), (242, -2)] := by decide +kernel
private theorem minor_10 : bank.getD 10 [] = [(18, -2), (30, -2), (42, -2), (45, 1), (63, 1), (78, 4), (117, -1)] := by decide +kernel
private theorem minor_11 : bank.getD 11 [] = [(30, -2), (42, -2), (50, -2), (70, 2), (75, 1), (78, 4), (98, -2), (130, 2), (147, 1), (182, 2), (195, -1), (273, -1), (338, -2)] := by decide +kernel
private theorem minor_12 : bank.getD 12 [] = [(18, 2), (30, 2), (42, -4), (45, -1), (63, 1), (78, 2), (117, -1)] := by decide +kernel
private theorem minor_13 : bank.getD 13 [] = [(18, 2), (30, -4), (42, 2), (45, 1), (63, -1), (78, 2), (117, -1)] := by decide +kernel
private theorem minor_14 : bank.getD 14 [] = [(18, 3), (66, 2), (99, -1), (102, -4), (153, 1)] := by decide +kernel
private theorem minor_15 : bank.getD 15 [] = [(12, 1), (18, -2), (20, -1), (27, 1), (28, -1), (30, 3), (42, 2), (63, -1), (66, -2), (99, -2), (105, -2), (110, 1), (154, 2), (231, 2), (363, 1), (847, -1)] := by decide +kernel
private theorem minor_16 : bank.getD 16 [] = [(12, -1), (18, 1), (28, -1), (42, 3), (52, 1), (63, -2), (66, 5), (78, -2), (117, 1), (154, 1), (242, -2), (286, -2), (429, -2), (1573, 1)] := by decide +kernel
private theorem minor_17 : bank.getD 17 [] = [(18, 2), (30, -1), (42, 2), (45, 1), (63, -1), (78, -1), (102, -2), (110, 2), (117, -1), (165, -1), (238, -2), (286, -2), (357, 1), (429, 1), (442, 2)] := by decide +kernel
private theorem minor_18 : bank.getD 18 [] = [(18, -2), (28, -2), (42, 6), (66, 4), (147, -2), (154, 2), (242, -2)] := by decide +kernel
private theorem minor_19 : bank.getD 19 [] = [(18, -6), (27, 1), (30, 4), (42, 2), (50, 2), (70, -2), (75, -1), (78, 2), (130, -2), (182, 2), (273, -1)] := by decide +kernel
private theorem minor_20 : bank.getD 20 [] = [(18, 3), (78, -1), (102, -2), (117, -1), (154, 2), (231, -1), (238, -2), (286, -2), (357, 1), (429, 1), (442, 2)] := by decide +kernel
private theorem minor_21 : bank.getD 21 [] = [(12, 1), (18, -2), (20, 1), (27, 1), (30, -2), (45, 3), (52, -1), (66, -2), (78, 2), (99, -2), (110, -1), (117, -1), (165, -1), (170, -1), (255, -1), (286, 2), (363, 1), (429, 2), (935, 1), (1573, -1)] := by decide +kernel
private theorem minor_22 : bank.getD 22 [] = [(18, -1), (27, -1), (30, 1), (45, 1), (66, -2), (78, 1), (99, 1), (102, 2), (110, -2), (117, 1), (170, 2), (255, -1), (286, 2), (429, -1), (442, -2)] := by decide +kernel
private theorem minor_23 : bank.getD 23 [] = [(12, 1), (18, -3), (27, 2), (66, -2), (99, 1), (102, 1), (153, -1), (242, 2), (363, -1), (374, -2), (561, 1)] := by decide +kernel
private theorem minor_24 : bank.getD 24 [] = [(12, -2), (18, 4), (27, -4), (66, 2), (99, 2), (102, 2), (153, 2), (242, -2), (374, 4), (561, -2), (578, -2)] := by decide +kernel
private theorem minor_25 : bank.getD 25 [] = [(30, -4), (42, 2), (50, 2), (70, -2), (78, 2), (98, 2), (105, 1), (130, -2), (147, -1), (182, -2), (195, 1), (338, 2), (507, -1)] := by decide +kernel
private theorem minor_26 : bank.getD 26 [] = [(42, -1), (45, -1), (50, 1), (63, 1), (78, 1), (110, -2), (154, 2), (165, 1), (182, -1), (231, -1)] := by decide +kernel
private theorem minor_27 : bank.getD 27 [] = [(12, -1), (18, 1), (20, 1), (28, -1), (30, -4), (42, 3), (63, -2), (66, 5), (154, 1), (242, -2)] := by decide +kernel
private theorem minor_28 : bank.getD 28 [] = [(30, -3), (66, 2), (78, 3), (102, -2), (154, 2), (170, 2), (231, -1), (238, -2), (286, -2), (357, 1)] := by decide +kernel
private theorem minor_29 : bank.getD 29 [] = [(20, -1), (30, 3), (45, -2), (52, 1), (66, -1), (78, -3), (99, 1), (102, 1), (117, 2), (153, -1), (170, 1), (242, 2), (286, -1), (363, -1), (374, -2), (561, 1)] := by decide +kernel
private theorem minor_30 : bank.getD 30 [] = [(18, 4), (27, -1), (30, -3), (45, 1), (50, -1), (78, -1), (102, -4), (110, 2), (117, -1), (130, 1), (153, 1), (165, -1), (170, 2), (195, 1), (286, -2), (429, 1), (442, 2), (1105, -1)] := by decide +kernel
private theorem minor_31 : bank.getD 31 [] = [(12, 1), (18, -2), (20, -1), (27, 1), (30, 2), (45, -1), (52, -1), (66, -2), (78, 2), (99, -2), (110, 1), (117, -1), (165, 1), (170, 1), (195, -2), (255, 1), (286, 2), (363, 1), (429, 2), (935, -1), (1573, -1)] := by decide +kernel
private theorem minor_32 : bank.getD 32 [] = [(66, -2), (78, -1), (102, 2), (110, 2), (117, -1), (130, -1), (170, -2), (195, -1), (286, 2), (338, 1), (429, 1), (442, -2), (507, 1), (1105, 1), (1859, -1)] := by decide +kernel
private theorem minor_33 : bank.getD 33 [] = [(52, -2), (78, 4), (117, -2), (242, -2), (286, 2), (374, 4), (429, 2), (442, 2), (507, -2), (578, -2), (663, 2), (2431, -2)] := by decide +kernel
private theorem minor_34 : bank.getD 34 [] = [(78, 5), (182, 1), (286, -4), (338, -1), (507, -1), (1859, 1)] := by decide +kernel
private theorem minor_35 : bank.getD 35 [] = [(20, -1), (28, 1), (30, 3), (42, -3), (45, -2), (63, 2), (66, -1), (102, 1), (110, 1), (238, -1)] := by decide +kernel
private theorem minor_36 : bank.getD 36 [] = [(52, -2), (78, 8), (507, -2)] := by decide +kernel
private theorem minor_37 : bank.getD 37 [] = [(18, -3), (20, -1), (30, 3), (45, -2), (52, 1), (66, 2), (78, -2), (102, 3), (110, 1), (117, 3), (286, -1), (374, -2), (429, -1), (442, -1), (663, -1), (2431, 1)] := by decide +kernel

private def tail_38 : List (Nat × Poly) := []
private theorem value_38 : weighted bank tail_38 = [] := rfl
private def tail_37 : List (Nat × Poly) := (37, [(1, -6)]) :: tail_38
private theorem value_37 : weighted bank tail_37 = [(18, 18), (20, 6), (30, -18), (45, 12), (52, -6), (66, -12), (78, 12), (102, -18), (110, -6), (117, -18), (286, 6), (374, 12), (429, 6), (442, 6), (663, 6), (2431, -6)] := by
  change add (mul [(1, -6)] (bank.getD 37 [])) (weighted bank tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List (Nat × Poly) := (36, [(1, 2)]) :: tail_37
private theorem value_36 : weighted bank tail_36 = [(18, 18), (20, 6), (30, -18), (45, 12), (52, -10), (66, -12), (78, 28), (102, -18), (110, -6), (117, -18), (286, 6), (374, 12), (429, 6), (442, 6), (507, -4), (663, 6), (2431, -6)] := by
  change add (mul [(1, 2)] (bank.getD 36 [])) (weighted bank tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List (Nat × Poly) := (35, [(1, 4)]) :: tail_36
private theorem value_35 : weighted bank tail_35 = [(18, 18), (20, 2), (28, 4), (30, -6), (42, -12), (45, 4), (52, -10), (63, 8), (66, -16), (78, 28), (102, -14), (110, -2), (117, -18), (238, -4), (286, 6), (374, 12), (429, 6), (442, 6), (507, -4), (663, 6), (2431, -6)] := by
  change add (mul [(1, 4)] (bank.getD 35 [])) (weighted bank tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List (Nat × Poly) := (34, [(1, 1)]) :: tail_35
private theorem value_34 : weighted bank tail_34 = [(18, 18), (20, 2), (28, 4), (30, -6), (42, -12), (45, 4), (52, -10), (63, 8), (66, -16), (78, 33), (102, -14), (110, -2), (117, -18), (182, 1), (238, -4), (286, 2), (338, -1), (374, 12), (429, 6), (442, 6), (507, -5), (663, 6), (1859, 1), (2431, -6)] := by
  change add (mul [(1, 1)] (bank.getD 34 [])) (weighted bank tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List (Nat × Poly) := (33, [(1, -3)]) :: tail_34
private theorem value_33 : weighted bank tail_33 = [(18, 18), (20, 2), (28, 4), (30, -6), (42, -12), (45, 4), (52, -4), (63, 8), (66, -16), (78, 21), (102, -14), (110, -2), (117, -12), (182, 1), (238, -4), (242, 6), (286, -4), (338, -1), (507, 1), (578, 6), (1859, 1)] := by
  change add (mul [(1, -3)] (bank.getD 33 [])) (weighted bank tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List (Nat × Poly) := (32, [(1, 1)]) :: tail_33
private theorem value_32 : weighted bank tail_32 = [(18, 18), (20, 2), (28, 4), (30, -6), (42, -12), (45, 4), (52, -4), (63, 8), (66, -18), (78, 20), (102, -12), (117, -13), (130, -1), (170, -2), (182, 1), (195, -1), (238, -4), (242, 6), (286, -2), (429, 1), (442, -2), (507, 2), (578, 6), (1105, 1)] := by
  change add (mul [(1, 1)] (bank.getD 32 [])) (weighted bank tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List (Nat × Poly) := (31, [(1, 3)]) :: tail_32
private theorem value_31 : weighted bank tail_31 = [(12, 3), (18, 12), (20, -1), (27, 3), (28, 4), (42, -12), (45, 1), (52, -7), (63, 8), (66, -24), (78, 26), (99, -6), (102, -12), (110, 3), (117, -16), (130, -1), (165, 3), (170, 1), (182, 1), (195, -7), (238, -4), (242, 6), (255, 3), (286, 4), (363, 3), (429, 7), (442, -2), (507, 2), (578, 6), (935, -3), (1105, 1), (1573, -3)] := by
  change add (mul [(1, 3)] (bank.getD 31 [])) (weighted bank tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List (Nat × Poly) := (30, [(1, 1)]) :: tail_31
private theorem value_30 : weighted bank tail_30 = [(12, 3), (18, 16), (20, -1), (27, 2), (28, 4), (30, -3), (42, -12), (45, 2), (50, -1), (52, -7), (63, 8), (66, -24), (78, 25), (99, -6), (102, -16), (110, 5), (117, -17), (153, 1), (165, 2), (170, 3), (182, 1), (195, -6), (238, -4), (242, 6), (255, 3), (286, 2), (363, 3), (429, 8), (507, 2), (578, 6), (935, -3), (1573, -3)] := by
  change add (mul [(1, 1)] (bank.getD 30 [])) (weighted bank tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List (Nat × Poly) := (29, [(1, 4)]) :: tail_30
private theorem value_29 : weighted bank tail_29 = [(12, 3), (18, 16), (20, -5), (27, 2), (28, 4), (30, 9), (42, -12), (45, -6), (50, -1), (52, -3), (63, 8), (66, -28), (78, 13), (99, -2), (102, -12), (110, 5), (117, -9), (153, -3), (165, 2), (170, 7), (182, 1), (195, -6), (238, -4), (242, 14), (255, 3), (286, -2), (363, -1), (374, -8), (429, 8), (507, 2), (561, 4), (578, 6), (935, -3), (1573, -3)] := by
  change add (mul [(1, 4)] (bank.getD 29 [])) (weighted bank tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List (Nat × Poly) := (28, [(1, -2)]) :: tail_29
private theorem value_28 : weighted bank tail_28 = [(12, 3), (18, 16), (20, -5), (27, 2), (28, 4), (30, 15), (42, -12), (45, -6), (50, -1), (52, -3), (63, 8), (66, -32), (78, 7), (99, -2), (102, -8), (110, 5), (117, -9), (153, -3), (154, -4), (165, 2), (170, 3), (182, 1), (195, -6), (231, 2), (242, 14), (255, 3), (286, 2), (357, -2), (363, -1), (374, -8), (429, 8), (507, 2), (561, 4), (578, 6), (935, -3), (1573, -3)] := by
  change add (mul [(1, -2)] (bank.getD 28 [])) (weighted bank tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List (Nat × Poly) := (27, [(1, 4)]) :: tail_28
private theorem value_27 : weighted bank tail_27 = [(12, -1), (18, 20), (20, -1), (27, 2), (30, -1), (45, -6), (50, -1), (52, -3), (66, -12), (78, 7), (99, -2), (102, -8), (110, 5), (117, -9), (153, -3), (165, 2), (170, 3), (182, 1), (195, -6), (231, 2), (242, 6), (255, 3), (286, 2), (357, -2), (363, -1), (374, -8), (429, 8), (507, 2), (561, 4), (578, 6), (935, -3), (1573, -3)] := by
  change add (mul [(1, 4)] (bank.getD 27 [])) (weighted bank tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List (Nat × Poly) := (26, [(1, 1)]) :: tail_27
private theorem value_26 : weighted bank tail_26 = [(12, -1), (18, 20), (20, -1), (27, 2), (30, -1), (42, -1), (45, -7), (52, -3), (63, 1), (66, -12), (78, 8), (99, -2), (102, -8), (110, 3), (117, -9), (153, -3), (154, 2), (165, 3), (170, 3), (195, -6), (231, 1), (242, 6), (255, 3), (286, 2), (357, -2), (363, -1), (374, -8), (429, 8), (507, 2), (561, 4), (578, 6), (935, -3), (1573, -3)] := by
  change add (mul [(1, 1)] (bank.getD 26 [])) (weighted bank tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List (Nat × Poly) := (25, [(1, 2)]) :: tail_26
private theorem value_25 : weighted bank tail_25 = [(12, -1), (18, 20), (20, -1), (27, 2), (30, -9), (42, 3), (45, -7), (50, 4), (52, -3), (63, 1), (66, -12), (70, -4), (78, 12), (98, 4), (99, -2), (102, -8), (105, 2), (110, 3), (117, -9), (130, -4), (147, -2), (153, -3), (154, 2), (165, 3), (170, 3), (182, -4), (195, -4), (231, 1), (242, 6), (255, 3), (286, 2), (338, 4), (357, -2), (363, -1), (374, -8), (429, 8), (561, 4), (578, 6), (935, -3), (1573, -3)] := by
  change add (mul [(1, 2)] (bank.getD 25 [])) (weighted bank tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List (Nat × Poly) := (24, [(1, 3)]) :: tail_25
private theorem value_24 : weighted bank tail_24 = [(12, -7), (18, 32), (20, -1), (27, -10), (30, -9), (42, 3), (45, -7), (50, 4), (52, -3), (63, 1), (66, -6), (70, -4), (78, 12), (98, 4), (99, 4), (102, -2), (105, 2), (110, 3), (117, -9), (130, -4), (147, -2), (153, 3), (154, 2), (165, 3), (170, 3), (182, -4), (195, -4), (231, 1), (255, 3), (286, 2), (338, 4), (357, -2), (363, -1), (374, 4), (429, 8), (561, -2), (935, -3), (1573, -3)] := by
  change add (mul [(1, 3)] (bank.getD 24 [])) (weighted bank tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List (Nat × Poly) := (23, [(1, 2)]) :: tail_24
private theorem value_23 : weighted bank tail_23 = [(12, -5), (18, 26), (20, -1), (27, -6), (30, -9), (42, 3), (45, -7), (50, 4), (52, -3), (63, 1), (66, -10), (70, -4), (78, 12), (98, 4), (99, 6), (105, 2), (110, 3), (117, -9), (130, -4), (147, -2), (153, 1), (154, 2), (165, 3), (170, 3), (182, -4), (195, -4), (231, 1), (242, 4), (255, 3), (286, 2), (338, 4), (357, -2), (363, -3), (429, 8), (935, -3), (1573, -3)] := by
  change add (mul [(1, 2)] (bank.getD 23 [])) (weighted bank tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List (Nat × Poly) := (22, [(1, 2)]) :: tail_23
private theorem value_22 : weighted bank tail_22 = [(12, -5), (18, 24), (20, -1), (27, -8), (30, -7), (42, 3), (45, -5), (50, 4), (52, -3), (63, 1), (66, -14), (70, -4), (78, 14), (98, 4), (99, 8), (102, 4), (105, 2), (110, -1), (117, -7), (130, -4), (147, -2), (153, 1), (154, 2), (165, 3), (170, 7), (182, -4), (195, -4), (231, 1), (242, 4), (255, 1), (286, 6), (338, 4), (357, -2), (363, -3), (429, 6), (442, -4), (935, -3), (1573, -3)] := by
  change add (mul [(1, 2)] (bank.getD 22 [])) (weighted bank tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List (Nat × Poly) := (21, [(1, 3)]) :: tail_22
private theorem value_21 : weighted bank tail_21 = [(12, -2), (18, 18), (20, 2), (27, -5), (30, -13), (42, 3), (45, 4), (50, 4), (52, -6), (63, 1), (66, -20), (70, -4), (78, 20), (98, 4), (99, 2), (102, 4), (105, 2), (110, -4), (117, -10), (130, -4), (147, -2), (153, 1), (154, 2), (170, 4), (182, -4), (195, -4), (231, 1), (242, 4), (255, -2), (286, 12), (338, 4), (357, -2), (429, 12), (442, -4), (1573, -6)] := by
  change add (mul [(1, 3)] (bank.getD 21 [])) (weighted bank tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List (Nat × Poly) := (20, [(1, 4)]) :: tail_21
private theorem value_20 : weighted bank tail_20 = [(12, -2), (18, 30), (20, 2), (27, -5), (30, -13), (42, 3), (45, 4), (50, 4), (52, -6), (63, 1), (66, -20), (70, -4), (78, 16), (98, 4), (99, 2), (102, -4), (105, 2), (110, -4), (117, -14), (130, -4), (147, -2), (153, 1), (154, 10), (170, 4), (182, -4), (195, -4), (231, -3), (238, -8), (242, 4), (255, -2), (286, 4), (338, 4), (357, 2), (429, 16), (442, 4), (1573, -6)] := by
  change add (mul [(1, 4)] (bank.getD 20 [])) (weighted bank tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List (Nat × Poly) := (19, [(1, -6)]) :: tail_20
private theorem value_19 : weighted bank tail_19 = [(12, -2), (18, 66), (20, 2), (27, -11), (30, -37), (42, -9), (45, 4), (50, -8), (52, -6), (63, 1), (66, -20), (70, 8), (75, 6), (78, 4), (98, 4), (99, 2), (102, -4), (105, 2), (110, -4), (117, -14), (130, 8), (147, -2), (153, 1), (154, 10), (170, 4), (182, -16), (195, -4), (231, -3), (238, -8), (242, 4), (255, -2), (273, 6), (286, 4), (338, 4), (357, 2), (429, 16), (442, 4), (1573, -6)] := by
  change add (mul [(1, -6)] (bank.getD 19 [])) (weighted bank tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List (Nat × Poly) := (18, [(1, -3)]) :: tail_19
private theorem value_18 : weighted bank tail_18 = [(12, -2), (18, 72), (20, 2), (27, -11), (28, 6), (30, -37), (42, -27), (45, 4), (50, -8), (52, -6), (63, 1), (66, -32), (70, 8), (75, 6), (78, 4), (98, 4), (99, 2), (102, -4), (105, 2), (110, -4), (117, -14), (130, 8), (147, 4), (153, 1), (154, 4), (170, 4), (182, -16), (195, -4), (231, -3), (238, -8), (242, 10), (255, -2), (273, 6), (286, 4), (338, 4), (357, 2), (429, 16), (442, 4), (1573, -6)] := by
  change add (mul [(1, -3)] (bank.getD 18 [])) (weighted bank tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List (Nat × Poly) := (17, [(1, -2)]) :: tail_18
private theorem value_17 : weighted bank tail_17 = [(12, -2), (18, 68), (20, 2), (27, -11), (28, 6), (30, -35), (42, -31), (45, 2), (50, -8), (52, -6), (63, 3), (66, -32), (70, 8), (75, 6), (78, 6), (98, 4), (99, 2), (105, 2), (110, -8), (117, -12), (130, 8), (147, 4), (153, 1), (154, 4), (165, 2), (170, 4), (182, -16), (195, -4), (231, -3), (238, -4), (242, 10), (255, -2), (273, 6), (286, 8), (338, 4), (429, 14), (1573, -6)] := by
  change add (mul [(1, -2)] (bank.getD 17 [])) (weighted bank tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List (Nat × Poly) := (16, [(1, 6)]) :: tail_17
private theorem value_16 : weighted bank tail_16 = [(12, -8), (18, 74), (20, 2), (27, -11), (30, -35), (42, -13), (45, 2), (50, -8), (63, -9), (66, -2), (70, 8), (75, 6), (78, -6), (98, 4), (99, 2), (105, 2), (110, -8), (117, -6), (130, 8), (147, 4), (153, 1), (154, 10), (165, 2), (170, 4), (182, -16), (195, -4), (231, -3), (238, -4), (242, -2), (255, -2), (273, 6), (286, -4), (338, 4), (429, 2)] := by
  change add (mul [(1, 6)] (bank.getD 16 [])) (weighted bank tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List (Nat × Poly) := (15, [(1, 1)]) :: tail_16
private theorem value_15 : weighted bank tail_15 = [(12, -7), (18, 72), (20, 1), (27, -10), (28, -1), (30, -32), (42, -11), (45, 2), (50, -8), (63, -10), (66, -4), (70, 8), (75, 6), (78, -6), (98, 4), (110, -7), (117, -6), (130, 8), (147, 4), (153, 1), (154, 12), (165, 2), (170, 4), (182, -16), (195, -4), (231, -1), (238, -4), (242, -2), (255, -2), (273, 6), (286, -4), (338, 4), (363, 1), (429, 2), (847, -1)] := by
  change add (mul [(1, 1)] (bank.getD 15 [])) (weighted bank tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List (Nat × Poly) := (14, [(1, -1)]) :: tail_15
private theorem value_14 : weighted bank tail_14 = [(12, -7), (18, 69), (20, 1), (27, -10), (28, -1), (30, -32), (42, -11), (45, 2), (50, -8), (63, -10), (66, -6), (70, 8), (75, 6), (78, -6), (98, 4), (99, 1), (102, 4), (110, -7), (117, -6), (130, 8), (147, 4), (154, 12), (165, 2), (170, 4), (182, -16), (195, -4), (231, -1), (238, -4), (242, -2), (255, -2), (273, 6), (286, -4), (338, 4), (363, 1), (429, 2), (847, -1)] := by
  change add (mul [(1, -1)] (bank.getD 14 [])) (weighted bank tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List (Nat × Poly) := (13, [(1, -8)]) :: tail_14
private theorem value_13 : weighted bank tail_13 = [(12, -7), (18, 53), (20, 1), (27, -10), (28, -1), (42, -27), (45, -6), (50, -8), (63, -2), (66, -6), (70, 8), (75, 6), (78, -22), (98, 4), (99, 1), (102, 4), (110, -7), (117, 2), (130, 8), (147, 4), (154, 12), (165, 2), (170, 4), (182, -16), (195, -4), (231, -1), (238, -4), (242, -2), (255, -2), (273, 6), (286, -4), (338, 4), (363, 1), (429, 2), (847, -1)] := by
  change add (mul [(1, -8)] (bank.getD 13 [])) (weighted bank tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List (Nat × Poly) := (12, [(1, -2)]) :: tail_13
private theorem value_12 : weighted bank tail_12 = [(12, -7), (18, 49), (20, 1), (27, -10), (28, -1), (30, -4), (42, -19), (45, -4), (50, -8), (63, -4), (66, -6), (70, 8), (75, 6), (78, -26), (98, 4), (99, 1), (102, 4), (110, -7), (117, 4), (130, 8), (147, 4), (154, 12), (165, 2), (170, 4), (182, -16), (195, -4), (231, -1), (238, -4), (242, -2), (255, -2), (273, 6), (286, -4), (338, 4), (363, 1), (429, 2), (847, -1)] := by
  change add (mul [(1, -2)] (bank.getD 12 [])) (weighted bank tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List (Nat × Poly) := (11, [(1, 2)]) :: tail_12
private theorem value_11 : weighted bank tail_11 = [(12, -7), (18, 49), (20, 1), (27, -10), (28, -1), (30, -8), (42, -23), (45, -4), (50, -12), (63, -4), (66, -6), (70, 12), (75, 8), (78, -18), (99, 1), (102, 4), (110, -7), (117, 4), (130, 12), (147, 6), (154, 12), (165, 2), (170, 4), (182, -12), (195, -6), (231, -1), (238, -4), (242, -2), (255, -2), (273, 4), (286, -4), (363, 1), (429, 2), (847, -1)] := by
  change add (mul [(1, 2)] (bank.getD 11 [])) (weighted bank tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List (Nat × Poly) := (10, [(1, 6)]) :: tail_11
private theorem value_10 : weighted bank tail_10 = [(12, -7), (18, 37), (20, 1), (27, -10), (28, -1), (30, -20), (42, -35), (45, 2), (50, -12), (63, 2), (66, -6), (70, 12), (75, 8), (78, 6), (99, 1), (102, 4), (110, -7), (117, -2), (130, 12), (147, 6), (154, 12), (165, 2), (170, 4), (182, -12), (195, -6), (231, -1), (238, -4), (242, -2), (255, -2), (273, 4), (286, -4), (363, 1), (429, 2), (847, -1)] := by
  change add (mul [(1, 6)] (bank.getD 10 [])) (weighted bank tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List (Nat × Poly) := (9, [(1, -1)]) :: tail_10
private theorem value_9 : weighted bank tail_9 = [(12, -5), (18, 33), (20, 1), (27, -8), (28, -1), (30, -20), (42, -35), (45, 2), (50, -12), (63, 2), (66, -12), (70, 12), (75, 8), (78, 6), (99, 1), (102, 4), (110, -7), (117, -2), (130, 12), (147, 6), (154, 12), (165, 2), (170, 4), (182, -12), (195, -6), (231, -1), (238, -4), (255, -2), (273, 4), (286, -4), (363, 1), (429, 2), (847, -1)] := by
  change add (mul [(1, -1)] (bank.getD 9 [])) (weighted bank tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List (Nat × Poly) := (8, [(1, 2)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(12, -5), (18, 27), (20, 1), (27, -8), (28, -1), (30, -20), (42, -29), (45, 2), (50, -12), (63, 2), (66, -8), (70, 12), (75, 8), (78, 4), (99, 1), (102, 4), (110, -7), (130, 12), (147, 6), (154, 8), (165, 2), (170, 4), (182, -12), (195, -6), (231, -1), (238, -4), (255, -2), (273, 4), (363, 1), (847, -1)] := by
  change add (mul [(1, 2)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(1, 2)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(12, -5), (18, 29), (20, 1), (27, -6), (28, -1), (30, -20), (42, -31), (45, 2), (50, -12), (66, -4), (70, 12), (75, 8), (78, 4), (99, -1), (110, -3), (130, 12), (147, 6), (154, 4), (182, -12), (195, -6), (231, 1), (273, 4), (363, 1), (847, -1)] := by
  change add (mul [(1, 2)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, 1)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(12, -6), (18, 31), (27, -7), (30, -17), (42, -33), (50, -12), (63, 1), (66, -2), (70, 12), (75, 8), (78, 4), (99, 1), (110, -2), (130, 12), (147, 6), (154, 2), (182, -12), (195, -6), (231, -1), (273, 4)] := by
  change add (mul [(1, 1)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 1)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(12, -6), (18, 30), (27, -6), (30, -20), (42, -32), (50, -12), (70, 12), (75, 8), (78, 4), (130, 12), (147, 6), (182, -12), (195, -6), (273, 4)] := by
  change add (mul [(1, 1)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 2)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, -6), (18, 26), (27, -6), (30, -20), (42, -24), (50, -12), (70, 12), (75, 8), (78, 12), (98, -4), (130, 12), (147, 6), (182, -4), (195, -6), (338, -4)] := by
  change add (mul [(1, 2)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -6)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, -6), (18, -10), (30, -8), (50, -12), (75, 8), (78, 24), (98, 8), (130, 24), (182, -16), (195, -12), (338, -4)] := by
  change add (mul [(1, -6)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -2)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, -6), (18, -6), (30, -16), (50, -8), (75, 8), (78, 16), (98, 8), (130, 16), (182, -16), (195, -8)] := by
  change add (mul [(1, -2)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -8)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, -6), (18, 10), (30, -16), (42, -16), (50, 8), (70, -16), (98, 8), (105, 8)] := by
  change add (mul [(1, -8)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 4)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, -6), (18, 2)] := by
  change add (mul [(1, 4)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (1, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (1, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 7, word := 0x6449b61663281000, codes := codes, equations := [equation] }

theorem checked : system.checkedAt 7 = true := by
  change (system.factorBounds && (equation.checked bank && true)) = true
  rw [equation_checked] <;> decide +kernel

theorem target_value (x : Fin 7 → ℝ) :
    eval (assign x) target = (((1 : ℝ) * (x 1)) + ((-3 : ℝ) * (x 0))) := by
  simp only [target, eval_add, eval_mul, eval_constant,
    key_value (by decide : 7 ≤ 8) x (0 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (1 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (2 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (3 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (4 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (5 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (6 : Fin 7)] <;> norm_num <;> ring

theorem forced (p : Fin 7 → Plane) (hp : Function.Injective p)
    (x : Fin 7 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) =
      x (colour (k := 7) 0x6449b61663281000 i j)) :
    (((1 : ℝ) * (x 1)) + ((-3 : ℝ) * (x 0))) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 7)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Length1

#print axioms Length1.checked
#print axioms Length1.target_value
#print axioms Length1.forced

namespace Length2

private abbrev tbl := table 7 7 0x6449b61663281000
private def codes : List Nat := [0x3213210, 0x3216210, 0x6216210, 0x3214310, 0x4314310, 0x3215310, 0x6215310, 0x4315310, 0x5315310, 0x3216310, 0x5216310, 0x6216310, 0x4316310, 0x5316310, 0x5315410, 0x6315410, 0x5415410, 0x6216410, 0x5316410, 0x5216510, 0x6216510, 0x6316510, 0x6516510, 0x5315320, 0x6315320, 0x6415320, 0x6515320, 0x5216520, 0x6216520, 0x6526520, 0x6515430, 0x5435430, 0x5416530]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (add (add (mul (constant (3)) (indeterminate (primeKey 2))) (mul (constant (-1)) (indeterminate (primeKey 6)))) (mul (constant (1)) (indeterminate (primeKey 0))))

private theorem minor_0 : bank.getD 0 [] = [(18, -2), (30, 4), (42, 4), (50, -2), (70, 4), (98, -2), (105, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, -2), (42, 2), (50, -2), (70, 2), (75, 1), (78, 2), (105, -1), (130, 2), (182, -2), (195, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -2), (30, 4), (50, -2), (78, 4), (130, 4), (195, -2), (338, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, 6), (27, -1), (30, -2), (42, -4), (70, 2), (78, -2), (98, -2), (130, -2), (147, 1), (182, 2), (195, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(18, -2), (42, 4), (78, 4), (98, -2), (182, 4), (273, -2), (338, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(18, -1), (27, 1), (30, -3), (42, 1), (63, -1), (66, 2), (99, -1), (110, 2), (154, -2), (231, 1)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(18, 1), (27, 1), (42, -1), (63, -1), (66, 2), (99, -1), (102, -2), (110, 2), (154, -2), (165, -1), (170, -2), (231, 1), (238, 2), (255, 1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(18, -3), (42, 3), (66, 2), (78, -1), (117, 1), (154, -2), (286, 2), (429, -1)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(12, -2), (18, 4), (27, -2), (66, 6), (242, -2)] := by decide +kernel
private theorem minor_9 : bank.getD 9 [] = [(18, -2), (30, -2), (42, -2), (45, 1), (63, 1), (78, 4), (117, -1)] := by decide +kernel
private theorem minor_10 : bank.getD 10 [] = [(18, 2), (30, 2), (42, -1), (45, -1), (63, -1), (78, -1), (102, -2), (117, 1), (154, -2), (170, -2), (231, 1), (238, 2), (255, 1), (286, 2), (429, -1)] := by decide +kernel
private theorem minor_11 : bank.getD 11 [] = [(18, 2), (30, 2), (42, -4), (45, -1), (63, 1), (78, 2), (117, -1)] := by decide +kernel
private theorem minor_12 : bank.getD 12 [] = [(18, 2), (30, -4), (42, 2), (45, 1), (63, -1), (78, 2), (117, -1)] := by decide +kernel
private theorem minor_13 : bank.getD 13 [] = [(18, 3), (66, 2), (99, -1), (102, -4), (153, 1)] := by decide +kernel
private theorem minor_14 : bank.getD 14 [] = [(12, -1), (18, 1), (28, -1), (42, 3), (52, 1), (63, -2), (66, 5), (78, -2), (117, 1), (154, 1), (242, -2), (286, -2), (429, -2), (1573, 1)] := by decide +kernel
private theorem minor_15 : bank.getD 15 [] = [(18, 2), (30, -1), (42, 2), (45, 1), (63, -1), (78, -1), (102, -2), (110, 2), (117, -1), (165, -1), (238, -2), (286, -2), (357, 1), (429, 1), (442, 2)] := by decide +kernel
private theorem minor_16 : bank.getD 16 [] = [(18, -2), (28, -2), (42, 6), (66, 4), (147, -2), (154, 2), (242, -2)] := by decide +kernel
private theorem minor_17 : bank.getD 17 [] = [(18, -6), (27, 1), (30, 4), (42, 2), (50, 2), (70, -2), (75, -1), (78, 2), (130, -2), (182, 2), (273, -1)] := by decide +kernel
private theorem minor_18 : bank.getD 18 [] = [(18, 3), (78, -1), (102, -2), (117, -1), (154, 2), (231, -1), (238, -2), (286, -2), (357, 1), (429, 1), (442, 2)] := by decide +kernel
private theorem minor_19 : bank.getD 19 [] = [(12, 1), (18, -2), (20, 1), (27, 1), (30, -2), (45, 3), (52, -1), (66, -2), (78, 2), (99, -2), (110, -1), (117, -1), (165, -1), (170, -1), (255, -1), (286, 2), (363, 1), (429, 2), (935, 1), (1573, -1)] := by decide +kernel
private theorem minor_20 : bank.getD 20 [] = [(18, -1), (27, -1), (30, 1), (45, 1), (66, -2), (78, 1), (99, 1), (102, 2), (110, -2), (117, 1), (170, 2), (255, -1), (286, 2), (429, -1), (442, -2)] := by decide +kernel
private theorem minor_21 : bank.getD 21 [] = [(18, -3), (27, 2), (66, 2), (99, -1), (102, 2), (153, -1)] := by decide +kernel
private theorem minor_22 : bank.getD 22 [] = [(12, -2), (18, 4), (27, -4), (66, 2), (99, 2), (102, 2), (153, 2), (242, -2), (374, 4), (561, -2), (578, -2)] := by decide +kernel
private theorem minor_23 : bank.getD 23 [] = [(12, -1), (18, 1), (20, 1), (28, -1), (30, -4), (42, 3), (63, -2), (66, 5), (154, 1), (242, -2)] := by decide +kernel
private theorem minor_24 : bank.getD 24 [] = [(30, -3), (66, 2), (78, 3), (102, -2), (154, 2), (170, 2), (231, -1), (238, -2), (286, -2), (357, 1)] := by decide +kernel
private theorem minor_25 : bank.getD 25 [] = [(30, -3), (66, 4), (78, 3), (99, -1), (102, -4), (130, 1), (153, 1), (170, 2), (195, 1), (286, -4), (338, -1), (442, 2), (507, -1), (1105, -1), (1859, 1)] := by decide +kernel
private theorem minor_26 : bank.getD 26 [] = [(20, -1), (30, 3), (45, -2), (52, 1), (66, -1), (78, -3), (99, 1), (102, 1), (117, 2), (153, -1), (170, 1), (242, 2), (286, -1), (363, -1), (374, -2), (561, 1)] := by decide +kernel
private theorem minor_27 : bank.getD 27 [] = [(12, 1), (18, -2), (20, -1), (27, 1), (30, 2), (45, -1), (52, -1), (66, -2), (78, 2), (99, -2), (110, 1), (117, -1), (165, 1), (170, 1), (195, -2), (255, 1), (286, 2), (363, 1), (429, 2), (935, -1), (1573, -1)] := by decide +kernel
private theorem minor_28 : bank.getD 28 [] = [(66, -2), (78, -1), (102, 2), (110, 2), (117, -1), (130, -1), (170, -2), (195, -1), (286, 2), (338, 1), (429, 1), (442, -2), (507, 1), (1105, 1), (1859, -1)] := by decide +kernel
private theorem minor_29 : bank.getD 29 [] = [(52, -2), (78, 4), (117, -2), (242, -2), (286, 2), (374, 4), (429, 2), (442, 2), (507, -2), (578, -2), (663, 2), (2431, -2)] := by decide +kernel
private theorem minor_30 : bank.getD 30 [] = [(20, -1), (28, 1), (30, 3), (42, -3), (45, -2), (63, 2), (66, -1), (102, 1), (110, 1), (238, -1)] := by decide +kernel
private theorem minor_31 : bank.getD 31 [] = [(52, -2), (78, 8), (507, -2)] := by decide +kernel
private theorem minor_32 : bank.getD 32 [] = [(18, -3), (20, -1), (30, 3), (45, -2), (52, 1), (66, 2), (78, -2), (102, 3), (110, 1), (117, 3), (286, -1), (374, -2), (429, -1), (442, -1), (663, -1), (2431, 1)] := by decide +kernel

private def tail_33 : List (Nat × Poly) := []
private theorem value_33 : weighted bank tail_33 = [] := rfl
private def tail_32 : List (Nat × Poly) := (32, [(1, 2)]) :: tail_33
private theorem value_32 : weighted bank tail_32 = [(18, -6), (20, -2), (30, 6), (45, -4), (52, 2), (66, 4), (78, -4), (102, 6), (110, 2), (117, 6), (286, -2), (374, -4), (429, -2), (442, -2), (663, -2), (2431, 2)] := by
  change add (mul [(1, 2)] (bank.getD 32 [])) (weighted bank tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List (Nat × Poly) := (31, [(1, -1)]) :: tail_32
private theorem value_31 : weighted bank tail_31 = [(18, -6), (20, -2), (30, 6), (45, -4), (52, 4), (66, 4), (78, -12), (102, 6), (110, 2), (117, 6), (286, -2), (374, -4), (429, -2), (442, -2), (507, 2), (663, -2), (2431, 2)] := by
  change add (mul [(1, -1)] (bank.getD 31 [])) (weighted bank tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List (Nat × Poly) := (30, [(1, -2)]) :: tail_31
private theorem value_30 : weighted bank tail_30 = [(18, -6), (28, -2), (42, 6), (52, 4), (63, -4), (66, 6), (78, -12), (102, 4), (117, 6), (238, 2), (286, -2), (374, -4), (429, -2), (442, -2), (507, 2), (663, -2), (2431, 2)] := by
  change add (mul [(1, -2)] (bank.getD 30 [])) (weighted bank tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List (Nat × Poly) := (29, [(1, 1)]) :: tail_30
private theorem value_29 : weighted bank tail_29 = [(18, -6), (28, -2), (42, 6), (52, 2), (63, -4), (66, 6), (78, -8), (102, 4), (117, 4), (238, 2), (242, -2), (578, -2)] := by
  change add (mul [(1, 1)] (bank.getD 29 [])) (weighted bank tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List (Nat × Poly) := (28, [(1, 1)]) :: tail_29
private theorem value_28 : weighted bank tail_28 = [(18, -6), (28, -2), (42, 6), (52, 2), (63, -4), (66, 4), (78, -9), (102, 6), (110, 2), (117, 3), (130, -1), (170, -2), (195, -1), (238, 2), (242, -2), (286, 2), (338, 1), (429, 1), (442, -2), (507, 1), (578, -2), (1105, 1), (1859, -1)] := by
  change add (mul [(1, 1)] (bank.getD 28 [])) (weighted bank tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List (Nat × Poly) := (27, [(1, -1)]) :: tail_28
private theorem value_27 : weighted bank tail_27 = [(12, -1), (18, -4), (20, 1), (27, -1), (28, -2), (30, -2), (42, 6), (45, 1), (52, 3), (63, -4), (66, 6), (78, -11), (99, 2), (102, 6), (110, 1), (117, 4), (130, -1), (165, -1), (170, -3), (195, 1), (238, 2), (242, -2), (255, -1), (338, 1), (363, -1), (429, -1), (442, -2), (507, 1), (578, -2), (935, 1), (1105, 1), (1573, 1), (1859, -1)] := by
  change add (mul [(1, -1)] (bank.getD 27 [])) (weighted bank tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List (Nat × Poly) := (26, [(1, -2)]) :: tail_27
private theorem value_26 : weighted bank tail_26 = [(12, -1), (18, -4), (20, 3), (27, -1), (28, -2), (30, -8), (42, 6), (45, 5), (52, 1), (63, -4), (66, 8), (78, -5), (102, 4), (110, 1), (130, -1), (153, 2), (165, -1), (170, -5), (195, 1), (238, 2), (242, -6), (255, -1), (286, 2), (338, 1), (363, 1), (374, 4), (429, -1), (442, -2), (507, 1), (561, -2), (578, -2), (935, 1), (1105, 1), (1573, 1), (1859, -1)] := by
  change add (mul [(1, -2)] (bank.getD 26 [])) (weighted bank tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List (Nat × Poly) := (25, [(1, 1)]) :: tail_26
private theorem value_25 : weighted bank tail_25 = [(12, -1), (18, -4), (20, 3), (27, -1), (28, -2), (30, -11), (42, 6), (45, 5), (52, 1), (63, -4), (66, 12), (78, -2), (99, -1), (110, 1), (153, 3), (165, -1), (170, -3), (195, 2), (238, 2), (242, -6), (255, -1), (286, -2), (363, 1), (374, 4), (429, -1), (561, -2), (578, -2), (935, 1), (1573, 1)] := by
  change add (mul [(1, 1)] (bank.getD 25 [])) (weighted bank tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List (Nat × Poly) := (24, [(1, 1)]) :: tail_25
private theorem value_24 : weighted bank tail_24 = [(12, -1), (18, -4), (20, 3), (27, -1), (28, -2), (30, -14), (42, 6), (45, 5), (52, 1), (63, -4), (66, 14), (78, 1), (99, -1), (102, -2), (110, 1), (153, 3), (154, 2), (165, -1), (170, -1), (195, 2), (231, -1), (242, -6), (255, -1), (286, -4), (357, 1), (363, 1), (374, 4), (429, -1), (561, -2), (578, -2), (935, 1), (1573, 1)] := by
  change add (mul [(1, 1)] (bank.getD 24 [])) (weighted bank tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List (Nat × Poly) := (23, [(1, -2)]) :: tail_24
private theorem value_23 : weighted bank tail_23 = [(12, 1), (18, -6), (20, 1), (27, -1), (30, -6), (45, 5), (52, 1), (66, 4), (78, 1), (99, -1), (102, -2), (110, 1), (153, 3), (165, -1), (170, -1), (195, 2), (231, -1), (242, -2), (255, -1), (286, -4), (357, 1), (363, 1), (374, 4), (429, -1), (561, -2), (578, -2), (935, 1), (1573, 1)] := by
  change add (mul [(1, -2)] (bank.getD 23 [])) (weighted bank tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List (Nat × Poly) := (22, [(1, -1)]) :: tail_23
private theorem value_22 : weighted bank tail_22 = [(12, 3), (18, -10), (20, 1), (27, 3), (30, -6), (45, 5), (52, 1), (66, 2), (78, 1), (99, -3), (102, -4), (110, 1), (153, 1), (165, -1), (170, -1), (195, 2), (231, -1), (255, -1), (286, -4), (357, 1), (363, 1), (429, -1), (935, 1), (1573, 1)] := by
  change add (mul [(1, -1)] (bank.getD 22 [])) (weighted bank tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List (Nat × Poly) := (21, [(1, 2)]) :: tail_22
private theorem value_21 : weighted bank tail_21 = [(12, 3), (18, -16), (20, 1), (27, 7), (30, -6), (45, 5), (52, 1), (66, 6), (78, 1), (99, -5), (110, 1), (153, -1), (165, -1), (170, -1), (195, 2), (231, -1), (255, -1), (286, -4), (357, 1), (363, 1), (429, -1), (935, 1), (1573, 1)] := by
  change add (mul [(1, 2)] (bank.getD 21 [])) (weighted bank tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List (Nat × Poly) := (20, [(1, -1)]) :: tail_21
private theorem value_20 : weighted bank tail_20 = [(12, 3), (18, -15), (20, 1), (27, 8), (30, -7), (45, 4), (52, 1), (66, 8), (99, -6), (102, -2), (110, 3), (117, -1), (153, -1), (165, -1), (170, -3), (195, 2), (231, -1), (286, -6), (357, 1), (363, 1), (442, 2), (935, 1), (1573, 1)] := by
  change add (mul [(1, -1)] (bank.getD 20 [])) (weighted bank tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List (Nat × Poly) := (19, [(1, -1)]) :: tail_20
private theorem value_19 : weighted bank tail_19 = [(12, 2), (18, -13), (27, 7), (30, -5), (45, 1), (52, 2), (66, 10), (78, -2), (99, -4), (102, -2), (110, 4), (153, -1), (170, -2), (195, 2), (231, -1), (255, 1), (286, -8), (357, 1), (429, -2), (442, 2), (1573, 2)] := by
  change add (mul [(1, -1)] (bank.getD 19 [])) (weighted bank tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List (Nat × Poly) := (18, [(1, -4)]) :: tail_19
private theorem value_18 : weighted bank tail_18 = [(12, 2), (18, -25), (27, 7), (30, -5), (45, 1), (52, 2), (66, 10), (78, 2), (99, -4), (102, 6), (110, 4), (117, 4), (153, -1), (154, -8), (170, -2), (195, 2), (231, 3), (238, 8), (255, 1), (357, -3), (429, -6), (442, -6), (1573, 2)] := by
  change add (mul [(1, -4)] (bank.getD 18 [])) (weighted bank tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List (Nat × Poly) := (17, [(1, 2)]) :: tail_18
private theorem value_17 : weighted bank tail_17 = [(12, 2), (18, -37), (27, 9), (30, 3), (42, 4), (45, 1), (50, 4), (52, 2), (66, 10), (70, -4), (75, -2), (78, 6), (99, -4), (102, 6), (110, 4), (117, 4), (130, -4), (153, -1), (154, -8), (170, -2), (182, 4), (195, 2), (231, 3), (238, 8), (255, 1), (273, -2), (357, -3), (429, -6), (442, -6), (1573, 2)] := by
  change add (mul [(1, 2)] (bank.getD 17 [])) (weighted bank tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List (Nat × Poly) := (16, [(1, 1)]) :: tail_17
private theorem value_16 : weighted bank tail_16 = [(12, 2), (18, -39), (27, 9), (28, -2), (30, 3), (42, 10), (45, 1), (50, 4), (52, 2), (66, 14), (70, -4), (75, -2), (78, 6), (99, -4), (102, 6), (110, 4), (117, 4), (130, -4), (147, -2), (153, -1), (154, -6), (170, -2), (182, 4), (195, 2), (231, 3), (238, 8), (242, -2), (255, 1), (273, -2), (357, -3), (429, -6), (442, -6), (1573, 2)] := by
  change add (mul [(1, 1)] (bank.getD 16 [])) (weighted bank tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List (Nat × Poly) := (15, [(1, 3)]) :: tail_16
private theorem value_15 : weighted bank tail_15 = [(12, 2), (18, -33), (27, 9), (28, -2), (42, 16), (45, 4), (50, 4), (52, 2), (63, -3), (66, 14), (70, -4), (75, -2), (78, 3), (99, -4), (110, 10), (117, 1), (130, -4), (147, -2), (153, -1), (154, -6), (165, -3), (170, -2), (182, 4), (195, 2), (231, 3), (238, 2), (242, -2), (255, 1), (273, -2), (286, -6), (429, -3), (1573, 2)] := by
  change add (mul [(1, 3)] (bank.getD 15 [])) (weighted bank tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List (Nat × Poly) := (14, [(1, -2)]) :: tail_15
private theorem value_14 : weighted bank tail_14 = [(12, 4), (18, -35), (27, 9), (42, 10), (45, 4), (50, 4), (63, 1), (66, 4), (70, -4), (75, -2), (78, 7), (99, -4), (110, 10), (117, -1), (130, -4), (147, -2), (153, -1), (154, -8), (165, -3), (170, -2), (182, 4), (195, 2), (231, 3), (238, 2), (242, 2), (255, 1), (273, -2), (286, -2), (429, 1)] := by
  change add (mul [(1, -2)] (bank.getD 14 [])) (weighted bank tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List (Nat × Poly) := (13, [(1, 1)]) :: tail_14
private theorem value_13 : weighted bank tail_13 = [(12, 4), (18, -32), (27, 9), (42, 10), (45, 4), (50, 4), (63, 1), (66, 6), (70, -4), (75, -2), (78, 7), (99, -5), (102, -4), (110, 10), (117, -1), (130, -4), (147, -2), (154, -8), (165, -3), (170, -2), (182, 4), (195, 2), (231, 3), (238, 2), (242, 2), (255, 1), (273, -2), (286, -2), (429, 1)] := by
  change add (mul [(1, 1)] (bank.getD 13 [])) (weighted bank tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List (Nat × Poly) := (12, [(1, 2)]) :: tail_13
private theorem value_12 : weighted bank tail_12 = [(12, 4), (18, -28), (27, 9), (30, -8), (42, 14), (45, 6), (50, 4), (63, -1), (66, 6), (70, -4), (75, -2), (78, 11), (99, -5), (102, -4), (110, 10), (117, -3), (130, -4), (147, -2), (154, -8), (165, -3), (170, -2), (182, 4), (195, 2), (231, 3), (238, 2), (242, 2), (255, 1), (273, -2), (286, -2), (429, 1)] := by
  change add (mul [(1, 2)] (bank.getD 12 [])) (weighted bank tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List (Nat × Poly) := (11, [(1, 1)]) :: tail_12
private theorem value_11 : weighted bank tail_11 = [(12, 4), (18, -26), (27, 9), (30, -6), (42, 10), (45, 5), (50, 4), (66, 6), (70, -4), (75, -2), (78, 13), (99, -5), (102, -4), (110, 10), (117, -4), (130, -4), (147, -2), (154, -8), (165, -3), (170, -2), (182, 4), (195, 2), (231, 3), (238, 2), (242, 2), (255, 1), (273, -2), (286, -2), (429, 1)] := by
  change add (mul [(1, 1)] (bank.getD 11 [])) (weighted bank tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List (Nat × Poly) := (10, [(1, 2)]) :: tail_11
private theorem value_10 : weighted bank tail_10 = [(12, 4), (18, -22), (27, 9), (30, -2), (42, 8), (45, 3), (50, 4), (63, -2), (66, 6), (70, -4), (75, -2), (78, 11), (99, -5), (102, -8), (110, 10), (117, -2), (130, -4), (147, -2), (154, -12), (165, -3), (170, -6), (182, 4), (195, 2), (231, 5), (238, 6), (242, 2), (255, 3), (273, -2), (286, 2), (429, -1)] := by
  change add (mul [(1, 2)] (bank.getD 10 [])) (weighted bank tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List (Nat × Poly) := (9, [(1, -3)]) :: tail_10
private theorem value_9 : weighted bank tail_9 = [(12, 4), (18, -16), (27, 9), (30, 4), (42, 14), (50, 4), (63, -5), (66, 6), (70, -4), (75, -2), (78, -1), (99, -5), (102, -8), (110, 10), (117, 1), (130, -4), (147, -2), (154, -12), (165, -3), (170, -6), (182, 4), (195, 2), (231, 5), (238, 6), (242, 2), (255, 3), (273, -2), (286, 2), (429, -1)] := by
  change add (mul [(1, -3)] (bank.getD 9 [])) (weighted bank tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List (Nat × Poly) := (8, [(1, 1)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(12, 2), (18, -12), (27, 7), (30, 4), (42, 14), (50, 4), (63, -5), (66, 12), (70, -4), (75, -2), (78, -1), (99, -5), (102, -8), (110, 10), (117, 1), (130, -4), (147, -2), (154, -12), (165, -3), (170, -6), (182, 4), (195, 2), (231, 5), (238, 6), (255, 3), (273, -2), (286, 2), (429, -1)] := by
  change add (mul [(1, 1)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(1, -1)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(12, 2), (18, -9), (27, 7), (30, 4), (42, 11), (50, 4), (63, -5), (66, 10), (70, -4), (75, -2), (99, -5), (102, -8), (110, 10), (130, -4), (147, -2), (154, -10), (165, -3), (170, -6), (182, 4), (195, 2), (231, 5), (238, 6), (255, 3), (273, -2)] := by
  change add (mul [(1, -1)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, -3)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(12, 2), (18, -12), (27, 4), (30, 4), (42, 14), (50, 4), (63, -2), (66, 4), (70, -4), (75, -2), (99, -2), (102, -2), (110, 4), (130, -4), (147, -2), (154, -4), (182, 4), (195, 2), (231, 2), (273, -2)] := by
  change add (mul [(1, -3)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, -2)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(12, 2), (18, -10), (27, 2), (30, 10), (42, 12), (50, 4), (70, -4), (75, -2), (102, -2), (130, -4), (147, -2), (182, 4), (195, 2), (273, -2)] := by
  change add (mul [(1, -2)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -1)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, 2), (18, -8), (27, 2), (30, 10), (42, 8), (50, 4), (70, -4), (75, -2), (78, -4), (98, 2), (102, -2), (130, -4), (147, -2), (195, 2), (338, 2)] := by
  change add (mul [(1, -1)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 2)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, 2), (18, 4), (30, 6), (50, 4), (75, -2), (78, -8), (98, -2), (102, -2), (130, -8), (182, 4), (195, 4), (338, 2)] := by
  change add (mul [(1, 2)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 1)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 2), (18, 2), (30, 10), (50, 2), (75, -2), (78, -4), (98, -2), (102, -2), (130, -4), (182, 4), (195, 2)] := by
  change add (mul [(1, 1)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 2)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 2), (18, -2), (30, 10), (42, 4), (50, -2), (70, 4), (98, -2), (102, -2), (105, -2)] := by
  change add (mul [(1, 2)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -1)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 2), (30, 6), (102, -2)] := by
  change add (mul [(1, -1)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (1, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (1, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 7, word := 0x6449b61663281000, codes := codes, equations := [equation] }

theorem checked : system.checkedAt 7 = true := by
  change (system.factorBounds && (equation.checked bank && true)) = true
  rw [equation_checked] <;> decide +kernel

theorem target_value (x : Fin 7 → ℝ) :
    eval (assign x) target = ((((3 : ℝ) * (x 2)) + ((-1 : ℝ) * (x 6))) + ((1 : ℝ) * (x 0))) := by
  simp only [target, eval_add, eval_mul, eval_constant,
    key_value (by decide : 7 ≤ 8) x (0 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (1 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (2 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (3 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (4 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (5 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (6 : Fin 7)] <;> norm_num <;> ring

theorem forced (p : Fin 7 → Plane) (hp : Function.Injective p)
    (x : Fin 7 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) =
      x (colour (k := 7) 0x6449b61663281000 i j)) :
    ((((3 : ℝ) * (x 2)) + ((-1 : ℝ) * (x 6))) + ((1 : ℝ) * (x 0))) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 7)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Length2

#print axioms Length2.checked
#print axioms Length2.target_value
#print axioms Length2.forced

namespace Length3

private abbrev tbl := table 7 7 0x6449b61663281000
private def codes : List Nat := [0x3213210, 0x5215210, 0x3216210, 0x6216210, 0x3214310, 0x4314310, 0x5215310, 0x6215310, 0x4315310, 0x5315310, 0x3216310, 0x5216310, 0x6216310, 0x4316310, 0x5316310, 0x5215410, 0x5315410, 0x6315410, 0x5415410, 0x6216410, 0x5316410, 0x5216510, 0x6216510, 0x5316510, 0x6316510, 0x5416510, 0x6516510, 0x6314320, 0x6514320, 0x5315320, 0x6315320, 0x6415320, 0x6515320, 0x5416320, 0x5216520, 0x6216520, 0x5316520, 0x6526520, 0x4315430, 0x5315430, 0x5415430, 0x6515430, 0x5435430, 0x5416530]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (add (add (mul (constant (3)) (indeterminate (primeKey 3))) (mul (constant (1)) (indeterminate (primeKey 6)))) (mul (constant (-8)) (indeterminate (primeKey 0))))

private theorem minor_0 : bank.getD 0 [] = [(18, -2), (30, 4), (42, 4), (50, -2), (70, 4), (98, -2), (105, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -2), (30, 4), (45, -2), (75, -2), (110, 4), (165, 4), (605, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -2), (42, 2), (50, -2), (70, 2), (75, 1), (78, 2), (105, -1), (130, 2), (182, -2), (195, -1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, -2), (30, 4), (50, -2), (78, 4), (130, 4), (195, -2), (338, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(18, 6), (27, -1), (30, -2), (42, -4), (70, 2), (78, -2), (98, -2), (130, -2), (147, 1), (182, 2), (195, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(18, -2), (42, 4), (78, 4), (98, -2), (182, 4), (273, -2), (338, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(12, -1), (18, 2), (20, -1), (27, -1), (28, 1), (30, 3), (42, -2), (45, -2), (63, 1), (66, 2), (99, 2), (110, 1), (154, -2), (231, -2), (363, -1), (847, 1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(18, 1), (27, 1), (42, -1), (63, -1), (66, 2), (99, -1), (102, -2), (110, 2), (154, -2), (165, -1), (170, -2), (231, 1), (238, 2), (255, 1)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(18, -3), (42, 3), (66, 2), (78, -1), (117, 1), (154, -2), (286, 2), (429, -1)] := by decide +kernel
private theorem minor_9 : bank.getD 9 [] = [(12, -2), (18, 4), (27, -2), (66, 6), (242, -2)] := by decide +kernel
private theorem minor_10 : bank.getD 10 [] = [(18, -2), (30, -2), (42, -2), (45, 1), (63, 1), (78, 4), (117, -1)] := by decide +kernel
private theorem minor_11 : bank.getD 11 [] = [(18, 2), (30, 2), (42, -1), (45, -1), (63, -1), (78, -1), (102, -2), (117, 1), (154, -2), (170, -2), (231, 1), (238, 2), (255, 1), (286, 2), (429, -1)] := by decide +kernel
private theorem minor_12 : bank.getD 12 [] = [(18, 2), (30, 2), (42, -4), (45, -1), (63, 1), (78, 2), (117, -1)] := by decide +kernel
private theorem minor_13 : bank.getD 13 [] = [(18, 2), (30, -4), (42, 2), (45, 1), (63, -1), (78, 2), (117, -1)] := by decide +kernel
private theorem minor_14 : bank.getD 14 [] = [(18, 3), (66, 2), (99, -1), (102, -4), (153, 1)] := by decide +kernel
private theorem minor_15 : bank.getD 15 [] = [(12, 1), (18, -2), (20, -1), (27, 1), (28, -1), (30, 3), (42, 2), (63, -1), (66, -2), (99, -2), (105, -2), (110, 1), (154, 2), (231, 2), (363, 1), (847, -1)] := by decide +kernel
private theorem minor_16 : bank.getD 16 [] = [(12, -1), (18, 1), (28, -1), (42, 3), (52, 1), (63, -2), (66, 5), (78, -2), (117, 1), (154, 1), (242, -2), (286, -2), (429, -2), (1573, 1)] := by decide +kernel
private theorem minor_17 : bank.getD 17 [] = [(18, 2), (30, -1), (42, 2), (45, 1), (63, -1), (78, -1), (102, -2), (110, 2), (117, -1), (165, -1), (238, -2), (286, -2), (357, 1), (429, 1), (442, 2)] := by decide +kernel
private theorem minor_18 : bank.getD 18 [] = [(18, -2), (28, -2), (42, 6), (66, 4), (147, -2), (154, 2), (242, -2)] := by decide +kernel
private theorem minor_19 : bank.getD 19 [] = [(18, -6), (27, 1), (30, 4), (42, 2), (50, 2), (70, -2), (75, -1), (78, 2), (130, -2), (182, 2), (273, -1)] := by decide +kernel
private theorem minor_20 : bank.getD 20 [] = [(18, 3), (78, -1), (102, -2), (117, -1), (154, 2), (231, -1), (238, -2), (286, -2), (357, 1), (429, 1), (442, 2)] := by decide +kernel
private theorem minor_21 : bank.getD 21 [] = [(12, 1), (18, -2), (20, 1), (27, 1), (30, -2), (45, 3), (52, -1), (66, -2), (78, 2), (99, -2), (110, -1), (117, -1), (165, -1), (170, -1), (255, -1), (286, 2), (363, 1), (429, 2), (935, 1), (1573, -1)] := by decide +kernel
private theorem minor_22 : bank.getD 22 [] = [(18, -1), (27, -1), (30, 1), (45, 1), (66, -2), (78, 1), (99, 1), (102, 2), (110, -2), (117, 1), (170, 2), (255, -1), (286, 2), (429, -1), (442, -2)] := by decide +kernel
private theorem minor_23 : bank.getD 23 [] = [(12, 1), (18, -3), (27, 2), (66, -2), (99, 1), (102, 1), (153, -1), (242, 2), (363, -1), (374, -2), (561, 1)] := by decide +kernel
private theorem minor_24 : bank.getD 24 [] = [(18, -3), (27, 2), (66, 2), (99, -1), (102, 2), (153, -1)] := by decide +kernel
private theorem minor_25 : bank.getD 25 [] = [(12, 1), (18, -3), (20, -1), (28, 1), (30, 2), (42, -2), (45, -1), (63, 3), (66, -3), (102, 2), (110, 2), (154, -1), (165, 2), (231, -1), (238, -1), (242, 2), (357, -1), (374, -2), (605, -1), (1309, 1)] := by decide +kernel
private theorem minor_26 : bank.getD 26 [] = [(12, -2), (18, 4), (27, -4), (66, 2), (99, 2), (102, 2), (153, 2), (242, -2), (374, 4), (561, -2), (578, -2)] := by decide +kernel
private theorem minor_27 : bank.getD 27 [] = [(30, -4), (42, 2), (50, 2), (70, -2), (78, 2), (98, 2), (105, 1), (130, -2), (147, -1), (182, -2), (195, 1), (338, 2), (507, -1)] := by decide +kernel
private theorem minor_28 : bank.getD 28 [] = [(42, -1), (45, -1), (50, 1), (63, 1), (78, 1), (110, -2), (154, 2), (165, 1), (182, -1), (231, -1)] := by decide +kernel
private theorem minor_29 : bank.getD 29 [] = [(12, -1), (18, 1), (20, 1), (28, -1), (30, -4), (42, 3), (63, -2), (66, 5), (154, 1), (242, -2)] := by decide +kernel
private theorem minor_30 : bank.getD 30 [] = [(30, -3), (66, 2), (78, 3), (102, -2), (154, 2), (170, 2), (231, -1), (238, -2), (286, -2), (357, 1)] := by decide +kernel
private theorem minor_31 : bank.getD 31 [] = [(30, -3), (66, 4), (78, 3), (99, -1), (102, -4), (130, 1), (153, 1), (170, 2), (195, 1), (286, -4), (338, -1), (442, 2), (507, -1), (1105, -1), (1859, 1)] := by decide +kernel
private theorem minor_32 : bank.getD 32 [] = [(20, -1), (30, 3), (45, -2), (52, 1), (66, -1), (78, -3), (99, 1), (102, 1), (117, 2), (153, -1), (170, 1), (242, 2), (286, -1), (363, -1), (374, -2), (561, 1)] := by decide +kernel
private theorem minor_33 : bank.getD 33 [] = [(18, 4), (27, -1), (30, -3), (45, 1), (50, -1), (78, -1), (102, -4), (110, 2), (117, -1), (130, 1), (153, 1), (165, -1), (170, 2), (195, 1), (286, -2), (429, 1), (442, 2), (1105, -1)] := by decide +kernel
private theorem minor_34 : bank.getD 34 [] = [(12, 1), (18, -2), (20, -1), (27, 1), (30, 2), (45, -1), (52, -1), (66, -2), (78, 2), (99, -2), (110, 1), (117, -1), (165, 1), (170, 1), (195, -2), (255, 1), (286, 2), (363, 1), (429, 2), (935, -1), (1573, -1)] := by decide +kernel
private theorem minor_35 : bank.getD 35 [] = [(66, -2), (78, -1), (102, 2), (110, 2), (117, -1), (130, -1), (170, -2), (195, -1), (286, 2), (338, 1), (429, 1), (442, -2), (507, 1), (1105, 1), (1859, -1)] := by decide +kernel
private theorem minor_36 : bank.getD 36 [] = [(18, -1), (20, -1), (27, -1), (28, 1), (30, 3), (42, -2), (45, -2), (63, 3), (66, -1), (99, 2), (102, 2), (154, -1), (170, 1), (231, -1), (238, -1), (242, 2), (357, -1), (363, -1), (374, -2), (1309, 1)] := by decide +kernel
private theorem minor_37 : bank.getD 37 [] = [(52, -2), (78, 4), (117, -2), (242, -2), (286, 2), (374, 4), (429, 2), (442, 2), (507, -2), (578, -2), (663, 2), (2431, -2)] := by decide +kernel
private theorem minor_38 : bank.getD 38 [] = [(78, 5), (182, 1), (286, -4), (338, -1), (507, -1), (1859, 1)] := by decide +kernel
private theorem minor_39 : bank.getD 39 [] = [(12, 1), (18, -4), (28, -1), (42, 4), (52, 1), (78, -3), (117, 2), (286, -1)] := by decide +kernel
private theorem minor_40 : bank.getD 40 [] = [(12, 1), (18, -4), (28, -1), (42, 4), (52, -1), (78, 3), (273, -2), (286, 1)] := by decide +kernel
private theorem minor_41 : bank.getD 41 [] = [(20, -1), (28, 1), (30, 3), (42, -3), (45, -2), (63, 2), (66, -1), (102, 1), (110, 1), (238, -1)] := by decide +kernel
private theorem minor_42 : bank.getD 42 [] = [(52, -2), (78, 8), (507, -2)] := by decide +kernel
private theorem minor_43 : bank.getD 43 [] = [(18, -3), (20, -1), (30, 3), (45, -2), (52, 1), (66, 2), (78, -2), (102, 3), (110, 1), (117, 3), (286, -1), (374, -2), (429, -1), (442, -1), (663, -1), (2431, 1)] := by decide +kernel

private def tail_44 : List (Nat × Poly) := []
private theorem value_44 : weighted bank tail_44 = [] := rfl
private def tail_43 : List (Nat × Poly) := (43, [(1, -18)]) :: tail_44
private theorem value_43 : weighted bank tail_43 = [(18, 54), (20, 18), (30, -54), (45, 36), (52, -18), (66, -36), (78, 36), (102, -54), (110, -18), (117, -54), (286, 18), (374, 36), (429, 18), (442, 18), (663, 18), (2431, -18)] := by
  change add (mul [(1, -18)] (bank.getD 43 [])) (weighted bank tail_44) = _
  rw [minor_43, value_44] <;> decide +kernel
private def tail_42 : List (Nat × Poly) := (42, [(1, 6)]) :: tail_43
private theorem value_42 : weighted bank tail_42 = [(18, 54), (20, 18), (30, -54), (45, 36), (52, -30), (66, -36), (78, 84), (102, -54), (110, -18), (117, -54), (286, 18), (374, 36), (429, 18), (442, 18), (507, -12), (663, 18), (2431, -18)] := by
  change add (mul [(1, 6)] (bank.getD 42 [])) (weighted bank tail_43) = _
  rw [minor_42, value_43] <;> decide +kernel
private def tail_41 : List (Nat × Poly) := (41, [(1, 12)]) :: tail_42
private theorem value_41 : weighted bank tail_41 = [(18, 54), (20, 6), (28, 12), (30, -18), (42, -36), (45, 12), (52, -30), (63, 24), (66, -48), (78, 84), (102, -42), (110, -6), (117, -54), (238, -12), (286, 18), (374, 36), (429, 18), (442, 18), (507, -12), (663, 18), (2431, -18)] := by
  change add (mul [(1, 12)] (bank.getD 41 [])) (weighted bank tail_42) = _
  rw [minor_41, value_42] <;> decide +kernel
private def tail_40 : List (Nat × Poly) := (40, [(1, -1)]) :: tail_41
private theorem value_40 : weighted bank tail_40 = [(12, -1), (18, 58), (20, 6), (28, 13), (30, -18), (42, -40), (45, 12), (52, -29), (63, 24), (66, -48), (78, 81), (102, -42), (110, -6), (117, -54), (238, -12), (273, 2), (286, 17), (374, 36), (429, 18), (442, 18), (507, -12), (663, 18), (2431, -18)] := by
  change add (mul [(1, -1)] (bank.getD 40 [])) (weighted bank tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List (Nat × Poly) := (39, [(1, 1)]) :: tail_40
private theorem value_39 : weighted bank tail_39 = [(18, 54), (20, 6), (28, 12), (30, -18), (42, -36), (45, 12), (52, -28), (63, 24), (66, -48), (78, 78), (102, -42), (110, -6), (117, -52), (238, -12), (273, 2), (286, 16), (374, 36), (429, 18), (442, 18), (507, -12), (663, 18), (2431, -18)] := by
  change add (mul [(1, 1)] (bank.getD 39 [])) (weighted bank tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List (Nat × Poly) := (38, [(1, 2)]) :: tail_39
private theorem value_38 : weighted bank tail_38 = [(18, 54), (20, 6), (28, 12), (30, -18), (42, -36), (45, 12), (52, -28), (63, 24), (66, -48), (78, 88), (102, -42), (110, -6), (117, -52), (182, 2), (238, -12), (273, 2), (286, 8), (338, -2), (374, 36), (429, 18), (442, 18), (507, -14), (663, 18), (1859, 2), (2431, -18)] := by
  change add (mul [(1, 2)] (bank.getD 38 [])) (weighted bank tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List (Nat × Poly) := (37, [(1, -9)]) :: tail_38
private theorem value_37 : weighted bank tail_37 = [(18, 54), (20, 6), (28, 12), (30, -18), (42, -36), (45, 12), (52, -10), (63, 24), (66, -48), (78, 52), (102, -42), (110, -6), (117, -34), (182, 2), (238, -12), (242, 18), (273, 2), (286, -10), (338, -2), (507, 4), (578, 18), (1859, 2)] := by
  change add (mul [(1, -9)] (bank.getD 37 [])) (weighted bank tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List (Nat × Poly) := (36, [(1, 2)]) :: tail_37
private theorem value_36 : weighted bank tail_36 = [(18, 52), (20, 4), (27, -2), (28, 14), (30, -12), (42, -40), (45, 8), (52, -10), (63, 30), (66, -50), (78, 52), (99, 4), (102, -38), (110, -6), (117, -34), (154, -2), (170, 2), (182, 2), (231, -2), (238, -14), (242, 22), (273, 2), (286, -10), (338, -2), (357, -2), (363, -2), (374, -4), (507, 4), (578, 18), (1309, 2), (1859, 2)] := by
  change add (mul [(1, 2)] (bank.getD 36 [])) (weighted bank tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List (Nat × Poly) := (35, [(1, 6)]) :: tail_36
private theorem value_35 : weighted bank tail_35 = [(18, 52), (20, 4), (27, -2), (28, 14), (30, -12), (42, -40), (45, 8), (52, -10), (63, 30), (66, -62), (78, 46), (99, 4), (102, -26), (110, 6), (117, -40), (130, -6), (154, -2), (170, -10), (182, 2), (195, -6), (231, -2), (238, -14), (242, 22), (273, 2), (286, 2), (338, 4), (357, -2), (363, -2), (374, -4), (429, 6), (442, -12), (507, 10), (578, 18), (1105, 6), (1309, 2), (1859, -4)] := by
  change add (mul [(1, 6)] (bank.getD 35 [])) (weighted bank tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List (Nat × Poly) := (34, [(1, 10)]) :: tail_35
private theorem value_34 : weighted bank tail_34 = [(12, 10), (18, 32), (20, -6), (27, 8), (28, 14), (30, 8), (42, -40), (45, -2), (52, -20), (63, 30), (66, -82), (78, 66), (99, -16), (102, -26), (110, 16), (117, -50), (130, -6), (154, -2), (165, 10), (182, 2), (195, -26), (231, -2), (238, -14), (242, 22), (255, 10), (273, 2), (286, 22), (338, 4), (357, -2), (363, 8), (374, -4), (429, 26), (442, -12), (507, 10), (578, 18), (935, -10), (1105, 6), (1309, 2), (1573, -10), (1859, -4)] := by
  change add (mul [(1, 10)] (bank.getD 34 [])) (weighted bank tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List (Nat × Poly) := (33, [(1, 2)]) :: tail_34
private theorem value_33 : weighted bank tail_33 = [(12, 10), (18, 40), (20, -6), (27, 6), (28, 14), (30, 2), (42, -40), (50, -2), (52, -20), (63, 30), (66, -82), (78, 64), (99, -16), (102, -34), (110, 20), (117, -52), (130, -4), (153, 2), (154, -2), (165, 8), (170, 4), (182, 2), (195, -24), (231, -2), (238, -14), (242, 22), (255, 10), (273, 2), (286, 18), (338, 4), (357, -2), (363, 8), (374, -4), (429, 28), (442, -8), (507, 10), (578, 18), (935, -10), (1105, 4), (1309, 2), (1573, -10), (1859, -4)] := by
  change add (mul [(1, 2)] (bank.getD 33 [])) (weighted bank tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List (Nat × Poly) := (32, [(1, 10)]) :: tail_33
private theorem value_32 : weighted bank tail_32 = [(12, 10), (18, 40), (20, -16), (27, 6), (28, 14), (30, 32), (42, -40), (45, -20), (50, -2), (52, -10), (63, 30), (66, -92), (78, 34), (99, -6), (102, -24), (110, 20), (117, -32), (130, -4), (153, -8), (154, -2), (165, 8), (170, 14), (182, 2), (195, -24), (231, -2), (238, -14), (242, 42), (255, 10), (273, 2), (286, 8), (338, 4), (357, -2), (363, -2), (374, -24), (429, 28), (442, -8), (507, 10), (561, 10), (578, 18), (935, -10), (1105, 4), (1309, 2), (1573, -10), (1859, -4)] := by
  change add (mul [(1, 10)] (bank.getD 32 [])) (weighted bank tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List (Nat × Poly) := (31, [(1, 4)]) :: tail_32
private theorem value_31 : weighted bank tail_31 = [(12, 10), (18, 40), (20, -16), (27, 6), (28, 14), (30, 20), (42, -40), (45, -20), (50, -2), (52, -10), (63, 30), (66, -76), (78, 46), (99, -10), (102, -40), (110, 20), (117, -32), (153, -4), (154, -2), (165, 8), (170, 22), (182, 2), (195, -20), (231, -2), (238, -14), (242, 42), (255, 10), (273, 2), (286, -8), (357, -2), (363, -2), (374, -24), (429, 28), (507, 6), (561, 10), (578, 18), (935, -10), (1309, 2), (1573, -10)] := by
  change add (mul [(1, 4)] (bank.getD 31 [])) (weighted bank tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List (Nat × Poly) := (30, [(1, -6)]) :: tail_31
private theorem value_30 : weighted bank tail_30 = [(12, 10), (18, 40), (20, -16), (27, 6), (28, 14), (30, 38), (42, -40), (45, -20), (50, -2), (52, -10), (63, 30), (66, -88), (78, 28), (99, -10), (102, -28), (110, 20), (117, -32), (153, -4), (154, -14), (165, 8), (170, 10), (182, 2), (195, -20), (231, 4), (238, -2), (242, 42), (255, 10), (273, 2), (286, 4), (357, -8), (363, -2), (374, -24), (429, 28), (507, 6), (561, 10), (578, 18), (935, -10), (1309, 2), (1573, -10)] := by
  change add (mul [(1, -6)] (bank.getD 30 [])) (weighted bank tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List (Nat × Poly) := (29, [(1, 12)]) :: tail_30
private theorem value_29 : weighted bank tail_29 = [(12, -2), (18, 52), (20, -4), (27, 6), (28, 2), (30, -10), (42, -4), (45, -20), (50, -2), (52, -10), (63, 6), (66, -28), (78, 28), (99, -10), (102, -28), (110, 20), (117, -32), (153, -4), (154, -2), (165, 8), (170, 10), (182, 2), (195, -20), (231, 4), (238, -2), (242, 18), (255, 10), (273, 2), (286, 4), (357, -8), (363, -2), (374, -24), (429, 28), (507, 6), (561, 10), (578, 18), (935, -10), (1309, 2), (1573, -10)] := by
  change add (mul [(1, 12)] (bank.getD 29 [])) (weighted bank tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List (Nat × Poly) := (28, [(1, 2)]) :: tail_29
private theorem value_28 : weighted bank tail_28 = [(12, -2), (18, 52), (20, -4), (27, 6), (28, 2), (30, -10), (42, -6), (45, -22), (52, -10), (63, 8), (66, -28), (78, 30), (99, -10), (102, -28), (110, 16), (117, -32), (153, -4), (154, 2), (165, 10), (170, 10), (195, -20), (231, 2), (238, -2), (242, 18), (255, 10), (273, 2), (286, 4), (357, -8), (363, -2), (374, -24), (429, 28), (507, 6), (561, 10), (578, 18), (935, -10), (1309, 2), (1573, -10)] := by
  change add (mul [(1, 2)] (bank.getD 28 [])) (weighted bank tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List (Nat × Poly) := (27, [(1, 6)]) :: tail_28
private theorem value_27 : weighted bank tail_27 = [(12, -2), (18, 52), (20, -4), (27, 6), (28, 2), (30, -34), (42, 6), (45, -22), (50, 12), (52, -10), (63, 8), (66, -28), (70, -12), (78, 42), (98, 12), (99, -10), (102, -28), (105, 6), (110, 16), (117, -32), (130, -12), (147, -6), (153, -4), (154, 2), (165, 10), (170, 10), (182, -12), (195, -14), (231, 2), (238, -2), (242, 18), (255, 10), (273, 2), (286, 4), (338, 12), (357, -8), (363, -2), (374, -24), (429, 28), (561, 10), (578, 18), (935, -10), (1309, 2), (1573, -10)] := by
  change add (mul [(1, 6)] (bank.getD 27 [])) (weighted bank tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List (Nat × Poly) := (26, [(1, 9)]) :: tail_27
private theorem value_26 : weighted bank tail_26 = [(12, -20), (18, 88), (20, -4), (27, -30), (28, 2), (30, -34), (42, 6), (45, -22), (50, 12), (52, -10), (63, 8), (66, -10), (70, -12), (78, 42), (98, 12), (99, 8), (102, -10), (105, 6), (110, 16), (117, -32), (130, -12), (147, -6), (153, 14), (154, 2), (165, 10), (170, 10), (182, -12), (195, -14), (231, 2), (238, -2), (255, 10), (273, 2), (286, 4), (338, 12), (357, -8), (363, -2), (374, 12), (429, 28), (561, -8), (935, -10), (1309, 2), (1573, -10)] := by
  change add (mul [(1, 9)] (bank.getD 26 [])) (weighted bank tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List (Nat × Poly) := (25, [(1, -2)]) :: tail_26
private theorem value_25 : weighted bank tail_25 = [(12, -22), (18, 94), (20, -2), (27, -30), (30, -38), (42, 10), (45, -20), (50, 12), (52, -10), (63, 2), (66, -4), (70, -12), (78, 42), (98, 12), (99, 8), (102, -14), (105, 6), (110, 12), (117, -32), (130, -12), (147, -6), (153, 14), (154, 4), (165, 6), (170, 10), (182, -12), (195, -14), (231, 4), (242, -4), (255, 10), (273, 2), (286, 4), (338, 12), (357, -6), (363, -2), (374, 16), (429, 28), (561, -8), (605, 2), (935, -10), (1573, -10)] := by
  change add (mul [(1, -2)] (bank.getD 25 [])) (weighted bank tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List (Nat × Poly) := (24, [(1, 2)]) :: tail_25
private theorem value_24 : weighted bank tail_24 = [(12, -22), (18, 88), (20, -2), (27, -26), (30, -38), (42, 10), (45, -20), (50, 12), (52, -10), (63, 2), (70, -12), (78, 42), (98, 12), (99, 6), (102, -10), (105, 6), (110, 12), (117, -32), (130, -12), (147, -6), (153, 12), (154, 4), (165, 6), (170, 10), (182, -12), (195, -14), (231, 4), (242, -4), (255, 10), (273, 2), (286, 4), (338, 12), (357, -6), (363, -2), (374, 16), (429, 28), (561, -8), (605, 2), (935, -10), (1573, -10)] := by
  change add (mul [(1, 2)] (bank.getD 24 [])) (weighted bank tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List (Nat × Poly) := (23, [(1, 8)]) :: tail_24
private theorem value_23 : weighted bank tail_23 = [(12, -14), (18, 64), (20, -2), (27, -10), (30, -38), (42, 10), (45, -20), (50, 12), (52, -10), (63, 2), (66, -16), (70, -12), (78, 42), (98, 12), (99, 14), (102, -2), (105, 6), (110, 12), (117, -32), (130, -12), (147, -6), (153, 4), (154, 4), (165, 6), (170, 10), (182, -12), (195, -14), (231, 4), (242, 12), (255, 10), (273, 2), (286, 4), (338, 12), (357, -6), (363, -10), (429, 28), (605, 2), (935, -10), (1573, -10)] := by
  change add (mul [(1, 8)] (bank.getD 23 [])) (weighted bank tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List (Nat × Poly) := (22, [(1, 6)]) :: tail_23
private theorem value_22 : weighted bank tail_22 = [(12, -14), (18, 58), (20, -2), (27, -16), (30, -32), (42, 10), (45, -14), (50, 12), (52, -10), (63, 2), (66, -28), (70, -12), (78, 48), (98, 12), (99, 20), (102, 10), (105, 6), (117, -26), (130, -12), (147, -6), (153, 4), (154, 4), (165, 6), (170, 22), (182, -12), (195, -14), (231, 4), (242, 12), (255, 4), (273, 2), (286, 16), (338, 12), (357, -6), (363, -10), (429, 22), (442, -12), (605, 2), (935, -10), (1573, -10)] := by
  change add (mul [(1, 6)] (bank.getD 22 [])) (weighted bank tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List (Nat × Poly) := (21, [(1, 10)]) :: tail_22
private theorem value_21 : weighted bank tail_21 = [(12, -4), (18, 38), (20, 8), (27, -6), (30, -52), (42, 10), (45, 16), (50, 12), (52, -20), (63, 2), (66, -48), (70, -12), (78, 68), (98, 12), (102, 10), (105, 6), (110, -10), (117, -36), (130, -12), (147, -6), (153, 4), (154, 4), (165, -4), (170, 12), (182, -12), (195, -14), (231, 4), (242, 12), (255, -6), (273, 2), (286, 36), (338, 12), (357, -6), (429, 42), (442, -12), (605, 2), (1573, -20)] := by
  change add (mul [(1, 10)] (bank.getD 21 [])) (weighted bank tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List (Nat × Poly) := (20, [(1, 10)]) :: tail_21
private theorem value_20 : weighted bank tail_20 = [(12, -4), (18, 68), (20, 8), (27, -6), (30, -52), (42, 10), (45, 16), (50, 12), (52, -20), (63, 2), (66, -48), (70, -12), (78, 58), (98, 12), (102, -10), (105, 6), (110, -10), (117, -46), (130, -12), (147, -6), (153, 4), (154, 24), (165, -4), (170, 12), (182, -12), (195, -14), (231, -6), (238, -20), (242, 12), (255, -6), (273, 2), (286, 16), (338, 12), (357, 4), (429, 52), (442, 8), (605, 2), (1573, -20)] := by
  change add (mul [(1, 10)] (bank.getD 20 [])) (weighted bank tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List (Nat × Poly) := (19, [(1, -20)]) :: tail_20
private theorem value_19 : weighted bank tail_19 = [(12, -4), (18, 188), (20, 8), (27, -26), (30, -132), (42, -30), (45, 16), (50, -28), (52, -20), (63, 2), (66, -48), (70, 28), (75, 20), (78, 18), (98, 12), (102, -10), (105, 6), (110, -10), (117, -46), (130, 28), (147, -6), (153, 4), (154, 24), (165, -4), (170, 12), (182, -52), (195, -14), (231, -6), (238, -20), (242, 12), (255, -6), (273, 22), (286, 16), (338, 12), (357, 4), (429, 52), (442, 8), (605, 2), (1573, -20)] := by
  change add (mul [(1, -20)] (bank.getD 19 [])) (weighted bank tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List (Nat × Poly) := (18, [(1, -10)]) :: tail_19
private theorem value_18 : weighted bank tail_18 = [(12, -4), (18, 208), (20, 8), (27, -26), (28, 20), (30, -132), (42, -90), (45, 16), (50, -28), (52, -20), (63, 2), (66, -88), (70, 28), (75, 20), (78, 18), (98, 12), (102, -10), (105, 6), (110, -10), (117, -46), (130, 28), (147, 14), (153, 4), (154, 4), (165, -4), (170, 12), (182, -52), (195, -14), (231, -6), (238, -20), (242, 32), (255, -6), (273, 22), (286, 16), (338, 12), (357, 4), (429, 52), (442, 8), (605, 2), (1573, -20)] := by
  change add (mul [(1, -10)] (bank.getD 18 [])) (weighted bank tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List (Nat × Poly) := (17, [(1, -4)]) :: tail_18
private theorem value_17 : weighted bank tail_17 = [(12, -4), (18, 200), (20, 8), (27, -26), (28, 20), (30, -128), (42, -98), (45, 12), (50, -28), (52, -20), (63, 6), (66, -88), (70, 28), (75, 20), (78, 22), (98, 12), (102, -2), (105, 6), (110, -18), (117, -42), (130, 28), (147, 14), (153, 4), (154, 4), (170, 12), (182, -52), (195, -14), (231, -6), (238, -12), (242, 32), (255, -6), (273, 22), (286, 24), (338, 12), (429, 48), (605, 2), (1573, -20)] := by
  change add (mul [(1, -4)] (bank.getD 17 [])) (weighted bank tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List (Nat × Poly) := (16, [(1, 20)]) :: tail_17
private theorem value_16 : weighted bank tail_16 = [(12, -24), (18, 220), (20, 8), (27, -26), (30, -128), (42, -38), (45, 12), (50, -28), (63, -34), (66, 12), (70, 28), (75, 20), (78, -18), (98, 12), (102, -2), (105, 6), (110, -18), (117, -22), (130, 28), (147, 14), (153, 4), (154, 24), (170, 12), (182, -52), (195, -14), (231, -6), (238, -12), (242, -8), (255, -6), (273, 22), (286, -16), (338, 12), (429, 8), (605, 2)] := by
  change add (mul [(1, 20)] (bank.getD 16 [])) (weighted bank tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List (Nat × Poly) := (15, [(1, 3)]) :: tail_16
private theorem value_15 : weighted bank tail_15 = [(12, -21), (18, 214), (20, 5), (27, -23), (28, -3), (30, -119), (42, -32), (45, 12), (50, -28), (63, -37), (66, 6), (70, 28), (75, 20), (78, -18), (98, 12), (99, -6), (102, -2), (110, -15), (117, -22), (130, 28), (147, 14), (153, 4), (154, 30), (170, 12), (182, -52), (195, -14), (238, -12), (242, -8), (255, -6), (273, 22), (286, -16), (338, 12), (363, 3), (429, 8), (605, 2), (847, -3)] := by
  change add (mul [(1, 3)] (bank.getD 15 [])) (weighted bank tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List (Nat × Poly) := (14, [(1, -4)]) :: tail_15
private theorem value_14 : weighted bank tail_14 = [(12, -21), (18, 202), (20, 5), (27, -23), (28, -3), (30, -119), (42, -32), (45, 12), (50, -28), (63, -37), (66, -2), (70, 28), (75, 20), (78, -18), (98, 12), (99, -2), (102, 14), (110, -15), (117, -22), (130, 28), (147, 14), (154, 30), (170, 12), (182, -52), (195, -14), (238, -12), (242, -8), (255, -6), (273, 22), (286, -16), (338, 12), (363, 3), (429, 8), (605, 2), (847, -3)] := by
  change add (mul [(1, -4)] (bank.getD 14 [])) (weighted bank tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List (Nat × Poly) := (13, [(1, -27)]) :: tail_14
private theorem value_13 : weighted bank tail_13 = [(12, -21), (18, 148), (20, 5), (27, -23), (28, -3), (30, -11), (42, -86), (45, -15), (50, -28), (63, -10), (66, -2), (70, 28), (75, 20), (78, -72), (98, 12), (99, -2), (102, 14), (110, -15), (117, 5), (130, 28), (147, 14), (154, 30), (170, 12), (182, -52), (195, -14), (238, -12), (242, -8), (255, -6), (273, 22), (286, -16), (338, 12), (363, 3), (429, 8), (605, 2), (847, -3)] := by
  change add (mul [(1, -27)] (bank.getD 13 [])) (weighted bank tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List (Nat × Poly) := (12, [(1, -6)]) :: tail_13
private theorem value_12 : weighted bank tail_12 = [(12, -21), (18, 136), (20, 5), (27, -23), (28, -3), (30, -23), (42, -62), (45, -9), (50, -28), (63, -16), (66, -2), (70, 28), (75, 20), (78, -84), (98, 12), (99, -2), (102, 14), (110, -15), (117, 11), (130, 28), (147, 14), (154, 30), (170, 12), (182, -52), (195, -14), (238, -12), (242, -8), (255, -6), (273, 22), (286, -16), (338, 12), (363, 3), (429, 8), (605, 2), (847, -3)] := by
  change add (mul [(1, -6)] (bank.getD 12 [])) (weighted bank tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List (Nat × Poly) := (11, [(1, 2)]) :: tail_12
private theorem value_11 : weighted bank tail_11 = [(12, -21), (18, 140), (20, 5), (27, -23), (28, -3), (30, -19), (42, -64), (45, -11), (50, -28), (63, -18), (66, -2), (70, 28), (75, 20), (78, -86), (98, 12), (99, -2), (102, 10), (110, -15), (117, 13), (130, 28), (147, 14), (154, 26), (170, 8), (182, -52), (195, -14), (231, 2), (238, -8), (242, -8), (255, -4), (273, 22), (286, -12), (338, 12), (363, 3), (429, 6), (605, 2), (847, -3)] := by
  change add (mul [(1, 2)] (bank.getD 11 [])) (weighted bank tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List (Nat × Poly) := (10, [(1, 19)]) :: tail_11
private theorem value_10 : weighted bank tail_10 = [(12, -21), (18, 102), (20, 5), (27, -23), (28, -3), (30, -57), (42, -102), (45, 8), (50, -28), (63, 1), (66, -2), (70, 28), (75, 20), (78, -10), (98, 12), (99, -2), (102, 10), (110, -15), (117, -6), (130, 28), (147, 14), (154, 26), (170, 8), (182, -52), (195, -14), (231, 2), (238, -8), (242, -8), (255, -4), (273, 22), (286, -12), (338, 12), (363, 3), (429, 6), (605, 2), (847, -3)] := by
  change add (mul [(1, 19)] (bank.getD 10 [])) (weighted bank tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List (Nat × Poly) := (9, [(1, -4)]) :: tail_10
private theorem value_9 : weighted bank tail_9 = [(12, -13), (18, 86), (20, 5), (27, -15), (28, -3), (30, -57), (42, -102), (45, 8), (50, -28), (63, 1), (66, -26), (70, 28), (75, 20), (78, -10), (98, 12), (99, -2), (102, 10), (110, -15), (117, -6), (130, 28), (147, 14), (154, 26), (170, 8), (182, -52), (195, -14), (231, 2), (238, -8), (255, -4), (273, 22), (286, -12), (338, 12), (363, 3), (429, 6), (605, 2), (847, -3)] := by
  change add (mul [(1, -4)] (bank.getD 9 [])) (weighted bank tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List (Nat × Poly) := (8, [(1, 6)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(12, -13), (18, 68), (20, 5), (27, -15), (28, -3), (30, -57), (42, -84), (45, 8), (50, -28), (63, 1), (66, -14), (70, 28), (75, 20), (78, -16), (98, 12), (99, -2), (102, 10), (110, -15), (130, 28), (147, 14), (154, 14), (170, 8), (182, -52), (195, -14), (231, 2), (238, -8), (255, -4), (273, 22), (338, 12), (363, 3), (605, 2), (847, -3)] := by
  change add (mul [(1, 6)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(1, 4)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(12, -13), (18, 72), (20, 5), (27, -11), (28, -3), (30, -57), (42, -88), (45, 8), (50, -28), (63, -3), (66, -6), (70, 28), (75, 20), (78, -16), (98, 12), (99, -6), (102, 2), (110, -7), (130, 28), (147, 14), (154, 6), (165, -4), (182, -52), (195, -14), (231, 6), (273, 22), (338, 12), (363, 3), (605, 2), (847, -3)] := by
  change add (mul [(1, 4)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, 3)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(12, -16), (18, 78), (20, 2), (27, -14), (30, -48), (42, -94), (45, 2), (50, -28), (70, 28), (75, 20), (78, -16), (98, 12), (102, 2), (110, -4), (130, 28), (147, 14), (165, -4), (182, -52), (195, -14), (273, 22), (338, 12), (605, 2)] := by
  change add (mul [(1, 3)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 11)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(12, -16), (18, 56), (20, 2), (27, -14), (30, -48), (42, -50), (45, 2), (50, -28), (70, 28), (75, 20), (78, 28), (98, -10), (102, 2), (110, -4), (130, 28), (147, 14), (165, -4), (182, -8), (195, -14), (338, -10), (605, 2)] := by
  change add (mul [(1, 11)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -14)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, -16), (18, -28), (20, 2), (30, -20), (42, 6), (45, 2), (50, -28), (75, 20), (78, 56), (98, 18), (102, 2), (110, -4), (130, 56), (165, -4), (182, -36), (195, -28), (338, -10), (605, 2)] := by
  change add (mul [(1, -14)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -5)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, -16), (18, -18), (20, 2), (30, -40), (42, 6), (45, 2), (50, -18), (75, 20), (78, 36), (98, 18), (102, 2), (110, -4), (130, 36), (165, -4), (182, -36), (195, -18), (605, 2)] := by
  change add (mul [(1, -5)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -18)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, -16), (18, 18), (20, 2), (30, -40), (42, -30), (45, 2), (50, 18), (70, -36), (75, 2), (98, 18), (102, 2), (105, 18), (110, -4), (165, -4), (605, 2)] := by
  change add (mul [(1, -18)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, -16), (18, 18), (30, -36), (42, -30), (50, 18), (70, -36), (98, 18), (102, 2), (105, 18)] := by
  change add (mul [(1, 1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 9)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, -16), (42, 6), (102, 2)] := by
  change add (mul [(1, 9)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (1, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (1, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 7, word := 0x6449b61663281000, codes := codes, equations := [equation] }

theorem checked : system.checkedAt 7 = true := by
  change (system.factorBounds && (equation.checked bank && true)) = true
  rw [equation_checked] <;> decide +kernel

theorem target_value (x : Fin 7 → ℝ) :
    eval (assign x) target = ((((3 : ℝ) * (x 3)) + ((1 : ℝ) * (x 6))) + ((-8 : ℝ) * (x 0))) := by
  simp only [target, eval_add, eval_mul, eval_constant,
    key_value (by decide : 7 ≤ 8) x (0 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (1 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (2 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (3 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (4 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (5 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (6 : Fin 7)] <;> norm_num <;> ring

theorem forced (p : Fin 7 → Plane) (hp : Function.Injective p)
    (x : Fin 7 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) =
      x (colour (k := 7) 0x6449b61663281000 i j)) :
    ((((3 : ℝ) * (x 3)) + ((1 : ℝ) * (x 6))) + ((-8 : ℝ) * (x 0))) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 7)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Length3

#print axioms Length3.checked
#print axioms Length3.target_value
#print axioms Length3.forced

namespace Length4

private abbrev tbl := table 7 7 0x6449b61663281000
private def codes : List Nat := [0x3213210, 0x3216210, 0x6216210, 0x3214310, 0x4314310, 0x3215310, 0x5215310, 0x6215310, 0x4315310, 0x5315310, 0x3216310, 0x4216310, 0x6216310, 0x4316310, 0x5316310, 0x5215410, 0x5315410, 0x6315410, 0x5415410, 0x6216410, 0x5316410, 0x5216510, 0x6216510, 0x5316510, 0x6516510, 0x6314320, 0x6514320, 0x5315320, 0x6315320, 0x6415320, 0x6515320, 0x5416320, 0x5216520, 0x6216520, 0x6526520, 0x4315430, 0x6515430, 0x5435430, 0x5416530]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (add (add (mul (constant (1)) (indeterminate (primeKey 4))) (mul (constant (1)) (indeterminate (primeKey 6)))) (mul (constant (-9)) (indeterminate (primeKey 0))))

private theorem minor_0 : bank.getD 0 [] = [(18, -2), (30, 4), (42, 4), (50, -2), (70, 4), (98, -2), (105, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, -2), (42, 2), (50, -2), (70, 2), (75, 1), (78, 2), (105, -1), (130, 2), (182, -2), (195, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -2), (30, 4), (50, -2), (78, 4), (130, 4), (195, -2), (338, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, 6), (27, -1), (30, -2), (42, -4), (70, 2), (78, -2), (98, -2), (130, -2), (147, 1), (182, 2), (195, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(18, -2), (42, 4), (78, 4), (98, -2), (182, 4), (273, -2), (338, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(18, -1), (27, 1), (30, -3), (42, 1), (63, -1), (66, 2), (99, -1), (110, 2), (154, -2), (231, 1)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(12, -1), (18, 2), (20, -1), (27, -1), (28, 1), (30, 3), (42, -2), (45, -2), (63, 1), (66, 2), (99, 2), (110, 1), (154, -2), (231, -2), (363, -1), (847, 1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(18, 1), (27, 1), (42, -1), (63, -1), (66, 2), (99, -1), (102, -2), (110, 2), (154, -2), (165, -1), (170, -2), (231, 1), (238, 2), (255, 1)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(18, -3), (42, 3), (66, 2), (78, -1), (117, 1), (154, -2), (286, 2), (429, -1)] := by decide +kernel
private theorem minor_9 : bank.getD 9 [] = [(12, -2), (18, 4), (27, -2), (66, 6), (242, -2)] := by decide +kernel
private theorem minor_10 : bank.getD 10 [] = [(18, -2), (30, -2), (42, -2), (45, 1), (63, 1), (78, 4), (117, -1)] := by decide +kernel
private theorem minor_11 : bank.getD 11 [] = [(30, -2), (42, -2), (50, -2), (70, 2), (75, 1), (78, 4), (98, -2), (130, 2), (147, 1), (182, 2), (195, -1), (273, -1), (338, -2)] := by decide +kernel
private theorem minor_12 : bank.getD 12 [] = [(18, 2), (30, 2), (42, -4), (45, -1), (63, 1), (78, 2), (117, -1)] := by decide +kernel
private theorem minor_13 : bank.getD 13 [] = [(18, 2), (30, -4), (42, 2), (45, 1), (63, -1), (78, 2), (117, -1)] := by decide +kernel
private theorem minor_14 : bank.getD 14 [] = [(18, 3), (66, 2), (99, -1), (102, -4), (153, 1)] := by decide +kernel
private theorem minor_15 : bank.getD 15 [] = [(12, 1), (18, -2), (20, -1), (27, 1), (28, -1), (30, 3), (42, 2), (63, -1), (66, -2), (99, -2), (105, -2), (110, 1), (154, 2), (231, 2), (363, 1), (847, -1)] := by decide +kernel
private theorem minor_16 : bank.getD 16 [] = [(12, -1), (18, 1), (28, -1), (42, 3), (52, 1), (63, -2), (66, 5), (78, -2), (117, 1), (154, 1), (242, -2), (286, -2), (429, -2), (1573, 1)] := by decide +kernel
private theorem minor_17 : bank.getD 17 [] = [(18, 2), (30, -1), (42, 2), (45, 1), (63, -1), (78, -1), (102, -2), (110, 2), (117, -1), (165, -1), (238, -2), (286, -2), (357, 1), (429, 1), (442, 2)] := by decide +kernel
private theorem minor_18 : bank.getD 18 [] = [(18, -2), (28, -2), (42, 6), (66, 4), (147, -2), (154, 2), (242, -2)] := by decide +kernel
private theorem minor_19 : bank.getD 19 [] = [(18, -6), (27, 1), (30, 4), (42, 2), (50, 2), (70, -2), (75, -1), (78, 2), (130, -2), (182, 2), (273, -1)] := by decide +kernel
private theorem minor_20 : bank.getD 20 [] = [(18, 3), (78, -1), (102, -2), (117, -1), (154, 2), (231, -1), (238, -2), (286, -2), (357, 1), (429, 1), (442, 2)] := by decide +kernel
private theorem minor_21 : bank.getD 21 [] = [(12, 1), (18, -2), (20, 1), (27, 1), (30, -2), (45, 3), (52, -1), (66, -2), (78, 2), (99, -2), (110, -1), (117, -1), (165, -1), (170, -1), (255, -1), (286, 2), (363, 1), (429, 2), (935, 1), (1573, -1)] := by decide +kernel
private theorem minor_22 : bank.getD 22 [] = [(18, -1), (27, -1), (30, 1), (45, 1), (66, -2), (78, 1), (99, 1), (102, 2), (110, -2), (117, 1), (170, 2), (255, -1), (286, 2), (429, -1), (442, -2)] := by decide +kernel
private theorem minor_23 : bank.getD 23 [] = [(12, 1), (18, -3), (27, 2), (66, -2), (99, 1), (102, 1), (153, -1), (242, 2), (363, -1), (374, -2), (561, 1)] := by decide +kernel
private theorem minor_24 : bank.getD 24 [] = [(12, -2), (18, 4), (27, -4), (66, 2), (99, 2), (102, 2), (153, 2), (242, -2), (374, 4), (561, -2), (578, -2)] := by decide +kernel
private theorem minor_25 : bank.getD 25 [] = [(30, -4), (42, 2), (50, 2), (70, -2), (78, 2), (98, 2), (105, 1), (130, -2), (147, -1), (182, -2), (195, 1), (338, 2), (507, -1)] := by decide +kernel
private theorem minor_26 : bank.getD 26 [] = [(42, -1), (45, -1), (50, 1), (63, 1), (78, 1), (110, -2), (154, 2), (165, 1), (182, -1), (231, -1)] := by decide +kernel
private theorem minor_27 : bank.getD 27 [] = [(12, -1), (18, 1), (20, 1), (28, -1), (30, -4), (42, 3), (63, -2), (66, 5), (154, 1), (242, -2)] := by decide +kernel
private theorem minor_28 : bank.getD 28 [] = [(30, -3), (66, 2), (78, 3), (102, -2), (154, 2), (170, 2), (231, -1), (238, -2), (286, -2), (357, 1)] := by decide +kernel
private theorem minor_29 : bank.getD 29 [] = [(30, -3), (66, 4), (78, 3), (99, -1), (102, -4), (130, 1), (153, 1), (170, 2), (195, 1), (286, -4), (338, -1), (442, 2), (507, -1), (1105, -1), (1859, 1)] := by decide +kernel
private theorem minor_30 : bank.getD 30 [] = [(20, -1), (30, 3), (45, -2), (52, 1), (66, -1), (78, -3), (99, 1), (102, 1), (117, 2), (153, -1), (170, 1), (242, 2), (286, -1), (363, -1), (374, -2), (561, 1)] := by decide +kernel
private theorem minor_31 : bank.getD 31 [] = [(18, 4), (27, -1), (30, -3), (45, 1), (50, -1), (78, -1), (102, -4), (110, 2), (117, -1), (130, 1), (153, 1), (165, -1), (170, 2), (195, 1), (286, -2), (429, 1), (442, 2), (1105, -1)] := by decide +kernel
private theorem minor_32 : bank.getD 32 [] = [(12, 1), (18, -2), (20, -1), (27, 1), (30, 2), (45, -1), (52, -1), (66, -2), (78, 2), (99, -2), (110, 1), (117, -1), (165, 1), (170, 1), (195, -2), (255, 1), (286, 2), (363, 1), (429, 2), (935, -1), (1573, -1)] := by decide +kernel
private theorem minor_33 : bank.getD 33 [] = [(66, -2), (78, -1), (102, 2), (110, 2), (117, -1), (130, -1), (170, -2), (195, -1), (286, 2), (338, 1), (429, 1), (442, -2), (507, 1), (1105, 1), (1859, -1)] := by decide +kernel
private theorem minor_34 : bank.getD 34 [] = [(52, -2), (78, 4), (117, -2), (242, -2), (286, 2), (374, 4), (429, 2), (442, 2), (507, -2), (578, -2), (663, 2), (2431, -2)] := by decide +kernel
private theorem minor_35 : bank.getD 35 [] = [(78, 5), (182, 1), (286, -4), (338, -1), (507, -1), (1859, 1)] := by decide +kernel
private theorem minor_36 : bank.getD 36 [] = [(20, -1), (28, 1), (30, 3), (42, -3), (45, -2), (63, 2), (66, -1), (102, 1), (110, 1), (238, -1)] := by decide +kernel
private theorem minor_37 : bank.getD 37 [] = [(52, -2), (78, 8), (507, -2)] := by decide +kernel
private theorem minor_38 : bank.getD 38 [] = [(18, -3), (20, -1), (30, 3), (45, -2), (52, 1), (66, 2), (78, -2), (102, 3), (110, 1), (117, 3), (286, -1), (374, -2), (429, -1), (442, -1), (663, -1), (2431, 1)] := by decide +kernel

private def tail_39 : List (Nat × Poly) := []
private theorem value_39 : weighted bank tail_39 = [] := rfl
private def tail_38 : List (Nat × Poly) := (38, [(1, -18)]) :: tail_39
private theorem value_38 : weighted bank tail_38 = [(18, 54), (20, 18), (30, -54), (45, 36), (52, -18), (66, -36), (78, 36), (102, -54), (110, -18), (117, -54), (286, 18), (374, 36), (429, 18), (442, 18), (663, 18), (2431, -18)] := by
  change add (mul [(1, -18)] (bank.getD 38 [])) (weighted bank tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List (Nat × Poly) := (37, [(1, 6)]) :: tail_38
private theorem value_37 : weighted bank tail_37 = [(18, 54), (20, 18), (30, -54), (45, 36), (52, -30), (66, -36), (78, 84), (102, -54), (110, -18), (117, -54), (286, 18), (374, 36), (429, 18), (442, 18), (507, -12), (663, 18), (2431, -18)] := by
  change add (mul [(1, 6)] (bank.getD 37 [])) (weighted bank tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List (Nat × Poly) := (36, [(1, 12)]) :: tail_37
private theorem value_36 : weighted bank tail_36 = [(18, 54), (20, 6), (28, 12), (30, -18), (42, -36), (45, 12), (52, -30), (63, 24), (66, -48), (78, 84), (102, -42), (110, -6), (117, -54), (238, -12), (286, 18), (374, 36), (429, 18), (442, 18), (507, -12), (663, 18), (2431, -18)] := by
  change add (mul [(1, 12)] (bank.getD 36 [])) (weighted bank tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List (Nat × Poly) := (35, [(1, 2)]) :: tail_36
private theorem value_35 : weighted bank tail_35 = [(18, 54), (20, 6), (28, 12), (30, -18), (42, -36), (45, 12), (52, -30), (63, 24), (66, -48), (78, 94), (102, -42), (110, -6), (117, -54), (182, 2), (238, -12), (286, 10), (338, -2), (374, 36), (429, 18), (442, 18), (507, -14), (663, 18), (1859, 2), (2431, -18)] := by
  change add (mul [(1, 2)] (bank.getD 35 [])) (weighted bank tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List (Nat × Poly) := (34, [(1, -9)]) :: tail_35
private theorem value_34 : weighted bank tail_34 = [(18, 54), (20, 6), (28, 12), (30, -18), (42, -36), (45, 12), (52, -12), (63, 24), (66, -48), (78, 58), (102, -42), (110, -6), (117, -36), (182, 2), (238, -12), (242, 18), (286, -8), (338, -2), (507, 4), (578, 18), (1859, 2)] := by
  change add (mul [(1, -9)] (bank.getD 34 [])) (weighted bank tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List (Nat × Poly) := (33, [(1, 4)]) :: tail_34
private theorem value_33 : weighted bank tail_33 = [(18, 54), (20, 6), (28, 12), (30, -18), (42, -36), (45, 12), (52, -12), (63, 24), (66, -56), (78, 54), (102, -34), (110, 2), (117, -40), (130, -4), (170, -8), (182, 2), (195, -4), (238, -12), (242, 18), (338, 2), (429, 4), (442, -8), (507, 8), (578, 18), (1105, 4), (1859, -2)] := by
  change add (mul [(1, 4)] (bank.getD 33 [])) (weighted bank tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List (Nat × Poly) := (32, [(1, 9)]) :: tail_33
private theorem value_32 : weighted bank tail_32 = [(12, 9), (18, 36), (20, -3), (27, 9), (28, 12), (42, -36), (45, 3), (52, -21), (63, 24), (66, -74), (78, 72), (99, -18), (102, -34), (110, 11), (117, -49), (130, -4), (165, 9), (170, 1), (182, 2), (195, -22), (238, -12), (242, 18), (255, 9), (286, 18), (338, 2), (363, 9), (429, 22), (442, -8), (507, 8), (578, 18), (935, -9), (1105, 4), (1573, -9), (1859, -2)] := by
  change add (mul [(1, 9)] (bank.getD 32 [])) (weighted bank tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List (Nat × Poly) := (31, [(1, 2)]) :: tail_32
private theorem value_31 : weighted bank tail_31 = [(12, 9), (18, 44), (20, -3), (27, 7), (28, 12), (30, -6), (42, -36), (45, 5), (50, -2), (52, -21), (63, 24), (66, -74), (78, 70), (99, -18), (102, -42), (110, 15), (117, -51), (130, -2), (153, 2), (165, 7), (170, 5), (182, 2), (195, -20), (238, -12), (242, 18), (255, 9), (286, 14), (338, 2), (363, 9), (429, 24), (442, -4), (507, 8), (578, 18), (935, -9), (1105, 2), (1573, -9), (1859, -2)] := by
  change add (mul [(1, 2)] (bank.getD 31 [])) (weighted bank tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List (Nat × Poly) := (30, [(1, 12)]) :: tail_31
private theorem value_30 : weighted bank tail_30 = [(12, 9), (18, 44), (20, -15), (27, 7), (28, 12), (30, 30), (42, -36), (45, -19), (50, -2), (52, -9), (63, 24), (66, -86), (78, 34), (99, -6), (102, -30), (110, 15), (117, -27), (130, -2), (153, -10), (165, 7), (170, 17), (182, 2), (195, -20), (238, -12), (242, 42), (255, 9), (286, 2), (338, 2), (363, -3), (374, -24), (429, 24), (442, -4), (507, 8), (561, 12), (578, 18), (935, -9), (1105, 2), (1573, -9), (1859, -2)] := by
  change add (mul [(1, 12)] (bank.getD 30 [])) (weighted bank tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List (Nat × Poly) := (29, [(1, 2)]) :: tail_30
private theorem value_29 : weighted bank tail_29 = [(12, 9), (18, 44), (20, -15), (27, 7), (28, 12), (30, 24), (42, -36), (45, -19), (50, -2), (52, -9), (63, 24), (66, -78), (78, 40), (99, -8), (102, -38), (110, 15), (117, -27), (153, -8), (165, 7), (170, 21), (182, 2), (195, -18), (238, -12), (242, 42), (255, 9), (286, -6), (363, -3), (374, -24), (429, 24), (507, 6), (561, 12), (578, 18), (935, -9), (1573, -9)] := by
  change add (mul [(1, 2)] (bank.getD 29 [])) (weighted bank tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List (Nat × Poly) := (28, [(1, -6)]) :: tail_29
private theorem value_28 : weighted bank tail_28 = [(12, 9), (18, 44), (20, -15), (27, 7), (28, 12), (30, 42), (42, -36), (45, -19), (50, -2), (52, -9), (63, 24), (66, -90), (78, 22), (99, -8), (102, -26), (110, 15), (117, -27), (153, -8), (154, -12), (165, 7), (170, 9), (182, 2), (195, -18), (231, 6), (242, 42), (255, 9), (286, 6), (357, -6), (363, -3), (374, -24), (429, 24), (507, 6), (561, 12), (578, 18), (935, -9), (1573, -9)] := by
  change add (mul [(1, -6)] (bank.getD 28 [])) (weighted bank tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List (Nat × Poly) := (27, [(1, 12)]) :: tail_28
private theorem value_27 : weighted bank tail_27 = [(12, -3), (18, 56), (20, -3), (27, 7), (30, -6), (45, -19), (50, -2), (52, -9), (66, -30), (78, 22), (99, -8), (102, -26), (110, 15), (117, -27), (153, -8), (165, 7), (170, 9), (182, 2), (195, -18), (231, 6), (242, 18), (255, 9), (286, 6), (357, -6), (363, -3), (374, -24), (429, 24), (507, 6), (561, 12), (578, 18), (935, -9), (1573, -9)] := by
  change add (mul [(1, 12)] (bank.getD 27 [])) (weighted bank tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List (Nat × Poly) := (26, [(1, 2)]) :: tail_27
private theorem value_26 : weighted bank tail_26 = [(12, -3), (18, 56), (20, -3), (27, 7), (30, -6), (42, -2), (45, -21), (52, -9), (63, 2), (66, -30), (78, 24), (99, -8), (102, -26), (110, 11), (117, -27), (153, -8), (154, 4), (165, 9), (170, 9), (195, -18), (231, 4), (242, 18), (255, 9), (286, 6), (357, -6), (363, -3), (374, -24), (429, 24), (507, 6), (561, 12), (578, 18), (935, -9), (1573, -9)] := by
  change add (mul [(1, 2)] (bank.getD 26 [])) (weighted bank tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List (Nat × Poly) := (25, [(1, 6)]) :: tail_26
private theorem value_25 : weighted bank tail_25 = [(12, -3), (18, 56), (20, -3), (27, 7), (30, -30), (42, 10), (45, -21), (50, 12), (52, -9), (63, 2), (66, -30), (70, -12), (78, 36), (98, 12), (99, -8), (102, -26), (105, 6), (110, 11), (117, -27), (130, -12), (147, -6), (153, -8), (154, 4), (165, 9), (170, 9), (182, -12), (195, -12), (231, 4), (242, 18), (255, 9), (286, 6), (338, 12), (357, -6), (363, -3), (374, -24), (429, 24), (561, 12), (578, 18), (935, -9), (1573, -9)] := by
  change add (mul [(1, 6)] (bank.getD 25 [])) (weighted bank tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List (Nat × Poly) := (24, [(1, 9)]) :: tail_25
private theorem value_24 : weighted bank tail_24 = [(12, -21), (18, 92), (20, -3), (27, -29), (30, -30), (42, 10), (45, -21), (50, 12), (52, -9), (63, 2), (66, -12), (70, -12), (78, 36), (98, 12), (99, 10), (102, -8), (105, 6), (110, 11), (117, -27), (130, -12), (147, -6), (153, 10), (154, 4), (165, 9), (170, 9), (182, -12), (195, -12), (231, 4), (255, 9), (286, 6), (338, 12), (357, -6), (363, -3), (374, 12), (429, 24), (561, -6), (935, -9), (1573, -9)] := by
  change add (mul [(1, 9)] (bank.getD 24 [])) (weighted bank tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List (Nat × Poly) := (23, [(1, 6)]) :: tail_24
private theorem value_23 : weighted bank tail_23 = [(12, -15), (18, 74), (20, -3), (27, -17), (30, -30), (42, 10), (45, -21), (50, 12), (52, -9), (63, 2), (66, -24), (70, -12), (78, 36), (98, 12), (99, 16), (102, -2), (105, 6), (110, 11), (117, -27), (130, -12), (147, -6), (153, 4), (154, 4), (165, 9), (170, 9), (182, -12), (195, -12), (231, 4), (242, 12), (255, 9), (286, 6), (338, 12), (357, -6), (363, -9), (429, 24), (935, -9), (1573, -9)] := by
  change add (mul [(1, 6)] (bank.getD 23 [])) (weighted bank tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List (Nat × Poly) := (22, [(1, 6)]) :: tail_23
private theorem value_22 : weighted bank tail_22 = [(12, -15), (18, 68), (20, -3), (27, -23), (30, -24), (42, 10), (45, -15), (50, 12), (52, -9), (63, 2), (66, -36), (70, -12), (78, 42), (98, 12), (99, 22), (102, 10), (105, 6), (110, -1), (117, -21), (130, -12), (147, -6), (153, 4), (154, 4), (165, 9), (170, 21), (182, -12), (195, -12), (231, 4), (242, 12), (255, 3), (286, 18), (338, 12), (357, -6), (363, -9), (429, 18), (442, -12), (935, -9), (1573, -9)] := by
  change add (mul [(1, 6)] (bank.getD 22 [])) (weighted bank tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List (Nat × Poly) := (21, [(1, 9)]) :: tail_22
private theorem value_21 : weighted bank tail_21 = [(12, -6), (18, 50), (20, 6), (27, -14), (30, -42), (42, 10), (45, 12), (50, 12), (52, -18), (63, 2), (66, -54), (70, -12), (78, 60), (98, 12), (99, 4), (102, 10), (105, 6), (110, -10), (117, -30), (130, -12), (147, -6), (153, 4), (154, 4), (170, 12), (182, -12), (195, -12), (231, 4), (242, 12), (255, -6), (286, 36), (338, 12), (357, -6), (429, 36), (442, -12), (1573, -18)] := by
  change add (mul [(1, 9)] (bank.getD 21 [])) (weighted bank tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List (Nat × Poly) := (20, [(1, 12)]) :: tail_21
private theorem value_20 : weighted bank tail_20 = [(12, -6), (18, 86), (20, 6), (27, -14), (30, -42), (42, 10), (45, 12), (50, 12), (52, -18), (63, 2), (66, -54), (70, -12), (78, 48), (98, 12), (99, 4), (102, -14), (105, 6), (110, -10), (117, -42), (130, -12), (147, -6), (153, 4), (154, 28), (170, 12), (182, -12), (195, -12), (231, -8), (238, -24), (242, 12), (255, -6), (286, 12), (338, 12), (357, 6), (429, 48), (442, 12), (1573, -18)] := by
  change add (mul [(1, 12)] (bank.getD 20 [])) (weighted bank tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List (Nat × Poly) := (19, [(1, -18)]) :: tail_20
private theorem value_19 : weighted bank tail_19 = [(12, -6), (18, 194), (20, 6), (27, -32), (30, -114), (42, -26), (45, 12), (50, -24), (52, -18), (63, 2), (66, -54), (70, 24), (75, 18), (78, 12), (98, 12), (99, 4), (102, -14), (105, 6), (110, -10), (117, -42), (130, 24), (147, -6), (153, 4), (154, 28), (170, 12), (182, -48), (195, -12), (231, -8), (238, -24), (242, 12), (255, -6), (273, 18), (286, 12), (338, 12), (357, 6), (429, 48), (442, 12), (1573, -18)] := by
  change add (mul [(1, -18)] (bank.getD 19 [])) (weighted bank tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List (Nat × Poly) := (18, [(1, -9)]) :: tail_19
private theorem value_18 : weighted bank tail_18 = [(12, -6), (18, 212), (20, 6), (27, -32), (28, 18), (30, -114), (42, -80), (45, 12), (50, -24), (52, -18), (63, 2), (66, -90), (70, 24), (75, 18), (78, 12), (98, 12), (99, 4), (102, -14), (105, 6), (110, -10), (117, -42), (130, 24), (147, 12), (153, 4), (154, 10), (170, 12), (182, -48), (195, -12), (231, -8), (238, -24), (242, 30), (255, -6), (273, 18), (286, 12), (338, 12), (357, 6), (429, 48), (442, 12), (1573, -18)] := by
  change add (mul [(1, -9)] (bank.getD 18 [])) (weighted bank tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List (Nat × Poly) := (17, [(1, -6)]) :: tail_18
private theorem value_17 : weighted bank tail_17 = [(12, -6), (18, 200), (20, 6), (27, -32), (28, 18), (30, -108), (42, -92), (45, 6), (50, -24), (52, -18), (63, 8), (66, -90), (70, 24), (75, 18), (78, 18), (98, 12), (99, 4), (102, -2), (105, 6), (110, -22), (117, -36), (130, 24), (147, 12), (153, 4), (154, 10), (165, 6), (170, 12), (182, -48), (195, -12), (231, -8), (238, -12), (242, 30), (255, -6), (273, 18), (286, 24), (338, 12), (429, 42), (1573, -18)] := by
  change add (mul [(1, -6)] (bank.getD 17 [])) (weighted bank tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List (Nat × Poly) := (16, [(1, 18)]) :: tail_17
private theorem value_16 : weighted bank tail_16 = [(12, -24), (18, 218), (20, 6), (27, -32), (30, -108), (42, -38), (45, 6), (50, -24), (63, -28), (70, 24), (75, 18), (78, -18), (98, 12), (99, 4), (102, -2), (105, 6), (110, -22), (117, -18), (130, 24), (147, 12), (153, 4), (154, 28), (165, 6), (170, 12), (182, -48), (195, -12), (231, -8), (238, -12), (242, -6), (255, -6), (273, 18), (286, -12), (338, 12), (429, 6)] := by
  change add (mul [(1, 18)] (bank.getD 16 [])) (weighted bank tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List (Nat × Poly) := (15, [(1, 3)]) :: tail_16
private theorem value_15 : weighted bank tail_15 = [(12, -21), (18, 212), (20, 3), (27, -29), (28, -3), (30, -99), (42, -32), (45, 6), (50, -24), (63, -31), (66, -6), (70, 24), (75, 18), (78, -18), (98, 12), (99, -2), (102, -2), (110, -19), (117, -18), (130, 24), (147, 12), (153, 4), (154, 34), (165, 6), (170, 12), (182, -48), (195, -12), (231, -2), (238, -12), (242, -6), (255, -6), (273, 18), (286, -12), (338, 12), (363, 3), (429, 6), (847, -3)] := by
  change add (mul [(1, 3)] (bank.getD 15 [])) (weighted bank tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List (Nat × Poly) := (14, [(1, -4)]) :: tail_15
private theorem value_14 : weighted bank tail_14 = [(12, -21), (18, 200), (20, 3), (27, -29), (28, -3), (30, -99), (42, -32), (45, 6), (50, -24), (63, -31), (66, -14), (70, 24), (75, 18), (78, -18), (98, 12), (99, 2), (102, 14), (110, -19), (117, -18), (130, 24), (147, 12), (154, 34), (165, 6), (170, 12), (182, -48), (195, -12), (231, -2), (238, -12), (242, -6), (255, -6), (273, 18), (286, -12), (338, 12), (363, 3), (429, 6), (847, -3)] := by
  change add (mul [(1, -4)] (bank.getD 14 [])) (weighted bank tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List (Nat × Poly) := (13, [(1, -24)]) :: tail_14
private theorem value_13 : weighted bank tail_13 = [(12, -21), (18, 152), (20, 3), (27, -29), (28, -3), (30, -3), (42, -80), (45, -18), (50, -24), (63, -7), (66, -14), (70, 24), (75, 18), (78, -66), (98, 12), (99, 2), (102, 14), (110, -19), (117, 6), (130, 24), (147, 12), (154, 34), (165, 6), (170, 12), (182, -48), (195, -12), (231, -2), (238, -12), (242, -6), (255, -6), (273, 18), (286, -12), (338, 12), (363, 3), (429, 6), (847, -3)] := by
  change add (mul [(1, -24)] (bank.getD 13 [])) (weighted bank tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List (Nat × Poly) := (12, [(1, -6)]) :: tail_13
private theorem value_12 : weighted bank tail_12 = [(12, -21), (18, 140), (20, 3), (27, -29), (28, -3), (30, -15), (42, -56), (45, -12), (50, -24), (63, -13), (66, -14), (70, 24), (75, 18), (78, -78), (98, 12), (99, 2), (102, 14), (110, -19), (117, 12), (130, 24), (147, 12), (154, 34), (165, 6), (170, 12), (182, -48), (195, -12), (231, -2), (238, -12), (242, -6), (255, -6), (273, 18), (286, -12), (338, 12), (363, 3), (429, 6), (847, -3)] := by
  change add (mul [(1, -6)] (bank.getD 12 [])) (weighted bank tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List (Nat × Poly) := (11, [(1, 6)]) :: tail_12
private theorem value_11 : weighted bank tail_11 = [(12, -21), (18, 140), (20, 3), (27, -29), (28, -3), (30, -27), (42, -68), (45, -12), (50, -36), (63, -13), (66, -14), (70, 36), (75, 24), (78, -54), (99, 2), (102, 14), (110, -19), (117, 12), (130, 36), (147, 18), (154, 34), (165, 6), (170, 12), (182, -36), (195, -18), (231, -2), (238, -12), (242, -6), (255, -6), (273, 12), (286, -12), (363, 3), (429, 6), (847, -3)] := by
  change add (mul [(1, 6)] (bank.getD 11 [])) (weighted bank tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List (Nat × Poly) := (10, [(1, 18)]) :: tail_11
private theorem value_10 : weighted bank tail_10 = [(12, -21), (18, 104), (20, 3), (27, -29), (28, -3), (30, -63), (42, -104), (45, 6), (50, -36), (63, 5), (66, -14), (70, 36), (75, 24), (78, 18), (99, 2), (102, 14), (110, -19), (117, -6), (130, 36), (147, 18), (154, 34), (165, 6), (170, 12), (182, -36), (195, -18), (231, -2), (238, -12), (242, -6), (255, -6), (273, 12), (286, -12), (363, 3), (429, 6), (847, -3)] := by
  change add (mul [(1, 18)] (bank.getD 10 [])) (weighted bank tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List (Nat × Poly) := (9, [(1, -3)]) :: tail_10
private theorem value_9 : weighted bank tail_9 = [(12, -15), (18, 92), (20, 3), (27, -23), (28, -3), (30, -63), (42, -104), (45, 6), (50, -36), (63, 5), (66, -32), (70, 36), (75, 24), (78, 18), (99, 2), (102, 14), (110, -19), (117, -6), (130, 36), (147, 18), (154, 34), (165, 6), (170, 12), (182, -36), (195, -18), (231, -2), (238, -12), (255, -6), (273, 12), (286, -12), (363, 3), (429, 6), (847, -3)] := by
  change add (mul [(1, -3)] (bank.getD 9 [])) (weighted bank tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List (Nat × Poly) := (8, [(1, 6)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(12, -15), (18, 74), (20, 3), (27, -23), (28, -3), (30, -63), (42, -86), (45, 6), (50, -36), (63, 5), (66, -20), (70, 36), (75, 24), (78, 12), (99, 2), (102, 14), (110, -19), (130, 36), (147, 18), (154, 22), (165, 6), (170, 12), (182, -36), (195, -18), (231, -2), (238, -12), (255, -6), (273, 12), (363, 3), (847, -3)] := by
  change add (mul [(1, 6)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(1, 6)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(12, -15), (18, 80), (20, 3), (27, -17), (28, -3), (30, -63), (42, -92), (45, 6), (50, -36), (63, -1), (66, -8), (70, 36), (75, 24), (78, 12), (99, -4), (102, 2), (110, -7), (130, 36), (147, 18), (154, 10), (182, -36), (195, -18), (231, 4), (273, 12), (363, 3), (847, -3)] := by
  change add (mul [(1, 6)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, 3)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(12, -18), (18, 86), (27, -20), (30, -54), (42, -98), (50, -36), (63, 2), (66, -2), (70, 36), (75, 24), (78, 12), (99, 2), (102, 2), (110, -4), (130, 36), (147, 18), (154, 4), (182, -36), (195, -18), (231, -2), (273, 12)] := by
  change add (mul [(1, 3)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 2)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(12, -18), (18, 84), (27, -18), (30, -60), (42, -96), (50, -36), (66, 2), (70, 36), (75, 24), (78, 12), (102, 2), (130, 36), (147, 18), (182, -36), (195, -18), (273, 12)] := by
  change add (mul [(1, 2)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, 6)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, -18), (18, 72), (27, -18), (30, -60), (42, -72), (50, -36), (66, 2), (70, 36), (75, 24), (78, 36), (98, -12), (102, 2), (130, 36), (147, 18), (182, -12), (195, -18), (338, -12)] := by
  change add (mul [(1, 6)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -18)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, -18), (18, -36), (30, -24), (50, -36), (66, 2), (75, 24), (78, 72), (98, 24), (102, 2), (130, 72), (182, -48), (195, -36), (338, -12)] := by
  change add (mul [(1, -18)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -6)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, -18), (18, -24), (30, -48), (50, -24), (66, 2), (75, 24), (78, 48), (98, 24), (102, 2), (130, 48), (182, -48), (195, -24)] := by
  change add (mul [(1, -6)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -24)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, -18), (18, 24), (30, -48), (42, -48), (50, 24), (66, 2), (70, -48), (98, 24), (102, 2), (105, 24)] := by
  change add (mul [(1, -24)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 12)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, -18), (66, 2), (102, 2)] := by
  change add (mul [(1, 12)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (1, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (1, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 7, word := 0x6449b61663281000, codes := codes, equations := [equation] }

theorem checked : system.checkedAt 7 = true := by
  change (system.factorBounds && (equation.checked bank && true)) = true
  rw [equation_checked] <;> decide +kernel

theorem target_value (x : Fin 7 → ℝ) :
    eval (assign x) target = ((((1 : ℝ) * (x 4)) + ((1 : ℝ) * (x 6))) + ((-9 : ℝ) * (x 0))) := by
  simp only [target, eval_add, eval_mul, eval_constant,
    key_value (by decide : 7 ≤ 8) x (0 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (1 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (2 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (3 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (4 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (5 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (6 : Fin 7)] <;> norm_num <;> ring

theorem forced (p : Fin 7 → Plane) (hp : Function.Injective p)
    (x : Fin 7 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) =
      x (colour (k := 7) 0x6449b61663281000 i j)) :
    ((((1 : ℝ) * (x 4)) + ((1 : ℝ) * (x 6))) + ((-9 : ℝ) * (x 0))) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 7)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Length4

#print axioms Length4.checked
#print axioms Length4.target_value
#print axioms Length4.forced

namespace Length5

private abbrev tbl := table 7 7 0x6449b61663281000
private def codes : List Nat := [0x3213210, 0x5215210, 0x3216210, 0x6216210, 0x3214310, 0x4314310, 0x3215310, 0x5215310, 0x6215310, 0x4315310, 0x5315310, 0x3216310, 0x4216310, 0x5216310, 0x6216310, 0x4316310, 0x5316310, 0x5215410, 0x5315410, 0x6315410, 0x5415410, 0x6216410, 0x5316410, 0x5216510, 0x6216510, 0x5316510, 0x6316510, 0x5416510, 0x6516510, 0x6314320, 0x6514320, 0x5315320, 0x6315320, 0x6415320, 0x6515320, 0x5416320, 0x5216520, 0x6216520, 0x5316520, 0x6526520, 0x4315430, 0x5315430, 0x5415430, 0x6515430, 0x5435430, 0x5416530]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (add (mul (constant (3)) (indeterminate (primeKey 5))) (mul (constant (-11)) (indeterminate (primeKey 0))))

private theorem minor_0 : bank.getD 0 [] = [(18, -2), (30, 4), (42, 4), (50, -2), (70, 4), (98, -2), (105, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(20, -2), (30, 4), (45, -2), (75, -2), (110, 4), (165, 4), (605, -2)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -2), (42, 2), (50, -2), (70, 2), (75, 1), (78, 2), (105, -1), (130, 2), (182, -2), (195, -1)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, -2), (30, 4), (50, -2), (78, 4), (130, 4), (195, -2), (338, -2)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(18, 6), (27, -1), (30, -2), (42, -4), (70, 2), (78, -2), (98, -2), (130, -2), (147, 1), (182, 2), (195, 1)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(18, -2), (42, 4), (78, 4), (98, -2), (182, 4), (273, -2), (338, -2)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(18, -1), (27, 1), (30, -3), (42, 1), (63, -1), (66, 2), (99, -1), (110, 2), (154, -2), (231, 1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(12, -1), (18, 2), (20, -1), (27, -1), (28, 1), (30, 3), (42, -2), (45, -2), (63, 1), (66, 2), (99, 2), (110, 1), (154, -2), (231, -2), (363, -1), (847, 1)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(18, 1), (27, 1), (42, -1), (63, -1), (66, 2), (99, -1), (102, -2), (110, 2), (154, -2), (165, -1), (170, -2), (231, 1), (238, 2), (255, 1)] := by decide +kernel
private theorem minor_9 : bank.getD 9 [] = [(18, -3), (42, 3), (66, 2), (78, -1), (117, 1), (154, -2), (286, 2), (429, -1)] := by decide +kernel
private theorem minor_10 : bank.getD 10 [] = [(12, -2), (18, 4), (27, -2), (66, 6), (242, -2)] := by decide +kernel
private theorem minor_11 : bank.getD 11 [] = [(18, -2), (30, -2), (42, -2), (45, 1), (63, 1), (78, 4), (117, -1)] := by decide +kernel
private theorem minor_12 : bank.getD 12 [] = [(30, -2), (42, -2), (50, -2), (70, 2), (75, 1), (78, 4), (98, -2), (130, 2), (147, 1), (182, 2), (195, -1), (273, -1), (338, -2)] := by decide +kernel
private theorem minor_13 : bank.getD 13 [] = [(18, 2), (30, 2), (42, -1), (45, -1), (63, -1), (78, -1), (102, -2), (117, 1), (154, -2), (170, -2), (231, 1), (238, 2), (255, 1), (286, 2), (429, -1)] := by decide +kernel
private theorem minor_14 : bank.getD 14 [] = [(18, 2), (30, 2), (42, -4), (45, -1), (63, 1), (78, 2), (117, -1)] := by decide +kernel
private theorem minor_15 : bank.getD 15 [] = [(18, 2), (30, -4), (42, 2), (45, 1), (63, -1), (78, 2), (117, -1)] := by decide +kernel
private theorem minor_16 : bank.getD 16 [] = [(18, 3), (66, 2), (99, -1), (102, -4), (153, 1)] := by decide +kernel
private theorem minor_17 : bank.getD 17 [] = [(12, 1), (18, -2), (20, -1), (27, 1), (28, -1), (30, 3), (42, 2), (63, -1), (66, -2), (99, -2), (105, -2), (110, 1), (154, 2), (231, 2), (363, 1), (847, -1)] := by decide +kernel
private theorem minor_18 : bank.getD 18 [] = [(12, -1), (18, 1), (28, -1), (42, 3), (52, 1), (63, -2), (66, 5), (78, -2), (117, 1), (154, 1), (242, -2), (286, -2), (429, -2), (1573, 1)] := by decide +kernel
private theorem minor_19 : bank.getD 19 [] = [(18, 2), (30, -1), (42, 2), (45, 1), (63, -1), (78, -1), (102, -2), (110, 2), (117, -1), (165, -1), (238, -2), (286, -2), (357, 1), (429, 1), (442, 2)] := by decide +kernel
private theorem minor_20 : bank.getD 20 [] = [(18, -2), (28, -2), (42, 6), (66, 4), (147, -2), (154, 2), (242, -2)] := by decide +kernel
private theorem minor_21 : bank.getD 21 [] = [(18, -6), (27, 1), (30, 4), (42, 2), (50, 2), (70, -2), (75, -1), (78, 2), (130, -2), (182, 2), (273, -1)] := by decide +kernel
private theorem minor_22 : bank.getD 22 [] = [(18, 3), (78, -1), (102, -2), (117, -1), (154, 2), (231, -1), (238, -2), (286, -2), (357, 1), (429, 1), (442, 2)] := by decide +kernel
private theorem minor_23 : bank.getD 23 [] = [(12, 1), (18, -2), (20, 1), (27, 1), (30, -2), (45, 3), (52, -1), (66, -2), (78, 2), (99, -2), (110, -1), (117, -1), (165, -1), (170, -1), (255, -1), (286, 2), (363, 1), (429, 2), (935, 1), (1573, -1)] := by decide +kernel
private theorem minor_24 : bank.getD 24 [] = [(18, -1), (27, -1), (30, 1), (45, 1), (66, -2), (78, 1), (99, 1), (102, 2), (110, -2), (117, 1), (170, 2), (255, -1), (286, 2), (429, -1), (442, -2)] := by decide +kernel
private theorem minor_25 : bank.getD 25 [] = [(12, 1), (18, -3), (27, 2), (66, -2), (99, 1), (102, 1), (153, -1), (242, 2), (363, -1), (374, -2), (561, 1)] := by decide +kernel
private theorem minor_26 : bank.getD 26 [] = [(18, -3), (27, 2), (66, 2), (99, -1), (102, 2), (153, -1)] := by decide +kernel
private theorem minor_27 : bank.getD 27 [] = [(12, 1), (18, -3), (20, -1), (28, 1), (30, 2), (42, -2), (45, -1), (63, 3), (66, -3), (102, 2), (110, 2), (154, -1), (165, 2), (231, -1), (238, -1), (242, 2), (357, -1), (374, -2), (605, -1), (1309, 1)] := by decide +kernel
private theorem minor_28 : bank.getD 28 [] = [(12, -2), (18, 4), (27, -4), (66, 2), (99, 2), (102, 2), (153, 2), (242, -2), (374, 4), (561, -2), (578, -2)] := by decide +kernel
private theorem minor_29 : bank.getD 29 [] = [(30, -4), (42, 2), (50, 2), (70, -2), (78, 2), (98, 2), (105, 1), (130, -2), (147, -1), (182, -2), (195, 1), (338, 2), (507, -1)] := by decide +kernel
private theorem minor_30 : bank.getD 30 [] = [(42, -1), (45, -1), (50, 1), (63, 1), (78, 1), (110, -2), (154, 2), (165, 1), (182, -1), (231, -1)] := by decide +kernel
private theorem minor_31 : bank.getD 31 [] = [(12, -1), (18, 1), (20, 1), (28, -1), (30, -4), (42, 3), (63, -2), (66, 5), (154, 1), (242, -2)] := by decide +kernel
private theorem minor_32 : bank.getD 32 [] = [(30, -3), (66, 2), (78, 3), (102, -2), (154, 2), (170, 2), (231, -1), (238, -2), (286, -2), (357, 1)] := by decide +kernel
private theorem minor_33 : bank.getD 33 [] = [(30, -3), (66, 4), (78, 3), (99, -1), (102, -4), (130, 1), (153, 1), (170, 2), (195, 1), (286, -4), (338, -1), (442, 2), (507, -1), (1105, -1), (1859, 1)] := by decide +kernel
private theorem minor_34 : bank.getD 34 [] = [(20, -1), (30, 3), (45, -2), (52, 1), (66, -1), (78, -3), (99, 1), (102, 1), (117, 2), (153, -1), (170, 1), (242, 2), (286, -1), (363, -1), (374, -2), (561, 1)] := by decide +kernel
private theorem minor_35 : bank.getD 35 [] = [(18, 4), (27, -1), (30, -3), (45, 1), (50, -1), (78, -1), (102, -4), (110, 2), (117, -1), (130, 1), (153, 1), (165, -1), (170, 2), (195, 1), (286, -2), (429, 1), (442, 2), (1105, -1)] := by decide +kernel
private theorem minor_36 : bank.getD 36 [] = [(12, 1), (18, -2), (20, -1), (27, 1), (30, 2), (45, -1), (52, -1), (66, -2), (78, 2), (99, -2), (110, 1), (117, -1), (165, 1), (170, 1), (195, -2), (255, 1), (286, 2), (363, 1), (429, 2), (935, -1), (1573, -1)] := by decide +kernel
private theorem minor_37 : bank.getD 37 [] = [(66, -2), (78, -1), (102, 2), (110, 2), (117, -1), (130, -1), (170, -2), (195, -1), (286, 2), (338, 1), (429, 1), (442, -2), (507, 1), (1105, 1), (1859, -1)] := by decide +kernel
private theorem minor_38 : bank.getD 38 [] = [(18, -1), (20, -1), (27, -1), (28, 1), (30, 3), (42, -2), (45, -2), (63, 3), (66, -1), (99, 2), (102, 2), (154, -1), (170, 1), (231, -1), (238, -1), (242, 2), (357, -1), (363, -1), (374, -2), (1309, 1)] := by decide +kernel
private theorem minor_39 : bank.getD 39 [] = [(52, -2), (78, 4), (117, -2), (242, -2), (286, 2), (374, 4), (429, 2), (442, 2), (507, -2), (578, -2), (663, 2), (2431, -2)] := by decide +kernel
private theorem minor_40 : bank.getD 40 [] = [(78, 5), (182, 1), (286, -4), (338, -1), (507, -1), (1859, 1)] := by decide +kernel
private theorem minor_41 : bank.getD 41 [] = [(12, 1), (18, -4), (28, -1), (42, 4), (52, 1), (78, -3), (117, 2), (286, -1)] := by decide +kernel
private theorem minor_42 : bank.getD 42 [] = [(12, 1), (18, -4), (28, -1), (42, 4), (52, -1), (78, 3), (273, -2), (286, 1)] := by decide +kernel
private theorem minor_43 : bank.getD 43 [] = [(20, -1), (28, 1), (30, 3), (42, -3), (45, -2), (63, 2), (66, -1), (102, 1), (110, 1), (238, -1)] := by decide +kernel
private theorem minor_44 : bank.getD 44 [] = [(52, -2), (78, 8), (507, -2)] := by decide +kernel
private theorem minor_45 : bank.getD 45 [] = [(18, -3), (20, -1), (30, 3), (45, -2), (52, 1), (66, 2), (78, -2), (102, 3), (110, 1), (117, 3), (286, -1), (374, -2), (429, -1), (442, -1), (663, -1), (2431, 1)] := by decide +kernel

private def tail_46 : List (Nat × Poly) := []
private theorem value_46 : weighted bank tail_46 = [] := rfl
private def tail_45 : List (Nat × Poly) := (45, [(1, -20)]) :: tail_46
private theorem value_45 : weighted bank tail_45 = [(18, 60), (20, 20), (30, -60), (45, 40), (52, -20), (66, -40), (78, 40), (102, -60), (110, -20), (117, -60), (286, 20), (374, 40), (429, 20), (442, 20), (663, 20), (2431, -20)] := by
  change add (mul [(1, -20)] (bank.getD 45 [])) (weighted bank tail_46) = _
  rw [minor_45, value_46] <;> decide +kernel
private def tail_44 : List (Nat × Poly) := (44, [(1, 7)]) :: tail_45
private theorem value_44 : weighted bank tail_44 = [(18, 60), (20, 20), (30, -60), (45, 40), (52, -34), (66, -40), (78, 96), (102, -60), (110, -20), (117, -60), (286, 20), (374, 40), (429, 20), (442, 20), (507, -14), (663, 20), (2431, -20)] := by
  change add (mul [(1, 7)] (bank.getD 44 [])) (weighted bank tail_45) = _
  rw [minor_44, value_45] <;> decide +kernel
private def tail_43 : List (Nat × Poly) := (43, [(1, 14)]) :: tail_44
private theorem value_43 : weighted bank tail_43 = [(18, 60), (20, 6), (28, 14), (30, -18), (42, -42), (45, 12), (52, -34), (63, 28), (66, -54), (78, 96), (102, -46), (110, -6), (117, -60), (238, -14), (286, 20), (374, 40), (429, 20), (442, 20), (507, -14), (663, 20), (2431, -20)] := by
  change add (mul [(1, 14)] (bank.getD 43 [])) (weighted bank tail_44) = _
  rw [minor_43, value_44] <;> decide +kernel
private def tail_42 : List (Nat × Poly) := (42, [(1, 1)]) :: tail_43
private theorem value_42 : weighted bank tail_42 = [(12, 1), (18, 56), (20, 6), (28, 13), (30, -18), (42, -38), (45, 12), (52, -35), (63, 28), (66, -54), (78, 99), (102, -46), (110, -6), (117, -60), (238, -14), (273, -2), (286, 21), (374, 40), (429, 20), (442, 20), (507, -14), (663, 20), (2431, -20)] := by
  change add (mul [(1, 1)] (bank.getD 42 [])) (weighted bank tail_43) = _
  rw [minor_42, value_43] <;> decide +kernel
private def tail_41 : List (Nat × Poly) := (41, [(1, -1)]) :: tail_42
private theorem value_41 : weighted bank tail_41 = [(18, 60), (20, 6), (28, 14), (30, -18), (42, -42), (45, 12), (52, -36), (63, 28), (66, -54), (78, 102), (102, -46), (110, -6), (117, -62), (238, -14), (273, -2), (286, 22), (374, 40), (429, 20), (442, 20), (507, -14), (663, 20), (2431, -20)] := by
  change add (mul [(1, -1)] (bank.getD 41 [])) (weighted bank tail_42) = _
  rw [minor_41, value_42] <;> decide +kernel
private def tail_40 : List (Nat × Poly) := (40, [(1, 4)]) :: tail_41
private theorem value_40 : weighted bank tail_40 = [(18, 60), (20, 6), (28, 14), (30, -18), (42, -42), (45, 12), (52, -36), (63, 28), (66, -54), (78, 122), (102, -46), (110, -6), (117, -62), (182, 4), (238, -14), (273, -2), (286, 6), (338, -4), (374, 40), (429, 20), (442, 20), (507, -18), (663, 20), (1859, 4), (2431, -20)] := by
  change add (mul [(1, 4)] (bank.getD 40 [])) (weighted bank tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List (Nat × Poly) := (39, [(1, -10)]) :: tail_40
private theorem value_39 : weighted bank tail_39 = [(18, 60), (20, 6), (28, 14), (30, -18), (42, -42), (45, 12), (52, -16), (63, 28), (66, -54), (78, 82), (102, -46), (110, -6), (117, -42), (182, 4), (238, -14), (242, 20), (273, -2), (286, -14), (338, -4), (507, 2), (578, 20), (1859, 4)] := by
  change add (mul [(1, -10)] (bank.getD 39 [])) (weighted bank tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List (Nat × Poly) := (38, [(1, -2)]) :: tail_39
private theorem value_38 : weighted bank tail_38 = [(18, 62), (20, 8), (27, 2), (28, 12), (30, -24), (42, -38), (45, 16), (52, -16), (63, 22), (66, -52), (78, 82), (99, -4), (102, -50), (110, -6), (117, -42), (154, 2), (170, -2), (182, 4), (231, 2), (238, -12), (242, 16), (273, -2), (286, -14), (338, -4), (357, 2), (363, 2), (374, 4), (507, 2), (578, 20), (1309, -2), (1859, 4)] := by
  change add (mul [(1, -2)] (bank.getD 38 [])) (weighted bank tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List (Nat × Poly) := (37, [(1, 5)]) :: tail_38
private theorem value_37 : weighted bank tail_37 = [(18, 62), (20, 8), (27, 2), (28, 12), (30, -24), (42, -38), (45, 16), (52, -16), (63, 22), (66, -62), (78, 77), (99, -4), (102, -40), (110, 4), (117, -47), (130, -5), (154, 2), (170, -12), (182, 4), (195, -5), (231, 2), (238, -12), (242, 16), (273, -2), (286, -4), (338, 1), (357, 2), (363, 2), (374, 4), (429, 5), (442, -10), (507, 7), (578, 20), (1105, 5), (1309, -2), (1859, -1)] := by
  change add (mul [(1, 5)] (bank.getD 37 [])) (weighted bank tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List (Nat × Poly) := (36, [(1, 9)]) :: tail_37
private theorem value_36 : weighted bank tail_36 = [(12, 9), (18, 44), (20, -1), (27, 11), (28, 12), (30, -6), (42, -38), (45, 7), (52, -25), (63, 22), (66, -80), (78, 95), (99, -22), (102, -40), (110, 13), (117, -56), (130, -5), (154, 2), (165, 9), (170, -3), (182, 4), (195, -23), (231, 2), (238, -12), (242, 16), (255, 9), (273, -2), (286, 14), (338, 1), (357, 2), (363, 11), (374, 4), (429, 23), (442, -10), (507, 7), (578, 20), (935, -9), (1105, 5), (1309, -2), (1573, -9), (1859, -1)] := by
  change add (mul [(1, 9)] (bank.getD 36 [])) (weighted bank tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List (Nat × Poly) := (35, [(1, 4)]) :: tail_36
private theorem value_35 : weighted bank tail_35 = [(12, 9), (18, 60), (20, -1), (27, 7), (28, 12), (30, -18), (42, -38), (45, 11), (50, -4), (52, -25), (63, 22), (66, -80), (78, 91), (99, -22), (102, -56), (110, 21), (117, -60), (130, -1), (153, 4), (154, 2), (165, 5), (170, 5), (182, 4), (195, -19), (231, 2), (238, -12), (242, 16), (255, 9), (273, -2), (286, 6), (338, 1), (357, 2), (363, 11), (374, 4), (429, 27), (442, -2), (507, 7), (578, 20), (935, -9), (1105, 1), (1309, -2), (1573, -9), (1859, -1)] := by
  change add (mul [(1, 4)] (bank.getD 35 [])) (weighted bank tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List (Nat × Poly) := (34, [(1, 16)]) :: tail_35
private theorem value_34 : weighted bank tail_34 = [(12, 9), (18, 60), (20, -17), (27, 7), (28, 12), (30, 30), (42, -38), (45, -21), (50, -4), (52, -9), (63, 22), (66, -96), (78, 43), (99, -6), (102, -40), (110, 21), (117, -28), (130, -1), (153, -12), (154, 2), (165, 5), (170, 21), (182, 4), (195, -19), (231, 2), (238, -12), (242, 48), (255, 9), (273, -2), (286, -10), (338, 1), (357, 2), (363, -5), (374, -28), (429, 27), (442, -2), (507, 7), (561, 16), (578, 20), (935, -9), (1105, 1), (1309, -2), (1573, -9), (1859, -1)] := by
  change add (mul [(1, 16)] (bank.getD 34 [])) (weighted bank tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List (Nat × Poly) := (33, [(1, 1)]) :: tail_34
private theorem value_33 : weighted bank tail_33 = [(12, 9), (18, 60), (20, -17), (27, 7), (28, 12), (30, 27), (42, -38), (45, -21), (50, -4), (52, -9), (63, 22), (66, -92), (78, 46), (99, -7), (102, -44), (110, 21), (117, -28), (153, -11), (154, 2), (165, 5), (170, 23), (182, 4), (195, -18), (231, 2), (238, -12), (242, 48), (255, 9), (273, -2), (286, -14), (357, 2), (363, -5), (374, -28), (429, 27), (507, 6), (561, 16), (578, 20), (935, -9), (1309, -2), (1573, -9)] := by
  change add (mul [(1, 1)] (bank.getD 33 [])) (weighted bank tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List (Nat × Poly) := (32, [(1, -7)]) :: tail_33
private theorem value_32 : weighted bank tail_32 = [(12, 9), (18, 60), (20, -17), (27, 7), (28, 12), (30, 48), (42, -38), (45, -21), (50, -4), (52, -9), (63, 22), (66, -106), (78, 25), (99, -7), (102, -30), (110, 21), (117, -28), (153, -11), (154, -12), (165, 5), (170, 9), (182, 4), (195, -18), (231, 9), (238, 2), (242, 48), (255, 9), (273, -2), (357, -5), (363, -5), (374, -28), (429, 27), (507, 6), (561, 16), (578, 20), (935, -9), (1309, -2), (1573, -9)] := by
  change add (mul [(1, -7)] (bank.getD 32 [])) (weighted bank tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List (Nat × Poly) := (31, [(1, 14)]) :: tail_32
private theorem value_31 : weighted bank tail_31 = [(12, -5), (18, 74), (20, -3), (27, 7), (28, -2), (30, -8), (42, 4), (45, -21), (50, -4), (52, -9), (63, -6), (66, -36), (78, 25), (99, -7), (102, -30), (110, 21), (117, -28), (153, -11), (154, 2), (165, 5), (170, 9), (182, 4), (195, -18), (231, 9), (238, 2), (242, 20), (255, 9), (273, -2), (357, -5), (363, -5), (374, -28), (429, 27), (507, 6), (561, 16), (578, 20), (935, -9), (1309, -2), (1573, -9)] := by
  change add (mul [(1, 14)] (bank.getD 31 [])) (weighted bank tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List (Nat × Poly) := (30, [(1, 4)]) :: tail_31
private theorem value_30 : weighted bank tail_30 = [(12, -5), (18, 74), (20, -3), (27, 7), (28, -2), (30, -8), (45, -25), (52, -9), (63, -2), (66, -36), (78, 29), (99, -7), (102, -30), (110, 13), (117, -28), (153, -11), (154, 10), (165, 9), (170, 9), (195, -18), (231, 5), (238, 2), (242, 20), (255, 9), (273, -2), (357, -5), (363, -5), (374, -28), (429, 27), (507, 6), (561, 16), (578, 20), (935, -9), (1309, -2), (1573, -9)] := by
  change add (mul [(1, 4)] (bank.getD 30 [])) (weighted bank tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List (Nat × Poly) := (29, [(1, 6)]) :: tail_30
private theorem value_29 : weighted bank tail_29 = [(12, -5), (18, 74), (20, -3), (27, 7), (28, -2), (30, -32), (42, 12), (45, -25), (50, 12), (52, -9), (63, -2), (66, -36), (70, -12), (78, 41), (98, 12), (99, -7), (102, -30), (105, 6), (110, 13), (117, -28), (130, -12), (147, -6), (153, -11), (154, 10), (165, 9), (170, 9), (182, -12), (195, -12), (231, 5), (238, 2), (242, 20), (255, 9), (273, -2), (338, 12), (357, -5), (363, -5), (374, -28), (429, 27), (561, 16), (578, 20), (935, -9), (1309, -2), (1573, -9)] := by
  change add (mul [(1, 6)] (bank.getD 29 [])) (weighted bank tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List (Nat × Poly) := (28, [(1, 10)]) :: tail_29
private theorem value_28 : weighted bank tail_28 = [(12, -25), (18, 114), (20, -3), (27, -33), (28, -2), (30, -32), (42, 12), (45, -25), (50, 12), (52, -9), (63, -2), (66, -16), (70, -12), (78, 41), (98, 12), (99, 13), (102, -10), (105, 6), (110, 13), (117, -28), (130, -12), (147, -6), (153, 9), (154, 10), (165, 9), (170, 9), (182, -12), (195, -12), (231, 5), (238, 2), (255, 9), (273, -2), (338, 12), (357, -5), (363, -5), (374, 12), (429, 27), (561, -4), (935, -9), (1309, -2), (1573, -9)] := by
  change add (mul [(1, 10)] (bank.getD 28 [])) (weighted bank tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List (Nat × Poly) := (27, [(1, 2)]) :: tail_28
private theorem value_27 : weighted bank tail_27 = [(12, -23), (18, 108), (20, -5), (27, -33), (30, -28), (42, 8), (45, -27), (50, 12), (52, -9), (63, 4), (66, -22), (70, -12), (78, 41), (98, 12), (99, 13), (102, -6), (105, 6), (110, 17), (117, -28), (130, -12), (147, -6), (153, 9), (154, 8), (165, 13), (170, 9), (182, -12), (195, -12), (231, 3), (242, 4), (255, 9), (273, -2), (338, 12), (357, -7), (363, -5), (374, 8), (429, 27), (561, -4), (605, -2), (935, -9), (1573, -9)] := by
  change add (mul [(1, 2)] (bank.getD 27 [])) (weighted bank tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List (Nat × Poly) := (26, [(1, 2)]) :: tail_27
private theorem value_26 : weighted bank tail_26 = [(12, -23), (18, 102), (20, -5), (27, -29), (30, -28), (42, 8), (45, -27), (50, 12), (52, -9), (63, 4), (66, -18), (70, -12), (78, 41), (98, 12), (99, 11), (102, -2), (105, 6), (110, 17), (117, -28), (130, -12), (147, -6), (153, 7), (154, 8), (165, 13), (170, 9), (182, -12), (195, -12), (231, 3), (242, 4), (255, 9), (273, -2), (338, 12), (357, -7), (363, -5), (374, 8), (429, 27), (561, -4), (605, -2), (935, -9), (1573, -9)] := by
  change add (mul [(1, 2)] (bank.getD 26 [])) (weighted bank tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List (Nat × Poly) := (25, [(1, 4)]) :: tail_26
private theorem value_25 : weighted bank tail_25 = [(12, -19), (18, 90), (20, -5), (27, -21), (30, -28), (42, 8), (45, -27), (50, 12), (52, -9), (63, 4), (66, -26), (70, -12), (78, 41), (98, 12), (99, 15), (102, 2), (105, 6), (110, 17), (117, -28), (130, -12), (147, -6), (153, 3), (154, 8), (165, 13), (170, 9), (182, -12), (195, -12), (231, 3), (242, 12), (255, 9), (273, -2), (338, 12), (357, -7), (363, -9), (429, 27), (605, -2), (935, -9), (1573, -9)] := by
  change add (mul [(1, 4)] (bank.getD 25 [])) (weighted bank tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List (Nat × Poly) := (24, [(1, 7)]) :: tail_25
private theorem value_24 : weighted bank tail_24 = [(12, -19), (18, 83), (20, -5), (27, -28), (30, -21), (42, 8), (45, -20), (50, 12), (52, -9), (63, 4), (66, -40), (70, -12), (78, 48), (98, 12), (99, 22), (102, 16), (105, 6), (110, 3), (117, -21), (130, -12), (147, -6), (153, 3), (154, 8), (165, 13), (170, 23), (182, -12), (195, -12), (231, 3), (242, 12), (255, 2), (273, -2), (286, 14), (338, 12), (357, -7), (363, -9), (429, 20), (442, -14), (605, -2), (935, -9), (1573, -9)] := by
  change add (mul [(1, 7)] (bank.getD 24 [])) (weighted bank tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List (Nat × Poly) := (23, [(1, 9)]) :: tail_24
private theorem value_23 : weighted bank tail_23 = [(12, -10), (18, 65), (20, 4), (27, -19), (30, -39), (42, 8), (45, 7), (50, 12), (52, -18), (63, 4), (66, -58), (70, -12), (78, 66), (98, 12), (99, 4), (102, 16), (105, 6), (110, -6), (117, -30), (130, -12), (147, -6), (153, 3), (154, 8), (165, 4), (170, 14), (182, -12), (195, -12), (231, 3), (242, 12), (255, -7), (273, -2), (286, 32), (338, 12), (357, -7), (429, 38), (442, -14), (605, -2), (1573, -18)] := by
  change add (mul [(1, 9)] (bank.getD 23 [])) (weighted bank tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List (Nat × Poly) := (22, [(1, 12)]) :: tail_23
private theorem value_22 : weighted bank tail_22 = [(12, -10), (18, 101), (20, 4), (27, -19), (30, -39), (42, 8), (45, 7), (50, 12), (52, -18), (63, 4), (66, -58), (70, -12), (78, 54), (98, 12), (99, 4), (102, -8), (105, 6), (110, -6), (117, -42), (130, -12), (147, -6), (153, 3), (154, 32), (165, 4), (170, 14), (182, -12), (195, -12), (231, -9), (238, -24), (242, 12), (255, -7), (273, -2), (286, 8), (338, 12), (357, 5), (429, 50), (442, 10), (605, -2), (1573, -18)] := by
  change add (mul [(1, 12)] (bank.getD 22 [])) (weighted bank tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List (Nat × Poly) := (21, [(1, -18)]) :: tail_22
private theorem value_21 : weighted bank tail_21 = [(12, -10), (18, 209), (20, 4), (27, -37), (30, -111), (42, -28), (45, 7), (50, -24), (52, -18), (63, 4), (66, -58), (70, 24), (75, 18), (78, 18), (98, 12), (99, 4), (102, -8), (105, 6), (110, -6), (117, -42), (130, 24), (147, -6), (153, 3), (154, 32), (165, 4), (170, 14), (182, -48), (195, -12), (231, -9), (238, -24), (242, 12), (255, -7), (273, 16), (286, 8), (338, 12), (357, 5), (429, 50), (442, 10), (605, -2), (1573, -18)] := by
  change add (mul [(1, -18)] (bank.getD 21 [])) (weighted bank tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List (Nat × Poly) := (20, [(1, -9)]) :: tail_21
private theorem value_20 : weighted bank tail_20 = [(12, -10), (18, 227), (20, 4), (27, -37), (28, 18), (30, -111), (42, -82), (45, 7), (50, -24), (52, -18), (63, 4), (66, -94), (70, 24), (75, 18), (78, 18), (98, 12), (99, 4), (102, -8), (105, 6), (110, -6), (117, -42), (130, 24), (147, 12), (153, 3), (154, 14), (165, 4), (170, 14), (182, -48), (195, -12), (231, -9), (238, -24), (242, 30), (255, -7), (273, 16), (286, 8), (338, 12), (357, 5), (429, 50), (442, 10), (605, -2), (1573, -18)] := by
  change add (mul [(1, -9)] (bank.getD 20 [])) (weighted bank tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List (Nat × Poly) := (19, [(1, -5)]) :: tail_20
private theorem value_19 : weighted bank tail_19 = [(12, -10), (18, 217), (20, 4), (27, -37), (28, 18), (30, -106), (42, -92), (45, 2), (50, -24), (52, -18), (63, 9), (66, -94), (70, 24), (75, 18), (78, 23), (98, 12), (99, 4), (102, 2), (105, 6), (110, -16), (117, -37), (130, 24), (147, 12), (153, 3), (154, 14), (165, 9), (170, 14), (182, -48), (195, -12), (231, -9), (238, -14), (242, 30), (255, -7), (273, 16), (286, 18), (338, 12), (429, 45), (605, -2), (1573, -18)] := by
  change add (mul [(1, -5)] (bank.getD 19 [])) (weighted bank tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List (Nat × Poly) := (18, [(1, 18)]) :: tail_19
private theorem value_18 : weighted bank tail_18 = [(12, -28), (18, 235), (20, 4), (27, -37), (30, -106), (42, -38), (45, 2), (50, -24), (63, -27), (66, -4), (70, 24), (75, 18), (78, -13), (98, 12), (99, 4), (102, 2), (105, 6), (110, -16), (117, -19), (130, 24), (147, 12), (153, 3), (154, 32), (165, 9), (170, 14), (182, -48), (195, -12), (231, -9), (238, -14), (242, -6), (255, -7), (273, 16), (286, -18), (338, 12), (429, 9), (605, -2)] := by
  change add (mul [(1, 18)] (bank.getD 18 [])) (weighted bank tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List (Nat × Poly) := (17, [(1, 3)]) :: tail_18
private theorem value_17 : weighted bank tail_17 = [(12, -25), (18, 229), (20, 1), (27, -34), (28, -3), (30, -97), (42, -32), (45, 2), (50, -24), (63, -30), (66, -10), (70, 24), (75, 18), (78, -13), (98, 12), (99, -2), (102, 2), (110, -13), (117, -19), (130, 24), (147, 12), (153, 3), (154, 38), (165, 9), (170, 14), (182, -48), (195, -12), (231, -3), (238, -14), (242, -6), (255, -7), (273, 16), (286, -18), (338, 12), (363, 3), (429, 9), (605, -2), (847, -3)] := by
  change add (mul [(1, 3)] (bank.getD 17 [])) (weighted bank tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List (Nat × Poly) := (16, [(1, -3)]) :: tail_17
private theorem value_16 : weighted bank tail_16 = [(12, -25), (18, 220), (20, 1), (27, -34), (28, -3), (30, -97), (42, -32), (45, 2), (50, -24), (63, -30), (66, -16), (70, 24), (75, 18), (78, -13), (98, 12), (99, 1), (102, 14), (110, -13), (117, -19), (130, 24), (147, 12), (154, 38), (165, 9), (170, 14), (182, -48), (195, -12), (231, -3), (238, -14), (242, -6), (255, -7), (273, 16), (286, -18), (338, 12), (363, 3), (429, 9), (605, -2), (847, -3)] := by
  change add (mul [(1, -3)] (bank.getD 16 [])) (weighted bank tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List (Nat × Poly) := (15, [(1, -23)]) :: tail_16
private theorem value_15 : weighted bank tail_15 = [(12, -25), (18, 174), (20, 1), (27, -34), (28, -3), (30, -5), (42, -78), (45, -21), (50, -24), (63, -7), (66, -16), (70, 24), (75, 18), (78, -59), (98, 12), (99, 1), (102, 14), (110, -13), (117, 4), (130, 24), (147, 12), (154, 38), (165, 9), (170, 14), (182, -48), (195, -12), (231, -3), (238, -14), (242, -6), (255, -7), (273, 16), (286, -18), (338, 12), (363, 3), (429, 9), (605, -2), (847, -3)] := by
  change add (mul [(1, -23)] (bank.getD 15 [])) (weighted bank tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List (Nat × Poly) := (14, [(1, -7)]) :: tail_15
private theorem value_14 : weighted bank tail_14 = [(12, -25), (18, 160), (20, 1), (27, -34), (28, -3), (30, -19), (42, -50), (45, -14), (50, -24), (63, -14), (66, -16), (70, 24), (75, 18), (78, -73), (98, 12), (99, 1), (102, 14), (110, -13), (117, 11), (130, 24), (147, 12), (154, 38), (165, 9), (170, 14), (182, -48), (195, -12), (231, -3), (238, -14), (242, -6), (255, -7), (273, 16), (286, -18), (338, 12), (363, 3), (429, 9), (605, -2), (847, -3)] := by
  change add (mul [(1, -7)] (bank.getD 14 [])) (weighted bank tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List (Nat × Poly) := (13, [(1, 2)]) :: tail_14
private theorem value_13 : weighted bank tail_13 = [(12, -25), (18, 164), (20, 1), (27, -34), (28, -3), (30, -15), (42, -52), (45, -16), (50, -24), (63, -16), (66, -16), (70, 24), (75, 18), (78, -75), (98, 12), (99, 1), (102, 10), (110, -13), (117, 13), (130, 24), (147, 12), (154, 34), (165, 9), (170, 10), (182, -48), (195, -12), (231, -1), (238, -10), (242, -6), (255, -5), (273, 16), (286, -14), (338, 12), (363, 3), (429, 7), (605, -2), (847, -3)] := by
  change add (mul [(1, 2)] (bank.getD 13 [])) (weighted bank tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List (Nat × Poly) := (12, [(1, 12)]) :: tail_13
private theorem value_12 : weighted bank tail_12 = [(12, -25), (18, 164), (20, 1), (27, -34), (28, -3), (30, -39), (42, -76), (45, -16), (50, -48), (63, -16), (66, -16), (70, 48), (75, 30), (78, -27), (98, -12), (99, 1), (102, 10), (110, -13), (117, 13), (130, 48), (147, 24), (154, 34), (165, 9), (170, 10), (182, -24), (195, -24), (231, -1), (238, -10), (242, -6), (255, -5), (273, 4), (286, -14), (338, -12), (363, 3), (429, 7), (605, -2), (847, -3)] := by
  change add (mul [(1, 12)] (bank.getD 12 [])) (weighted bank tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List (Nat × Poly) := (11, [(1, 20)]) :: tail_12
private theorem value_11 : weighted bank tail_11 = [(12, -25), (18, 124), (20, 1), (27, -34), (28, -3), (30, -79), (42, -116), (45, 4), (50, -48), (63, 4), (66, -16), (70, 48), (75, 30), (78, 53), (98, -12), (99, 1), (102, 10), (110, -13), (117, -7), (130, 48), (147, 24), (154, 34), (165, 9), (170, 10), (182, -24), (195, -24), (231, -1), (238, -10), (242, -6), (255, -5), (273, 4), (286, -14), (338, -12), (363, 3), (429, 7), (605, -2), (847, -3)] := by
  change add (mul [(1, 20)] (bank.getD 11 [])) (weighted bank tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List (Nat × Poly) := (10, [(1, -3)]) :: tail_11
private theorem value_10 : weighted bank tail_10 = [(12, -19), (18, 112), (20, 1), (27, -28), (28, -3), (30, -79), (42, -116), (45, 4), (50, -48), (63, 4), (66, -34), (70, 48), (75, 30), (78, 53), (98, -12), (99, 1), (102, 10), (110, -13), (117, -7), (130, 48), (147, 24), (154, 34), (165, 9), (170, 10), (182, -24), (195, -24), (231, -1), (238, -10), (255, -5), (273, 4), (286, -14), (338, -12), (363, 3), (429, 7), (605, -2), (847, -3)] := by
  change add (mul [(1, -3)] (bank.getD 10 [])) (weighted bank tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List (Nat × Poly) := (9, [(1, 7)]) :: tail_10
private theorem value_9 : weighted bank tail_9 = [(12, -19), (18, 91), (20, 1), (27, -28), (28, -3), (30, -79), (42, -95), (45, 4), (50, -48), (63, 4), (66, -20), (70, 48), (75, 30), (78, 46), (98, -12), (99, 1), (102, 10), (110, -13), (130, 48), (147, 24), (154, 20), (165, 9), (170, 10), (182, -24), (195, -24), (231, -1), (238, -10), (255, -5), (273, 4), (338, -12), (363, 3), (605, -2), (847, -3)] := by
  change add (mul [(1, 7)] (bank.getD 9 [])) (weighted bank tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List (Nat × Poly) := (8, [(1, 5)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(12, -19), (18, 96), (20, 1), (27, -23), (28, -3), (30, -79), (42, -100), (45, 4), (50, -48), (63, -1), (66, -10), (70, 48), (75, 30), (78, 46), (98, -12), (99, -4), (110, -3), (130, 48), (147, 24), (154, 10), (165, 4), (182, -24), (195, -24), (231, 4), (273, 4), (338, -12), (363, 3), (605, -2), (847, -3)] := by
  change add (mul [(1, 5)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(1, 3)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(12, -22), (18, 102), (20, -2), (27, -26), (30, -70), (42, -106), (45, -2), (50, -48), (63, 2), (66, -4), (70, 48), (75, 30), (78, 46), (98, -12), (99, 2), (130, 48), (147, 24), (154, 4), (165, 4), (182, -24), (195, -24), (231, -2), (273, 4), (338, -12), (605, -2)] := by
  change add (mul [(1, 3)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, 2)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(12, -22), (18, 100), (20, -2), (27, -24), (30, -76), (42, -104), (45, -2), (50, -48), (70, 48), (75, 30), (78, 46), (98, -12), (110, 4), (130, 48), (147, 24), (165, 4), (182, -24), (195, -24), (273, 4), (338, -12), (605, -2)] := by
  change add (mul [(1, 2)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, 2)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(12, -22), (18, 96), (20, -2), (27, -24), (30, -76), (42, -96), (45, -2), (50, -48), (70, 48), (75, 30), (78, 54), (98, -16), (110, 4), (130, 48), (147, 24), (165, 4), (182, -16), (195, -24), (338, -16), (605, -2)] := by
  change add (mul [(1, 2)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -24)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, -22), (18, -48), (20, -2), (30, -28), (45, -2), (50, -48), (75, 30), (78, 102), (98, 32), (110, 4), (130, 96), (165, 4), (182, -64), (195, -48), (338, -16), (605, -2)] := by
  change add (mul [(1, -24)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, -8)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, -22), (18, -32), (20, -2), (30, -60), (45, -2), (50, -32), (75, 30), (78, 70), (98, 32), (110, 4), (130, 64), (165, 4), (182, -64), (195, -32), (605, -2)] := by
  change add (mul [(1, -8)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, -32)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, -22), (18, 32), (20, -2), (30, -60), (42, -64), (45, -2), (50, 32), (70, -64), (75, -2), (78, 6), (98, 32), (105, 32), (110, 4), (165, 4), (605, -2)] := by
  change add (mul [(1, -32)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, -1)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, -22), (18, 32), (30, -64), (42, -64), (50, 32), (70, -64), (78, 6), (98, 32), (105, 32)] := by
  change add (mul [(1, -1)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, 16)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, -22), (78, 6)] := by
  change add (mul [(1, 16)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(0, 0), (1, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(0, 0), (1, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 7, word := 0x6449b61663281000, codes := codes, equations := [equation] }

theorem checked : system.checkedAt 7 = true := by
  change (system.factorBounds && (equation.checked bank && true)) = true
  rw [equation_checked] <;> decide +kernel

theorem target_value (x : Fin 7 → ℝ) :
    eval (assign x) target = (((3 : ℝ) * (x 5)) + ((-11 : ℝ) * (x 0))) := by
  simp only [target, eval_add, eval_mul, eval_constant,
    key_value (by decide : 7 ≤ 8) x (0 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (1 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (2 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (3 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (4 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (5 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (6 : Fin 7)] <;> norm_num <;> ring

theorem forced (p : Fin 7 → Plane) (hp : Function.Injective p)
    (x : Fin 7 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) =
      x (colour (k := 7) 0x6449b61663281000 i j)) :
    (((3 : ℝ) * (x 5)) + ((-11 : ℝ) * (x 0))) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 7)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Length5

#print axioms Length5.checked
#print axioms Length5.target_value
#print axioms Length5.forced

namespace Quadratic

private abbrev tbl := table 7 7 0x6449b61663281000
private def codes : List Nat := [0x3213210, 0x3216210, 0x6216210, 0x3214310, 0x4314310, 0x3215310, 0x5215310, 0x6215310, 0x4315310, 0x5315310, 0x3216310, 0x6216310, 0x4316310, 0x5316310, 0x5215410, 0x5315410, 0x6315410, 0x5415410, 0x6216410, 0x5316410, 0x5216510, 0x6216510, 0x5316510, 0x6316510, 0x6516510, 0x6314320, 0x6514320, 0x5315320, 0x6315320, 0x6415320, 0x6515320, 0x5416320, 0x5216520, 0x6216520, 0x6526520, 0x4315430, 0x6515430, 0x5435430, 0x5416530, 0x6516530]
private def bank : List Poly := codes.map (minor tbl)

def target : Poly := (add (add (mul (constant (1)) (mul (indeterminate (primeKey 6)) (indeterminate (primeKey 6)))) (mul (constant (-9)) (mul (indeterminate (primeKey 0)) (indeterminate (primeKey 6))))) (mul (constant (12)) (mul (indeterminate (primeKey 0)) (indeterminate (primeKey 0)))))

private theorem minor_0 : bank.getD 0 [] = [(18, -2), (30, 4), (42, 4), (50, -2), (70, 4), (98, -2), (105, -2)] := by decide +kernel
private theorem minor_1 : bank.getD 1 [] = [(18, -2), (42, 2), (50, -2), (70, 2), (75, 1), (78, 2), (105, -1), (130, 2), (182, -2), (195, -1)] := by decide +kernel
private theorem minor_2 : bank.getD 2 [] = [(18, -2), (30, 4), (50, -2), (78, 4), (130, 4), (195, -2), (338, -2)] := by decide +kernel
private theorem minor_3 : bank.getD 3 [] = [(18, 6), (27, -1), (30, -2), (42, -4), (70, 2), (78, -2), (98, -2), (130, -2), (147, 1), (182, 2), (195, 1)] := by decide +kernel
private theorem minor_4 : bank.getD 4 [] = [(18, -2), (42, 4), (78, 4), (98, -2), (182, 4), (273, -2), (338, -2)] := by decide +kernel
private theorem minor_5 : bank.getD 5 [] = [(18, -1), (27, 1), (30, -3), (42, 1), (63, -1), (66, 2), (99, -1), (110, 2), (154, -2), (231, 1)] := by decide +kernel
private theorem minor_6 : bank.getD 6 [] = [(12, -1), (18, 2), (20, -1), (27, -1), (28, 1), (30, 3), (42, -2), (45, -2), (63, 1), (66, 2), (99, 2), (110, 1), (154, -2), (231, -2), (363, -1), (847, 1)] := by decide +kernel
private theorem minor_7 : bank.getD 7 [] = [(18, 1), (27, 1), (42, -1), (63, -1), (66, 2), (99, -1), (102, -2), (110, 2), (154, -2), (165, -1), (170, -2), (231, 1), (238, 2), (255, 1)] := by decide +kernel
private theorem minor_8 : bank.getD 8 [] = [(18, -3), (42, 3), (66, 2), (78, -1), (117, 1), (154, -2), (286, 2), (429, -1)] := by decide +kernel
private theorem minor_9 : bank.getD 9 [] = [(12, -2), (18, 4), (27, -2), (66, 6), (242, -2)] := by decide +kernel
private theorem minor_10 : bank.getD 10 [] = [(18, -2), (30, -2), (42, -2), (45, 1), (63, 1), (78, 4), (117, -1)] := by decide +kernel
private theorem minor_11 : bank.getD 11 [] = [(18, 2), (30, 2), (42, -4), (45, -1), (63, 1), (78, 2), (117, -1)] := by decide +kernel
private theorem minor_12 : bank.getD 12 [] = [(18, 2), (30, -4), (42, 2), (45, 1), (63, -1), (78, 2), (117, -1)] := by decide +kernel
private theorem minor_13 : bank.getD 13 [] = [(18, 3), (66, 2), (99, -1), (102, -4), (153, 1)] := by decide +kernel
private theorem minor_14 : bank.getD 14 [] = [(12, 1), (18, -2), (20, -1), (27, 1), (28, -1), (30, 3), (42, 2), (63, -1), (66, -2), (99, -2), (105, -2), (110, 1), (154, 2), (231, 2), (363, 1), (847, -1)] := by decide +kernel
private theorem minor_15 : bank.getD 15 [] = [(12, -1), (18, 1), (28, -1), (42, 3), (52, 1), (63, -2), (66, 5), (78, -2), (117, 1), (154, 1), (242, -2), (286, -2), (429, -2), (1573, 1)] := by decide +kernel
private theorem minor_16 : bank.getD 16 [] = [(18, 2), (30, -1), (42, 2), (45, 1), (63, -1), (78, -1), (102, -2), (110, 2), (117, -1), (165, -1), (238, -2), (286, -2), (357, 1), (429, 1), (442, 2)] := by decide +kernel
private theorem minor_17 : bank.getD 17 [] = [(18, -2), (28, -2), (42, 6), (66, 4), (147, -2), (154, 2), (242, -2)] := by decide +kernel
private theorem minor_18 : bank.getD 18 [] = [(18, -6), (27, 1), (30, 4), (42, 2), (50, 2), (70, -2), (75, -1), (78, 2), (130, -2), (182, 2), (273, -1)] := by decide +kernel
private theorem minor_19 : bank.getD 19 [] = [(18, 3), (78, -1), (102, -2), (117, -1), (154, 2), (231, -1), (238, -2), (286, -2), (357, 1), (429, 1), (442, 2)] := by decide +kernel
private theorem minor_20 : bank.getD 20 [] = [(12, 1), (18, -2), (20, 1), (27, 1), (30, -2), (45, 3), (52, -1), (66, -2), (78, 2), (99, -2), (110, -1), (117, -1), (165, -1), (170, -1), (255, -1), (286, 2), (363, 1), (429, 2), (935, 1), (1573, -1)] := by decide +kernel
private theorem minor_21 : bank.getD 21 [] = [(18, -1), (27, -1), (30, 1), (45, 1), (66, -2), (78, 1), (99, 1), (102, 2), (110, -2), (117, 1), (170, 2), (255, -1), (286, 2), (429, -1), (442, -2)] := by decide +kernel
private theorem minor_22 : bank.getD 22 [] = [(12, 1), (18, -3), (27, 2), (66, -2), (99, 1), (102, 1), (153, -1), (242, 2), (363, -1), (374, -2), (561, 1)] := by decide +kernel
private theorem minor_23 : bank.getD 23 [] = [(18, -3), (27, 2), (66, 2), (99, -1), (102, 2), (153, -1)] := by decide +kernel
private theorem minor_24 : bank.getD 24 [] = [(12, -2), (18, 4), (27, -4), (66, 2), (99, 2), (102, 2), (153, 2), (242, -2), (374, 4), (561, -2), (578, -2)] := by decide +kernel
private theorem minor_25 : bank.getD 25 [] = [(30, -4), (42, 2), (50, 2), (70, -2), (78, 2), (98, 2), (105, 1), (130, -2), (147, -1), (182, -2), (195, 1), (338, 2), (507, -1)] := by decide +kernel
private theorem minor_26 : bank.getD 26 [] = [(42, -1), (45, -1), (50, 1), (63, 1), (78, 1), (110, -2), (154, 2), (165, 1), (182, -1), (231, -1)] := by decide +kernel
private theorem minor_27 : bank.getD 27 [] = [(12, -1), (18, 1), (20, 1), (28, -1), (30, -4), (42, 3), (63, -2), (66, 5), (154, 1), (242, -2)] := by decide +kernel
private theorem minor_28 : bank.getD 28 [] = [(30, -3), (66, 2), (78, 3), (102, -2), (154, 2), (170, 2), (231, -1), (238, -2), (286, -2), (357, 1)] := by decide +kernel
private theorem minor_29 : bank.getD 29 [] = [(30, -3), (66, 4), (78, 3), (99, -1), (102, -4), (130, 1), (153, 1), (170, 2), (195, 1), (286, -4), (338, -1), (442, 2), (507, -1), (1105, -1), (1859, 1)] := by decide +kernel
private theorem minor_30 : bank.getD 30 [] = [(20, -1), (30, 3), (45, -2), (52, 1), (66, -1), (78, -3), (99, 1), (102, 1), (117, 2), (153, -1), (170, 1), (242, 2), (286, -1), (363, -1), (374, -2), (561, 1)] := by decide +kernel
private theorem minor_31 : bank.getD 31 [] = [(18, 4), (27, -1), (30, -3), (45, 1), (50, -1), (78, -1), (102, -4), (110, 2), (117, -1), (130, 1), (153, 1), (165, -1), (170, 2), (195, 1), (286, -2), (429, 1), (442, 2), (1105, -1)] := by decide +kernel
private theorem minor_32 : bank.getD 32 [] = [(12, 1), (18, -2), (20, -1), (27, 1), (30, 2), (45, -1), (52, -1), (66, -2), (78, 2), (99, -2), (110, 1), (117, -1), (165, 1), (170, 1), (195, -2), (255, 1), (286, 2), (363, 1), (429, 2), (935, -1), (1573, -1)] := by decide +kernel
private theorem minor_33 : bank.getD 33 [] = [(66, -2), (78, -1), (102, 2), (110, 2), (117, -1), (130, -1), (170, -2), (195, -1), (286, 2), (338, 1), (429, 1), (442, -2), (507, 1), (1105, 1), (1859, -1)] := by decide +kernel
private theorem minor_34 : bank.getD 34 [] = [(52, -2), (78, 4), (117, -2), (242, -2), (286, 2), (374, 4), (429, 2), (442, 2), (507, -2), (578, -2), (663, 2), (2431, -2)] := by decide +kernel
private theorem minor_35 : bank.getD 35 [] = [(78, 5), (182, 1), (286, -4), (338, -1), (507, -1), (1859, 1)] := by decide +kernel
private theorem minor_36 : bank.getD 36 [] = [(20, -1), (28, 1), (30, 3), (42, -3), (45, -2), (63, 2), (66, -1), (102, 1), (110, 1), (238, -1)] := by decide +kernel
private theorem minor_37 : bank.getD 37 [] = [(52, -2), (78, 8), (507, -2)] := by decide +kernel
private theorem minor_38 : bank.getD 38 [] = [(18, -3), (20, -1), (30, 3), (45, -2), (52, 1), (66, 2), (78, -2), (102, 3), (110, 1), (117, 3), (286, -1), (374, -2), (429, -1), (442, -1), (663, -1), (2431, 1)] := by decide +kernel
private theorem minor_39 : bank.getD 39 [] = [(12, -1), (18, 3), (27, -2), (66, -1), (99, 1), (102, 2), (153, -1), (374, 2), (561, -1), (578, -2), (867, 1)] := by decide +kernel

private def tail_40 : List (Nat × Poly) := []
private theorem value_40 : weighted bank tail_40 = [] := rfl
private def tail_39 : List (Nat × Poly) := (39, [(1, 2)]) :: tail_40
private theorem value_39 : weighted bank tail_39 = [(12, -2), (18, 6), (27, -4), (66, -2), (99, 2), (102, 4), (153, -2), (374, 4), (561, -2), (578, -4), (867, 2)] := by
  change add (mul [(1, 2)] (bank.getD 39 [])) (weighted bank tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List (Nat × Poly) := (38, [(1, 26)]) :: tail_39
private theorem value_38 : weighted bank tail_38 = [(12, -2), (18, -72), (20, -26), (27, -4), (30, 78), (45, -52), (52, 26), (66, 50), (78, -52), (99, 2), (102, 82), (110, 26), (117, 78), (153, -2), (286, -26), (374, -48), (429, -26), (442, -26), (561, -2), (578, -4), (663, -26), (867, 2), (2431, 26)] := by
  change add (mul [(1, 26)] (bank.getD 38 [])) (weighted bank tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List (Nat × Poly) := (37, [(1, -9)]) :: tail_38
private theorem value_37 : weighted bank tail_37 = [(12, -2), (18, -72), (20, -26), (27, -4), (30, 78), (45, -52), (52, 44), (66, 50), (78, -124), (99, 2), (102, 82), (110, 26), (117, 78), (153, -2), (286, -26), (374, -48), (429, -26), (442, -26), (507, 18), (561, -2), (578, -4), (663, -26), (867, 2), (2431, 26)] := by
  change add (mul [(1, -9)] (bank.getD 37 [])) (weighted bank tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List (Nat × Poly) := (36, [(1, -18)]) :: tail_37
private theorem value_36 : weighted bank tail_36 = [(12, -2), (18, -72), (20, -8), (27, -4), (28, -18), (30, 24), (42, 54), (45, -16), (52, 44), (63, -36), (66, 68), (78, -124), (99, 2), (102, 64), (110, 8), (117, 78), (153, -2), (238, 18), (286, -26), (374, -48), (429, -26), (442, -26), (507, 18), (561, -2), (578, -4), (663, -26), (867, 2), (2431, 26)] := by
  change add (mul [(1, -18)] (bank.getD 36 [])) (weighted bank tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List (Nat × Poly) := (35, [(1, -3)]) :: tail_36
private theorem value_35 : weighted bank tail_35 = [(12, -2), (18, -72), (20, -8), (27, -4), (28, -18), (30, 24), (42, 54), (45, -16), (52, 44), (63, -36), (66, 68), (78, -139), (99, 2), (102, 64), (110, 8), (117, 78), (153, -2), (182, -3), (238, 18), (286, -14), (338, 3), (374, -48), (429, -26), (442, -26), (507, 21), (561, -2), (578, -4), (663, -26), (867, 2), (1859, -3), (2431, 26)] := by
  change add (mul [(1, -3)] (bank.getD 35 [])) (weighted bank tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List (Nat × Poly) := (34, [(1, 13)]) :: tail_35
private theorem value_34 : weighted bank tail_34 = [(12, -2), (18, -72), (20, -8), (27, -4), (28, -18), (30, 24), (42, 54), (45, -16), (52, 18), (63, -36), (66, 68), (78, -87), (99, 2), (102, 64), (110, 8), (117, 52), (153, -2), (182, -3), (238, 18), (242, -26), (286, 12), (338, 3), (374, 4), (507, -5), (561, -2), (578, -30), (867, 2), (1859, -3)] := by
  change add (mul [(1, 13)] (bank.getD 34 [])) (weighted bank tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List (Nat × Poly) := (33, [(1, -6)]) :: tail_34
private theorem value_33 : weighted bank tail_33 = [(12, -2), (18, -72), (20, -8), (27, -4), (28, -18), (30, 24), (42, 54), (45, -16), (52, 18), (63, -36), (66, 80), (78, -81), (99, 2), (102, 52), (110, -4), (117, 58), (130, 6), (153, -2), (170, 12), (182, -3), (195, 6), (238, 18), (242, -26), (338, -3), (374, 4), (429, -6), (442, 12), (507, -11), (561, -2), (578, -30), (867, 2), (1105, -6), (1859, 3)] := by
  change add (mul [(1, -6)] (bank.getD 33 [])) (weighted bank tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List (Nat × Poly) := (32, [(1, -14)]) :: tail_33
private theorem value_32 : weighted bank tail_32 = [(12, -16), (18, -44), (20, 6), (27, -18), (28, -18), (30, -4), (42, 54), (45, -2), (52, 32), (63, -36), (66, 108), (78, -109), (99, 30), (102, 52), (110, -18), (117, 72), (130, 6), (153, -2), (165, -14), (170, -2), (182, -3), (195, 34), (238, 18), (242, -26), (255, -14), (286, -28), (338, -3), (363, -14), (374, 4), (429, -34), (442, 12), (507, -11), (561, -2), (578, -30), (867, 2), (935, 14), (1105, -6), (1573, 14), (1859, 3)] := by
  change add (mul [(1, -14)] (bank.getD 32 [])) (weighted bank tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List (Nat × Poly) := (31, [(1, -3)]) :: tail_32
private theorem value_31 : weighted bank tail_31 = [(12, -16), (18, -56), (20, 6), (27, -15), (28, -18), (30, 5), (42, 54), (45, -5), (50, 3), (52, 32), (63, -36), (66, 108), (78, -106), (99, 30), (102, 64), (110, -24), (117, 75), (130, 3), (153, -5), (165, -11), (170, -8), (182, -3), (195, 31), (238, 18), (242, -26), (255, -14), (286, -22), (338, -3), (363, -14), (374, 4), (429, -37), (442, 6), (507, -11), (561, -2), (578, -30), (867, 2), (935, 14), (1105, -3), (1573, 14), (1859, 3)] := by
  change add (mul [(1, -3)] (bank.getD 31 [])) (weighted bank tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List (Nat × Poly) := (30, [(1, -18)]) :: tail_31
private theorem value_30 : weighted bank tail_30 = [(12, -16), (18, -56), (20, 24), (27, -15), (28, -18), (30, -49), (42, 54), (45, 31), (50, 3), (52, 14), (63, -36), (66, 126), (78, -52), (99, 12), (102, 46), (110, -24), (117, 39), (130, 3), (153, 13), (165, -11), (170, -26), (182, -3), (195, 31), (238, 18), (242, -62), (255, -14), (286, -4), (338, -3), (363, 4), (374, 40), (429, -37), (442, 6), (507, -11), (561, -20), (578, -30), (867, 2), (935, 14), (1105, -3), (1573, 14), (1859, 3)] := by
  change add (mul [(1, -18)] (bank.getD 30 [])) (weighted bank tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List (Nat × Poly) := (29, [(1, -3)]) :: tail_30
private theorem value_29 : weighted bank tail_29 = [(12, -16), (18, -56), (20, 24), (27, -15), (28, -18), (30, -40), (42, 54), (45, 31), (50, 3), (52, 14), (63, -36), (66, 114), (78, -61), (99, 15), (102, 58), (110, -24), (117, 39), (153, 10), (165, -11), (170, -32), (182, -3), (195, 28), (238, 18), (242, -62), (255, -14), (286, 8), (363, 4), (374, 40), (429, -37), (507, -8), (561, -20), (578, -30), (867, 2), (935, 14), (1573, 14)] := by
  change add (mul [(1, -3)] (bank.getD 29 [])) (weighted bank tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List (Nat × Poly) := (28, [(1, 9)]) :: tail_29
private theorem value_28 : weighted bank tail_28 = [(12, -16), (18, -56), (20, 24), (27, -15), (28, -18), (30, -67), (42, 54), (45, 31), (50, 3), (52, 14), (63, -36), (66, 132), (78, -34), (99, 15), (102, 40), (110, -24), (117, 39), (153, 10), (154, 18), (165, -11), (170, -14), (182, -3), (195, 28), (231, -9), (242, -62), (255, -14), (286, -10), (357, 9), (363, 4), (374, 40), (429, -37), (507, -8), (561, -20), (578, -30), (867, 2), (935, 14), (1573, 14)] := by
  change add (mul [(1, 9)] (bank.getD 28 [])) (weighted bank tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List (Nat × Poly) := (27, [(1, -18)]) :: tail_28
private theorem value_27 : weighted bank tail_27 = [(12, 2), (18, -74), (20, 6), (27, -15), (30, 5), (45, 31), (50, 3), (52, 14), (66, 42), (78, -34), (99, 15), (102, 40), (110, -24), (117, 39), (153, 10), (165, -11), (170, -14), (182, -3), (195, 28), (231, -9), (242, -26), (255, -14), (286, -10), (357, 9), (363, 4), (374, 40), (429, -37), (507, -8), (561, -20), (578, -30), (867, 2), (935, 14), (1573, 14)] := by
  change add (mul [(1, -18)] (bank.getD 27 [])) (weighted bank tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List (Nat × Poly) := (26, [(1, -3)]) :: tail_27
private theorem value_26 : weighted bank tail_26 = [(12, 2), (18, -74), (20, 6), (27, -15), (30, 5), (42, 3), (45, 34), (52, 14), (63, -3), (66, 42), (78, -37), (99, 15), (102, 40), (110, -18), (117, 39), (153, 10), (154, -6), (165, -14), (170, -14), (195, 28), (231, -6), (242, -26), (255, -14), (286, -10), (357, 9), (363, 4), (374, 40), (429, -37), (507, -8), (561, -20), (578, -30), (867, 2), (935, 14), (1573, 14)] := by
  change add (mul [(1, -3)] (bank.getD 26 [])) (weighted bank tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List (Nat × Poly) := (25, [(1, -8)]) :: tail_26
private theorem value_25 : weighted bank tail_25 = [(12, 2), (18, -74), (20, 6), (27, -15), (30, 37), (42, -13), (45, 34), (50, -16), (52, 14), (63, -3), (66, 42), (70, 16), (78, -53), (98, -16), (99, 15), (102, 40), (105, -8), (110, -18), (117, 39), (130, 16), (147, 8), (153, 10), (154, -6), (165, -14), (170, -14), (182, 16), (195, 20), (231, -6), (242, -26), (255, -14), (286, -10), (338, -16), (357, 9), (363, 4), (374, 40), (429, -37), (561, -20), (578, -30), (867, 2), (935, 14), (1573, 14)] := by
  change add (mul [(1, -8)] (bank.getD 25 [])) (weighted bank tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List (Nat × Poly) := (24, [(1, -15)]) :: tail_25
private theorem value_24 : weighted bank tail_24 = [(12, 32), (18, -134), (20, 6), (27, 45), (30, 37), (42, -13), (45, 34), (50, -16), (52, 14), (63, -3), (66, 12), (70, 16), (78, -53), (98, -16), (99, -15), (102, 10), (105, -8), (110, -18), (117, 39), (130, 16), (147, 8), (153, -20), (154, -6), (165, -14), (170, -14), (182, 16), (195, 20), (231, -6), (242, 4), (255, -14), (286, -10), (338, -16), (357, 9), (363, 4), (374, -20), (429, -37), (561, 10), (867, 2), (935, 14), (1573, 14)] := by
  change add (mul [(1, -15)] (bank.getD 24 [])) (weighted bank tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List (Nat × Poly) := (23, [(1, -2)]) :: tail_24
private theorem value_23 : weighted bank tail_23 = [(12, 32), (18, -128), (20, 6), (27, 41), (30, 37), (42, -13), (45, 34), (50, -16), (52, 14), (63, -3), (66, 8), (70, 16), (78, -53), (98, -16), (99, -13), (102, 6), (105, -8), (110, -18), (117, 39), (130, 16), (147, 8), (153, -18), (154, -6), (165, -14), (170, -14), (182, 16), (195, 20), (231, -6), (242, 4), (255, -14), (286, -10), (338, -16), (357, 9), (363, 4), (374, -20), (429, -37), (561, 10), (867, 2), (935, 14), (1573, 14)] := by
  change add (mul [(1, -2)] (bank.getD 23 [])) (weighted bank tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List (Nat × Poly) := (22, [(1, -10)]) :: tail_23
private theorem value_22 : weighted bank tail_22 = [(12, 22), (18, -98), (20, 6), (27, 21), (30, 37), (42, -13), (45, 34), (50, -16), (52, 14), (63, -3), (66, 28), (70, 16), (78, -53), (98, -16), (99, -23), (102, -4), (105, -8), (110, -18), (117, 39), (130, 16), (147, 8), (153, -8), (154, -6), (165, -14), (170, -14), (182, 16), (195, 20), (231, -6), (242, -16), (255, -14), (286, -10), (338, -16), (357, 9), (363, 14), (429, -37), (867, 2), (935, 14), (1573, 14)] := by
  change add (mul [(1, -10)] (bank.getD 22 [])) (weighted bank tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List (Nat × Poly) := (21, [(1, -9)]) :: tail_22
private theorem value_21 : weighted bank tail_21 = [(12, 22), (18, -89), (20, 6), (27, 30), (30, 28), (42, -13), (45, 25), (50, -16), (52, 14), (63, -3), (66, 46), (70, 16), (78, -62), (98, -16), (99, -32), (102, -22), (105, -8), (117, 30), (130, 16), (147, 8), (153, -8), (154, -6), (165, -14), (170, -32), (182, 16), (195, 20), (231, -6), (242, -16), (255, -5), (286, -28), (338, -16), (357, 9), (363, 14), (429, -28), (442, 18), (867, 2), (935, 14), (1573, 14)] := by
  change add (mul [(1, -9)] (bank.getD 21 [])) (weighted bank tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List (Nat × Poly) := (20, [(1, -14)]) :: tail_21
private theorem value_20 : weighted bank tail_20 = [(12, 8), (18, -61), (20, -8), (27, 16), (30, 56), (42, -13), (45, -17), (50, -16), (52, 28), (63, -3), (66, 74), (70, 16), (78, -90), (98, -16), (99, -4), (102, -22), (105, -8), (110, 14), (117, 44), (130, 16), (147, 8), (153, -8), (154, -6), (170, -18), (182, 16), (195, 20), (231, -6), (242, -16), (255, 9), (286, -56), (338, -16), (357, 9), (429, -56), (442, 18), (867, 2), (1573, 28)] := by
  change add (mul [(1, -14)] (bank.getD 20 [])) (weighted bank tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List (Nat × Poly) := (19, [(1, -18)]) :: tail_20
private theorem value_19 : weighted bank tail_19 = [(12, 8), (18, -115), (20, -8), (27, 16), (30, 56), (42, -13), (45, -17), (50, -16), (52, 28), (63, -3), (66, 74), (70, 16), (78, -72), (98, -16), (99, -4), (102, 14), (105, -8), (110, 14), (117, 62), (130, 16), (147, 8), (153, -8), (154, -42), (170, -18), (182, 16), (195, 20), (231, 12), (238, 36), (242, -16), (255, 9), (286, -20), (338, -16), (357, -9), (429, -74), (442, -18), (867, 2), (1573, 28)] := by
  change add (mul [(1, -18)] (bank.getD 19 [])) (weighted bank tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List (Nat × Poly) := (18, [(1, 28)]) :: tail_19
private theorem value_18 : weighted bank tail_18 = [(12, 8), (18, -283), (20, -8), (27, 44), (30, 168), (42, 43), (45, -17), (50, 40), (52, 28), (63, -3), (66, 74), (70, -40), (75, -28), (78, -16), (98, -16), (99, -4), (102, 14), (105, -8), (110, 14), (117, 62), (130, -40), (147, 8), (153, -8), (154, -42), (170, -18), (182, 72), (195, 20), (231, 12), (238, 36), (242, -16), (255, 9), (273, -28), (286, -20), (338, -16), (357, -9), (429, -74), (442, -18), (867, 2), (1573, 28)] := by
  change add (mul [(1, 28)] (bank.getD 18 [])) (weighted bank tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List (Nat × Poly) := (17, [(1, 14)]) :: tail_18
private theorem value_17 : weighted bank tail_17 = [(12, 8), (18, -311), (20, -8), (27, 44), (28, -28), (30, 168), (42, 127), (45, -17), (50, 40), (52, 28), (63, -3), (66, 130), (70, -40), (75, -28), (78, -16), (98, -16), (99, -4), (102, 14), (105, -8), (110, 14), (117, 62), (130, -40), (147, -20), (153, -8), (154, -14), (170, -18), (182, 72), (195, 20), (231, 12), (238, 36), (242, -44), (255, 9), (273, -28), (286, -20), (338, -16), (357, -9), (429, -74), (442, -18), (867, 2), (1573, 28)] := by
  change add (mul [(1, 14)] (bank.getD 17 [])) (weighted bank tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List (Nat × Poly) := (16, [(1, 9)]) :: tail_17
private theorem value_16 : weighted bank tail_16 = [(12, 8), (18, -293), (20, -8), (27, 44), (28, -28), (30, 159), (42, 145), (45, -8), (50, 40), (52, 28), (63, -12), (66, 130), (70, -40), (75, -28), (78, -25), (98, -16), (99, -4), (102, -4), (105, -8), (110, 32), (117, 53), (130, -40), (147, -20), (153, -8), (154, -14), (165, -9), (170, -18), (182, 72), (195, 20), (231, 12), (238, 18), (242, -44), (255, 9), (273, -28), (286, -38), (338, -16), (429, -65), (867, 2), (1573, 28)] := by
  change add (mul [(1, 9)] (bank.getD 16 [])) (weighted bank tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List (Nat × Poly) := (15, [(1, -28)]) :: tail_16
private theorem value_15 : weighted bank tail_15 = [(12, 36), (18, -321), (20, -8), (27, 44), (30, 159), (42, 61), (45, -8), (50, 40), (63, 44), (66, -10), (70, -40), (75, -28), (78, 31), (98, -16), (99, -4), (102, -4), (105, -8), (110, 32), (117, 25), (130, -40), (147, -20), (153, -8), (154, -42), (165, -9), (170, -18), (182, 72), (195, 20), (231, 12), (238, 18), (242, 12), (255, 9), (273, -28), (286, 18), (338, -16), (429, -9), (867, 2)] := by
  change add (mul [(1, -28)] (bank.getD 15 [])) (weighted bank tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List (Nat × Poly) := (14, [(1, -4)]) :: tail_15
private theorem value_14 : weighted bank tail_14 = [(12, 32), (18, -313), (20, -4), (27, 40), (28, 4), (30, 147), (42, 53), (45, -8), (50, 40), (63, 48), (66, -2), (70, -40), (75, -28), (78, 31), (98, -16), (99, 4), (102, -4), (110, 28), (117, 25), (130, -40), (147, -20), (153, -8), (154, -50), (165, -9), (170, -18), (182, 72), (195, 20), (231, 4), (238, 18), (242, 12), (255, 9), (273, -28), (286, 18), (338, -16), (363, -4), (429, -9), (847, 4), (867, 2)] := by
  change add (mul [(1, -4)] (bank.getD 14 [])) (weighted bank tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List (Nat × Poly) := (13, [(1, 8)]) :: tail_14
private theorem value_13 : weighted bank tail_13 = [(12, 32), (18, -289), (20, -4), (27, 40), (28, 4), (30, 147), (42, 53), (45, -8), (50, 40), (63, 48), (66, 14), (70, -40), (75, -28), (78, 31), (98, -16), (99, -4), (102, -36), (110, 28), (117, 25), (130, -40), (147, -20), (154, -50), (165, -9), (170, -18), (182, 72), (195, 20), (231, 4), (238, 18), (242, 12), (255, 9), (273, -28), (286, 18), (338, -16), (363, -4), (429, -9), (847, 4), (867, 2)] := by
  change add (mul [(1, 8)] (bank.getD 13 [])) (weighted bank tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List (Nat × Poly) := (12, [(1, 36)]) :: tail_13
private theorem value_12 : weighted bank tail_12 = [(12, 32), (18, -217), (20, -4), (27, 40), (28, 4), (30, 3), (42, 125), (45, 28), (50, 40), (63, 12), (66, 14), (70, -40), (75, -28), (78, 103), (98, -16), (99, -4), (102, -36), (110, 28), (117, -11), (130, -40), (147, -20), (154, -50), (165, -9), (170, -18), (182, 72), (195, 20), (231, 4), (238, 18), (242, 12), (255, 9), (273, -28), (286, 18), (338, -16), (363, -4), (429, -9), (847, 4), (867, 2)] := by
  change add (mul [(1, 36)] (bank.getD 12 [])) (weighted bank tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List (Nat × Poly) := (11, [(1, 8)]) :: tail_12
private theorem value_11 : weighted bank tail_11 = [(12, 32), (18, -201), (20, -4), (27, 40), (28, 4), (30, 19), (42, 93), (45, 20), (50, 40), (63, 20), (66, 14), (70, -40), (75, -28), (78, 119), (98, -16), (99, -4), (102, -36), (110, 28), (117, -19), (130, -40), (147, -20), (154, -50), (165, -9), (170, -18), (182, 72), (195, 20), (231, 4), (238, 18), (242, 12), (255, 9), (273, -28), (286, 18), (338, -16), (363, -4), (429, -9), (847, 4), (867, 2)] := by
  change add (mul [(1, 8)] (bank.getD 11 [])) (weighted bank tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List (Nat × Poly) := (10, [(1, -28)]) :: tail_11
private theorem value_10 : weighted bank tail_10 = [(12, 32), (18, -145), (20, -4), (27, 40), (28, 4), (30, 75), (42, 149), (45, -8), (50, 40), (63, -8), (66, 14), (70, -40), (75, -28), (78, 7), (98, -16), (99, -4), (102, -36), (110, 28), (117, 9), (130, -40), (147, -20), (154, -50), (165, -9), (170, -18), (182, 72), (195, 20), (231, 4), (238, 18), (242, 12), (255, 9), (273, -28), (286, 18), (338, -16), (363, -4), (429, -9), (847, 4), (867, 2)] := by
  change add (mul [(1, -28)] (bank.getD 10 [])) (weighted bank tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List (Nat × Poly) := (9, [(1, 6)]) :: tail_10
private theorem value_9 : weighted bank tail_9 = [(12, 20), (18, -121), (20, -4), (27, 28), (28, 4), (30, 75), (42, 149), (45, -8), (50, 40), (63, -8), (66, 50), (70, -40), (75, -28), (78, 7), (98, -16), (99, -4), (102, -36), (110, 28), (117, 9), (130, -40), (147, -20), (154, -50), (165, -9), (170, -18), (182, 72), (195, 20), (231, 4), (238, 18), (255, 9), (273, -28), (286, 18), (338, -16), (363, -4), (429, -9), (847, 4), (867, 2)] := by
  change add (mul [(1, 6)] (bank.getD 9 [])) (weighted bank tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List (Nat × Poly) := (8, [(1, -9)]) :: tail_9
private theorem value_8 : weighted bank tail_8 = [(12, 20), (18, -94), (20, -4), (27, 28), (28, 4), (30, 75), (42, 122), (45, -8), (50, 40), (63, -8), (66, 32), (70, -40), (75, -28), (78, 16), (98, -16), (99, -4), (102, -36), (110, 28), (130, -40), (147, -20), (154, -32), (165, -9), (170, -18), (182, 72), (195, 20), (231, 4), (238, 18), (255, 9), (273, -28), (338, -16), (363, -4), (847, 4), (867, 2)] := by
  change add (mul [(1, -9)] (bank.getD 8 [])) (weighted bank tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List (Nat × Poly) := (7, [(1, -9)]) :: tail_8
private theorem value_7 : weighted bank tail_7 = [(12, 20), (18, -103), (20, -4), (27, 19), (28, 4), (30, 75), (42, 131), (45, -8), (50, 40), (63, 1), (66, 14), (70, -40), (75, -28), (78, 16), (98, -16), (99, 5), (102, -18), (110, 10), (130, -40), (147, -20), (154, -14), (182, 72), (195, 20), (231, -5), (273, -28), (338, -16), (363, -4), (847, 4), (867, 2)] := by
  change add (mul [(1, -9)] (bank.getD 7 [])) (weighted bank tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List (Nat × Poly) := (6, [(1, -4)]) :: tail_7
private theorem value_6 : weighted bank tail_6 = [(12, 24), (18, -111), (27, 23), (30, 63), (42, 139), (50, 40), (63, -3), (66, 6), (70, -40), (75, -28), (78, 16), (98, -16), (99, -3), (102, -18), (110, 6), (130, -40), (147, -20), (154, -6), (182, 72), (195, 20), (231, 3), (273, -28), (338, -16), (867, 2)] := by
  change add (mul [(1, -4)] (bank.getD 6 [])) (weighted bank tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List (Nat × Poly) := (5, [(1, -3)]) :: tail_6
private theorem value_5 : weighted bank tail_5 = [(12, 24), (18, -108), (27, 20), (30, 72), (42, 136), (50, 40), (70, -40), (75, -28), (78, 16), (98, -16), (102, -18), (130, -40), (147, -20), (182, 72), (195, 20), (273, -28), (338, -16), (867, 2)] := by
  change add (mul [(1, -3)] (bank.getD 5 [])) (weighted bank tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List (Nat × Poly) := (4, [(1, -14)]) :: tail_5
private theorem value_4 : weighted bank tail_4 = [(12, 24), (18, -80), (27, 20), (30, 72), (42, 80), (50, 40), (70, -40), (75, -28), (78, -40), (98, 12), (102, -18), (130, -40), (147, -20), (182, 16), (195, 20), (338, 12), (867, 2)] := by
  change add (mul [(1, -14)] (bank.getD 4 [])) (weighted bank tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List (Nat × Poly) := (3, [(1, 20)]) :: tail_4
private theorem value_3 : weighted bank tail_3 = [(12, 24), (18, 40), (30, 32), (50, 40), (75, -28), (78, -80), (98, -28), (102, -18), (130, -80), (182, 56), (195, 40), (338, 12), (867, 2)] := by
  change add (mul [(1, 20)] (bank.getD 3 [])) (weighted bank tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List (Nat × Poly) := (2, [(1, 6)]) :: tail_3
private theorem value_2 : weighted bank tail_2 = [(12, 24), (18, 28), (30, 56), (50, 28), (75, -28), (78, -56), (98, -28), (102, -18), (130, -56), (182, 56), (195, 28), (867, 2)] := by
  change add (mul [(1, 6)] (bank.getD 2 [])) (weighted bank tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List (Nat × Poly) := (1, [(1, 28)]) :: tail_2
private theorem value_1 : weighted bank tail_1 = [(12, 24), (18, -28), (30, 56), (42, 56), (50, -28), (70, 56), (98, -28), (102, -18), (105, -28), (867, 2)] := by
  change add (mul [(1, 28)] (bank.getD 1 [])) (weighted bank tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List (Nat × Poly) := (0, [(1, -14)]) :: tail_1
private theorem value_0 : weighted bank tail_0 = [(12, 24), (102, -18), (867, 2)] := by
  change add (mul [(1, -14)] (bank.getD 0 [])) (weighted bank tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def equation : Equation :=
  { target := target, scale := 2, nonzeroFactors := [(1, 0)],
    combination := tail_0 }

private theorem equation_checked : equation.checked bank = true := by
  change (decide ((2 : Int) ≠ 0) && isZero (sub
    (mul (constant 2) (mul target (product primeKey [(1, 0)])))
    (weighted bank tail_0))) = true
  rw [value_0] <;> decide +kernel

def system : System :=
  { palette := 7, word := 0x6449b61663281000, codes := codes, equations := [equation] }

theorem checked : system.checkedAt 7 = true := by
  change (system.factorBounds && (equation.checked bank && true)) = true
  rw [equation_checked] <;> decide +kernel

theorem target_value (x : Fin 7 → ℝ) :
    eval (assign x) target = ((((1 : ℝ) * ((x 6) * (x 6))) + ((-9 : ℝ) * ((x 0) * (x 6)))) + ((12 : ℝ) * ((x 0) * (x 0)))) := by
  simp only [target, eval_add, eval_mul, eval_constant,
    key_value (by decide : 7 ≤ 8) x (0 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (1 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (2 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (3 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (4 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (5 : Fin 7),
    key_value (by decide : 7 ≤ 8) x (6 : Fin 7)] <;> norm_num <;> ring

theorem forced (p : Fin 7 → Plane) (hp : Function.Injective p)
    (x : Fin 7 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) =
      x (colour (k := 7) 0x6449b61663281000 i j)) :
    ((((1 : ℝ) * ((x 6) * (x 6))) + ((-9 : ℝ) * ((x 0) * (x 6)))) + ((12 : ℝ) * ((x 0) * (x 0)))) = 0 := by
  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)
  have all := System.realizationAt (s := system) (n := 7)
    (by decide) checked p x hx nonzero measured
  have result := all equation (by simp only [system, List.mem_singleton])
  change eval (assign x) target = 0 at result
  rw [target_value] at result
  exact result

end Quadratic

#print axioms Quadratic.checked
#print axioms Quadratic.target_value
#print axioms Quadratic.forced

end Erdos132.CoreTwentyNineQuadratic
