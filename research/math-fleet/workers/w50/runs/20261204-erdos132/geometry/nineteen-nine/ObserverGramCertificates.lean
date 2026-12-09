import ReflectedGramSoundness
import PatternRestriction

namespace Erdos132.ObserverGramCertificates

open Erdos132.ReflectedSparse Erdos132.ReflectedPattern
open Erdos132.PatternRestriction

set_option maxHeartbeats 0
set_option maxRecDepth 150000

namespace Core4Spokes000006

private abbrev tbl := table 7 7 0x614181a000440000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3216210 = [(12, 1), (18, -1), (30, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x6216210 = [(12, 6), (18, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x3216310 = [(20, -1), (30, -1), (50, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x6316310 = [(20, 6), (50, -2)] := by decide +kernel

private def tail_5 : List WeightedMinor := []
private theorem value_5 : sumTerms tbl tail_5 = [] := rfl
private def tail_4 : List WeightedMinor := (0x6316310, [(1, 1)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(20, 6), (50, -2)] := by
  change add (mul [(1, 1)] (minor tbl 0x6316310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x3216310, [(1, -2)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(20, 8), (30, 2), (50, -4)] := by
  change add (mul [(1, -2)] (minor tbl 0x3216310)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x6216210, [(1, 1)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(12, 6), (18, -2), (20, 8), (30, 2), (50, -4)] := by
  change add (mul [(1, 1)] (minor tbl 0x6216210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3216210, [(1, 2)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(12, 8), (18, -4), (20, 8), (30, 4), (50, -4)] := by
  change add (mul [(1, 2)] (minor tbl 0x3216210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -2)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 4)] := by
  change add (mul [(1, -2)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x614181a000440000, scale := 4,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 4) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes000006

#print axioms Core4Spokes000006.all_checked
#print axioms Core4Spokes000006.no_realization

namespace Core4Spokes666666

private abbrev tbl := table 7 7 0x6d7199a180470000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3216210 = [(12, 1), (18, -1), (30, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5216210 = [(12, 1), (18, -1), (42, 1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x6214310 = [(8, -1), (12, 1), (30, -1), (50, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x6215310 = [(8, -1), (12, 1), (30, -1), (70, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x4216310 = [(8, -1), (20, 1), (30, -1), (66, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4316310 = [(20, 1), (50, -1), (110, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_10 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x5216410 = [(8, 1), (12, -1), (20, -1), (78, 1)] := by decide +kernel

private def tail_12 : List WeightedMinor := []
private theorem value_12 : sumTerms tbl tail_12 = [] := rfl
private def tail_11 : List WeightedMinor := (0x5216410, [(1, 6)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 6), (12, -6), (20, -6), (78, 6)] := by
  change add (mul [(1, 6)] (minor tbl 0x5216410)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x5315410, [(1, 4)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 6), (12, 6), (20, -6), (44, -12), (52, 8), (78, -2), (130, 4)] := by
  change add (mul [(1, 4)] (minor tbl 0x5315410)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4215410, [(1, -2)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 6), (12, 6), (28, -6), (44, -12), (52, 12)] := by
  change add (mul [(1, -2)] (minor tbl 0x4215410)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4316310, [(1, 12)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 6), (12, 6), (20, 12), (28, -6), (44, -12), (50, -12), (52, 12), (110, 12)] := by
  change add (mul [(1, 12)] (minor tbl 0x4316310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x4216310, [(1, -6)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 12), (12, 6), (20, 6), (28, -6), (30, 6), (44, -12), (50, -12), (52, 12), (66, -6), (110, 12)] := by
  change add (mul [(1, -6)] (minor tbl 0x4216310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x6215310, [(1, -3)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 15), (12, 3), (20, 6), (28, -6), (30, 9), (44, -12), (50, -12), (52, 12), (66, -6), (70, -3), (110, 12)] := by
  change add (mul [(1, -3)] (minor tbl 0x6215310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x5215310, [(1, 3)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(12, 15), (18, 3), (20, 12), (30, 3), (42, -6), (44, -12), (50, -12), (52, 12), (66, -6), (110, 12)] := by
  change add (mul [(1, 3)] (minor tbl 0x5215310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x6214310, [(1, -12)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 12), (12, 3), (18, 3), (20, 12), (30, 15), (42, -6), (44, -12), (50, -24), (52, 12), (66, -6), (110, 12)] := by
  change add (mul [(1, -12)] (minor tbl 0x6214310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x4214310, [(1, 6)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, -18), (12, 15), (18, 3), (20, 36), (30, 3), (42, -6), (50, -18), (52, 12)] := by
  change add (mul [(1, 6)] (minor tbl 0x4214310)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5216210, [(1, 6)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -18), (12, 21), (18, -3), (20, 36), (30, 3), (50, -18), (52, 12)] := by
  change add (mul [(1, 6)] (minor tbl 0x5216210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3216210, [(1, 15)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, -18), (12, 36), (18, -18), (20, 36), (30, 18), (50, -18), (52, 12)] := by
  change add (mul [(1, 15)] (minor tbl 0x3216210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -9)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(52, 12)] := by
  change add (mul [(1, -9)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x6d7199a180470000, scale := 12,
    factors := [(0, 0), (0, 0), (5, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 12) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes666666

#print axioms Core4Spokes666666.all_checked
#print axioms Core4Spokes666666.no_realization

namespace Core4Spokes012346

private abbrev tbl := table 7 7 0x695989a040440000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(8, 2), (12, 3), (18, -2), (20, -4), (30, 4), (50, 2), (66, -4), (75, -1), (99, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x3215210 = [(8, 2), (12, 3), (18, -6), (20, -2), (27, 1), (28, -2), (30, 2), (42, 2), (70, 2), (105, -1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x3216210 = [(12, 4), (18, -1), (20, -2), (30, 2), (42, -4), (50, 2), (63, 1), (75, -1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x4216210 = [(20, 2), (30, 5), (45, -1), (50, -2), (66, -4), (99, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x6216210 = [(30, 8), (45, -2), (50, -2)] := by decide +kernel
private theorem minor_8 : minor tbl 0x3214310 = [(8, -2), (12, 2), (20, -3), (30, -2), (44, 2), (50, 6), (66, -2), (110, -2), (125, -1), (165, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_10 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x6214310 = [(8, -2), (12, -1), (28, 2), (30, 2), (42, 1), (44, 2), (50, 2), (66, -2), (70, -2), (75, -1), (110, -2), (165, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x6215310 = [(8, -2), (12, -1), (28, 2), (42, 3), (68, 2), (70, 2), (98, -2), (102, -2), (105, -1), (170, -2), (255, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x3216310 = [(12, -2), (18, 2), (20, -2), (28, 2), (30, -3), (42, -2), (50, 6), (70, -2), (105, 1), (125, -1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x4216310 = [(8, -2), (12, -3), (18, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 2), (99, -1), (110, -4), (165, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x5216310 = [(8, -2), (12, -3), (18, 6), (20, 4), (27, -1), (30, -4), (50, 1), (68, 2), (102, -2), (170, -2), (255, 1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x6216310 = [(12, -4), (18, 1), (30, 2), (42, 4), (50, 2), (63, -1), (70, -2), (75, -1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x6316310 = [(18, -2), (30, 4), (42, 4), (50, -2), (70, 4), (98, -2), (105, -2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_23 : minor tbl 0x6215410 = [(20, -2), (28, 2), (30, -1), (42, 1), (44, 2), (66, 1), (68, -2), (102, -1), (154, -2), (170, 2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x6315410 = [(12, 2), (18, 1), (66, -3), (68, -2), (110, 1), (170, -1), (374, 2)] := by decide +kernel
private theorem minor_26 : minor tbl 0x4216410 = [(8, 2), (12, -4), (18, 2), (20, 1), (30, -1), (44, -2), (66, -1), (110, 2)] := by decide +kernel
private theorem minor_27 : minor tbl 0x5216410 = [(8, 2), (12, -4), (18, 2), (20, 1), (30, -1), (68, -2), (78, 4), (102, -1), (117, -1), (130, -2), (170, 2)] := by decide +kernel
private theorem minor_28 : minor tbl 0x6216410 = [(20, 2), (30, -3), (45, 1), (66, 4), (99, -1), (110, -2)] := by decide +kernel
private theorem minor_29 : minor tbl 0x4316410 = [(8, 2), (12, -2), (20, -2), (28, 3), (30, 2), (44, -4), (66, -1), (110, -1), (242, 2)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5316410 = [(8, 2), (12, -2), (20, -2), (28, 3), (30, 2), (44, -2), (66, -1), (68, -2), (78, 2), (130, 2), (170, -1), (182, -2), (195, -1), (374, 2)] := by decide +kernel
private theorem minor_31 : minor tbl 0x6316410 = [(12, 2), (18, -2), (20, -2), (28, 2), (30, 2), (42, 1), (66, -2), (99, 1), (110, 2), (154, -2), (165, -1)] := by decide +kernel

private def tail_32 : List WeightedMinor := []
private theorem value_32 : sumTerms tbl tail_32 = [] := rfl
private def tail_31 : List WeightedMinor := (0x6316410, [(1, -403)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(12, -806), (18, 806), (20, 806), (28, -806), (30, -806), (42, -403), (66, 806), (99, -403), (110, -806), (154, 806), (165, 403)] := by
  change add (mul [(1, -403)] (minor tbl 0x6316410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5316410, [(1, -594)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, -1188), (12, 382), (18, 806), (20, 1994), (28, -2588), (30, -1994), (42, -403), (44, 1188), (66, 1400), (68, 1188), (78, -1188), (99, -403), (110, -806), (130, -1188), (154, 806), (165, 403), (170, 594), (182, 1188), (195, 594), (374, -1188)] := by
  change add (mul [(1, -594)] (minor tbl 0x5316410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x4316410, [(1, -1082)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -3352), (12, 2546), (18, 806), (20, 4158), (28, -5834), (30, -4158), (42, -403), (44, 5516), (66, 2482), (68, 1188), (78, -1188), (99, -403), (110, 276), (130, -1188), (154, 806), (165, 403), (170, 594), (182, 1188), (195, 594), (242, -2164), (374, -1188)] := by
  change add (mul [(1, -1082)] (minor tbl 0x4316410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x6216410, [(1, 597)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -3352), (12, 2546), (18, 806), (20, 5352), (28, -5834), (30, -5949), (42, -403), (44, 5516), (45, 597), (66, 4870), (68, 1188), (78, -1188), (99, -1000), (110, -918), (130, -1188), (154, 806), (165, 403), (170, 594), (182, 1188), (195, 594), (242, -2164), (374, -1188)] := by
  change add (mul [(1, 597)] (minor tbl 0x6216410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x5216410, [(1, 297)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -2758), (12, 1358), (18, 1400), (20, 5649), (28, -5834), (30, -6246), (42, -403), (44, 5516), (45, 597), (66, 4870), (68, 594), (99, -1000), (102, -297), (110, -918), (117, -297), (130, -1782), (154, 806), (165, 403), (170, 1188), (182, 1188), (195, 594), (242, -2164), (374, -1188)] := by
  change add (mul [(1, 297)] (minor tbl 0x5216410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x4216410, [(1, 1101)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -556), (12, -3046), (18, 3602), (20, 6750), (28, -5834), (30, -7347), (42, -403), (44, 3314), (45, 597), (66, 3769), (68, 594), (99, -1000), (102, -297), (110, 1284), (117, -297), (130, -1782), (154, 806), (165, 403), (170, 1188), (182, 1188), (195, 594), (242, -2164), (374, -1188)] := by
  change add (mul [(1, 1101)] (minor tbl 0x4216410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x6315410, [(1, 594)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, -556), (12, -1858), (18, 4196), (20, 6750), (28, -5834), (30, -7347), (42, -403), (44, 3314), (45, 597), (66, 1987), (68, -594), (99, -1000), (102, -297), (110, 1878), (117, -297), (130, -1782), (154, 806), (165, 403), (170, 594), (182, 1188), (195, 594), (242, -2164)] := by
  change add (mul [(1, 594)] (minor tbl 0x6315410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5315410, [(1, 198)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, -556), (12, -1264), (18, 4196), (20, 6750), (28, -5834), (30, -7347), (42, -403), (44, 2720), (45, 597), (52, 396), (66, 1987), (68, -594), (78, -396), (99, -1000), (102, -297), (110, 1878), (117, -297), (130, -1584), (154, 806), (165, 403), (170, 594), (182, 1188), (195, 594), (242, -2164)] := by
  change add (mul [(1, 198)] (minor tbl 0x5315410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x6215410, [(1, -297)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, -556), (12, -1264), (18, 4196), (20, 7344), (28, -6428), (30, -7050), (42, -700), (44, 2126), (45, 597), (52, 396), (66, 1690), (78, -396), (99, -1000), (110, 1878), (117, -297), (130, -1584), (154, 1400), (165, 403), (182, 1188), (195, 594), (242, -2164)] := by
  change add (mul [(1, -297)] (minor tbl 0x6215410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5215410, [(1, 594)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, -556), (12, -1264), (18, 4196), (20, 5562), (28, -4646), (30, -7050), (42, -700), (44, 2126), (45, 597), (52, 1584), (66, 1690), (78, 198), (99, -1000), (110, 1878), (117, -297), (130, -1584), (154, 1400), (165, 403), (195, 594), (242, -2164)] := by
  change add (mul [(1, 594)] (minor tbl 0x5215410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x4215410, [(1, 198)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, -556), (12, -1264), (18, 4196), (20, 4968), (28, -4052), (30, -7050), (42, -700), (44, 2126), (45, 597), (52, 1188), (66, 1690), (99, -1000), (110, 1878), (117, -297), (130, -1188), (154, 1400), (165, 403), (195, 594), (242, -2164)] := by
  change add (mul [(1, 198)] (minor tbl 0x4215410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x6316310, [(1, 381)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, -556), (12, -1264), (18, 3434), (20, 4968), (28, -4052), (30, -5526), (42, 824), (44, 2126), (45, 597), (50, -762), (52, 1188), (66, 1690), (70, 1524), (98, -762), (99, -1000), (105, -762), (110, 1878), (117, -297), (130, -1188), (154, 1400), (165, 403), (195, 594), (242, -2164)] := by
  change add (mul [(1, 381)] (minor tbl 0x6316310)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x6216310, [(1, -787)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, -556), (12, 1884), (18, 2647), (20, 4968), (28, -4052), (30, -7100), (42, -2324), (44, 2126), (45, 597), (50, -2336), (52, 1188), (63, 787), (66, 1690), (70, 3098), (75, 787), (98, -762), (99, -1000), (105, -762), (110, 1878), (117, -297), (130, -1188), (154, 1400), (165, 403), (195, 594), (242, -2164)] := by
  change add (mul [(1, -787)] (minor tbl 0x6216310)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x5216310, [(1, 514)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, -1584), (12, 342), (18, 5731), (20, 7024), (27, -514), (28, -4052), (30, -9156), (42, -2324), (44, 2126), (45, 597), (50, -1822), (52, 1188), (63, 787), (66, 1690), (68, 1028), (70, 3098), (75, 787), (98, -762), (99, -1000), (102, -1028), (105, -762), (110, 1878), (117, -297), (130, -1188), (154, 1400), (165, 403), (170, -1028), (195, 594), (242, -2164), (255, 514)] := by
  change add (mul [(1, 514)] (minor tbl 0x5216310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x4216310, [(1, -544)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, -496), (12, 1974), (18, 4643), (20, 4848), (27, -514), (28, -4052), (30, -8068), (42, -2324), (44, 1038), (45, 597), (50, -2366), (52, 1188), (63, 787), (66, 602), (68, 1028), (70, 3098), (75, 787), (98, -762), (99, -456), (102, -1028), (105, -762), (110, 4054), (117, -297), (130, -1188), (154, 1400), (165, -141), (170, -1028), (195, 594), (242, -2164), (255, 514)] := by
  change add (mul [(1, -544)] (minor tbl 0x4216310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x3216310, [(1, 762)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, -496), (12, 450), (18, 6167), (20, 3324), (27, -514), (28, -2528), (30, -10354), (42, -3848), (44, 1038), (45, 597), (50, 2206), (52, 1188), (63, 787), (66, 602), (68, 1028), (70, 1574), (75, 787), (98, -762), (99, -456), (102, -1028), (110, 4054), (117, -297), (125, -762), (130, -1188), (154, 1400), (165, -141), (170, -1028), (195, 594), (242, -2164), (255, 514)] := by
  change add (mul [(1, 762)] (minor tbl 0x3216310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x6215310, [(1, -514)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 532), (12, 964), (18, 6167), (20, 3324), (27, -514), (28, -3556), (30, -10354), (42, -5390), (44, 1038), (45, 597), (50, 2206), (52, 1188), (63, 787), (66, 602), (70, 546), (75, 787), (98, 266), (99, -456), (105, 514), (110, 4054), (117, -297), (125, -762), (130, -1188), (154, 1400), (165, -141), (195, 594), (242, -2164)] := by
  change add (mul [(1, -514)] (minor tbl 0x6215310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x5215310, [(1, 126)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -98), (12, 1468), (18, 6293), (20, 3576), (27, -514), (28, -3304), (30, -10606), (42, -5642), (44, 1038), (45, 597), (50, 2206), (52, 1188), (63, 787), (66, 602), (70, 672), (75, 787), (98, 266), (99, -456), (105, 514), (110, 4054), (117, -297), (125, -762), (130, -1188), (154, 1400), (165, -141), (195, 594), (242, -2164)] := by
  change add (mul [(1, 126)] (minor tbl 0x5215310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4215310, [(1, 700)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, -3598), (12, 2868), (18, 6293), (20, 4976), (27, -514), (28, -1904), (30, -12006), (42, -5642), (44, 2438), (45, 597), (50, 2206), (52, 2588), (63, 787), (66, 1302), (70, 1372), (75, 787), (78, -1400), (98, 266), (99, -456), (105, 514), (110, 4054), (117, -297), (125, -762), (130, -2588), (165, -141), (195, 1294), (242, -2164)] := by
  change add (mul [(1, 700)] (minor tbl 0x4215310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4314310, [(1, -1082)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, -1434), (12, 2868), (18, 6293), (20, 648), (27, -514), (28, -1904), (30, -12006), (42, -5642), (44, -1890), (45, 597), (50, 4370), (52, 2588), (63, 787), (66, 1302), (70, 1372), (75, 787), (78, -1400), (98, 266), (99, -456), (105, 514), (110, 1890), (117, -297), (125, -762), (130, -2588), (165, -141), (195, 1294)] := by
  change add (mul [(1, -1082)] (minor tbl 0x4314310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x6214310, [(1, 903)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, -3240), (12, 1965), (18, 6293), (20, 648), (27, -514), (28, -98), (30, -10200), (42, -4739), (44, -84), (45, 597), (50, 6176), (52, 2588), (63, 787), (66, -504), (70, -434), (75, -116), (78, -1400), (98, 266), (99, -456), (105, 514), (110, 84), (117, -297), (125, -762), (130, -2588), (165, 762), (195, 1294)] := by
  change add (mul [(1, 903)] (minor tbl 0x6214310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x5214310, [(1, -1294)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 3230), (12, -3211), (18, 4999), (20, -4528), (27, -514), (28, -98), (30, -5024), (42, -4739), (44, -84), (45, 597), (50, 4882), (63, 787), (66, -504), (70, -434), (75, -116), (78, 1188), (98, 266), (99, -456), (105, 514), (110, 84), (117, -297), (125, -762), (165, 762)] := by
  change add (mul [(1, -1294)] (minor tbl 0x5214310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4214310, [(1, 804)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, -790), (12, -1603), (18, 4999), (20, -1312), (27, -514), (28, -98), (30, -6632), (42, -4739), (44, 1524), (45, 597), (50, 5686), (63, 787), (66, 300), (70, -434), (75, -116), (78, 1188), (98, 266), (99, -456), (105, 514), (110, -1524), (117, -297), (125, -762), (165, 762)] := by
  change add (mul [(1, 804)] (minor tbl 0x4214310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x3214310, [(1, -762)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 734), (12, -3127), (18, 4999), (20, 974), (27, -514), (28, -98), (30, -5108), (42, -4739), (45, 597), (50, 1114), (63, 787), (66, 1824), (70, -434), (75, -116), (78, 1188), (98, 266), (99, -456), (105, 514), (117, -297)] := by
  change add (mul [(1, -762)] (minor tbl 0x3214310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x6216210, [(1, 406)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 734), (12, -3127), (18, 4999), (20, 974), (27, -514), (28, -98), (30, -1860), (42, -4739), (45, -215), (50, 302), (63, 787), (66, 1824), (70, -434), (75, -116), (78, 1188), (98, 266), (99, -456), (105, 514), (117, -297)] := by
  change add (mul [(1, 406)] (minor tbl 0x6216210)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x4216210, [(1, -215)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 734), (12, -3127), (18, 4999), (20, 544), (27, -514), (28, -98), (30, -2935), (42, -4739), (50, 732), (63, 787), (66, 2684), (70, -434), (75, -116), (78, 1188), (98, 266), (99, -671), (105, 514), (117, -297)] := by
  change add (mul [(1, -215)] (minor tbl 0x4216210)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x3216210, [(1, -787)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 734), (12, -6275), (18, 5786), (20, 2118), (27, -514), (28, -98), (30, -4509), (42, -1591), (50, -842), (66, 2684), (70, -434), (75, 671), (78, 1188), (98, 266), (99, -671), (105, 514), (117, -297)] := by
  change add (mul [(1, -787)] (minor tbl 0x3216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x5215210, [(1, 133)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 468), (12, -5743), (18, 5520), (20, 2118), (27, -514), (28, 434), (30, -4509), (42, -1325), (50, -842), (66, 2684), (70, -434), (75, 671), (78, 1188), (99, -671), (105, 514), (117, -297)] := by
  change add (mul [(1, 133)] (minor tbl 0x5215210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x4215210, [(1, 297)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, -126), (12, -4555), (18, 4926), (20, 2712), (27, -514), (28, 1028), (30, -4212), (42, -1028), (50, -842), (66, 2684), (70, -1028), (75, 671), (99, -671), (105, 514)] := by
  change add (mul [(1, 297)] (minor tbl 0x4215210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x3215210, [(1, 514)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 902), (12, -3013), (18, 1842), (20, 1684), (30, -3184), (50, -842), (66, 2684), (75, 671), (99, -671)] := by
  change add (mul [(1, 514)] (minor tbl 0x3215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, 671)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 2244), (12, -1000), (18, 500), (20, -1000), (30, -500), (50, 500)] := by
  change add (mul [(1, 671)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 250)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 1744)] := by
  change add (mul [(1, 250)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x695989a040440000, scale := 1744,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 1744) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes012346

#print axioms Core4Spokes012346.all_checked
#print axioms Core4Spokes012346.no_realization

namespace Core4Spokes016234

private abbrev tbl := table 7 7 0x475199a040440000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_2 : minor tbl 0x3216210 = [(12, 4), (18, -1), (30, -4), (45, 1), (68, -2), (102, 2), (170, 2), (255, -1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x4216210 = [(30, 4), (42, -4), (45, -1), (63, 1), (68, 2), (102, 1), (170, -2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x6214310 = [(8, -2), (12, -1), (20, 2), (28, 2), (30, 3), (42, -2), (70, -2), (75, -1), (105, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x4216310 = [(8, -2), (12, -3), (18, 2), (20, 2), (28, 2), (30, -2), (42, -2), (66, 4), (68, 2), (70, -2), (99, -1), (105, 1), (170, 1), (374, -2)] := by decide +kernel
private theorem minor_8 : minor tbl 0x6216310 = [(12, -4), (18, 1), (30, 4), (45, -1), (102, 2), (255, -1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x6316310 = [(18, -2), (30, 8), (75, -2)] := by decide +kernel
private theorem minor_10 : minor tbl 0x6215410 = [(20, -2), (28, 4), (30, -1), (42, 2), (44, -2), (66, -1), (98, -2), (110, 2)] := by decide +kernel
private theorem minor_11 : minor tbl 0x6315410 = [(12, 2), (18, 1), (28, 2), (42, -2), (44, -4), (66, -1), (70, 1), (110, -1), (242, 2)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4216410 = [(8, 2), (12, -4), (18, 2), (20, -2), (28, -2), (30, -1), (42, -1), (68, 3), (70, 2)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4316410 = [(8, 2), (12, -2), (20, 1), (28, -2), (30, 2), (44, -2), (66, -1), (70, -1), (154, 2)] := by decide +kernel
private theorem minor_14 : minor tbl 0x5216510 = [(8, 2), (12, -4), (18, 2), (28, -2), (42, -1), (44, -2), (66, -1), (68, 3), (154, 2)] := by decide +kernel
private theorem minor_15 : minor tbl 0x6216510 = [(42, -4), (63, 1), (66, 4), (68, 2), (99, -1), (102, 1), (374, -2)] := by decide +kernel
private theorem minor_16 : minor tbl 0x5316510 = [(8, 2), (12, -4), (18, -1), (20, 1), (30, 2), (44, -2), (66, 2), (110, -1)] := by decide +kernel

private def tail_17 : List WeightedMinor := []
private theorem value_17 : sumTerms tbl tail_17 = [] := rfl
private def tail_16 : List WeightedMinor := (0x5316510, [(1, 1)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 2), (12, -4), (18, -1), (20, 1), (30, 2), (44, -2), (66, 2), (110, -1)] := by
  change add (mul [(1, 1)] (minor tbl 0x5316510)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x6216510, [(1, -6)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 2), (12, -4), (18, -1), (20, 1), (30, 2), (42, 24), (44, -2), (63, -6), (66, -22), (68, -12), (99, 6), (102, -6), (110, -1), (374, 12)] := by
  change add (mul [(1, -6)] (minor tbl 0x6216510)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x5216510, [(1, -3)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -4), (12, 8), (18, -7), (20, 1), (28, 6), (30, 2), (42, 27), (44, 4), (63, -6), (66, -19), (68, -21), (99, 6), (102, -6), (110, -1), (154, -6), (374, 12)] := by
  change add (mul [(1, -3)] (minor tbl 0x5216510)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4316410, [(1, 3)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 2), (12, 2), (18, -7), (20, 4), (30, 8), (42, 27), (44, -2), (63, -6), (66, -22), (68, -21), (70, -3), (99, 6), (102, -6), (110, -1), (374, 12)] := by
  change add (mul [(1, 3)] (minor tbl 0x4316410)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4216410, [(1, 1)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 4), (12, -2), (18, -5), (20, 2), (28, -2), (30, 7), (42, 26), (44, -2), (63, -6), (66, -22), (68, -18), (70, -1), (99, 6), (102, -6), (110, -1), (374, 12)] := by
  change add (mul [(1, 1)] (minor tbl 0x4216410)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x6315410, [(1, 3)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 4), (12, 4), (18, -2), (20, 2), (28, 4), (30, 7), (42, 20), (44, -14), (63, -6), (66, -25), (68, -18), (70, 2), (99, 6), (102, -6), (110, -4), (242, 6), (374, 12)] := by
  change add (mul [(1, 3)] (minor tbl 0x6315410)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x6215410, [(1, -1)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 4), (12, 4), (18, -2), (20, 4), (30, 8), (42, 18), (44, -12), (63, -6), (66, -24), (68, -18), (70, 2), (98, 2), (99, 6), (102, -6), (110, -6), (242, 6), (374, 12)] := by
  change add (mul [(1, -1)] (minor tbl 0x6215410)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x6316310, [(1, 3)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 4), (12, 4), (18, -8), (20, 4), (30, 32), (42, 18), (44, -12), (63, -6), (66, -24), (68, -18), (70, 2), (75, -6), (98, 2), (99, 6), (102, -6), (110, -6), (242, 6), (374, 12)] := by
  change add (mul [(1, 3)] (minor tbl 0x6316310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x6216310, [(1, -3)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 4), (12, 16), (18, -11), (20, 4), (30, 20), (42, 18), (44, -12), (45, 3), (63, -6), (66, -24), (68, -18), (70, 2), (75, -6), (98, 2), (99, 6), (102, -12), (110, -6), (242, 6), (255, 3), (374, 12)] := by
  change add (mul [(1, -3)] (minor tbl 0x6216310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x4216310, [(1, 6)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, -8), (12, -2), (18, 1), (20, 16), (28, 12), (30, 8), (42, 6), (44, -12), (45, 3), (63, -6), (68, -6), (70, -10), (75, -6), (98, 2), (102, -12), (105, 6), (110, -6), (170, 6), (242, 6), (255, 3)] := by
  change add (mul [(1, 6)] (minor tbl 0x4216310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x5215310, [(1, -2)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 2), (12, -10), (18, -1), (20, 12), (28, 8), (30, 12), (42, 10), (44, -12), (45, 3), (63, -6), (68, -6), (70, -12), (75, -6), (98, 2), (102, -12), (105, 6), (110, -6), (170, 6), (242, 6), (255, 3)] := by
  change add (mul [(1, -2)] (minor tbl 0x5215310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4314310, [(1, 3)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -4), (12, -10), (18, -1), (20, 24), (28, 8), (30, 12), (42, 10), (45, 3), (50, -6), (63, -6), (68, -6), (70, -12), (75, -6), (98, 2), (102, -12), (105, 6), (170, 6), (255, 3)] := by
  change add (mul [(1, 3)] (minor tbl 0x4314310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x6214310, [(1, -6)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 8), (12, -4), (18, -1), (20, 12), (28, -4), (30, -6), (42, 22), (45, 3), (50, -6), (63, -6), (68, -6), (98, 2), (102, -12), (170, 6), (255, 3)] := by
  change add (mul [(1, -6)] (minor tbl 0x6214310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x4216210, [(1, 6)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 8), (12, -4), (18, -1), (20, 12), (28, -4), (30, 18), (42, -2), (45, -3), (50, -6), (68, 6), (98, 2), (102, -6), (170, -6), (255, 3)] := by
  change add (mul [(1, 6)] (minor tbl 0x4216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x3216210, [(1, 3)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 8), (12, 8), (18, -4), (20, 12), (28, -4), (30, 6), (42, -2), (50, -6), (98, 2)] := by
  change add (mul [(1, 3)] (minor tbl 0x3216210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x5215210, [(1, 1)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 6), (12, 12), (18, -6), (20, 12), (30, 6), (50, -6)] := by
  change add (mul [(1, 1)] (minor tbl 0x5215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -3)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 12)] := by
  change add (mul [(1, -3)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x475199a040440000, scale := 12,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 12) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes016234

#print axioms Core4Spokes016234.all_checked
#print axioms Core4Spokes016234.no_realization

namespace Core29Spokes000006

private abbrev tbl := table 7 7 0x6041a21623281000

private theorem minor_0 : minor tbl 0x3214310 = [(18, 6), (27, -1), (30, -2), (42, -4), (70, 2), (78, -2), (98, -2), (130, -2), (147, 1), (182, 2), (195, 1)] := by decide +kernel
private theorem minor_1 : minor tbl 0x6214310 = [(18, 1), (30, -1), (70, 1), (98, -1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x6215310 = [(12, 1), (18, 1), (20, 1), (28, -1), (42, -1), (45, -1), (66, 1), (102, -2), (110, 1), (154, -1), (170, -2), (238, 2), (255, 1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x3216310 = [(18, 1), (30, -1), (42, -1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x4216310 = [(30, -1), (42, 1), (98, -1), (130, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x5216310 = [(12, 1), (18, 1), (20, 1), (28, -1), (30, 1), (42, -1), (45, -1), (66, 1), (102, -2), (154, -1), (170, -2), (238, 2), (255, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x6216310 = [(12, 3), (20, 3), (28, -3), (30, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x4316310 = [(18, -1), (42, 1), (78, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x5315410 = [(12, -1), (18, 1), (28, -1), (42, 3), (52, 1), (63, -2), (66, 5), (78, -2), (117, 1), (154, 1), (242, -2), (286, -2), (429, -2), (1573, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x6315410 = [(12, 1), (18, 1), (28, 1), (42, 1), (52, -1), (63, -1), (66, 1), (78, -1), (102, -2), (238, -2), (286, -1), (357, 1), (442, 2)] := by decide +kernel
private theorem minor_10 : minor tbl 0x5415410 = [(18, -2), (28, -2), (42, 6), (66, 4), (147, -2), (154, 2), (242, -2)] := by decide +kernel
private theorem minor_11 : minor tbl 0x4316410 = [(42, -1), (98, 1), (182, -1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x5316410 = [(12, 1), (18, 2), (28, 1), (52, -1), (63, -1), (78, -1), (102, -2), (154, 1), (238, -2), (286, -1), (357, 1), (442, 2)] := by decide +kernel
private theorem minor_13 : minor tbl 0x6216510 = [(20, 1), (30, 1), (110, -2), (170, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x5316510 = [(18, -1), (27, 1), (44, 1), (66, -1), (99, -1), (102, 1), (153, -1), (242, 1), (374, -2), (561, 1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x5315320 = [(12, -1), (18, 1), (20, 1), (28, -1), (30, -4), (42, 3), (63, -2), (66, 5), (154, 1), (242, -2)] := by decide +kernel
private theorem minor_16 : minor tbl 0x5415320 = [(12, -2), (18, 4), (20, 1), (27, -2), (30, -4), (52, 1), (66, 6), (78, -2), (117, 1), (195, 2), (242, -2), (286, -2), (429, -2), (1573, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x6515320 = [(18, -1), (20, -1), (27, 1), (30, 1), (44, 1), (66, -1), (99, -1), (102, 1), (153, -1), (170, 1), (242, 1), (374, -2), (561, 1)] := by decide +kernel

private def tail_18 : List WeightedMinor := []
private theorem value_18 : sumTerms tbl tail_18 = [] := rfl
private def tail_17 : List WeightedMinor := (0x6515320, [(1, 2)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(18, -2), (20, -2), (27, 2), (30, 2), (44, 2), (66, -2), (99, -2), (102, 2), (153, -2), (170, 2), (242, 2), (374, -4), (561, 2)] := by
  change add (mul [(1, 2)] (minor tbl 0x6515320)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x5415320, [(1, 3)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(12, -6), (18, 10), (20, 1), (27, -4), (30, -10), (44, 2), (52, 3), (66, 16), (78, -6), (99, -2), (102, 2), (117, 3), (153, -2), (170, 2), (195, 6), (242, -4), (286, -6), (374, -4), (429, -6), (561, 2), (1573, 3)] := by
  change add (mul [(1, 3)] (minor tbl 0x5415320)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x5315320, [(1, 3)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(12, -9), (18, 13), (20, 4), (27, -4), (28, -3), (30, -22), (42, 9), (44, 2), (52, 3), (63, -6), (66, 31), (78, -6), (99, -2), (102, 2), (117, 3), (153, -2), (154, 3), (170, 2), (195, 6), (242, -10), (286, -6), (374, -4), (429, -6), (561, 2), (1573, 3)] := by
  change add (mul [(1, 3)] (minor tbl 0x5315320)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x5316510, [(1, -2)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(12, -9), (18, 15), (20, 4), (27, -6), (28, -3), (30, -22), (42, 9), (52, 3), (63, -6), (66, 33), (78, -6), (117, 3), (154, 3), (170, 2), (195, 6), (242, -12), (286, -6), (429, -6), (1573, 3)] := by
  change add (mul [(1, -2)] (minor tbl 0x5316510)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x6216510, [(1, -2)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(12, -9), (18, 15), (20, 2), (27, -6), (28, -3), (30, -24), (42, 9), (52, 3), (63, -6), (66, 33), (78, -6), (110, 4), (117, 3), (154, 3), (195, 6), (242, -12), (286, -6), (429, -6), (1573, 3)] := by
  change add (mul [(1, -2)] (minor tbl 0x6216510)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x5316410, [(1, 6)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(12, -3), (18, 27), (20, 2), (27, -6), (28, 3), (30, -24), (42, 9), (52, -3), (63, -12), (66, 33), (78, -12), (102, -12), (110, 4), (117, 3), (154, 9), (195, 6), (238, -12), (242, -12), (286, -12), (357, 6), (429, -6), (442, 12), (1573, 3)] := by
  change add (mul [(1, 6)] (minor tbl 0x5316410)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x4316410, [(1, -12)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(12, -3), (18, 27), (20, 2), (27, -6), (28, 3), (30, -24), (42, 21), (52, -3), (63, -12), (66, 33), (78, -12), (98, -12), (102, -12), (110, 4), (117, 3), (154, 9), (182, 12), (195, 6), (238, -12), (242, -12), (286, -12), (357, 6), (429, -6), (442, 12), (1573, 3)] := by
  change add (mul [(1, -12)] (minor tbl 0x4316410)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x5415410, [(1, -3)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(12, -3), (18, 33), (20, 2), (27, -6), (28, 9), (30, -24), (42, 3), (52, -3), (63, -12), (66, 21), (78, -12), (98, -12), (102, -12), (110, 4), (117, 3), (147, 6), (154, 3), (182, 12), (195, 6), (238, -12), (242, -6), (286, -12), (357, 6), (429, -6), (442, 12), (1573, 3)] := by
  change add (mul [(1, -3)] (minor tbl 0x5415410)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x6315410, [(1, -6)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(12, -9), (18, 27), (20, 2), (27, -6), (28, 3), (30, -24), (42, -3), (52, 3), (63, -6), (66, 15), (78, -6), (98, -12), (110, 4), (117, 3), (147, 6), (154, 3), (182, 12), (195, 6), (242, -6), (286, -6), (429, -6), (1573, 3)] := by
  change add (mul [(1, -6)] (minor tbl 0x6315410)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x5315410, [(1, -3)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(12, -6), (18, 24), (20, 2), (27, -6), (28, 6), (30, -24), (42, -12), (98, -12), (110, 4), (147, 6), (182, 12), (195, 6)] := by
  change add (mul [(1, -3)] (minor tbl 0x5315410)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x4316310, [(1, -12)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(12, -6), (18, 36), (20, 2), (27, -6), (28, 6), (30, -24), (42, -24), (78, -12), (98, -12), (110, 4), (147, 6), (182, 12), (195, 6)] := by
  change add (mul [(1, -12)] (minor tbl 0x4316310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x6216310, [(1, 2)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(18, 36), (20, 8), (27, -6), (30, -28), (42, -24), (78, -12), (98, -12), (110, 4), (147, 6), (182, 12), (195, 6)] := by
  change add (mul [(1, 2)] (minor tbl 0x6216310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x5216310, [(1, 4)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(12, 4), (18, 40), (20, 12), (27, -6), (28, -4), (30, -24), (42, -28), (45, -4), (66, 4), (78, -12), (98, -12), (102, -8), (110, 4), (147, 6), (154, -4), (170, -8), (182, 12), (195, 6), (238, 8), (255, 4)] := by
  change add (mul [(1, 4)] (minor tbl 0x5216310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x4216310, [(1, -12)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(12, 4), (18, 40), (20, 12), (27, -6), (28, -4), (30, -12), (42, -40), (45, -4), (66, 4), (78, -12), (102, -8), (110, 4), (130, -12), (147, 6), (154, -4), (170, -8), (182, 12), (195, 6), (238, 8), (255, 4)] := by
  change add (mul [(1, -12)] (minor tbl 0x4216310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x3216310, [(1, -12)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(12, 4), (18, 28), (20, 12), (27, -6), (28, -4), (42, -28), (45, -4), (66, 4), (78, -12), (102, -8), (110, 4), (130, -12), (147, 6), (154, -4), (170, -8), (182, 12), (195, 6), (238, 8), (255, 4)] := by
  change add (mul [(1, -12)] (minor tbl 0x3216310)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x6215310, [(1, -4)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(18, 24), (20, 8), (27, -6), (42, -24), (78, -12), (130, -12), (147, 6), (182, 12), (195, 6)] := by
  change add (mul [(1, -4)] (minor tbl 0x6215310)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x6214310, [(1, 12)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(18, 36), (20, 8), (27, -6), (30, -12), (42, -24), (70, 12), (78, -12), (98, -12), (130, -12), (147, 6), (182, 12), (195, 6)] := by
  change add (mul [(1, 12)] (minor tbl 0x6214310)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3214310, [(1, -6)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(20, 8)] := by
  change add (mul [(1, -6)] (minor tbl 0x3214310)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x6041a21623281000, scale := 8,
    factors := [(0, 0), (0, 0), (2, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 8) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core29Spokes000006

#print axioms Core29Spokes000006.all_checked
#print axioms Core29Spokes000006.no_realization

namespace Core29Spokes666666

private abbrev tbl := table 7 7 0x6c71ba17a32b1000

private theorem minor_0 : minor tbl 0x5215310 = [(12, -1), (18, 2), (20, -1), (27, -1), (28, 1), (30, 3), (42, -2), (45, -2), (63, 1), (66, 2), (99, 2), (110, 1), (154, -2), (231, -2), (363, -1), (847, 1)] := by decide +kernel
private theorem minor_1 : minor tbl 0x5216310 = [(12, -1), (18, 1), (20, -1), (28, 1), (30, 2), (42, -1), (45, -1), (66, 1), (154, -1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215410 = [(12, 1), (18, -2), (20, -1), (27, 1), (28, -1), (30, 3), (42, 2), (63, -1), (66, -2), (99, -2), (105, -2), (110, 1), (154, 2), (231, 2), (363, 1), (847, -1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x6215410 = [(12, 1), (18, -1), (20, -1), (28, -1), (30, 1), (42, 1), (66, -1), (105, -1), (110, 1), (154, 1)] := by decide +kernel

private def tail_4 : List WeightedMinor := []
private theorem value_4 : sumTerms tbl tail_4 = [] := rfl
private def tail_3 : List WeightedMinor := (0x6215410, [(1, -2)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(12, -2), (18, 2), (20, 2), (28, 2), (30, -2), (42, -2), (66, 2), (105, 2), (110, -2), (154, -2)] := by
  change add (mul [(1, -2)] (minor tbl 0x6215410)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215410, [(1, 1)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(12, -1), (20, 1), (27, 1), (28, 1), (30, 1), (63, -1), (99, -2), (110, -1), (231, 2), (363, 1), (847, -1)] := by
  change add (mul [(1, 1)] (minor tbl 0x5215410)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x5216310, [(1, -2)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(12, 1), (18, -2), (20, 3), (27, 1), (28, -1), (30, -3), (42, 2), (45, 2), (63, -1), (66, -2), (99, -2), (110, -1), (154, 2), (231, 2), (363, 1), (847, -1)] := by
  change add (mul [(1, -2)] (minor tbl 0x5216310)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x5215310, [(1, 1)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(20, 2)] := by
  change add (mul [(1, 1)] (minor tbl 0x5215310)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x6c71ba17a32b1000, scale := 2,
    factors := [(0, 0), (0, 0), (2, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 2) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core29Spokes666666

#print axioms Core29Spokes666666.all_checked
#print axioms Core29Spokes666666.no_realization

namespace Core29Spokes012346

private abbrev tbl := table 7 7 0x6859aa1663281000

private theorem minor_0 : minor tbl 0x3213210 = [(18, -2), (30, 4), (42, 4), (50, -2), (70, 4), (98, -2), (105, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3215210 = [(30, -3), (45, 1), (50, -1), (70, 1), (105, 1), (110, 4), (165, -1), (385, -1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(20, -2), (30, 4), (45, -2), (75, -2), (110, 4), (165, 4), (605, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x3216210 = [(18, -2), (30, 6), (42, 2), (70, -4), (75, -1), (105, -1), (175, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x6216210 = [(18, -2), (30, 8), (75, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x3214310 = [(18, 6), (27, -1), (30, -2), (42, -4), (70, 2), (78, -2), (98, -2), (130, -2), (147, 1), (182, 2), (195, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x4214310 = [(18, 2), (30, -2), (42, 4), (63, -1), (70, 2), (78, -2), (98, -6), (130, 2), (182, 2), (343, 1), (455, -1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x6214310 = [(18, 6), (27, -1), (30, -2), (42, -6), (66, -2), (70, 4), (110, -2), (147, 1), (154, 2), (165, 1), (245, -1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x3215310 = [(18, -1), (27, 1), (30, -3), (42, 1), (63, -1), (66, 2), (99, -1), (110, 2), (154, -2), (231, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x5215310 = [(12, -1), (18, 2), (20, -1), (27, -1), (28, 1), (30, 3), (42, -2), (45, -2), (63, 1), (66, 2), (99, 2), (110, 1), (154, -2), (231, -2), (363, -1), (847, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x6215310 = [(18, 1), (27, 1), (30, -1), (42, -1), (45, -1), (63, -1), (66, 2), (70, 1), (99, -1), (102, -2), (105, 1), (110, 2), (154, -2), (170, -2), (231, 1), (238, 2), (255, 1), (385, -1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x4315310 = [(18, -3), (42, 3), (66, 2), (78, -1), (117, 1), (154, -2), (286, 2), (429, -1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x5315310 = [(12, -2), (18, 4), (27, -2), (66, 6), (242, -2)] := by decide +kernel
private theorem minor_13 : minor tbl 0x3216310 = [(30, 4), (42, -6), (45, -1), (63, 1), (70, -2), (98, 2), (105, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4216310 = [(30, 2), (42, -2), (66, -2), (70, 2), (78, 2), (98, -2), (105, -1), (110, -2), (147, 1), (154, 2), (165, 1), (195, -1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x5216310 = [(18, 2), (30, 1), (42, -1), (63, -1), (102, -2), (110, 2), (154, -2), (165, -1), (170, -2), (231, 1), (238, 2), (255, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x6216310 = [(30, 4), (42, -2), (45, -1), (63, 1), (105, -1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x4316310 = [(42, 2), (66, -4), (78, 4), (98, 2), (99, 1), (117, -1), (147, -1), (182, -2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x5316310 = [(18, 4), (27, -1), (42, -1), (63, 1), (102, -4), (153, 1), (154, 2), (231, -1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x6316310 = [(42, 8), (63, -2), (98, -2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x5215410 = [(12, 1), (18, -2), (20, -1), (27, 1), (28, -1), (30, 3), (42, 2), (63, -1), (66, -2), (99, -2), (105, -2), (110, 1), (154, 2), (231, 2), (363, 1), (847, -1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x6215410 = [(18, -1), (27, -1), (42, 1), (63, 1), (66, -2), (70, -1), (99, 1), (102, 2), (105, -1), (110, 3), (154, 2), (165, 1), (170, -2), (231, -1), (238, -2), (595, 1), (605, -1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5315410 = [(12, -1), (18, 1), (28, -1), (42, 3), (52, 1), (63, -2), (66, 5), (78, -2), (117, 1), (154, 1), (242, -2), (286, -2), (429, -2), (1573, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x6315410 = [(18, 2), (42, 2), (63, -1), (66, -1), (78, -1), (99, 1), (102, -2), (117, -1), (238, -2), (242, 2), (286, -2), (357, 1), (363, -1), (429, 1), (442, 2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5415410 = [(18, -2), (28, -2), (42, 6), (66, 4), (147, -2), (154, 2), (242, -2)] := by decide +kernel
private theorem minor_25 : minor tbl 0x4216410 = [(18, -2), (30, 2), (42, -4), (63, 1), (66, 2), (70, 2), (98, 2), (110, -2), (154, -2), (245, -1), (385, 1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x5216410 = [(18, 1), (27, -1), (30, 1), (66, -4), (99, 1), (102, 2), (110, 2), (154, 2), (170, -2), (238, -2), (385, -1), (595, 1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x6216410 = [(18, -6), (27, 1), (30, 4), (42, 2), (66, 2), (105, -1), (165, -1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x5316410 = [(18, 5), (42, -3), (63, -1), (66, -2), (78, -1), (98, 1), (102, -2), (117, -1), (147, 1), (154, 4), (238, -2), (286, -2), (357, 1), (429, 1), (442, 2), (539, -1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x6316410 = [(42, 2), (66, 4), (78, -4), (98, 2), (99, -1), (117, 1), (147, -1), (154, -2)] := by decide +kernel
private theorem minor_30 : minor tbl 0x6416410 = [(18, -2), (42, 4), (66, 4), (98, -2), (154, 4), (231, -2), (242, -2)] := by decide +kernel
private theorem minor_31 : minor tbl 0x6216510 = [(18, -1), (27, -1), (30, 2), (45, 2), (66, -2), (99, 1), (102, 2), (165, -1), (255, -1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x5316510 = [(12, 2), (18, -5), (27, 3), (28, -1), (42, 2), (63, -1), (66, -4), (99, -1), (102, 1), (153, -1), (154, 2), (231, 2), (242, 2), (374, -2), (561, 1), (847, -1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x6316510 = [(18, -4), (27, 1), (42, 1), (63, 1), (102, 4), (153, -1), (154, 2), (231, -1), (238, -2)] := by decide +kernel
private theorem minor_34 : minor tbl 0x5314320 = [(18, -2), (42, 1), (66, 2), (78, -1), (98, 1), (117, 1), (130, -1), (154, -2), (286, 2), (429, -1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x6314320 = [(30, 2), (42, -2), (66, -2), (70, -4), (78, 2), (98, 6), (110, 2), (154, -2), (182, -2), (195, -1), (231, 1), (343, -1), (455, 1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x6514320 = [(18, 2), (30, 1), (42, -4), (66, -1), (70, -2), (98, 1), (99, -1), (110, 1), (147, 1), (154, 4), (242, -2), (363, 1), (539, -1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x5315320 = [(12, -1), (18, 1), (20, 1), (28, -1), (30, -4), (42, 3), (63, -2), (66, 5), (154, 1), (242, -2)] := by decide +kernel
private theorem minor_38 : minor tbl 0x5415320 = [(12, -2), (18, 4), (20, 1), (27, -2), (30, -4), (52, 1), (66, 6), (78, -2), (117, 1), (195, 2), (242, -2), (286, -2), (429, -2), (1573, 1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x6515320 = [(12, 1), (18, -2), (27, 1), (28, -1), (42, 2), (45, 2), (63, -1), (66, -3), (99, -1), (102, 1), (105, -2), (110, -1), (153, -1), (154, 2), (170, 1), (231, 2), (242, 2), (374, -2), (561, 1), (847, -1)] := by decide +kernel
private theorem minor_40 : minor tbl 0x3216320 = [(30, 2), (42, -4), (50, -2), (70, 6), (105, -1), (147, 1), (245, -1)] := by decide +kernel
private theorem minor_41 : minor tbl 0x5216320 = [(18, 2), (30, -3), (42, -1), (45, 1), (50, -1), (63, -1), (70, 1), (102, -2), (105, 1), (110, 2), (154, -2), (165, -1), (170, 2), (231, 1), (238, 2), (595, -1)] := by decide +kernel
private theorem minor_42 : minor tbl 0x6216320 = [(30, 2), (70, -4), (75, -1), (105, 1), (175, 1)] := by decide +kernel

private def tail_43 : List WeightedMinor := []
private theorem value_43 : sumTerms tbl tail_43 = [] := rfl
private def tail_42 : List WeightedMinor := (0x6216320, [(1, -652)]) :: tail_43
private theorem value_42 : sumTerms tbl tail_42 = [(30, -1304), (70, 2608), (75, 652), (105, -652), (175, -652)] := by
  change add (mul [(1, -652)] (minor tbl 0x6216320)) (sumTerms tbl tail_43) = _
  rw [minor_42, value_43] <;> decide +kernel
private def tail_41 : List WeightedMinor := (0x5216320, [(1, 132)]) :: tail_42
private theorem value_41 : sumTerms tbl tail_41 = [(18, 264), (30, -1700), (42, -132), (45, 132), (50, -132), (63, -132), (70, 2740), (75, 652), (102, -264), (105, -520), (110, 264), (154, -264), (165, -132), (170, 264), (175, -652), (231, 132), (238, 264), (595, -132)] := by
  change add (mul [(1, 132)] (minor tbl 0x5216320)) (sumTerms tbl tail_42) = _
  rw [minor_41, value_42] <;> decide +kernel
private def tail_40 : List WeightedMinor := (0x3216320, [(1, 632)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(18, 264), (30, -436), (42, -2660), (45, 132), (50, -1396), (63, -132), (70, 6532), (75, 652), (102, -264), (105, -1152), (110, 264), (147, 632), (154, -264), (165, -132), (170, 264), (175, -652), (231, 132), (238, 264), (245, -632), (595, -132)] := by
  change add (mul [(1, 632)] (minor tbl 0x3216320)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x6515320, [(1, -108)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(12, -108), (18, 480), (27, -108), (28, 108), (30, -436), (42, -2876), (45, -84), (50, -1396), (63, -24), (66, 324), (70, 6532), (75, 652), (99, 108), (102, -372), (105, -936), (110, 372), (147, 632), (153, 108), (154, -480), (165, -132), (170, 156), (175, -652), (231, -84), (238, 264), (242, -216), (245, -632), (374, 216), (561, -108), (595, -132), (847, 108)] := by
  change add (mul [(1, -108)] (minor tbl 0x6515320)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x5415320, [(1, -119)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(12, 130), (18, 4), (20, -119), (27, 130), (28, 108), (30, 40), (42, -2876), (45, -84), (50, -1396), (52, -119), (63, -24), (66, -390), (70, 6532), (75, 652), (78, 238), (99, 108), (102, -372), (105, -936), (110, 372), (117, -119), (147, 632), (153, 108), (154, -480), (165, -132), (170, 156), (175, -652), (195, -238), (231, -84), (238, 264), (242, 22), (245, -632), (286, 238), (374, 216), (429, 238), (561, -108), (595, -132), (847, 108), (1573, -119)] := by
  change add (mul [(1, -119)] (minor tbl 0x5415320)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x5315320, [(1, -421)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(12, 551), (18, -417), (20, -540), (27, 130), (28, 529), (30, 1724), (42, -4139), (45, -84), (50, -1396), (52, -119), (63, 818), (66, -2495), (70, 6532), (75, 652), (78, 238), (99, 108), (102, -372), (105, -936), (110, 372), (117, -119), (147, 632), (153, 108), (154, -901), (165, -132), (170, 156), (175, -652), (195, -238), (231, -84), (238, 264), (242, 864), (245, -632), (286, 238), (374, 216), (429, 238), (561, -108), (595, -132), (847, 108), (1573, -119)] := by
  change add (mul [(1, -421)] (minor tbl 0x5315320)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x6514320, [(1, -698)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(12, 551), (18, -1813), (20, -540), (27, 130), (28, 529), (30, 1026), (42, -1347), (45, -84), (50, -1396), (52, -119), (63, 818), (66, -1797), (70, 7928), (75, 652), (78, 238), (98, -698), (99, 806), (102, -372), (105, -936), (110, -326), (117, -119), (147, -66), (153, 108), (154, -3693), (165, -132), (170, 156), (175, -652), (195, -238), (231, -84), (238, 264), (242, 2260), (245, -632), (286, 238), (363, -698), (374, 216), (429, 238), (539, 698), (561, -108), (595, -132), (847, 108), (1573, -119)] := by
  change add (mul [(1, -698)] (minor tbl 0x6514320)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x6314320, [(1, -238)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(12, 551), (18, -1813), (20, -540), (27, 130), (28, 529), (30, 550), (42, -871), (45, -84), (50, -1396), (52, -119), (63, 818), (66, -1321), (70, 8880), (75, 652), (78, -238), (98, -2126), (99, 806), (102, -372), (105, -936), (110, -802), (117, -119), (147, -66), (153, 108), (154, -3217), (165, -132), (170, 156), (175, -652), (182, 476), (231, -322), (238, 264), (242, 2260), (245, -632), (286, 238), (343, 238), (363, -698), (374, 216), (429, 238), (455, -238), (539, 698), (561, -108), (595, -132), (847, 108), (1573, -119)] := by
  change add (mul [(1, -238)] (minor tbl 0x6314320)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x5314320, [(1, 382)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(12, 551), (18, -2577), (20, -540), (27, 130), (28, 529), (30, 550), (42, -489), (45, -84), (50, -1396), (52, -119), (63, 818), (66, -557), (70, 8880), (75, 652), (78, -620), (98, -1744), (99, 806), (102, -372), (105, -936), (110, -802), (117, 263), (130, -382), (147, -66), (153, 108), (154, -3981), (165, -132), (170, 156), (175, -652), (182, 476), (231, -322), (238, 264), (242, 2260), (245, -632), (286, 1002), (343, 238), (363, -698), (374, 216), (429, -144), (455, -238), (539, 698), (561, -108), (595, -132), (847, 108), (1573, -119)] := by
  change add (mul [(1, 382)] (minor tbl 0x5314320)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x6316510, [(1, -54)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(12, 551), (18, -2361), (20, -540), (27, 76), (28, 529), (30, 550), (42, -543), (45, -84), (50, -1396), (52, -119), (63, 764), (66, -557), (70, 8880), (75, 652), (78, -620), (98, -1744), (99, 806), (102, -588), (105, -936), (110, -802), (117, 263), (130, -382), (147, -66), (153, 162), (154, -4089), (165, -132), (170, 156), (175, -652), (182, 476), (231, -268), (238, 372), (242, 2260), (245, -632), (286, 1002), (343, 238), (363, -698), (374, 216), (429, -144), (455, -238), (539, 698), (561, -108), (595, -132), (847, 108), (1573, -119)] := by
  change add (mul [(1, -54)] (minor tbl 0x6316510)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x5316510, [(1, 108)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(12, 767), (18, -2901), (20, -540), (27, 400), (28, 421), (30, 550), (42, -327), (45, -84), (50, -1396), (52, -119), (63, 656), (66, -989), (70, 8880), (75, 652), (78, -620), (98, -1744), (99, 698), (102, -480), (105, -936), (110, -802), (117, 263), (130, -382), (147, -66), (153, 54), (154, -3873), (165, -132), (170, 156), (175, -652), (182, 476), (231, -52), (238, 372), (242, 2476), (245, -632), (286, 1002), (343, 238), (363, -698), (429, -144), (455, -238), (539, 698), (595, -132), (1573, -119)] := by
  change add (mul [(1, 108)] (minor tbl 0x5316510)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x6216510, [(1, -54)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(12, 767), (18, -2847), (20, -540), (27, 454), (28, 421), (30, 442), (42, -327), (45, -192), (50, -1396), (52, -119), (63, 656), (66, -881), (70, 8880), (75, 652), (78, -620), (98, -1744), (99, 644), (102, -588), (105, -936), (110, -802), (117, 263), (130, -382), (147, -66), (153, 54), (154, -3873), (165, -78), (170, 156), (175, -652), (182, 476), (231, -52), (238, 372), (242, 2476), (245, -632), (255, 54), (286, 1002), (343, 238), (363, -698), (429, -144), (455, -238), (539, 698), (595, -132), (1573, -119)] := by
  change add (mul [(1, -54)] (minor tbl 0x6216510)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x6416410, [(1, -20)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(12, 767), (18, -2807), (20, -540), (27, 454), (28, 421), (30, 442), (42, -407), (45, -192), (50, -1396), (52, -119), (63, 656), (66, -961), (70, 8880), (75, 652), (78, -620), (98, -1704), (99, 644), (102, -588), (105, -936), (110, -802), (117, 263), (130, -382), (147, -66), (153, 54), (154, -3953), (165, -78), (170, 156), (175, -652), (182, 476), (231, -12), (238, 372), (242, 2516), (245, -632), (255, 54), (286, 1002), (343, 238), (363, -698), (429, -144), (455, -238), (539, 698), (595, -132), (1573, -119)] := by
  change add (mul [(1, -20)] (minor tbl 0x6416410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x6316410, [(1, -429)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(12, 767), (18, -2807), (20, -540), (27, 454), (28, 421), (30, 442), (42, -1265), (45, -192), (50, -1396), (52, -119), (63, 656), (66, -2677), (70, 8880), (75, 652), (78, 1096), (98, -2562), (99, 1073), (102, -588), (105, -936), (110, -802), (117, -166), (130, -382), (147, 363), (153, 54), (154, -3095), (165, -78), (170, 156), (175, -652), (182, 476), (231, -12), (238, 372), (242, 2516), (245, -632), (255, 54), (286, 1002), (343, 238), (363, -698), (429, -144), (455, -238), (539, 698), (595, -132), (1573, -119)] := by
  change add (mul [(1, -429)] (minor tbl 0x6316410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x5316410, [(1, 698)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(12, 767), (18, 683), (20, -540), (27, 454), (28, 421), (30, 442), (42, -3359), (45, -192), (50, -1396), (52, -119), (63, -42), (66, -4073), (70, 8880), (75, 652), (78, 398), (98, -1864), (99, 1073), (102, -1984), (105, -936), (110, -802), (117, -864), (130, -382), (147, 1061), (153, 54), (154, -303), (165, -78), (170, 156), (175, -652), (182, 476), (231, -12), (238, -1024), (242, 2516), (245, -632), (255, 54), (286, -394), (343, 238), (357, 698), (363, -698), (429, 554), (442, 1396), (455, -238), (595, -132), (1573, -119)] := by
  change add (mul [(1, 698)] (minor tbl 0x5316410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x6216410, [(1, -633)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(12, 767), (18, 4481), (20, -540), (27, -179), (28, 421), (30, -2090), (42, -4625), (45, -192), (50, -1396), (52, -119), (63, -42), (66, -5339), (70, 8880), (75, 652), (78, 398), (98, -1864), (99, 1073), (102, -1984), (105, -303), (110, -802), (117, -864), (130, -382), (147, 1061), (153, 54), (154, -303), (165, 555), (170, 156), (175, -652), (182, 476), (231, -12), (238, -1024), (242, 2516), (245, -632), (255, 54), (286, -394), (343, 238), (357, 698), (363, -698), (429, 554), (442, 1396), (455, -238), (595, -132), (1573, -119)] := by
  change add (mul [(1, -633)] (minor tbl 0x6216410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x5216410, [(1, 28)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(12, 767), (18, 4509), (20, -540), (27, -207), (28, 421), (30, -2062), (42, -4625), (45, -192), (50, -1396), (52, -119), (63, -42), (66, -5451), (70, 8880), (75, 652), (78, 398), (98, -1864), (99, 1101), (102, -1928), (105, -303), (110, -746), (117, -864), (130, -382), (147, 1061), (153, 54), (154, -247), (165, 555), (170, 100), (175, -652), (182, 476), (231, -12), (238, -1080), (242, 2516), (245, -632), (255, 54), (286, -394), (343, 238), (357, 698), (363, -698), (385, -28), (429, 554), (442, 1396), (455, -238), (595, -104), (1573, -119)] := by
  change add (mul [(1, 28)] (minor tbl 0x5216410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x4216410, [(1, -302)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(12, 767), (18, 5113), (20, -540), (27, -207), (28, 421), (30, -2666), (42, -3417), (45, -192), (50, -1396), (52, -119), (63, -344), (66, -6055), (70, 8276), (75, 652), (78, 398), (98, -2468), (99, 1101), (102, -1928), (105, -303), (110, -142), (117, -864), (130, -382), (147, 1061), (153, 54), (154, 357), (165, 555), (170, 100), (175, -652), (182, 476), (231, -12), (238, -1080), (242, 2516), (245, -330), (255, 54), (286, -394), (343, 238), (357, 698), (363, -698), (385, -330), (429, 554), (442, 1396), (455, -238), (595, -104), (1573, -119)] := by
  change add (mul [(1, -302)] (minor tbl 0x4216410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5415410, [(1, 151)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(12, 767), (18, 4811), (20, -540), (27, -207), (28, 119), (30, -2666), (42, -2511), (45, -192), (50, -1396), (52, -119), (63, -344), (66, -5451), (70, 8276), (75, 652), (78, 398), (98, -2468), (99, 1101), (102, -1928), (105, -303), (110, -142), (117, -864), (130, -382), (147, 759), (153, 54), (154, 659), (165, 555), (170, 100), (175, -652), (182, 476), (231, -12), (238, -1080), (242, 2214), (245, -330), (255, 54), (286, -394), (343, 238), (357, 698), (363, -698), (385, -330), (429, 554), (442, 1396), (455, -238), (595, -104), (1573, -119)] := by
  change add (mul [(1, 151)] (minor tbl 0x5415410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x6315410, [(1, -698)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(12, 767), (18, 3415), (20, -540), (27, -207), (28, 119), (30, -2666), (42, -3907), (45, -192), (50, -1396), (52, -119), (63, 354), (66, -4753), (70, 8276), (75, 652), (78, 1096), (98, -2468), (99, 403), (102, -532), (105, -303), (110, -142), (117, -166), (130, -382), (147, 759), (153, 54), (154, 659), (165, 555), (170, 100), (175, -652), (182, 476), (231, -12), (238, 316), (242, 818), (245, -330), (255, 54), (286, 1002), (343, 238), (385, -330), (429, -144), (455, -238), (595, -104), (1573, -119)] := by
  change add (mul [(1, -698)] (minor tbl 0x6315410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5315410, [(1, 119)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(12, 648), (18, 3534), (20, -540), (27, -207), (30, -2666), (42, -3550), (45, -192), (50, -1396), (63, 116), (66, -4158), (70, 8276), (75, 652), (78, 858), (98, -2468), (99, 403), (102, -532), (105, -303), (110, -142), (117, -47), (130, -382), (147, 759), (153, 54), (154, 778), (165, 555), (170, 100), (175, -652), (182, 476), (231, -12), (238, 316), (242, 580), (245, -330), (255, 54), (286, 764), (343, 238), (385, -330), (429, -382), (455, -238), (595, -104)] := by
  change add (mul [(1, 119)] (minor tbl 0x5315410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x6215410, [(1, 104)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(12, 648), (18, 3430), (20, -540), (27, -311), (30, -2666), (42, -3446), (45, -192), (50, -1396), (63, 220), (66, -4366), (70, 8172), (75, 652), (78, 858), (98, -2468), (99, 507), (102, -324), (105, -407), (110, 170), (117, -47), (130, -382), (147, 759), (153, 54), (154, 986), (165, 659), (170, -108), (175, -652), (182, 476), (231, -116), (238, 108), (242, 580), (245, -330), (255, 54), (286, 764), (343, 238), (385, -330), (429, -382), (455, -238), (605, -104)] := by
  change add (mul [(1, 104)] (minor tbl 0x6215410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x5215410, [(1, -218)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(12, 430), (18, 3866), (20, -322), (27, -529), (28, 218), (30, -3320), (42, -3882), (45, -192), (50, -1396), (63, 438), (66, -3930), (70, 8172), (75, 652), (78, 858), (98, -2468), (99, 943), (102, -324), (105, 29), (110, -48), (117, -47), (130, -382), (147, 759), (153, 54), (154, 550), (165, 659), (170, -108), (175, -652), (182, 476), (231, -552), (238, 108), (242, 580), (245, -330), (255, 54), (286, 764), (343, 238), (363, -218), (385, -330), (429, -382), (455, -238), (605, -104), (847, 218)] := by
  change add (mul [(1, -218)] (minor tbl 0x5215410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x6316310, [(1, 218)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(12, 430), (18, 3866), (20, -322), (27, -529), (28, 218), (30, -3320), (42, -2138), (45, -192), (50, -1396), (63, 2), (66, -3930), (70, 8172), (75, 652), (78, 858), (98, -2904), (99, 943), (102, -324), (105, 29), (110, -48), (117, -47), (130, -382), (147, 759), (153, 54), (154, 550), (165, 659), (170, -108), (175, -652), (182, 476), (231, -552), (238, 108), (242, 580), (245, -330), (255, 54), (286, 764), (343, 238), (363, -218), (385, -330), (429, -382), (455, -238), (605, -104), (847, 218)] := by
  change add (mul [(1, 218)] (minor tbl 0x6316310)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x5316310, [(1, -54)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(12, 430), (18, 3650), (20, -322), (27, -475), (28, 218), (30, -3320), (42, -2084), (45, -192), (50, -1396), (63, -52), (66, -3930), (70, 8172), (75, 652), (78, 858), (98, -2904), (99, 943), (102, -108), (105, 29), (110, -48), (117, -47), (130, -382), (147, 759), (154, 442), (165, 659), (170, -108), (175, -652), (182, 476), (231, -498), (238, 108), (242, 580), (245, -330), (255, 54), (286, 764), (343, 238), (363, -218), (385, -330), (429, -382), (455, -238), (605, -104), (847, 218)] := by
  change add (mul [(1, -54)] (minor tbl 0x5316310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x4316310, [(1, -429)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(12, 430), (18, 3650), (20, -322), (27, -475), (28, 218), (30, -3320), (42, -2942), (45, -192), (50, -1396), (63, -52), (66, -2214), (70, 8172), (75, 652), (78, -858), (98, -3762), (99, 514), (102, -108), (105, 29), (110, -48), (117, 382), (130, -382), (147, 1188), (154, 442), (165, 659), (170, -108), (175, -652), (182, 1334), (231, -498), (238, 108), (242, 580), (245, -330), (255, 54), (286, 764), (343, 238), (363, -218), (385, -330), (429, -382), (455, -238), (605, -104), (847, 218)] := by
  change add (mul [(1, -429)] (minor tbl 0x4316310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x6216310, [(1, 337)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(12, 430), (18, 3650), (20, -322), (27, -475), (28, 218), (30, -1972), (42, -3616), (45, -529), (50, -1396), (63, 285), (66, -2214), (70, 8172), (75, 652), (78, -858), (98, -3762), (99, 514), (102, -108), (105, -308), (110, -48), (117, 382), (130, -382), (147, 1188), (154, 442), (165, 659), (170, -108), (175, -652), (182, 1334), (231, -498), (238, 108), (242, 580), (245, -330), (255, 54), (286, 764), (343, 238), (363, -218), (385, -330), (429, -382), (455, -238), (605, -104), (847, 218)] := by
  change add (mul [(1, 337)] (minor tbl 0x6216310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x5216310, [(1, -16)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(12, 430), (18, 3618), (20, -322), (27, -475), (28, 218), (30, -1988), (42, -3600), (45, -529), (50, -1396), (63, 301), (66, -2214), (70, 8172), (75, 652), (78, -858), (98, -3762), (99, 514), (102, -76), (105, -308), (110, -80), (117, 382), (130, -382), (147, 1188), (154, 474), (165, 675), (170, -76), (175, -652), (182, 1334), (231, -514), (238, 76), (242, 580), (245, -330), (255, 38), (286, 764), (343, 238), (363, -218), (385, -330), (429, -382), (455, -238), (605, -104), (847, 218)] := by
  change add (mul [(1, -16)] (minor tbl 0x5216310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4216310, [(1, -429)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(12, 430), (18, 3618), (20, -322), (27, -475), (28, 218), (30, -2846), (42, -2742), (45, -529), (50, -1396), (63, 301), (66, -1356), (70, 7314), (75, 652), (78, -1716), (98, -2904), (99, 514), (102, -76), (105, 121), (110, 778), (117, 382), (130, -382), (147, 759), (154, -384), (165, 246), (170, -76), (175, -652), (182, 1334), (195, 429), (231, -514), (238, 76), (242, 580), (245, -330), (255, 38), (286, 764), (343, 238), (363, -218), (385, -330), (429, -382), (455, -238), (605, -104), (847, 218)] := by
  change add (mul [(1, -429)] (minor tbl 0x4216310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x3216310, [(1, -243)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(12, 430), (18, 3618), (20, -322), (27, -475), (28, 218), (30, -3818), (42, -1284), (45, -286), (50, -1396), (63, 58), (66, -1356), (70, 7800), (75, 652), (78, -1716), (98, -3390), (99, 514), (102, -76), (105, -122), (110, 778), (117, 382), (130, -382), (147, 759), (154, -384), (165, 246), (170, -76), (175, -652), (182, 1334), (195, 429), (231, -514), (238, 76), (242, 580), (245, -330), (255, 38), (286, 764), (343, 238), (363, -218), (385, -330), (429, -382), (455, -238), (605, -104), (847, 218)] := by
  change add (mul [(1, -243)] (minor tbl 0x3216310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x5315310, [(1, 290)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(12, -150), (18, 4778), (20, -322), (27, -1055), (28, 218), (30, -3818), (42, -1284), (45, -286), (50, -1396), (63, 58), (66, 384), (70, 7800), (75, 652), (78, -1716), (98, -3390), (99, 514), (102, -76), (105, -122), (110, 778), (117, 382), (130, -382), (147, 759), (154, -384), (165, 246), (170, -76), (175, -652), (182, 1334), (195, 429), (231, -514), (238, 76), (245, -330), (255, 38), (286, 764), (343, 238), (363, -218), (385, -330), (429, -382), (455, -238), (605, -104), (847, 218)] := by
  change add (mul [(1, 290)] (minor tbl 0x5315310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x4315310, [(1, -382)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(12, -150), (18, 5924), (20, -322), (27, -1055), (28, 218), (30, -3818), (42, -2430), (45, -286), (50, -1396), (63, 58), (66, -380), (70, 7800), (75, 652), (78, -1334), (98, -3390), (99, 514), (102, -76), (105, -122), (110, 778), (130, -382), (147, 759), (154, 380), (165, 246), (170, -76), (175, -652), (182, 1334), (195, 429), (231, -514), (238, 76), (245, -330), (255, 38), (343, 238), (363, -218), (385, -330), (455, -238), (605, -104), (847, 218)] := by
  change add (mul [(1, -382)] (minor tbl 0x4315310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x6215310, [(1, -38)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(12, -150), (18, 5886), (20, -322), (27, -1093), (28, 218), (30, -3780), (42, -2392), (45, -248), (50, -1396), (63, 96), (66, -456), (70, 7762), (75, 652), (78, -1334), (98, -3390), (99, 552), (105, -160), (110, 702), (130, -382), (147, 759), (154, 456), (165, 246), (175, -652), (182, 1334), (195, 429), (231, -552), (245, -330), (343, 238), (363, -218), (385, -292), (455, -238), (605, -104), (847, 218)] := by
  change add (mul [(1, -38)] (minor tbl 0x6215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x5215310, [(1, -218)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(12, 68), (18, 5450), (20, -104), (27, -875), (30, -4434), (42, -1956), (45, 188), (50, -1396), (63, -122), (66, -892), (70, 7762), (75, 652), (78, -1334), (98, -3390), (99, 116), (105, -160), (110, 484), (130, -382), (147, 759), (154, 892), (165, 246), (175, -652), (182, 1334), (195, 429), (231, -116), (245, -330), (343, 238), (385, -292), (455, -238), (605, -104)] := by
  change add (mul [(1, -218)] (minor tbl 0x5215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x3215310, [(1, 116)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(12, 68), (18, 5334), (20, -104), (27, -759), (30, -4782), (42, -1840), (45, 188), (50, -1396), (63, -238), (66, -660), (70, 7762), (75, 652), (78, -1334), (98, -3390), (105, -160), (110, 716), (130, -382), (147, 759), (154, 660), (165, 246), (175, -652), (182, 1334), (195, 429), (245, -330), (343, 238), (385, -292), (455, -238), (605, -104)] := by
  change add (mul [(1, 116)] (minor tbl 0x3215310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x6214310, [(1, -330)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(12, 68), (18, 3354), (20, -104), (27, -429), (30, -4122), (42, 140), (45, 188), (50, -1396), (63, -238), (70, 6442), (75, 652), (78, -1334), (98, -3390), (105, -160), (110, 1376), (130, -382), (147, 429), (165, -84), (175, -652), (182, 1334), (195, 429), (343, 238), (385, -292), (455, -238), (605, -104)] := by
  change add (mul [(1, -330)] (minor tbl 0x6214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x4214310, [(1, -238)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(12, 68), (18, 2878), (20, -104), (27, -429), (30, -3646), (42, -812), (45, 188), (50, -1396), (70, 5966), (75, 652), (78, -858), (98, -1962), (105, -160), (110, 1376), (130, -858), (147, 429), (165, -84), (175, -652), (182, 858), (195, 429), (385, -292), (605, -104)] := by
  change add (mul [(1, -238)] (minor tbl 0x4214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x3214310, [(1, -429)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(12, 68), (18, 304), (20, -104), (30, -2788), (42, 904), (45, 188), (50, -1396), (70, 5108), (75, 652), (98, -1104), (105, -160), (110, 1376), (165, -84), (175, -652), (385, -292), (605, -104)] := by
  change add (mul [(1, -429)] (minor tbl 0x3214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x6216210, [(1, 52)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(12, 68), (18, 200), (20, -104), (30, -2372), (42, 904), (45, 188), (50, -1396), (70, 5108), (75, 548), (98, -1104), (105, -160), (110, 1376), (165, -84), (175, -652), (385, -292), (605, -104)] := by
  change add (mul [(1, 52)] (minor tbl 0x6216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x3216210, [(1, 652)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(12, 68), (18, -1104), (20, -104), (30, 1540), (42, 2208), (45, 188), (50, -1396), (70, 2500), (75, -104), (98, -1104), (105, -812), (110, 1376), (165, -84), (385, -292), (605, -104)] := by
  change add (mul [(1, 652)] (minor tbl 0x3216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, -52)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(12, 68), (18, -1104), (30, 1332), (42, 2208), (45, 292), (50, -1396), (70, 2500), (98, -1104), (105, -812), (110, 1168), (165, -292), (385, -292)] := by
  change add (mul [(1, -52)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3215210, [(1, -292)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(12, 68), (18, -1104), (30, 2208), (42, 2208), (50, -1104), (70, 2208), (98, -1104), (105, -1104)] := by
  change add (mul [(1, -292)] (minor tbl 0x3215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -552)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(12, 68)] := by
  change add (mul [(1, -552)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x6859aa1663281000, scale := 68,
    factors := [(0, 0), (0, 0), (1, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 68) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core29Spokes012346

#print axioms Core29Spokes012346.all_checked
#print axioms Core29Spokes012346.no_realization

namespace Core29Spokes016234

private abbrev tbl := table 7 7 0x4651ba1663281000

private theorem minor_0 : minor tbl 0x3213210 = [(18, -2), (30, 4), (42, 4), (50, -2), (70, 4), (98, -2), (105, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(18, 2), (30, 4), (42, -4), (45, -1), (50, -2), (70, 4), (98, 2), (130, -4), (245, -1), (325, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x3215210 = [(30, -3), (45, 1), (50, -1), (70, 1), (105, 1), (110, 4), (165, -1), (385, -1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x5215210 = [(20, -2), (30, 4), (45, -2), (75, -2), (110, 4), (165, 4), (605, -2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x5214310 = [(18, -3), (27, 1), (30, -1), (42, 4), (66, 4), (70, 1), (98, -1), (99, -1), (147, -1), (154, -4), (539, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x6214310 = [(18, 6), (27, -1), (30, -4), (42, -6), (50, 2), (70, 2), (105, 1), (147, 1), (175, -1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x3215310 = [(18, -1), (27, 1), (30, -3), (42, 1), (63, -1), (66, 2), (99, -1), (110, 2), (154, -2), (231, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x4215310 = [(18, -2), (30, -3), (42, 3), (63, 1), (66, 2), (98, -1), (110, 2), (130, 1), (147, -1), (154, -2), (195, 1), (231, -1), (539, 1), (715, -1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x5215310 = [(12, -1), (18, 2), (20, -1), (27, -1), (28, 1), (30, 3), (42, -2), (45, -2), (63, 1), (66, 2), (99, 2), (110, 1), (154, -2), (231, -2), (363, -1), (847, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4315310 = [(18, -3), (42, 3), (66, 2), (78, -1), (117, 1), (154, -2), (286, 2), (429, -1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x5315310 = [(12, -2), (18, 4), (27, -2), (66, 6), (242, -2)] := by decide +kernel
private theorem minor_11 : minor tbl 0x3216310 = [(30, -2), (42, -4), (50, -2), (63, 1), (70, 2), (75, 1), (102, 4), (153, -1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x5216310 = [(18, 2), (30, 2), (42, -1), (45, -1), (63, -1), (66, -2), (102, -1), (110, -2), (153, 1), (165, 1), (231, 1), (374, 2), (561, -1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x6216310 = [(30, 2), (42, -4), (50, 2), (63, 1), (75, -1), (102, 4), (153, -1), (170, -2)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4316310 = [(30, 2), (42, -4), (63, 1), (70, 2), (78, 4), (105, -1), (117, -1), (130, -2)] := by decide +kernel
private theorem minor_15 : minor tbl 0x5316310 = [(18, 4), (27, -1), (30, -1), (45, 1), (66, -4), (99, 1), (110, 2), (165, -1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x6316310 = [(30, 8), (45, -2), (50, -2)] := by decide +kernel
private theorem minor_17 : minor tbl 0x5215410 = [(12, 1), (18, -2), (20, -1), (27, 1), (28, -1), (30, 3), (42, 2), (63, -1), (66, -2), (99, -2), (105, -2), (110, 1), (154, 2), (231, 2), (363, 1), (847, -1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x6215410 = [(18, -1), (27, -1), (42, 1), (63, 1), (99, 1), (231, -1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x6315410 = [(18, 2), (42, 1), (66, -2), (78, -1), (117, -1), (429, 1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x5415410 = [(18, -2), (28, -2), (42, 6), (66, 4), (147, -2), (154, 2), (242, -2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x6216410 = [(18, -6), (27, 1), (30, 2), (42, 4), (102, 2), (105, -1), (357, -1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5316410 = [(18, 5), (30, -2), (42, -1), (63, -1), (66, -4), (70, 1), (78, -1), (105, 1), (110, 2), (117, -1), (231, 1), (385, -1), (429, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x6316410 = [(30, 2), (42, 4), (63, -1), (78, -4), (105, -1), (117, 1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5416410 = [(18, 2), (42, 1), (66, -2)] := by decide +kernel
private theorem minor_25 : minor tbl 0x6416410 = [(18, -2), (42, 8), (147, -2)] := by decide +kernel
private theorem minor_26 : minor tbl 0x6216510 = [(18, -1), (27, -1), (30, 1), (45, 1), (99, 1), (102, 1), (153, 1), (165, -1), (561, -1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x5316510 = [(12, 2), (18, -5), (20, -1), (27, 3), (30, 2), (45, -1), (66, -3), (99, -2), (110, 2), (165, 2), (363, 1), (605, -1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x6316510 = [(18, -4), (27, 1), (30, 1), (45, 1), (66, 4), (99, -1), (165, -1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x5416510 = [(12, 1), (18, -3), (63, 2), (66, -1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x6416510 = [(18, -5), (42, 2), (63, 2), (66, 4), (231, -2)] := by decide +kernel
private theorem minor_31 : minor tbl 0x6516510 = [(12, -2), (18, 4), (27, -4), (66, 4), (99, 4), (363, -2)] := by decide +kernel
private theorem minor_32 : minor tbl 0x5314320 = [(18, -2), (42, 1), (66, 2), (78, -1), (98, 1), (117, 1), (130, -1), (154, -2), (286, 2), (429, -1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x6314320 = [(42, -4), (50, -2), (70, 6), (78, 2), (102, 2), (130, -4), (147, 1), (238, -2), (245, -1), (325, 1), (442, 2), (663, -1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x6514320 = [(18, 2), (30, -2), (42, -1), (50, -1), (63, -1), (66, -2), (70, 2), (102, 1), (105, 1), (110, 2), (231, 1), (238, -1), (385, -1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x5315320 = [(12, -1), (18, 1), (20, 1), (28, -1), (30, -4), (42, 3), (63, -2), (66, 5), (154, 1), (242, -2)] := by decide +kernel
private theorem minor_36 : minor tbl 0x6315320 = [(18, 2), (30, -4), (42, -1), (50, -1), (63, -1), (66, -2), (70, 1), (102, 3), (105, 1), (110, 4), (231, 1), (374, -2), (385, -1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x3216320 = [(30, -2), (42, -2), (50, 2), (70, 4), (98, -2), (102, 2), (147, 1), (170, -2), (175, -1), (238, 2), (357, -1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x5316320 = [(18, 2), (30, -3), (42, 2), (45, 1), (50, -1), (63, -1), (66, -2), (110, 4), (154, -2), (165, -1), (231, 1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x5416320 = [(18, 4), (27, -1), (30, -2), (42, -1), (63, 1), (66, -4), (70, -1), (78, -1), (99, 1), (110, 2), (117, -1), (130, 1), (154, 2), (195, 1), (231, -1), (429, 1), (715, -1)] := by decide +kernel
private theorem minor_40 : minor tbl 0x6416320 = [(30, 4), (42, 2), (45, -1), (50, -2), (70, -4), (78, -2), (130, 2), (175, 1), (238, 2), (357, -1), (442, -2), (663, 1)] := by decide +kernel

private def tail_41 : List WeightedMinor := []
private theorem value_41 : sumTerms tbl tail_41 = [] := rfl
private def tail_40 : List WeightedMinor := (0x6416320, [(1, 11)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(30, 44), (42, 22), (45, -11), (50, -22), (70, -44), (78, -22), (130, 22), (175, 11), (238, 22), (357, -11), (442, -22), (663, 11)] := by
  change add (mul [(1, 11)] (minor tbl 0x6416320)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x5416320, [(1, 25)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(18, 100), (27, -25), (30, -6), (42, -3), (45, -11), (50, -22), (63, 25), (66, -100), (70, -69), (78, -47), (99, 25), (110, 50), (117, -25), (130, 47), (154, 50), (175, 11), (195, 25), (231, -25), (238, 22), (357, -11), (429, 25), (442, -22), (663, 11), (715, -25)] := by
  change add (mul [(1, 25)] (minor tbl 0x5416320)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x5316320, [(1, 10)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(18, 120), (27, -25), (30, -36), (42, 17), (45, -1), (50, -32), (63, 15), (66, -120), (70, -69), (78, -47), (99, 25), (110, 90), (117, -25), (130, 47), (154, 30), (165, -10), (175, 11), (195, 25), (231, -15), (238, 22), (357, -11), (429, 25), (442, -22), (663, 11), (715, -25)] := by
  change add (mul [(1, 10)] (minor tbl 0x5316320)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x3216320, [(1, -8)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(18, 120), (27, -25), (30, -20), (42, 33), (45, -1), (50, -48), (63, 15), (66, -120), (70, -101), (78, -47), (98, 16), (99, 25), (102, -16), (110, 90), (117, -25), (130, 47), (147, -8), (154, 30), (165, -10), (170, 16), (175, 19), (195, 25), (231, -15), (238, 6), (357, -3), (429, 25), (442, -22), (663, 11), (715, -25)] := by
  change add (mul [(1, -8)] (minor tbl 0x3216320)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x6315320, [(1, 16)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(18, 152), (27, -25), (30, -84), (42, 17), (45, -1), (50, -64), (63, -1), (66, -152), (70, -85), (78, -47), (98, 16), (99, 25), (102, 32), (105, 16), (110, 154), (117, -25), (130, 47), (147, -8), (154, 30), (165, -10), (170, 16), (175, 19), (195, 25), (231, 1), (238, 6), (357, -3), (374, -32), (385, -16), (429, 25), (442, -22), (663, 11), (715, -25)] := by
  change add (mul [(1, 16)] (minor tbl 0x6315320)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x5315320, [(1, 6)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(12, -6), (18, 158), (20, 6), (27, -25), (28, -6), (30, -108), (42, 35), (45, -1), (50, -64), (63, -13), (66, -122), (70, -85), (78, -47), (98, 16), (99, 25), (102, 32), (105, 16), (110, 154), (117, -25), (130, 47), (147, -8), (154, 36), (165, -10), (170, 16), (175, 19), (195, 25), (231, 1), (238, 6), (242, -12), (357, -3), (374, -32), (385, -16), (429, 25), (442, -22), (663, 11), (715, -25)] := by
  change add (mul [(1, 6)] (minor tbl 0x5315320)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x6514320, [(1, -16)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(12, -6), (18, 126), (20, 6), (27, -25), (28, -6), (30, -76), (42, 51), (45, -1), (50, -48), (63, 3), (66, -90), (70, -117), (78, -47), (98, 16), (99, 25), (102, 16), (110, 122), (117, -25), (130, 47), (147, -8), (154, 36), (165, -10), (170, 16), (175, 19), (195, 25), (231, -15), (238, 22), (242, -12), (357, -3), (374, -32), (429, 25), (442, -22), (663, 11), (715, -25)] := by
  change add (mul [(1, -16)] (minor tbl 0x6514320)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x6314320, [(1, 11)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(12, -6), (18, 126), (20, 6), (27, -25), (28, -6), (30, -76), (42, 7), (45, -1), (50, -70), (63, 3), (66, -90), (70, -51), (78, -25), (98, 16), (99, 25), (102, 38), (110, 122), (117, -25), (130, 3), (147, 3), (154, 36), (165, -10), (170, 16), (175, 19), (195, 25), (231, -15), (242, -12), (245, -11), (325, 11), (357, -3), (374, -32), (429, 25), (715, -25)] := by
  change add (mul [(1, 11)] (minor tbl 0x6314320)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x5314320, [(1, 38)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(12, -6), (18, 50), (20, 6), (27, -25), (28, -6), (30, -76), (42, 45), (45, -1), (50, -70), (63, 3), (66, -14), (70, -51), (78, -63), (98, 54), (99, 25), (102, 38), (110, 122), (117, 13), (130, -35), (147, 3), (154, -40), (165, -10), (170, 16), (175, 19), (195, 25), (231, -15), (242, -12), (245, -11), (286, 76), (325, 11), (357, -3), (374, -32), (429, -13), (715, -25)] := by
  change add (mul [(1, 38)] (minor tbl 0x5314320)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x6516510, [(1, 8)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(12, -22), (18, 82), (20, 6), (27, -57), (28, -6), (30, -76), (42, 45), (45, -1), (50, -70), (63, 3), (66, 18), (70, -51), (78, -63), (98, 54), (99, 57), (102, 38), (110, 122), (117, 13), (130, -35), (147, 3), (154, -40), (165, -10), (170, 16), (175, 19), (195, 25), (231, -15), (242, -12), (245, -11), (286, 76), (325, 11), (357, -3), (363, -16), (374, -32), (429, -13), (715, -25)] := by
  change add (mul [(1, 8)] (minor tbl 0x6516510)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x6416510, [(1, -15)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(12, -22), (18, 157), (20, 6), (27, -57), (28, -6), (30, -76), (42, 15), (45, -1), (50, -70), (63, -27), (66, -42), (70, -51), (78, -63), (98, 54), (99, 57), (102, 38), (110, 122), (117, 13), (130, -35), (147, 3), (154, -40), (165, -10), (170, 16), (175, 19), (195, 25), (231, 15), (242, -12), (245, -11), (286, 76), (325, 11), (357, -3), (363, -16), (374, -32), (429, -13), (715, -25)] := by
  change add (mul [(1, -15)] (minor tbl 0x6416510)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x5416510, [(1, 6)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(12, -16), (18, 139), (20, 6), (27, -57), (28, -6), (30, -76), (42, 15), (45, -1), (50, -70), (63, -15), (66, -48), (70, -51), (78, -63), (98, 54), (99, 57), (102, 38), (110, 122), (117, 13), (130, -35), (147, 3), (154, -40), (165, -10), (170, 16), (175, 19), (195, 25), (231, 15), (242, -12), (245, -11), (286, 76), (325, 11), (357, -3), (363, -16), (374, -32), (429, -13), (715, -25)] := by
  change add (mul [(1, 6)] (minor tbl 0x5416510)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x6316510, [(1, 35)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(12, -16), (18, -1), (20, 6), (27, -22), (28, -6), (30, -41), (42, 15), (45, 34), (50, -70), (63, -15), (66, 92), (70, -51), (78, -63), (98, 54), (99, 22), (102, 38), (110, 122), (117, 13), (130, -35), (147, 3), (154, -40), (165, -45), (170, 16), (175, 19), (195, 25), (231, 15), (242, -12), (245, -11), (286, 76), (325, 11), (357, -3), (363, -16), (374, -32), (429, -13), (715, -25)] := by
  change add (mul [(1, 35)] (minor tbl 0x6316510)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x5316510, [(1, 16)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(12, 16), (18, -81), (20, -10), (27, 26), (28, -6), (30, -9), (42, 15), (45, 18), (50, -70), (63, -15), (66, 44), (70, -51), (78, -63), (98, 54), (99, -10), (102, 38), (110, 154), (117, 13), (130, -35), (147, 3), (154, -40), (165, -13), (170, 16), (175, 19), (195, 25), (231, 15), (242, -12), (245, -11), (286, 76), (325, 11), (357, -3), (374, -32), (429, -13), (605, -16), (715, -25)] := by
  change add (mul [(1, 16)] (minor tbl 0x5316510)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x6216510, [(1, -16)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(12, 16), (18, -65), (20, -10), (27, 42), (28, -6), (30, -25), (42, 15), (45, 2), (50, -70), (63, -15), (66, 44), (70, -51), (78, -63), (98, 54), (99, -26), (102, 22), (110, 154), (117, 13), (130, -35), (147, 3), (153, -16), (154, -40), (165, 3), (170, 16), (175, 19), (195, 25), (231, 15), (242, -12), (245, -11), (286, 76), (325, 11), (357, -3), (374, -32), (429, -13), (561, 16), (605, -16), (715, -25)] := by
  change add (mul [(1, -16)] (minor tbl 0x6216510)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x6416410, [(1, 14)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(12, 16), (18, -93), (20, -10), (27, 42), (28, -6), (30, -25), (42, 127), (45, 2), (50, -70), (63, -15), (66, 44), (70, -51), (78, -63), (98, 54), (99, -26), (102, 22), (110, 154), (117, 13), (130, -35), (147, -25), (153, -16), (154, -40), (165, 3), (170, 16), (175, 19), (195, 25), (231, 15), (242, -12), (245, -11), (286, 76), (325, 11), (357, -3), (374, -32), (429, -13), (561, 16), (605, -16), (715, -25)] := by
  change add (mul [(1, 14)] (minor tbl 0x6416410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5416410, [(1, 7)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(12, 16), (18, -79), (20, -10), (27, 42), (28, -6), (30, -25), (42, 134), (45, 2), (50, -70), (63, -15), (66, 30), (70, -51), (78, -63), (98, 54), (99, -26), (102, 22), (110, 154), (117, 13), (130, -35), (147, -25), (153, -16), (154, -40), (165, 3), (170, 16), (175, 19), (195, 25), (231, 15), (242, -12), (245, -11), (286, 76), (325, 11), (357, -3), (374, -32), (429, -13), (561, 16), (605, -16), (715, -25)] := by
  change add (mul [(1, 7)] (minor tbl 0x5416410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x6316410, [(1, -8)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(12, 16), (18, -79), (20, -10), (27, 42), (28, -6), (30, -41), (42, 102), (45, 2), (50, -70), (63, -7), (66, 30), (70, -51), (78, -31), (98, 54), (99, -26), (102, 22), (105, 8), (110, 154), (117, 5), (130, -35), (147, -25), (153, -16), (154, -40), (165, 3), (170, 16), (175, 19), (195, 25), (231, 15), (242, -12), (245, -11), (286, 76), (325, 11), (357, -3), (374, -32), (429, -13), (561, 16), (605, -16), (715, -25)] := by
  change add (mul [(1, -8)] (minor tbl 0x6316410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5316410, [(1, 4)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(12, 16), (18, -59), (20, -10), (27, 42), (28, -6), (30, -49), (42, 98), (45, 2), (50, -70), (63, -11), (66, 14), (70, -47), (78, -35), (98, 54), (99, -26), (102, 22), (105, 12), (110, 162), (117, 1), (130, -35), (147, -25), (153, -16), (154, -40), (165, 3), (170, 16), (175, 19), (195, 25), (231, 19), (242, -12), (245, -11), (286, 76), (325, 11), (357, -3), (374, -32), (385, -4), (429, -9), (561, 16), (605, -16), (715, -25)] := by
  change add (mul [(1, 4)] (minor tbl 0x5316410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x6216410, [(1, -3)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(12, 16), (18, -41), (20, -10), (27, 39), (28, -6), (30, -55), (42, 86), (45, 2), (50, -70), (63, -11), (66, 14), (70, -47), (78, -35), (98, 54), (99, -26), (102, 16), (105, 15), (110, 162), (117, 1), (130, -35), (147, -25), (153, -16), (154, -40), (165, 3), (170, 16), (175, 19), (195, 25), (231, 19), (242, -12), (245, -11), (286, 76), (325, 11), (374, -32), (385, -4), (429, -9), (561, 16), (605, -16), (715, -25)] := by
  change add (mul [(1, -3)] (minor tbl 0x6216410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x5415410, [(1, -3)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(12, 16), (18, -35), (20, -10), (27, 39), (30, -55), (42, 68), (45, 2), (50, -70), (63, -11), (66, 2), (70, -47), (78, -35), (98, 54), (99, -26), (102, 16), (105, 15), (110, 162), (117, 1), (130, -35), (147, -19), (153, -16), (154, -46), (165, 3), (170, 16), (175, 19), (195, 25), (231, 19), (242, -6), (245, -11), (286, 76), (325, 11), (374, -32), (385, -4), (429, -9), (561, 16), (605, -16), (715, -25)] := by
  change add (mul [(1, -3)] (minor tbl 0x5415410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x6315410, [(1, -29)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(12, 16), (18, -93), (20, -10), (27, 39), (30, -55), (42, 39), (45, 2), (50, -70), (63, -11), (66, 60), (70, -47), (78, -6), (98, 54), (99, -26), (102, 16), (105, 15), (110, 162), (117, 30), (130, -35), (147, -19), (153, -16), (154, -46), (165, 3), (170, 16), (175, 19), (195, 25), (231, 19), (242, -6), (245, -11), (286, 76), (325, 11), (374, -32), (385, -4), (429, -38), (561, 16), (605, -16), (715, -25)] := by
  change add (mul [(1, -29)] (minor tbl 0x6315410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x6215410, [(1, 50)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(12, 16), (18, -143), (20, -10), (27, -11), (30, -55), (42, 89), (45, 2), (50, -70), (63, 39), (66, 60), (70, -47), (78, -6), (98, 54), (99, 24), (102, 16), (105, 15), (110, 162), (117, 30), (130, -35), (147, -19), (153, -16), (154, -46), (165, 3), (170, 16), (175, 19), (195, 25), (231, -31), (242, -6), (245, -11), (286, 76), (325, 11), (374, -32), (385, -4), (429, -38), (561, 16), (605, -16), (715, -25)] := by
  change add (mul [(1, 50)] (minor tbl 0x6215410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x5215410, [(1, 3)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(12, 19), (18, -149), (20, -13), (27, -8), (28, -3), (30, -46), (42, 95), (45, 2), (50, -70), (63, 36), (66, 54), (70, -47), (78, -6), (98, 54), (99, 18), (102, 16), (105, 9), (110, 165), (117, 30), (130, -35), (147, -19), (153, -16), (154, -40), (165, 3), (170, 16), (175, 19), (195, 25), (231, -25), (242, -6), (245, -11), (286, 76), (325, 11), (363, 3), (374, -32), (385, -4), (429, -38), (561, 16), (605, -16), (715, -25), (847, -3)] := by
  change add (mul [(1, 3)] (minor tbl 0x5215410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x6316310, [(1, -3)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(12, 19), (18, -149), (20, -13), (27, -8), (28, -3), (30, -70), (42, 95), (45, 8), (50, -64), (63, 36), (66, 54), (70, -47), (78, -6), (98, 54), (99, 18), (102, 16), (105, 9), (110, 165), (117, 30), (130, -35), (147, -19), (153, -16), (154, -40), (165, 3), (170, 16), (175, 19), (195, 25), (231, -25), (242, -6), (245, -11), (286, 76), (325, 11), (363, 3), (374, -32), (385, -4), (429, -38), (561, 16), (605, -16), (715, -25), (847, -3)] := by
  change add (mul [(1, -3)] (minor tbl 0x6316310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x5316310, [(1, -9)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(12, 19), (18, -185), (20, -13), (27, 1), (28, -3), (30, -61), (42, 95), (45, -1), (50, -64), (63, 36), (66, 90), (70, -47), (78, -6), (98, 54), (99, 9), (102, 16), (105, 9), (110, 147), (117, 30), (130, -35), (147, -19), (153, -16), (154, -40), (165, 12), (170, 16), (175, 19), (195, 25), (231, -25), (242, -6), (245, -11), (286, 76), (325, 11), (363, 3), (374, -32), (385, -4), (429, -38), (561, 16), (605, -16), (715, -25), (847, -3)] := by
  change add (mul [(1, -9)] (minor tbl 0x5316310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4316310, [(1, -8)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(12, 19), (18, -185), (20, -13), (27, 1), (28, -3), (30, -77), (42, 127), (45, -1), (50, -64), (63, 28), (66, 90), (70, -63), (78, -38), (98, 54), (99, 9), (102, 16), (105, 17), (110, 147), (117, 38), (130, -19), (147, -19), (153, -16), (154, -40), (165, 12), (170, 16), (175, 19), (195, 25), (231, -25), (242, -6), (245, -11), (286, 76), (325, 11), (363, 3), (374, -32), (385, -4), (429, -38), (561, 16), (605, -16), (715, -25), (847, -3)] := by
  change add (mul [(1, -8)] (minor tbl 0x4316310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x6216310, [(1, 8)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(12, 19), (18, -185), (20, -13), (27, 1), (28, -3), (30, -61), (42, 95), (45, -1), (50, -48), (63, 36), (66, 90), (70, -63), (75, -8), (78, -38), (98, 54), (99, 9), (102, 48), (105, 17), (110, 147), (117, 38), (130, -19), (147, -19), (153, -24), (154, -40), (165, 12), (175, 19), (195, 25), (231, -25), (242, -6), (245, -11), (286, 76), (325, 11), (363, 3), (374, -32), (385, -4), (429, -38), (561, 16), (605, -16), (715, -25), (847, -3)] := by
  change add (mul [(1, 8)] (minor tbl 0x6216310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x5216310, [(1, 16)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(12, 19), (18, -153), (20, -13), (27, 1), (28, -3), (30, -29), (42, 79), (45, -17), (50, -48), (63, 20), (66, 58), (70, -63), (75, -8), (78, -38), (98, 54), (99, 9), (102, 32), (105, 17), (110, 115), (117, 38), (130, -19), (147, -19), (153, -8), (154, -40), (165, 28), (175, 19), (195, 25), (231, -9), (242, -6), (245, -11), (286, 76), (325, 11), (363, 3), (385, -4), (429, -38), (605, -16), (715, -25), (847, -3)] := by
  change add (mul [(1, 16)] (minor tbl 0x5216310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x3216310, [(1, -8)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(12, 19), (18, -153), (20, -13), (27, 1), (28, -3), (30, -13), (42, 111), (45, -17), (50, -32), (63, 12), (66, 58), (70, -79), (75, -16), (78, -38), (98, 54), (99, 9), (105, 17), (110, 115), (117, 38), (130, -19), (147, -19), (154, -40), (165, 28), (175, 19), (195, 25), (231, -9), (242, -6), (245, -11), (286, 76), (325, 11), (363, 3), (385, -4), (429, -38), (605, -16), (715, -25), (847, -3)] := by
  change add (mul [(1, -8)] (minor tbl 0x3216310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x5315310, [(1, -3)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(12, 25), (18, -165), (20, -13), (27, 7), (28, -3), (30, -13), (42, 111), (45, -17), (50, -32), (63, 12), (66, 40), (70, -79), (75, -16), (78, -38), (98, 54), (99, 9), (105, 17), (110, 115), (117, 38), (130, -19), (147, -19), (154, -40), (165, 28), (175, 19), (195, 25), (231, -9), (245, -11), (286, 76), (325, 11), (363, 3), (385, -4), (429, -38), (605, -16), (715, -25), (847, -3)] := by
  change add (mul [(1, -3)] (minor tbl 0x5315310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4315310, [(1, -38)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(12, 25), (18, -51), (20, -13), (27, 7), (28, -3), (30, -13), (42, -3), (45, -17), (50, -32), (63, 12), (66, -36), (70, -79), (75, -16), (98, 54), (99, 9), (105, 17), (110, 115), (130, -19), (147, -19), (154, 36), (165, 28), (175, 19), (195, 25), (231, -9), (245, -11), (325, 11), (363, 3), (385, -4), (605, -16), (715, -25), (847, -3)] := by
  change add (mul [(1, -38)] (minor tbl 0x4315310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x5215310, [(1, 3)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(12, 22), (18, -45), (20, -16), (27, 4), (30, -4), (42, -9), (45, -23), (50, -32), (63, 15), (66, -30), (70, -79), (75, -16), (98, 54), (99, 15), (105, 17), (110, 118), (130, -19), (147, -19), (154, 30), (165, 28), (175, 19), (195, 25), (231, -15), (245, -11), (325, 11), (385, -4), (605, -16), (715, -25)] := by
  change add (mul [(1, 3)] (minor tbl 0x5215310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x4215310, [(1, -25)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(12, 22), (18, 5), (20, -16), (27, 4), (30, 71), (42, -84), (45, -23), (50, -32), (63, -10), (66, -80), (70, -79), (75, -16), (98, 79), (99, 15), (105, 17), (110, 68), (130, -44), (147, 6), (154, 80), (165, 28), (175, 19), (231, 10), (245, -11), (325, 11), (385, -4), (539, -25), (605, -16)] := by
  change add (mul [(1, -25)] (minor tbl 0x4215310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x3215310, [(1, -10)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(12, 22), (18, 15), (20, -16), (27, -6), (30, 101), (42, -94), (45, -23), (50, -32), (66, -100), (70, -79), (75, -16), (98, 79), (99, 25), (105, 17), (110, 48), (130, -44), (147, 6), (154, 100), (165, 28), (175, 19), (245, -11), (325, 11), (385, -4), (539, -25), (605, -16)] := by
  change add (mul [(1, -10)] (minor tbl 0x3215310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x6214310, [(1, 19)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(12, 22), (18, 129), (20, -16), (27, -25), (30, 25), (42, -208), (45, -23), (50, 6), (66, -100), (70, -41), (75, -16), (98, 79), (99, 25), (105, 36), (110, 48), (130, -44), (147, 25), (154, 100), (165, 28), (245, -11), (325, 11), (385, -4), (539, -25), (605, -16)] := by
  change add (mul [(1, 19)] (minor tbl 0x6214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x5214310, [(1, 25)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(12, 22), (18, 54), (20, -16), (42, -108), (45, -23), (50, 6), (70, -16), (75, -16), (98, 54), (105, 36), (110, 48), (130, -44), (165, 28), (245, -11), (325, 11), (385, -4), (605, -16)] := by
  change add (mul [(1, 25)] (minor tbl 0x5214310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x5215210, [(1, -8)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(12, 22), (18, 54), (30, -32), (42, -108), (45, -7), (50, 6), (70, -16), (98, 54), (105, 36), (110, 16), (130, -44), (165, -4), (245, -11), (325, 11), (385, -4)] := by
  change add (mul [(1, -8)] (minor tbl 0x5215210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x3215210, [(1, -4)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(12, 22), (18, 54), (30, -20), (42, -108), (45, -11), (50, 10), (70, -20), (98, 54), (105, 32), (130, -44), (245, -11), (325, 11)] := by
  change add (mul [(1, -4)] (minor tbl 0x3215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, -11)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(12, 22), (18, 32), (30, -64), (42, -64), (50, 32), (70, -64), (98, 32), (105, 32)] := by
  change add (mul [(1, -11)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 16)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(12, 22)] := by
  change add (mul [(1, 16)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x4651ba1663281000, scale := 22,
    factors := [(0, 0), (0, 0), (1, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 22) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core29Spokes016234

#print axioms Core29Spokes016234.all_checked
#print axioms Core29Spokes016234.no_realization

namespace Core10119Spokes000006

private abbrev tbl := table 7 7 0x6140815623043288

private theorem minor_0 : minor tbl 0x3213210 = [(18, -2), (20, -2), (30, 6), (42, 4), (70, 2), (75, -2), (98, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(18, 1), (28, -1), (30, 1), (42, 2), (44, 1), (45, -2), (66, -4), (70, -1), (78, 2), (98, 1), (105, 2), (130, 1), (182, -2)] := by decide +kernel
private theorem minor_2 : minor tbl 0x3215210 = [(8, 1), (12, -3), (18, -2), (28, -2), (30, 3), (42, 5), (50, 1), (66, -1), (70, -2), (98, 1), (105, -2), (110, -1), (154, 1), (165, 2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x4215210 = [(18, -1), (20, -1), (30, 3), (42, 2), (63, -2), (70, 1), (78, -2), (98, -1), (99, 2), (130, -2), (147, 2), (182, 1), (231, -2), (286, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x3216210 = [(12, 1), (18, -2), (28, -1), (30, 1), (42, 2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4216210 = [(18, -1), (42, 1), (52, -1), (78, 2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x3214310 = [(18, 2), (20, 2), (30, -4), (42, -2), (45, -1), (66, -2), (70, -3), (75, 1), (105, 2), (110, -1), (130, 4), (154, 2), (175, 1), (245, -1), (325, -1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x4214310 = [(18, -1), (27, -1), (28, 1), (30, -1), (42, -1), (44, -1), (45, 1), (63, 3), (66, 3), (70, 1), (78, 2), (98, -2), (130, 1), (147, -3), (154, 1), (195, -1), (245, -1), (286, -2), (343, 1), (455, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x5214310 = [(8, -1), (12, 2), (18, 1), (28, 3), (30, -1), (42, -2), (52, -2), (63, -1), (66, 1), (78, -2), (98, -3), (99, 1), (105, 1), (110, 1), (147, 2), (154, -1), (165, -1), (182, 4), (231, -2), (245, 1), (343, -1), (385, -1), (455, -1), (539, 1), (715, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x6214310 = [(12, -1), (18, 1), (28, 1), (30, -1), (98, -1), (130, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4314310 = [(18, -2), (20, -2), (30, 2), (66, 4), (70, 4), (105, 2), (110, 2), (165, -2), (175, -2), (242, -2), (245, -2), (385, 2)] := by decide +kernel
private theorem minor_11 : minor tbl 0x3215310 = [(12, -2), (20, 1), (28, 2), (30, -3), (42, 2), (50, 4), (70, -2), (75, 1), (98, -2), (105, -1), (110, -2), (125, -1), (165, 1), (245, 1), (275, 1), (385, -1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4215310 = [(18, -1), (28, 1), (30, 1), (44, -1), (45, 1), (50, 1), (63, -1), (66, 2), (70, 1), (75, -1), (78, -2), (98, -2), (99, 1), (105, -1), (110, -2), (130, -1), (147, 2), (165, 1), (175, 1), (182, 2), (231, -2), (242, 1), (343, -1), (385, -1), (539, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x5215310 = [(8, -1), (12, 1), (20, -2), (28, 3), (30, -1), (44, 1), (50, 1), (66, 2), (70, 2), (98, -3), (105, 1), (110, 1), (147, -1), (154, -3), (165, -1), (175, -1), (231, 2), (275, 1), (343, 1), (363, -1), (385, 1), (539, -2), (605, -1), (847, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x6215310 = [(12, 1), (20, 1), (28, -1), (30, -1), (42, 1), (50, 1), (66, 1), (98, -1), (102, -2), (154, -1), (170, -1), (238, 2)] := by decide +kernel
private theorem minor_15 : minor tbl 0x4315310 = [(12, 2), (20, -1), (42, -2), (44, -2), (70, 4), (110, 3), (130, -4), (154, 2), (165, 1), (175, -1), (245, 1), (275, -1), (325, 1), (385, -3), (605, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x3216310 = [(20, 2), (30, -3), (70, -1), (75, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x4216310 = [(18, -1), (28, 1), (30, -1), (44, -1), (45, 1), (66, 2), (70, 1), (98, -1), (105, -1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x5216310 = [(8, -1), (12, 3), (20, 1), (30, -1), (42, -1), (66, 1), (98, -1), (102, -2), (105, 1), (110, 1), (154, -1), (165, -1), (170, -1), (238, 2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x4316310 = [(20, -2), (30, 1), (70, 2), (110, 1), (175, -1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x6316310 = [(20, 6), (50, -2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x6215410 = [(8, -1), (12, 3), (18, -1), (20, -1), (28, 1), (30, 1), (52, -1), (66, 1), (68, 1), (70, 1), (102, -3), (182, -1), (238, -1), (286, -1), (442, 2)] := by decide +kernel
private theorem minor_22 : minor tbl 0x4315410 = [(8, -1), (12, 1), (28, 3), (42, 2), (44, 1), (70, -1), (78, -2), (98, -3), (99, 1), (105, -1), (110, 1), (130, -1), (147, -1), (154, -2), (165, -1), (195, 1), (242, -1), (245, 3), (286, 2), (343, 1), (363, -1), (385, -1), (455, -1), (539, -1), (847, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x6315410 = [(8, -1), (12, 2), (20, 1), (28, 2), (30, -1), (44, -1), (66, 1), (98, -1), (102, -2), (110, 1), (154, -1), (165, -1), (170, -1), (242, -1), (245, 1), (255, 1), (374, 2), (595, -1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x4216410 = [(18, -1), (27, 1), (42, 1), (52, 1), (63, -2), (78, -1), (147, 1), (182, -1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5216410 = [(8, -1), (12, 3), (18, -1), (28, 1), (42, -1), (52, -2), (63, 1), (66, 1), (68, 1), (78, 2), (98, 1), (99, -1), (102, -3), (147, -1), (182, -1), (231, 1), (238, -1), (286, -1), (442, 2)] := by decide +kernel
private theorem minor_26 : minor tbl 0x6216410 = [(8, -2), (12, 6), (18, -1), (28, 2), (42, -1), (52, -3)] := by decide +kernel
private theorem minor_27 : minor tbl 0x4316410 = [(12, -1), (18, 1), (42, 1), (44, 1), (66, -1), (70, -1), (105, -1), (154, -1), (245, 1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x5316410 = [(12, 1), (20, 1), (30, -1), (42, 1), (44, -1), (66, 1), (102, -2), (130, 1), (154, -1), (165, -1), (170, -1), (242, -1), (255, 1), (374, 2), (385, 1), (595, -1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x6316410 = [(12, 3), (20, 2), (30, -2), (44, -3), (70, 1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x6216510 = [(8, -1), (12, 2), (20, -3), (28, 2), (42, -1), (44, 2), (66, -1), (68, -1), (102, 2)] := by decide +kernel
private theorem minor_31 : minor tbl 0x6316510 = [(8, -3), (20, 1), (28, 3), (70, -2), (110, 1), (170, 1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x6416510 = [(8, -1), (12, 1), (28, 3), (42, -2), (44, 2), (52, -3), (66, 1), (68, -1), (98, 1), (102, 1), (154, -2), (238, 1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x3214320 = [(27, -1), (42, 1), (45, 2), (63, 3), (66, -1), (70, 1), (75, -1), (98, -1), (105, -2), (110, -1), (130, 2), (147, -3), (154, 1), (165, 2), (175, 1), (195, -1), (245, -2), (325, -1), (343, 1), (455, 1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x6214320 = [(27, -1), (45, 1), (63, 2), (105, -1), (130, 1), (147, -1), (195, -1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x4314320 = [(27, 1), (42, -1), (45, -2), (63, -2), (66, 1), (70, -1), (75, 1), (99, -1), (105, 3), (110, 1), (130, 2), (147, 1), (154, 1), (165, -3), (175, -1), (195, 1), (231, 2), (242, -1), (245, 1), (325, -1), (385, 1), (455, -2), (539, -1), (715, 1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x5314320 = [(18, -1), (28, 1), (30, -1), (42, 2), (44, -1), (45, -1), (50, 2), (63, 1), (75, 2), (98, -2), (110, 1), (125, -1), (130, -2), (147, -2), (154, 1), (165, -1), (175, -3), (195, 1), (245, 3), (275, 1), (325, 1), (343, 1), (385, -1), (455, -1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x6414320 = [(27, -1), (45, 1), (63, 1), (99, 1), (105, -1), (130, -1), (231, -1), (455, 1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x3215320 = [(12, -1), (18, -1), (20, -1), (28, 1), (30, 3), (42, 3), (45, 1), (50, 2), (63, -1), (75, -2), (98, -2), (99, 1), (125, -1), (147, 2), (165, -2), (175, 1), (231, -2), (245, 1), (275, 1), (343, -1), (385, -2), (539, 1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x4315320 = [(12, 1), (18, 1), (20, 1), (30, -3), (42, -2), (44, -1), (45, -1), (63, 1), (66, -1), (75, 1), (99, -1), (130, 1), (147, -1), (154, 2), (165, 2), (195, 1), (275, -1), (363, 1), (539, 1), (605, 1), (715, -2), (847, -1)] := by decide +kernel
private theorem minor_40 : minor tbl 0x6216320 = [(12, 2), (18, -1), (20, 2), (28, -2), (30, -4), (42, 1), (45, 1)] := by decide +kernel

private def tail_41 : List WeightedMinor := []
private theorem value_41 : sumTerms tbl tail_41 = [] := rfl
private def tail_40 : List WeightedMinor := (0x6216320, [(1, 20)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(12, 40), (18, -20), (20, 40), (28, -40), (30, -80), (42, 20), (45, 20)] := by
  change add (mul [(1, 20)] (minor tbl 0x6216320)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x4315320, [(1, 16)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(12, 56), (18, -4), (20, 56), (28, -40), (30, -128), (42, -12), (44, -16), (45, 4), (63, 16), (66, -16), (75, 16), (99, -16), (130, 16), (147, -16), (154, 32), (165, 32), (195, 16), (275, -16), (363, 16), (539, 16), (605, 16), (715, -32), (847, -16)] := by
  change add (mul [(1, 16)] (minor tbl 0x4315320)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x3215320, [(1, 26)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(12, 30), (18, -30), (20, 30), (28, -14), (30, -50), (42, 66), (44, -16), (45, 30), (50, 52), (63, -10), (66, -16), (75, -36), (98, -52), (99, 10), (125, -26), (130, 16), (147, 36), (154, 32), (165, -20), (175, 26), (195, 16), (231, -52), (245, 26), (275, 10), (343, -26), (363, 16), (385, -52), (539, 42), (605, 16), (715, -32), (847, -16)] := by
  change add (mul [(1, 26)] (minor tbl 0x3215320)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x6414320, [(1, 64)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(12, 30), (18, -30), (20, 30), (27, -64), (28, -14), (30, -50), (42, 66), (44, -16), (45, 94), (50, 52), (63, 54), (66, -16), (75, -36), (98, -52), (99, 74), (105, -64), (125, -26), (130, -48), (147, 36), (154, 32), (165, -20), (175, 26), (195, 16), (231, -116), (245, 26), (275, 10), (343, -26), (363, 16), (385, -52), (455, 64), (539, 42), (605, 16), (715, -32), (847, -16)] := by
  change add (mul [(1, 64)] (minor tbl 0x6414320)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x5314320, [(1, -184)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(12, 30), (18, 154), (20, 30), (27, -64), (28, -198), (30, 134), (42, -302), (44, 168), (45, 278), (50, -316), (63, -130), (66, -16), (75, -404), (98, 316), (99, 74), (105, -64), (110, -184), (125, 158), (130, 320), (147, 404), (154, -152), (165, 164), (175, 578), (195, -168), (231, -116), (245, -526), (275, -174), (325, -184), (343, -210), (363, 16), (385, 132), (455, 248), (539, 42), (605, 16), (715, -32), (847, -16)] := by
  change add (mul [(1, -184)] (minor tbl 0x5314320)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x4314320, [(1, -28)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(12, 30), (18, 154), (20, 30), (27, -92), (28, -198), (30, 134), (42, -274), (44, 168), (45, 334), (50, -316), (63, -74), (66, -44), (70, 28), (75, -432), (98, 316), (99, 102), (105, -148), (110, -212), (125, 158), (130, 264), (147, 376), (154, -180), (165, 248), (175, 606), (195, -196), (231, -172), (242, 28), (245, -554), (275, -174), (325, -156), (343, -210), (363, 16), (385, 104), (455, 304), (539, 70), (605, 16), (715, -60), (847, -16)] := by
  change add (mul [(1, -28)] (minor tbl 0x4314320)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x6214320, [(1, 48)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(12, 30), (18, 154), (20, 30), (27, -140), (28, -198), (30, 134), (42, -274), (44, 168), (45, 382), (50, -316), (63, 22), (66, -44), (70, 28), (75, -432), (98, 316), (99, 102), (105, -196), (110, -212), (125, 158), (130, 312), (147, 328), (154, -180), (165, 248), (175, 606), (195, -244), (231, -172), (242, 28), (245, -554), (275, -174), (325, -156), (343, -210), (363, 16), (385, 104), (455, 304), (539, 70), (605, 16), (715, -60), (847, -16)] := by
  change add (mul [(1, 48)] (minor tbl 0x6214320)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x3214320, [(1, -202)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(12, 30), (18, 154), (20, 30), (27, 62), (28, -198), (30, 134), (42, -476), (44, 168), (45, -22), (50, -316), (63, -584), (66, 158), (70, -174), (75, -230), (98, 518), (99, 102), (105, 208), (110, -10), (125, 158), (130, -92), (147, 934), (154, -382), (165, -156), (175, 404), (195, -42), (231, -172), (242, 28), (245, -150), (275, -174), (325, 46), (343, -412), (363, 16), (385, 104), (455, 102), (539, 70), (605, 16), (715, -60), (847, -16)] := by
  change add (mul [(1, -202)] (minor tbl 0x3214320)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x6416510, [(1, -40)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 40), (12, -10), (18, 154), (20, 30), (27, 62), (28, -318), (30, 134), (42, -396), (44, 88), (45, -22), (50, -316), (52, 120), (63, -584), (66, 118), (68, 40), (70, -174), (75, -230), (98, 478), (99, 102), (102, -40), (105, 208), (110, -10), (125, 158), (130, -92), (147, 934), (154, -302), (165, -156), (175, 404), (195, -42), (231, -172), (238, -40), (242, 28), (245, -150), (275, -174), (325, 46), (343, -412), (363, 16), (385, 104), (455, 102), (539, 70), (605, 16), (715, -60), (847, -16)] := by
  change add (mul [(1, -40)] (minor tbl 0x6416510)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x6316510, [(1, 20)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -20), (12, -10), (18, 154), (20, 50), (27, 62), (28, -258), (30, 134), (42, -396), (44, 88), (45, -22), (50, -316), (52, 120), (63, -584), (66, 118), (68, 40), (70, -214), (75, -230), (98, 478), (99, 102), (102, -40), (105, 208), (110, 10), (125, 158), (130, -92), (147, 934), (154, -302), (165, -156), (170, 20), (175, 404), (195, -42), (231, -172), (238, -40), (242, 28), (245, -150), (275, -174), (325, 46), (343, -412), (363, 16), (385, 104), (455, 102), (539, 70), (605, 16), (715, -60), (847, -16)] := by
  change add (mul [(1, 20)] (minor tbl 0x6316510)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x6216510, [(1, 40)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, -60), (12, 70), (18, 154), (20, -70), (27, 62), (28, -178), (30, 134), (42, -436), (44, 168), (45, -22), (50, -316), (52, 120), (63, -584), (66, 78), (70, -214), (75, -230), (98, 478), (99, 102), (102, 40), (105, 208), (110, 10), (125, 158), (130, -92), (147, 934), (154, -302), (165, -156), (170, 20), (175, 404), (195, -42), (231, -172), (238, -40), (242, 28), (245, -150), (275, -174), (325, 46), (343, -412), (363, 16), (385, 104), (455, 102), (539, 70), (605, 16), (715, -60), (847, -16)] := by
  change add (mul [(1, 40)] (minor tbl 0x6216510)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x6316410, [(1, 40)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -60), (12, 190), (18, 154), (20, 10), (27, 62), (28, -178), (30, 54), (42, -436), (44, 48), (45, -22), (50, -316), (52, 120), (63, -584), (66, 78), (70, -174), (75, -230), (98, 478), (99, 102), (102, 40), (105, 208), (110, 10), (125, 158), (130, -92), (147, 934), (154, -302), (165, -156), (170, 20), (175, 404), (195, -42), (231, -172), (238, -40), (242, 28), (245, -150), (275, -174), (325, 46), (343, -412), (363, 16), (385, 104), (455, 102), (539, 70), (605, 16), (715, -60), (847, -16)] := by
  change add (mul [(1, 40)] (minor tbl 0x6316410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x5316410, [(1, 70)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -60), (12, 260), (18, 154), (20, 80), (27, 62), (28, -178), (30, -16), (42, -366), (44, -22), (45, -22), (50, -316), (52, 120), (63, -584), (66, 148), (70, -174), (75, -230), (98, 478), (99, 102), (102, -100), (105, 208), (110, 10), (125, 158), (130, -22), (147, 934), (154, -372), (165, -226), (170, -50), (175, 404), (195, -42), (231, -172), (238, -40), (242, -42), (245, -150), (255, 70), (275, -174), (325, 46), (343, -412), (363, 16), (374, 140), (385, 174), (455, 102), (539, 70), (595, -70), (605, 16), (715, -60), (847, -16)] := by
  change add (mul [(1, 70)] (minor tbl 0x5316410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x4316410, [(1, -864)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -60), (12, 1124), (18, -710), (20, 80), (27, 62), (28, -178), (30, -16), (42, -1230), (44, -886), (45, -22), (50, -316), (52, 120), (63, -584), (66, 1012), (70, 690), (75, -230), (98, 478), (99, 102), (102, -100), (105, 1072), (110, 10), (125, 158), (130, -22), (147, 934), (154, 492), (165, -226), (170, -50), (175, 404), (195, -42), (231, -172), (238, -40), (242, -42), (245, -1014), (255, 70), (275, -174), (325, 46), (343, -412), (363, 16), (374, 140), (385, 174), (455, 102), (539, 70), (595, -70), (605, 16), (715, -60), (847, -16)] := by
  change add (mul [(1, -864)] (minor tbl 0x4316410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x6216410, [(1, 20)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -100), (12, 1244), (18, -730), (20, 80), (27, 62), (28, -138), (30, -16), (42, -1250), (44, -886), (45, -22), (50, -316), (52, 60), (63, -584), (66, 1012), (70, 690), (75, -230), (98, 478), (99, 102), (102, -100), (105, 1072), (110, 10), (125, 158), (130, -22), (147, 934), (154, 492), (165, -226), (170, -50), (175, 404), (195, -42), (231, -172), (238, -40), (242, -42), (245, -1014), (255, 70), (275, -174), (325, 46), (343, -412), (363, 16), (374, 140), (385, 174), (455, 102), (539, 70), (595, -70), (605, 16), (715, -60), (847, -16)] := by
  change add (mul [(1, 20)] (minor tbl 0x6216410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5216410, [(1, -104)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 4), (12, 932), (18, -626), (20, 80), (27, 62), (28, -242), (30, -16), (42, -1146), (44, -886), (45, -22), (50, -316), (52, 268), (63, -688), (66, 908), (68, -104), (70, 690), (75, -230), (78, -208), (98, 374), (99, 206), (102, 212), (105, 1072), (110, 10), (125, 158), (130, -22), (147, 1038), (154, 492), (165, -226), (170, -50), (175, 404), (182, 104), (195, -42), (231, -276), (238, 64), (242, -42), (245, -1014), (255, 70), (275, -174), (286, 104), (325, 46), (343, -412), (363, 16), (374, 140), (385, 174), (442, -208), (455, 102), (539, 70), (595, -70), (605, 16), (715, -60), (847, -16)] := by
  change add (mul [(1, -104)] (minor tbl 0x5216410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x4216410, [(1, 96)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 4), (12, 932), (18, -722), (20, 80), (27, 158), (28, -242), (30, -16), (42, -1050), (44, -886), (45, -22), (50, -316), (52, 364), (63, -880), (66, 908), (68, -104), (70, 690), (75, -230), (78, -304), (98, 374), (99, 206), (102, 212), (105, 1072), (110, 10), (125, 158), (130, -22), (147, 1134), (154, 492), (165, -226), (170, -50), (175, 404), (182, 8), (195, -42), (231, -276), (238, 64), (242, -42), (245, -1014), (255, 70), (275, -174), (286, 104), (325, 46), (343, -412), (363, 16), (374, 140), (385, 174), (442, -208), (455, 102), (539, 70), (595, -70), (605, 16), (715, -60), (847, -16)] := by
  change add (mul [(1, 96)] (minor tbl 0x4216410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x6315410, [(1, -70)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 74), (12, 792), (18, -722), (20, 10), (27, 158), (28, -382), (30, 54), (42, -1050), (44, -816), (45, -22), (50, -316), (52, 364), (63, -880), (66, 838), (68, -104), (70, 690), (75, -230), (78, -304), (98, 444), (99, 206), (102, 352), (105, 1072), (110, -60), (125, 158), (130, -22), (147, 1134), (154, 562), (165, -156), (170, 20), (175, 404), (182, 8), (195, -42), (231, -276), (238, 64), (242, 28), (245, -1084), (275, -174), (286, 104), (325, 46), (343, -412), (363, 16), (385, 174), (442, -208), (455, 102), (539, 70), (605, 16), (715, -60), (847, -16)] := by
  change add (mul [(1, -70)] (minor tbl 0x6315410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x4315410, [(1, 200)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, -126), (12, 992), (18, -722), (20, 10), (27, 158), (28, 218), (30, 54), (42, -650), (44, -616), (45, -22), (50, -316), (52, 364), (63, -880), (66, 838), (68, -104), (70, 490), (75, -230), (78, -704), (98, -156), (99, 406), (102, 352), (105, 872), (110, 140), (125, 158), (130, -222), (147, 934), (154, 162), (165, -356), (170, 20), (175, 404), (182, 8), (195, 158), (231, -276), (238, 64), (242, -172), (245, -484), (275, -174), (286, 504), (325, 46), (343, -212), (363, -184), (385, -26), (442, -208), (455, -98), (539, -130), (605, 16), (715, -60), (847, 184)] := by
  change add (mul [(1, 200)] (minor tbl 0x4315410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x6215410, [(1, 104)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, -230), (12, 1304), (18, -826), (20, -94), (27, 158), (28, 322), (30, 158), (42, -650), (44, -616), (45, -22), (50, -316), (52, 260), (63, -880), (66, 942), (70, 594), (75, -230), (78, -704), (98, -156), (99, 406), (102, 40), (105, 872), (110, 140), (125, 158), (130, -222), (147, 934), (154, 162), (165, -356), (170, 20), (175, 404), (182, -96), (195, 158), (231, -276), (238, -40), (242, -172), (245, -484), (275, -174), (286, 400), (325, 46), (343, -212), (363, -184), (385, -26), (455, -98), (539, -130), (605, 16), (715, -60), (847, 184)] := by
  change add (mul [(1, 104)] (minor tbl 0x6215410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x6316310, [(1, 20)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, -230), (12, 1304), (18, -826), (20, 26), (27, 158), (28, 322), (30, 158), (42, -650), (44, -616), (45, -22), (50, -356), (52, 260), (63, -880), (66, 942), (70, 594), (75, -230), (78, -704), (98, -156), (99, 406), (102, 40), (105, 872), (110, 140), (125, 158), (130, -222), (147, 934), (154, 162), (165, -356), (170, 20), (175, 404), (182, -96), (195, 158), (231, -276), (238, -40), (242, -172), (245, -484), (275, -174), (286, 400), (325, 46), (343, -212), (363, -184), (385, -26), (455, -98), (539, -130), (605, 16), (715, -60), (847, 184)] := by
  change add (mul [(1, 20)] (minor tbl 0x6316310)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x4316310, [(1, 806)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, -230), (12, 1304), (18, -826), (20, -1586), (27, 158), (28, 322), (30, 964), (42, -650), (44, -616), (45, -22), (50, -356), (52, 260), (63, -880), (66, 942), (70, 2206), (75, -230), (78, -704), (98, -156), (99, 406), (102, 40), (105, 872), (110, 946), (125, 158), (130, -222), (147, 934), (154, 162), (165, -356), (170, 20), (175, -402), (182, -96), (195, 158), (231, -276), (238, -40), (242, -172), (245, -484), (275, -174), (286, 400), (325, 46), (343, -212), (363, -184), (385, -26), (455, -98), (539, -130), (605, 16), (715, -60), (847, 184)] := by
  change add (mul [(1, 806)] (minor tbl 0x4316310)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x5216310, [(1, -270)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 40), (12, 494), (18, -826), (20, -1856), (27, 158), (28, 322), (30, 1234), (42, -380), (44, -616), (45, -22), (50, -356), (52, 260), (63, -880), (66, 672), (70, 2206), (75, -230), (78, -704), (98, 114), (99, 406), (102, 580), (105, 602), (110, 676), (125, 158), (130, -222), (147, 934), (154, 432), (165, -86), (170, 290), (175, -402), (182, -96), (195, 158), (231, -276), (238, -580), (242, -172), (245, -484), (275, -174), (286, 400), (325, 46), (343, -212), (363, -184), (385, -26), (455, -98), (539, -130), (605, 16), (715, -60), (847, 184)] := by
  change add (mul [(1, -270)] (minor tbl 0x5216310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x4216310, [(1, -528)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 40), (12, 494), (18, -298), (20, -1856), (27, 158), (28, -206), (30, 1762), (42, -380), (44, -88), (45, -550), (50, -356), (52, 260), (63, -880), (66, -384), (70, 1678), (75, -230), (78, -704), (98, 642), (99, 406), (102, 580), (105, 1130), (110, 676), (125, 158), (130, -222), (147, 934), (154, 432), (165, -86), (170, 290), (175, -402), (182, -96), (195, 158), (231, -276), (238, -580), (242, -172), (245, -484), (275, -174), (286, 400), (325, 46), (343, -212), (363, -184), (385, -26), (455, -98), (539, -130), (605, 16), (715, -60), (847, 184)] := by
  change add (mul [(1, -528)] (minor tbl 0x4216310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x3216310, [(1, 666)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 40), (12, 494), (18, -298), (20, -524), (27, 158), (28, -206), (30, -236), (42, -380), (44, -88), (45, -550), (50, -356), (52, 260), (63, -880), (66, -384), (70, 1012), (75, 436), (78, -704), (98, 642), (99, 406), (102, 580), (105, 1130), (110, 676), (125, 158), (130, -222), (147, 934), (154, 432), (165, -86), (170, 290), (175, -402), (182, -96), (195, 158), (231, -276), (238, -580), (242, -172), (245, -484), (275, -174), (286, 400), (325, 46), (343, -212), (363, -184), (385, -26), (455, -98), (539, -130), (605, 16), (715, -60), (847, 184)] := by
  change add (mul [(1, 666)] (minor tbl 0x3216310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x4315310, [(1, -200)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 40), (12, 94), (18, -298), (20, -324), (27, 158), (28, -206), (30, -236), (42, 20), (44, 312), (45, -550), (50, -356), (52, 260), (63, -880), (66, -384), (70, 212), (75, 436), (78, -704), (98, 642), (99, 406), (102, 580), (105, 1130), (110, 76), (125, 158), (130, 578), (147, 934), (154, 32), (165, -286), (170, 290), (175, -202), (182, -96), (195, 158), (231, -276), (238, -580), (242, -172), (245, -684), (275, 26), (286, 400), (325, -154), (343, -212), (363, -184), (385, 574), (455, -98), (539, -130), (605, -184), (715, -60), (847, 184)] := by
  change add (mul [(1, -200)] (minor tbl 0x4315310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x6215310, [(1, 290)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 40), (12, 384), (18, -298), (20, -34), (27, 158), (28, -496), (30, -526), (42, 310), (44, 312), (45, -550), (50, -66), (52, 260), (63, -880), (66, -94), (70, 212), (75, 436), (78, -704), (98, 352), (99, 406), (105, 1130), (110, 76), (125, 158), (130, 578), (147, 934), (154, -258), (165, -286), (175, -202), (182, -96), (195, 158), (231, -276), (242, -172), (245, -684), (275, 26), (286, 400), (325, -154), (343, -212), (363, -184), (385, 574), (455, -98), (539, -130), (605, -184), (715, -60), (847, 184)] := by
  change add (mul [(1, 290)] (minor tbl 0x6215310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x5215310, [(1, -184)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 224), (12, 200), (18, -298), (20, 334), (27, 158), (28, -1048), (30, -342), (42, 310), (44, 128), (45, -550), (50, -250), (52, 260), (63, -880), (66, -462), (70, -156), (75, 436), (78, -704), (98, 904), (99, 406), (105, 946), (110, -108), (125, 158), (130, 578), (147, 1118), (154, 294), (165, -102), (175, -18), (182, -96), (195, 158), (231, -644), (242, -172), (245, -684), (275, -158), (286, 400), (325, -154), (343, -396), (385, 390), (455, -98), (539, 238), (715, -60)] := by
  change add (mul [(1, -184)] (minor tbl 0x5215310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4215310, [(1, -298)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 224), (12, 200), (20, 334), (27, 158), (28, -1346), (30, -640), (42, 310), (44, 426), (45, -848), (50, -548), (52, 260), (63, -582), (66, -1058), (70, -454), (75, 734), (78, -108), (98, 1500), (99, 108), (105, 1244), (110, 488), (125, 158), (130, 876), (147, 522), (154, 294), (165, -400), (175, -316), (182, -692), (195, 158), (231, -48), (242, -470), (245, -684), (275, -158), (286, 400), (325, -154), (343, -98), (385, 688), (455, -98), (539, -60), (715, -60)] := by
  change add (mul [(1, -298)] (minor tbl 0x4215310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x3215310, [(1, 158)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 224), (12, -116), (20, 492), (27, 158), (28, -1030), (30, -1114), (42, 626), (44, 426), (45, -848), (50, 84), (52, 260), (63, -582), (66, -1058), (70, -770), (75, 892), (78, -108), (98, 1184), (99, 108), (105, 1086), (110, 172), (130, 876), (147, 522), (154, 294), (165, -242), (175, -316), (182, -692), (195, 158), (231, -48), (242, -470), (245, -526), (286, 400), (325, -154), (343, -98), (385, 530), (455, -98), (539, -60), (715, -60)] := by
  change add (mul [(1, 158)] (minor tbl 0x3215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4314310, [(1, -235)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 224), (12, -116), (18, 470), (20, 962), (27, 158), (28, -1030), (30, -1584), (42, 626), (44, 426), (45, -848), (50, 84), (52, 260), (63, -582), (66, -1998), (70, -1710), (75, 892), (78, -108), (98, 1184), (99, 108), (105, 616), (110, -298), (130, 876), (147, 522), (154, 294), (165, 228), (175, 154), (182, -692), (195, 158), (231, -48), (245, -56), (286, 400), (325, -154), (343, -98), (385, 60), (455, -98), (539, -60), (715, -60)] := by
  change add (mul [(1, -235)] (minor tbl 0x4314310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x6214310, [(1, -318)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 224), (12, 202), (18, 152), (20, 962), (27, 158), (28, -1348), (30, -1266), (42, 626), (44, 426), (45, -848), (50, 84), (52, 260), (63, -582), (66, -1998), (70, -1710), (75, 892), (78, -108), (98, 1502), (99, 108), (105, 616), (110, -298), (130, 558), (147, 522), (154, 294), (165, 228), (175, 154), (182, -692), (195, 158), (231, -48), (245, -56), (286, 400), (325, -154), (343, -98), (385, 60), (455, -98), (539, -60), (715, -60)] := by
  change add (mul [(1, -318)] (minor tbl 0x6214310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x5214310, [(1, 60)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 164), (12, 322), (18, 212), (20, 962), (27, 158), (28, -1168), (30, -1326), (42, 506), (44, 426), (45, -848), (50, 84), (52, 140), (63, -642), (66, -1938), (70, -1710), (75, 892), (78, -228), (98, 1322), (99, 168), (105, 676), (110, -238), (130, 558), (147, 642), (154, 234), (165, 168), (175, 154), (182, -452), (195, 158), (231, -168), (245, 4), (286, 400), (325, -154), (343, -158), (455, -158)] := by
  change add (mul [(1, 60)] (minor tbl 0x5214310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x4214310, [(1, 158)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 164), (12, 322), (18, 54), (20, 962), (28, -1010), (30, -1484), (42, 348), (44, 268), (45, -690), (50, 84), (52, 140), (63, -168), (66, -1464), (70, -1552), (75, 892), (78, 88), (98, 1006), (99, 168), (105, 676), (110, -238), (130, 716), (147, 168), (154, 392), (165, 168), (175, 154), (182, -452), (231, -168), (245, -154), (286, 84), (325, -154)] := by
  change add (mul [(1, 158)] (minor tbl 0x4214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x3214310, [(1, -154)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 164), (12, 322), (18, -254), (20, 654), (28, -1010), (30, -868), (42, 656), (44, 268), (45, -536), (50, 84), (52, 140), (63, -168), (66, -1156), (70, -1090), (75, 738), (78, 88), (98, 1006), (99, 168), (105, 368), (110, -84), (130, 100), (147, 168), (154, 84), (165, 168), (182, -452), (231, -168), (286, 84)] := by
  change add (mul [(1, -154)] (minor tbl 0x3214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4216210, [(1, 140)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 164), (12, 322), (18, -394), (20, 654), (28, -1010), (30, -868), (42, 796), (44, 268), (45, -536), (50, 84), (63, -168), (66, -1156), (70, -1090), (75, 738), (78, 368), (98, 1006), (99, 168), (105, 368), (110, -84), (130, 100), (147, 168), (154, 84), (165, 168), (182, -452), (231, -168), (286, 84)] := by
  change add (mul [(1, 140)] (minor tbl 0x4216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x3216210, [(1, -574)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 164), (12, -252), (18, 754), (20, 654), (28, -436), (30, -1442), (42, -352), (44, 268), (45, -536), (50, 84), (63, -168), (66, -1156), (70, -1090), (75, 738), (78, 368), (98, 1006), (99, 168), (105, 368), (110, -84), (130, 100), (147, 168), (154, 84), (165, 168), (182, -452), (231, -168), (286, 84)] := by
  change add (mul [(1, -574)] (minor tbl 0x3216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x4215210, [(1, -84)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 164), (12, -252), (18, 838), (20, 738), (28, -436), (30, -1694), (42, -520), (44, 268), (45, -536), (50, 84), (66, -1156), (70, -1174), (75, 738), (78, 536), (98, 1090), (105, 368), (110, -84), (130, 268), (154, 84), (165, 168), (182, -536)] := by
  change add (mul [(1, -84)] (minor tbl 0x4215210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x3215210, [(1, -84)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 80), (18, 1006), (20, 738), (28, -268), (30, -1946), (42, -940), (44, 268), (45, -536), (66, -1072), (70, -1006), (75, 738), (78, 536), (98, 1006), (105, 536), (130, 268), (182, -536)] := by
  change add (mul [(1, -84)] (minor tbl 0x3215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, -268)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 80), (18, 738), (20, 738), (30, -2214), (42, -1476), (70, -738), (75, 738), (98, 738)] := by
  change add (mul [(1, -268)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 369)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 80)] := by
  change add (mul [(1, 369)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x6140815623043288, scale := 80,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 80) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core10119Spokes000006

#print axioms Core10119Spokes000006.all_checked
#print axioms Core10119Spokes000006.no_realization

namespace Core10119Spokes666666

private abbrev tbl := table 7 7 0x6d709957a3073288

private theorem minor_0 : minor tbl 0x3213210 = [(18, -2), (20, -2), (30, 6), (42, 4), (70, 2), (75, -2), (98, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3216210 = [(12, 1), (18, -2), (28, -1), (30, 1), (42, 2)] := by decide +kernel
private theorem minor_2 : minor tbl 0x6214310 = [(12, -1), (18, 1), (28, 1), (30, -1), (98, -1), (130, 1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x3216310 = [(20, 2), (30, -3), (70, -1), (75, 1)] := by decide +kernel

private def tail_4 : List WeightedMinor := []
private theorem value_4 : sumTerms tbl tail_4 = [] := rfl
private def tail_3 : List WeightedMinor := (0x3216310, [(1, 2)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(20, 4), (30, -6), (70, -2), (75, 2)] := by
  change add (mul [(1, 2)] (minor tbl 0x3216310)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x6214310, [(1, -2)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(12, 2), (18, -2), (20, 4), (28, -2), (30, -4), (70, -2), (75, 2), (98, 2), (130, -2)] := by
  change add (mul [(1, -2)] (minor tbl 0x6214310)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3216210, [(1, -2)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(18, 2), (20, 4), (30, -6), (42, -4), (70, -2), (75, 2), (98, 2), (130, -2)] := by
  change add (mul [(1, -2)] (minor tbl 0x3216210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 1)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(20, 2), (130, -2)] := by
  change add (mul [(1, 1)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x6d709957a3073288, scale := 2,
    factors := [(0, 0), (2, 0), (0, 6)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 2) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core10119Spokes666666

#print axioms Core10119Spokes666666.all_checked
#print axioms Core10119Spokes666666.no_realization

namespace Core10119Spokes012346

private abbrev tbl := table 7 7 0x6958895663043288

private theorem minor_0 : minor tbl 0x3213210 = [(18, -2), (20, -2), (30, 6), (42, 4), (70, 2), (75, -2), (98, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(18, 1), (28, -1), (30, 1), (42, 2), (44, 1), (45, -2), (66, -4), (70, -1), (78, 2), (98, 1), (105, 2), (130, 1), (182, -2)] := by decide +kernel
private theorem minor_2 : minor tbl 0x3215210 = [(8, 1), (12, -3), (18, -2), (28, -2), (30, 3), (42, 5), (50, 1), (66, -1), (70, -2), (98, 1), (105, -2), (110, -1), (154, 1), (165, 2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x4215210 = [(18, -1), (20, -1), (30, 3), (42, 2), (63, -2), (70, 1), (78, -2), (98, -1), (99, 2), (130, -2), (147, 2), (182, 1), (231, -2), (286, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x5215210 = [(18, -2), (20, -2), (30, 4), (42, 2), (50, -2), (66, 2), (70, 2), (110, 2), (147, -2), (154, -2), (231, 4), (363, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x3216210 = [(8, -1), (12, 4), (18, -3), (28, 1), (42, -1), (45, 2), (50, 1), (70, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x4216210 = [(12, 1), (18, -3), (20, -1), (27, 2), (28, -1), (30, 3), (42, 3), (44, 1), (63, -2), (66, -4), (70, 1), (78, 3), (130, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x5216210 = [(12, 1), (18, -1), (20, -1), (30, 5), (42, -2), (44, -1), (50, -2), (63, 2), (66, 3), (68, 1), (70, 1), (99, -2), (102, -4), (110, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x6216210 = [(12, -2), (18, 4), (27, -2), (30, 6), (50, -2)] := by decide +kernel
private theorem minor_9 : minor tbl 0x3214310 = [(18, 2), (20, 2), (30, -4), (42, -2), (45, -1), (66, -2), (70, -3), (75, 1), (105, 2), (110, -1), (130, 4), (154, 2), (175, 1), (245, -1), (325, -1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4214310 = [(18, -1), (27, -1), (28, 1), (30, -1), (42, -1), (44, -1), (45, 1), (63, 3), (66, 3), (70, 1), (78, 2), (98, -2), (130, 1), (147, -3), (154, 1), (195, -1), (245, -1), (286, -2), (343, 1), (455, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x5214310 = [(8, -1), (12, 2), (18, 1), (28, 3), (30, -1), (42, -2), (52, -2), (63, -1), (66, 1), (78, -2), (98, -3), (99, 1), (105, 1), (110, 1), (147, 2), (154, -1), (165, -1), (182, 4), (231, -2), (245, 1), (343, -1), (385, -1), (455, -1), (539, 1), (715, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x6214310 = [(8, 1), (12, -3), (18, 1), (27, 1), (28, -2), (30, 1), (42, 4), (45, -1), (52, 2), (63, -2), (66, -2), (70, 1), (98, -1), (105, -1), (110, -1), (147, 1), (154, 2), (182, -2), (195, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4314310 = [(18, -2), (20, -2), (30, 2), (66, 4), (70, 4), (105, 2), (110, 2), (165, -2), (175, -2), (242, -2), (245, -2), (385, 2)] := by decide +kernel
private theorem minor_14 : minor tbl 0x3215310 = [(12, -2), (20, 1), (28, 2), (30, -3), (42, 2), (50, 4), (70, -2), (75, 1), (98, -2), (105, -1), (110, -2), (125, -1), (165, 1), (245, 1), (275, 1), (385, -1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x4215310 = [(18, -1), (28, 1), (30, 1), (44, -1), (45, 1), (50, 1), (63, -1), (66, 2), (70, 1), (75, -1), (78, -2), (98, -2), (99, 1), (105, -1), (110, -2), (130, -1), (147, 2), (165, 1), (175, 1), (182, 2), (231, -2), (242, 1), (343, -1), (385, -1), (539, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x5215310 = [(8, -1), (12, 1), (20, -2), (28, 3), (30, -1), (44, 1), (50, 1), (66, 2), (70, 2), (98, -3), (105, 1), (110, 1), (147, -1), (154, -3), (165, -1), (175, -1), (231, 2), (275, 1), (343, 1), (363, -1), (385, 1), (539, -2), (605, -1), (847, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x6215310 = [(8, 1), (12, -2), (18, 1), (20, 2), (28, -2), (30, 1), (42, 1), (44, -1), (45, -1), (63, 1), (66, 2), (70, -2), (75, 1), (98, 1), (99, -1), (102, -2), (110, 1), (147, -1), (154, -1), (165, -1), (170, -1), (231, 1), (238, 2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x4315310 = [(12, 2), (20, -1), (42, -2), (44, -2), (70, 4), (110, 3), (130, -4), (154, 2), (165, 1), (175, -1), (245, 1), (275, -1), (325, 1), (385, -3), (605, 1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x5315310 = [(8, -2), (28, 4), (98, -2), (110, 6), (275, -2), (385, 2), (605, -2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x3216310 = [(12, 2), (20, 1), (28, -2), (30, -6), (42, -2), (45, 1), (50, 4), (70, -1), (75, 2), (98, 2), (105, -1), (125, -1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x4216310 = [(18, -2), (27, 1), (30, 1), (42, 1), (45, 2), (50, 1), (63, -2), (66, 1), (70, 1), (75, -1), (98, -2), (105, -2), (110, -3), (147, 1), (154, 2), (175, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5216310 = [(12, 3), (18, 1), (20, -2), (30, -1), (42, -4), (50, 1), (63, 1), (66, 2), (70, 2), (99, -1), (102, -2), (105, 2), (110, 1), (147, -1), (154, -2), (165, -2), (170, -1), (175, -1), (231, 1), (238, 2), (275, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x6216310 = [(12, -3), (18, 4), (20, 2), (27, -1), (30, 2), (42, -1), (45, -2), (63, 1), (70, -2), (75, 1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x4316310 = [(12, -2), (20, -1), (30, 3), (42, 2), (44, 2), (45, 1), (70, 4), (75, -1), (105, -3), (110, -4), (154, -2), (165, 1), (175, -1), (245, 1), (275, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5316310 = [(8, 2), (20, -1), (28, -4), (30, 3), (70, 2), (75, -1), (98, 2), (105, 1), (110, 3), (165, -2), (170, -4), (245, -1), (275, -1), (385, 1), (425, 1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x6316310 = [(8, -2), (28, 4), (30, 6), (45, -2), (75, -2), (98, -2), (105, 2)] := by decide +kernel
private theorem minor_27 : minor tbl 0x6215410 = [(18, 1), (27, -1), (28, 1), (30, 1), (42, -3), (44, -2), (45, 1), (63, 2), (66, 5), (68, 1), (70, 2), (78, -1), (98, -1), (99, -2), (102, -3), (105, -1), (110, -2), (147, 1), (154, 1), (238, -1), (242, 1), (273, -1), (286, -2), (429, 1), (442, 2)] := by decide +kernel
private theorem minor_28 : minor tbl 0x4315410 = [(8, -1), (12, 1), (28, 3), (42, 2), (44, 1), (70, -1), (78, -2), (98, -3), (99, 1), (105, -1), (110, 1), (130, -1), (147, -1), (154, -2), (165, -1), (195, 1), (242, -1), (245, 3), (286, 2), (343, 1), (363, -1), (385, -1), (455, -1), (539, -1), (847, 1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x6315410 = [(12, 1), (18, 2), (28, 2), (42, -2), (44, -2), (45, -1), (66, 1), (70, -1), (98, -2), (99, -1), (102, -2), (105, 2), (110, 2), (147, 1), (154, 2), (165, -2), (170, -1), (231, -1), (242, -2), (245, 1), (255, 1), (363, 1), (374, 2), (385, -1), (595, -1), (605, 1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x4216410 = [(12, 1), (18, -2), (20, -1), (27, 3), (28, -1), (30, 2), (42, 1), (44, 1), (45, -1), (63, -4), (66, -3), (70, 2), (78, -1), (98, 1), (105, 2), (117, -1), (147, 1), (154, -1), (182, -2), (245, -1), (273, 1), (286, 2)] := by decide +kernel
private theorem minor_31 : minor tbl 0x5216410 = [(12, 1), (20, -1), (30, 1), (42, -3), (44, -1), (63, 3), (66, 2), (68, 1), (70, 2), (78, 2), (99, -3), (102, -3), (105, -1), (110, 1), (130, -2), (147, -1), (154, 1), (165, 1), (231, 1), (238, -1), (245, 1), (273, -1), (286, -2), (385, -1), (429, 1), (442, 2)] := by decide +kernel
private theorem minor_32 : minor tbl 0x4316410 = [(8, 1), (12, -2), (18, 2), (27, 1), (28, -3), (30, 1), (42, 2), (45, -1), (63, -2), (66, -3), (70, 1), (98, 3), (99, -1), (105, -2), (110, -1), (147, 2), (154, -2), (165, 1), (231, 1), (242, 2), (245, 1), (343, -1), (385, -1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x5316410 = [(8, 1), (12, -1), (18, 1), (28, -3), (30, 1), (42, 2), (44, -1), (45, -1), (52, 2), (63, 1), (98, 1), (99, -1), (102, -2), (110, 1), (147, -1), (154, 2), (165, -2), (170, -1), (182, -2), (195, 1), (242, -2), (255, 1), (343, 1), (363, 1), (374, 2), (385, 1), (539, -1), (595, -1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x6316410 = [(12, -1), (18, 3), (27, -1), (28, -2), (30, 2), (42, 2), (44, 2), (45, -3), (63, 1), (66, -4), (98, 2), (99, 1), (105, 1), (147, -1), (154, -2), (165, 1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x6416410 = [(12, -2), (18, 4), (27, -4), (42, 2), (63, 2), (66, 2), (98, -2), (99, 2), (154, 4), (231, -2), (242, -2)] := by decide +kernel
private theorem minor_36 : minor tbl 0x5216510 = [(12, 1), (18, 1), (20, -1), (30, -1), (42, -3), (44, -1), (63, 1), (68, 1), (70, 2), (99, -1), (102, -2), (105, -1), (147, 2), (154, 1), (165, 1), (170, 2), (231, -3), (238, -1), (242, 1), (245, -1), (363, 1), (374, -1), (385, 2), (605, -1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x3214320 = [(27, -1), (42, 1), (45, 2), (63, 3), (66, -1), (70, 1), (75, -1), (98, -1), (105, -2), (110, -1), (130, 2), (147, -3), (154, 1), (165, 2), (175, 1), (195, -1), (245, -2), (325, -1), (343, 1), (455, 1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x4214320 = [(63, 2), (78, 2), (99, -2), (117, 1), (130, 2), (147, -2), (182, -1), (195, -3), (231, 2), (273, -2), (286, -1), (455, -1), (637, 1), (845, 1)] := by decide +kernel
private theorem minor_39 : minor tbl 0x5214320 = [(18, -2), (27, -1), (30, 1), (42, 2), (45, 2), (50, 1), (52, -1), (63, 3), (70, -1), (75, -1), (78, -1), (105, -4), (147, -1), (175, -1), (182, 2), (195, 1), (245, 2), (325, 1), (343, -1), (455, -1)] := by decide +kernel
private theorem minor_40 : minor tbl 0x6214320 = [(18, 1), (27, -1), (45, 2), (50, 1), (52, 1), (66, -1), (75, -1), (98, -1), (105, -3), (110, -1), (147, 1), (154, 1), (165, 2), (175, -1), (182, -1), (195, -1), (245, 1), (325, 1)] := by decide +kernel
private theorem minor_41 : minor tbl 0x4314320 = [(27, 1), (42, -1), (45, -2), (63, -2), (66, 1), (70, -1), (75, 1), (99, -1), (105, 3), (110, 1), (130, 2), (147, 1), (154, 1), (165, -3), (175, -1), (195, 1), (231, 2), (242, -1), (245, 1), (325, -1), (385, 1), (455, -2), (539, -1), (715, 1)] := by decide +kernel
private theorem minor_42 : minor tbl 0x5314320 = [(18, -1), (28, 1), (30, -1), (42, 2), (44, -1), (45, -1), (50, 2), (63, 1), (75, 2), (98, -2), (110, 1), (125, -1), (130, -2), (147, -2), (154, 1), (165, -1), (175, -3), (195, 1), (245, 3), (275, 1), (325, 1), (343, 1), (385, -1), (455, -1)] := by decide +kernel
private theorem minor_43 : minor tbl 0x6314320 = [(18, 1), (28, -1), (30, -1), (42, -2), (44, 1), (45, -1), (50, 2), (63, -1), (70, 1), (75, 2), (98, 2), (110, -2), (125, -1), (147, 2), (154, -1), (175, -3), (245, 2), (275, 2), (343, -1), (385, -1)] := by decide +kernel
private theorem minor_44 : minor tbl 0x5414320 = [(18, -2), (27, -1), (30, 1), (42, 2), (45, 2), (50, 1), (52, 1), (63, 2), (75, -1), (99, 1), (105, -3), (110, -1), (130, -2), (147, -1), (165, -1), (175, -1), (182, -2), (195, 2), (245, 1), (273, -1), (286, 1), (385, 1), (455, 2), (539, -1), (637, 1), (845, -1)] := by decide +kernel
private theorem minor_45 : minor tbl 0x6414320 = [(18, 1), (27, -1), (42, -1), (45, 2), (50, 1), (52, -1), (63, -1), (70, 1), (75, -1), (78, -1), (99, 1), (105, -2), (110, -2), (147, 2), (154, -1), (165, 1), (175, -1), (182, 2), (231, -1), (242, 1), (273, 1), (385, 1), (455, 1), (637, -1), (715, -1)] := by decide +kernel
private theorem minor_46 : minor tbl 0x6514320 = [(12, 1), (18, 2), (20, -2), (28, -1), (30, -3), (42, -2), (44, 1), (50, 1), (52, 1), (63, -2), (70, 5), (105, 3), (110, -1), (147, 1), (154, -1), (165, 1), (175, -1), (182, -1), (195, -1), (245, -3), (275, -1), (325, 1), (343, 1), (385, 1)] := by decide +kernel
private theorem minor_47 : minor tbl 0x3215320 = [(12, -1), (18, -1), (20, -1), (28, 1), (30, 3), (42, 3), (45, 1), (50, 2), (63, -1), (75, -2), (98, -2), (99, 1), (125, -1), (147, 2), (165, -2), (175, 1), (231, -2), (245, 1), (275, 1), (343, -1), (385, -2), (539, 1)] := by decide +kernel
private theorem minor_48 : minor tbl 0x5215320 = [(12, -1), (18, -1), (20, -1), (28, 1), (30, 1), (42, 1), (45, 1), (50, 2), (63, -1), (66, 2), (75, -2), (98, -2), (99, 1), (125, 1), (147, 2), (165, -2), (175, -1), (231, -2), (245, -1), (275, -1), (343, 1), (385, 2), (539, -1)] := by decide +kernel
private theorem minor_49 : minor tbl 0x4315320 = [(12, 1), (18, 1), (20, 1), (30, -3), (42, -2), (44, -1), (45, -1), (63, 1), (66, -1), (75, 1), (99, -1), (130, 1), (147, -1), (154, 2), (165, 2), (195, 1), (275, -1), (363, 1), (539, 1), (605, 1), (715, -2), (847, -1)] := by decide +kernel
private theorem minor_50 : minor tbl 0x5315320 = [(8, -1), (12, -1), (20, 1), (28, 3), (30, -2), (50, 3), (66, 1), (70, -2), (75, 1), (98, -1), (105, -2), (110, 1), (125, -1), (147, 1), (154, -1), (165, 1), (175, 1), (231, -1), (245, 1), (275, -3), (343, -1), (385, 2), (539, 1)] := by decide +kernel
private theorem minor_51 : minor tbl 0x6315320 = [(8, 1), (12, 1), (28, -3), (30, -3), (50, 3), (66, -1), (70, 1), (75, 1), (98, 1), (105, -1), (110, 1), (125, -1), (147, -1), (154, 1), (165, 1), (170, -2), (175, 1), (231, 1), (245, -1), (255, 1), (275, -3), (343, 1), (385, 2), (425, 1), (539, -1), (595, -1)] := by decide +kernel

private def tail_52 : List WeightedMinor := []
private theorem value_52 : sumTerms tbl tail_52 = [] := rfl
private def tail_51 : List WeightedMinor := (0x6315320, [(1, 63176119632)]) :: tail_52
private theorem value_51 : sumTerms tbl tail_51 = [(8, 63176119632), (12, 63176119632), (28, -189528358896), (30, -189528358896), (50, 189528358896), (66, -63176119632), (70, 63176119632), (75, 63176119632), (98, 63176119632), (105, -63176119632), (110, 63176119632), (125, -63176119632), (147, -63176119632), (154, 63176119632), (165, 63176119632), (170, -126352239264), (175, 63176119632), (231, 63176119632), (245, -63176119632), (255, 63176119632), (275, -189528358896), (343, 63176119632), (385, 126352239264), (425, 63176119632), (539, -63176119632), (595, -63176119632)] := by
  change add (mul [(1, 63176119632)] (minor tbl 0x6315320)) (sumTerms tbl tail_52) = _
  rw [minor_51, value_52] <;> decide +kernel
private def tail_50 : List WeightedMinor := (0x5315320, [(1, -266142356497)]) :: tail_51
private theorem value_50 : sumTerms tbl tail_50 = [(8, 329318476129), (12, 329318476129), (20, -266142356497), (28, -987955428387), (30, 342756354098), (50, -608898710595), (66, -329318476129), (70, 595460832626), (75, -202966236865), (98, 329318476129), (105, 469108593362), (110, -202966236865), (125, 202966236865), (147, -329318476129), (154, 329318476129), (165, -202966236865), (170, -126352239264), (175, -202966236865), (231, 329318476129), (245, -329318476129), (255, 63176119632), (275, 608898710595), (343, 329318476129), (385, -405932473730), (425, 63176119632), (539, -329318476129), (595, -63176119632)] := by
  change add (mul [(1, -266142356497)] (minor tbl 0x5315320)) (sumTerms tbl tail_51) = _
  rw [minor_50, value_51] <;> decide +kernel
private def tail_49 : List WeightedMinor := (0x4315320, [(1, -22907733720)]) :: tail_50
private theorem value_49 : sumTerms tbl tail_49 = [(8, 329318476129), (12, 306410742409), (18, -22907733720), (20, -289050090217), (28, -987955428387), (30, 411479555258), (42, 45815467440), (44, 22907733720), (45, 22907733720), (50, -608898710595), (63, -22907733720), (66, -306410742409), (70, 595460832626), (75, -225873970585), (98, 329318476129), (99, 22907733720), (105, 469108593362), (110, -202966236865), (125, 202966236865), (130, -22907733720), (147, -306410742409), (154, 283503008689), (165, -248781704305), (170, -126352239264), (175, -202966236865), (195, -22907733720), (231, 329318476129), (245, -329318476129), (255, 63176119632), (275, 631806444315), (343, 329318476129), (363, -22907733720), (385, -405932473730), (425, 63176119632), (539, -352226209849), (595, -63176119632), (605, -22907733720), (715, 45815467440), (847, 22907733720)] := by
  change add (mul [(1, -22907733720)] (minor tbl 0x4315320)) (sumTerms tbl tail_50) = _
  rw [minor_49, value_50] <;> decide +kernel
private def tail_48 : List WeightedMinor := (0x5215320, [(1, -2869699500)]) :: tail_49
private theorem value_48 : sumTerms tbl tail_48 = [(8, 329318476129), (12, 309280441909), (18, -20038034220), (20, -286180390717), (28, -990825127887), (30, 408609855758), (42, 42945767940), (44, 22907733720), (45, 20038034220), (50, -614638109595), (63, -20038034220), (66, -312150141409), (70, 595460832626), (75, -220134571585), (98, 335057875129), (99, 20038034220), (105, 469108593362), (110, -202966236865), (125, 200096537365), (130, -22907733720), (147, -312150141409), (154, 283503008689), (165, -243042305305), (170, -126352239264), (175, -200096537365), (195, -22907733720), (231, 335057875129), (245, -326448776629), (255, 63176119632), (275, 634676143815), (343, 326448776629), (363, -22907733720), (385, -411671872730), (425, 63176119632), (539, -349356510349), (595, -63176119632), (605, -22907733720), (715, 45815467440), (847, 22907733720)] := by
  change add (mul [(1, -2869699500)] (minor tbl 0x5215320)) (sumTerms tbl tail_49) = _
  rw [minor_48, value_49] <;> decide +kernel
private def tail_47 : List WeightedMinor := (0x3215320, [(1, -213994475653)]) :: tail_48
private theorem value_47 : sumTerms tbl tail_47 = [(8, 329318476129), (12, 523274917562), (18, 193956441433), (20, -72185915064), (28, -1204819603540), (30, -233373571201), (42, -599037659019), (44, 22907733720), (45, -193956441433), (50, -1042627060901), (63, 193956441433), (66, -312150141409), (70, 595460832626), (75, 207854379721), (98, 763046826435), (99, -193956441433), (105, 469108593362), (110, -202966236865), (125, 414091013018), (130, -22907733720), (147, -740139092715), (154, 283503008689), (165, 184946646001), (170, -126352239264), (175, -414091013018), (195, -22907733720), (231, 763046826435), (245, -540443252282), (255, 63176119632), (275, 420681668162), (343, 540443252282), (363, -22907733720), (385, 16317078576), (425, 63176119632), (539, -563350986002), (595, -63176119632), (605, -22907733720), (715, 45815467440), (847, 22907733720)] := by
  change add (mul [(1, -213994475653)] (minor tbl 0x3215320)) (sumTerms tbl tail_48) = _
  rw [minor_47, value_48] <;> decide +kernel
private def tail_46 : List WeightedMinor := (0x6514320, [(1, -119520396000)]) :: tail_47
private theorem value_46 : sumTerms tbl tail_46 = [(8, 329318476129), (12, 403754521562), (18, -45084350567), (20, 166854876936), (28, -1085299207540), (30, 125187616799), (42, -359996867019), (44, -96612662280), (45, -193956441433), (50, -1162147456901), (52, -119520396000), (63, 432997233433), (66, -312150141409), (70, -2141147374), (75, 207854379721), (98, 763046826435), (99, -193956441433), (105, 110547405362), (110, -83445840865), (125, 414091013018), (130, -22907733720), (147, -859659488715), (154, 403023404689), (165, 65426250001), (170, -126352239264), (175, -294570617018), (182, 119520396000), (195, 96612662280), (231, 763046826435), (245, -181882064282), (255, 63176119632), (275, 540202064162), (325, -119520396000), (343, 420922856282), (363, -22907733720), (385, -103203317424), (425, 63176119632), (539, -563350986002), (595, -63176119632), (605, -22907733720), (715, 45815467440), (847, 22907733720)] := by
  change add (mul [(1, -119520396000)] (minor tbl 0x6514320)) (sumTerms tbl tail_47) = _
  rw [minor_46, value_47] <;> decide +kernel
private def tail_45 : List WeightedMinor := (0x6414320, [(1, 5753167776)]) :: tail_46
private theorem value_45 : sumTerms tbl tail_45 = [(8, 329318476129), (12, 403754521562), (18, -39331182791), (20, 166854876936), (27, -5753167776), (28, -1085299207540), (30, 125187616799), (42, -365750034795), (44, -96612662280), (45, -182450105881), (50, -1156394289125), (52, -125273563776), (63, 427244065657), (66, -312150141409), (70, 3612020402), (75, 202101211945), (78, -5753167776), (98, 763046826435), (99, -188203273657), (105, 99041069810), (110, -94952176417), (125, 414091013018), (130, -22907733720), (147, -848153153163), (154, 397270236913), (165, 71179417777), (170, -126352239264), (175, -300323784794), (182, 131026731552), (195, 96612662280), (231, 757293658659), (242, 5753167776), (245, -181882064282), (255, 63176119632), (273, 5753167776), (275, 540202064162), (325, -119520396000), (343, 420922856282), (363, -22907733720), (385, -97450149648), (425, 63176119632), (455, 5753167776), (539, -563350986002), (595, -63176119632), (605, -22907733720), (637, -5753167776), (715, 40062299664), (847, 22907733720)] := by
  change add (mul [(1, 5753167776)] (minor tbl 0x6414320)) (sumTerms tbl tail_46) = _
  rw [minor_45, value_46] <;> decide +kernel
private def tail_44 : List WeightedMinor := (0x5414320, [(1, 2876583888)]) :: tail_45
private theorem value_44 : sumTerms tbl tail_44 = [(8, 329318476129), (12, 403754521562), (18, -45084350567), (20, 166854876936), (27, -8629751664), (28, -1085299207540), (30, 128064200687), (42, -359996867019), (44, -96612662280), (45, -176696938105), (50, -1153517705237), (52, -122396979888), (63, 432997233433), (66, -312150141409), (70, 3612020402), (75, 199224628057), (78, -5753167776), (98, 763046826435), (99, -185326689769), (105, 90411318146), (110, -97828760305), (125, 414091013018), (130, -28660901496), (147, -851029737051), (154, 397270236913), (165, 68302833889), (170, -126352239264), (175, -303200368682), (182, 125273563776), (195, 102365830056), (231, 757293658659), (242, 5753167776), (245, -179005480394), (255, 63176119632), (273, 2876583888), (275, 540202064162), (286, 2876583888), (325, -119520396000), (343, 420922856282), (363, -22907733720), (385, -94573565760), (425, 63176119632), (455, 11506335552), (539, -566227569890), (595, -63176119632), (605, -22907733720), (637, -2876583888), (715, 40062299664), (845, -2876583888), (847, 22907733720)] := by
  change add (mul [(1, 2876583888)] (minor tbl 0x5414320)) (sumTerms tbl tail_45) = _
  rw [minor_44, value_45] <;> decide +kernel
private def tail_43 : List WeightedMinor := (0x6314320, [(1, 161514998625)]) :: tail_44
private theorem value_43 : sumTerms tbl tail_43 = [(8, 329318476129), (12, 403754521562), (18, 116430648058), (20, 166854876936), (27, -8629751664), (28, -1246814206165), (30, -33450797938), (42, -683026864269), (44, 64902336345), (45, -338211936730), (50, -830487707987), (52, -122396979888), (63, 271482234808), (66, -312150141409), (70, 165127019027), (75, 522254625307), (78, -5753167776), (98, 1086076823685), (99, -185326689769), (105, 90411318146), (110, -420858757555), (125, 252576014393), (130, -28660901496), (147, -527999739801), (154, 235755238288), (165, 68302833889), (170, -126352239264), (175, -787745364557), (182, 125273563776), (195, 102365830056), (231, 757293658659), (242, 5753167776), (245, 144024516856), (255, 63176119632), (273, 2876583888), (275, 863232061412), (286, 2876583888), (325, -119520396000), (343, 259407857657), (363, -22907733720), (385, -256088564385), (425, 63176119632), (455, 11506335552), (539, -566227569890), (595, -63176119632), (605, -22907733720), (637, -2876583888), (715, 40062299664), (845, -2876583888), (847, 22907733720)] := by
  change add (mul [(1, 161514998625)] (minor tbl 0x6314320)) (sumTerms tbl tail_44) = _
  rw [minor_43, value_44] <;> decide +kernel
private def tail_42 : List WeightedMinor := (0x5314320, [(1, -353763893822)]) :: tail_43
private theorem value_42 : sumTerms tbl tail_42 = [(8, 329318476129), (12, 403754521562), (18, 470194541880), (20, 166854876936), (27, -8629751664), (28, -1600578099987), (30, 320313095884), (42, -1390554651913), (44, 418666230167), (45, 15551957092), (50, -1538015495631), (52, -122396979888), (63, -82281659014), (66, -312150141409), (70, 165127019027), (75, -185273162337), (78, -5753167776), (98, 1793604611329), (99, -185326689769), (105, 90411318146), (110, -774622651377), (125, 606339908215), (130, 678866886148), (147, 179528047843), (154, -118008655534), (165, 422066727711), (170, -126352239264), (175, 273546316909), (182, 125273563776), (195, -251398063766), (231, 757293658659), (242, 5753167776), (245, -917267164610), (255, 63176119632), (273, 2876583888), (275, 509468167590), (286, 2876583888), (325, -473284289822), (343, -94356036165), (363, -22907733720), (385, 97675329437), (425, 63176119632), (455, 365270229374), (539, -566227569890), (595, -63176119632), (605, -22907733720), (637, -2876583888), (715, 40062299664), (845, -2876583888), (847, 22907733720)] := by
  change add (mul [(1, -353763893822)] (minor tbl 0x5314320)) (sumTerms tbl tail_43) = _
  rw [minor_42, value_43] <;> decide +kernel
private def tail_41 : List WeightedMinor := (0x4314320, [(1, -34004466222)]) :: tail_42
private theorem value_41 : sumTerms tbl tail_41 = [(8, 329318476129), (12, 403754521562), (18, 470194541880), (20, 166854876936), (27, -42634217886), (28, -1600578099987), (30, 320313095884), (42, -1356550185691), (44, 418666230167), (45, 83560889536), (50, -1538015495631), (52, -122396979888), (63, -14272726570), (66, -346154607631), (70, 199131485249), (75, -219277628559), (78, -5753167776), (98, 1793604611329), (99, -151322223547), (105, -11602080520), (110, -808627117599), (125, 606339908215), (130, 610857953704), (147, 145523581621), (154, -152013121756), (165, 524080126377), (170, -126352239264), (175, 307550783131), (182, 125273563776), (195, -285402529988), (231, 689284726215), (242, 39757633998), (245, -951271630832), (255, 63176119632), (273, 2876583888), (275, 509468167590), (286, 2876583888), (325, -439279823600), (343, -94356036165), (363, -22907733720), (385, 63670863215), (425, 63176119632), (455, 433279161818), (539, -532223103668), (595, -63176119632), (605, -22907733720), (637, -2876583888), (715, 6057833442), (845, -2876583888), (847, 22907733720)] := by
  change add (mul [(1, -34004466222)] (minor tbl 0x4314320)) (sumTerms tbl tail_42) = _
  rw [minor_41, value_42] <;> decide +kernel
private def tail_40 : List WeightedMinor := (0x6214320, [(1, 109361188656)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(8, 329318476129), (12, 403754521562), (18, 579555730536), (20, 166854876936), (27, -151995406542), (28, -1600578099987), (30, 320313095884), (42, -1356550185691), (44, 418666230167), (45, 302283266848), (50, -1428654306975), (52, -13035791232), (63, -14272726570), (66, -455515796287), (70, 199131485249), (75, -328638817215), (78, -5753167776), (98, 1684243422673), (99, -151322223547), (105, -339685646488), (110, -917988306255), (125, 606339908215), (130, 610857953704), (147, 254884770277), (154, -42651933100), (165, 742802503689), (170, -126352239264), (175, 198189594475), (182, 15912375120), (195, -394763718644), (231, 689284726215), (242, 39757633998), (245, -841910442176), (255, 63176119632), (273, 2876583888), (275, 509468167590), (286, 2876583888), (325, -329918634944), (343, -94356036165), (363, -22907733720), (385, 63670863215), (425, 63176119632), (455, 433279161818), (539, -532223103668), (595, -63176119632), (605, -22907733720), (637, -2876583888), (715, 6057833442), (845, -2876583888), (847, 22907733720)] := by
  change add (mul [(1, 109361188656)] (minor tbl 0x6214320)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x5214320, [(1, -67054006476)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(8, 329318476129), (12, 403754521562), (18, 713663743488), (20, 166854876936), (27, -84941400066), (28, -1600578099987), (30, 253259089408), (42, -1490658198643), (44, 418666230167), (45, 168175253896), (50, -1495708313451), (52, 54018215244), (63, -215434745998), (66, -455515796287), (70, 266185491725), (75, -261584810739), (78, 61300838700), (98, 1684243422673), (99, -151322223547), (105, -71469620584), (110, -917988306255), (125, 606339908215), (130, 610857953704), (147, 321938776753), (154, -42651933100), (165, 742802503689), (170, -126352239264), (175, 265243600951), (182, -118195637832), (195, -461817725120), (231, 689284726215), (242, 39757633998), (245, -976018455128), (255, 63176119632), (273, 2876583888), (275, 509468167590), (286, 2876583888), (325, -396972641420), (343, -27302029689), (363, -22907733720), (385, 63670863215), (425, 63176119632), (455, 500333168294), (539, -532223103668), (595, -63176119632), (605, -22907733720), (637, -2876583888), (715, 6057833442), (845, -2876583888), (847, 22907733720)] := by
  change add (mul [(1, -67054006476)] (minor tbl 0x5214320)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x4214320, [(1, 2876583888)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, 329318476129), (12, 403754521562), (18, 713663743488), (20, 166854876936), (27, -84941400066), (28, -1600578099987), (30, 253259089408), (42, -1490658198643), (44, 418666230167), (45, 168175253896), (50, -1495708313451), (52, 54018215244), (63, -209681578222), (66, -455515796287), (70, 266185491725), (75, -261584810739), (78, 67054006476), (98, 1684243422673), (99, -157075391323), (105, -71469620584), (110, -917988306255), (117, 2876583888), (125, 606339908215), (130, 616611121480), (147, 316185608977), (154, -42651933100), (165, 742802503689), (170, -126352239264), (175, 265243600951), (182, -121072221720), (195, -470447476784), (231, 695037893991), (242, 39757633998), (245, -976018455128), (255, 63176119632), (273, -2876583888), (275, 509468167590), (325, -396972641420), (343, -27302029689), (363, -22907733720), (385, 63670863215), (425, 63176119632), (455, 497456584406), (539, -532223103668), (595, -63176119632), (605, -22907733720), (715, 6057833442), (847, 22907733720)] := by
  change add (mul [(1, 2876583888)] (minor tbl 0x4214320)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x3214320, [(1, -192716887303)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, 329318476129), (12, 403754521562), (18, 713663743488), (20, 166854876936), (27, 107775487237), (28, -1600578099987), (30, 253259089408), (42, -1683375085946), (44, 418666230167), (45, -217258520710), (50, -1495708313451), (52, 54018215244), (63, -787832240131), (66, -262798908984), (70, 73468604422), (75, -68867923436), (78, 67054006476), (98, 1876960309976), (99, -157075391323), (105, 313964154022), (110, -725271418952), (117, 2876583888), (125, 606339908215), (130, 231177346874), (147, 894336270886), (154, -235368820403), (165, 357368729083), (170, -126352239264), (175, 72526713648), (182, -121072221720), (195, -277730589481), (231, 695037893991), (242, 39757633998), (245, -590584680522), (255, 63176119632), (273, -2876583888), (275, 509468167590), (325, -204255754117), (343, -220018916992), (363, -22907733720), (385, 63670863215), (425, 63176119632), (455, 304739697103), (539, -532223103668), (595, -63176119632), (605, -22907733720), (715, 6057833442), (847, 22907733720)] := by
  change add (mul [(1, -192716887303)] (minor tbl 0x3214320)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x5216510, [(1, -126352239264)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, 329318476129), (12, 277402282298), (18, 587311504224), (20, 293207116200), (27, 107775487237), (28, -1600578099987), (30, 379611328672), (42, -1304318368154), (44, 545018469431), (45, -217258520710), (50, -1495708313451), (52, 54018215244), (63, -914184479395), (66, -262798908984), (68, -126352239264), (70, -179235874106), (75, -68867923436), (78, 67054006476), (98, 1876960309976), (99, -30723152059), (102, 252704478528), (105, 440316393286), (110, -725271418952), (117, 2876583888), (125, 606339908215), (130, 231177346874), (147, 641631792358), (154, -361721059667), (165, 231016489819), (170, -379056717792), (175, 72526713648), (182, -121072221720), (195, -277730589481), (231, 1074094611783), (238, 126352239264), (242, -86594605266), (245, -464232441258), (255, 63176119632), (273, -2876583888), (275, 509468167590), (325, -204255754117), (343, -220018916992), (363, -149259972984), (374, 126352239264), (385, -189033615313), (425, 63176119632), (455, 304739697103), (539, -532223103668), (595, -63176119632), (605, 103444505544), (715, 6057833442), (847, 22907733720)] := by
  change add (mul [(1, -126352239264)] (minor tbl 0x5216510)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x6416410, [(1, 3766400784)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, 329318476129), (12, 269869480730), (18, 602377107360), (20, 293207116200), (27, 92709884101), (28, -1600578099987), (30, 379611328672), (42, -1296785566586), (44, 545018469431), (45, -217258520710), (50, -1495708313451), (52, 54018215244), (63, -906651677827), (66, -255266107416), (68, -126352239264), (70, -179235874106), (75, -68867923436), (78, 67054006476), (98, 1869427508408), (99, -23190350491), (102, 252704478528), (105, 440316393286), (110, -725271418952), (117, 2876583888), (125, 606339908215), (130, 231177346874), (147, 641631792358), (154, -346655456531), (165, 231016489819), (170, -379056717792), (175, 72526713648), (182, -121072221720), (195, -277730589481), (231, 1066561810215), (238, 126352239264), (242, -94127406834), (245, -464232441258), (255, 63176119632), (273, -2876583888), (275, 509468167590), (325, -204255754117), (343, -220018916992), (363, -149259972984), (374, 126352239264), (385, -189033615313), (425, 63176119632), (455, 304739697103), (539, -532223103668), (595, -63176119632), (605, 103444505544), (715, 6057833442), (847, 22907733720)] := by
  change add (mul [(1, 3766400784)] (minor tbl 0x6416410)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x6316410, [(1, -5739399000)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 329318476129), (12, 275608879730), (18, 585158910360), (20, 293207116200), (27, 98449283101), (28, -1589099301987), (30, 368132530672), (42, -1308264364586), (44, 533539671431), (45, -200040323710), (50, -1495708313451), (52, 54018215244), (63, -912391076827), (66, -232308511416), (68, -126352239264), (70, -179235874106), (75, -68867923436), (78, 67054006476), (98, 1857948710408), (99, -28929749491), (102, 252704478528), (105, 434576994286), (110, -725271418952), (117, 2876583888), (125, 606339908215), (130, 231177346874), (147, 647371191358), (154, -335176658531), (165, 225277090819), (170, -379056717792), (175, 72526713648), (182, -121072221720), (195, -277730589481), (231, 1066561810215), (238, 126352239264), (242, -94127406834), (245, -464232441258), (255, 63176119632), (273, -2876583888), (275, 509468167590), (325, -204255754117), (343, -220018916992), (363, -149259972984), (374, 126352239264), (385, -189033615313), (425, 63176119632), (455, 304739697103), (539, -532223103668), (595, -63176119632), (605, 103444505544), (715, 6057833442), (847, 22907733720)] := by
  change add (mul [(1, -5739399000)] (minor tbl 0x6316410)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x5316410, [(1, -59506915728)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 269811560401), (12, 335115795458), (18, 525651994632), (20, 293207116200), (27, 98449283101), (28, -1410578554803), (30, 308625614944), (42, -1427278196042), (44, 593046587159), (45, -140533407982), (50, -1495708313451), (52, -64995616212), (63, -971897992555), (66, -232308511416), (68, -126352239264), (70, -179235874106), (75, -68867923436), (78, 67054006476), (98, 1798441794680), (99, 30577166237), (102, 371718309984), (105, 434576994286), (110, -784778334680), (117, 2876583888), (125, 606339908215), (130, 231177346874), (147, 706878107086), (154, -454190489987), (165, 344290922275), (170, -319549802064), (175, 72526713648), (182, -2058390264), (195, -337237505209), (231, 1066561810215), (238, 126352239264), (242, 24886424622), (245, -464232441258), (255, 3669203904), (273, -2876583888), (275, 509468167590), (325, -204255754117), (343, -279525832720), (363, -208766888712), (374, 7338407808), (385, -248540531041), (425, 63176119632), (455, 304739697103), (539, -472716187940), (595, -3669203904), (605, 103444505544), (715, 6057833442), (847, 22907733720)] := by
  change add (mul [(1, -59506915728)] (minor tbl 0x5316410)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x4316410, [(1, -308614564977)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, -38803004576), (12, 952344925412), (18, -91577135322), (20, 293207116200), (27, -210165281876), (28, -484734859872), (30, 11049967), (42, -2044507325996), (44, 593046587159), (45, 168081156995), (50, -1495708313451), (52, -64995616212), (63, -354668862601), (66, 693535183515), (68, -126352239264), (70, -487850439083), (75, -68867923436), (78, 67054006476), (98, 872598099749), (99, 339191731214), (102, 371718309984), (105, 1051806124240), (110, -476163769703), (117, 2876583888), (125, 606339908215), (130, 231177346874), (147, 89648977132), (154, 163038639967), (165, 35676357298), (170, -319549802064), (175, 72526713648), (182, -2058390264), (195, -337237505209), (231, 757947245238), (238, 126352239264), (242, -592342705332), (245, -772847006235), (255, 3669203904), (273, -2876583888), (275, 509468167590), (325, -204255754117), (343, 29088732257), (363, -208766888712), (374, 7338407808), (385, 60074033936), (425, 63176119632), (455, 304739697103), (539, -472716187940), (595, -3669203904), (605, 103444505544), (715, 6057833442), (847, 22907733720)] := by
  change add (mul [(1, -308614564977)] (minor tbl 0x4316410)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x5216410, [(1, -674463161010)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -38803004576), (12, 277881764402), (18, -91577135322), (20, 967670277210), (27, -210165281876), (28, -484734859872), (30, -674452111043), (42, -21117842966), (44, 1267509748169), (45, 168081156995), (50, -1495708313451), (52, -64995616212), (63, -2378058345631), (66, -655391138505), (68, -800815400274), (70, -1836776761103), (75, -68867923436), (78, -1281872315544), (98, 872598099749), (99, 2362581214244), (102, 2395107793014), (105, 1726269285250), (110, -1150626930713), (117, 2876583888), (125, 606339908215), (130, 1580103668894), (147, 764112138142), (154, -511424521043), (165, -638786803712), (170, -319549802064), (175, 72526713648), (182, -2058390264), (195, -337237505209), (231, 83484084228), (238, 800815400274), (242, -592342705332), (245, -1447310167245), (255, 3669203904), (273, 671586577122), (275, 509468167590), (286, 1348926322020), (325, -204255754117), (343, 29088732257), (363, -208766888712), (374, 7338407808), (385, 734537194946), (425, 63176119632), (429, -674463161010), (442, -1348926322020), (455, 304739697103), (539, -472716187940), (595, -3669203904), (605, 103444505544), (715, 6057833442), (847, 22907733720)] := by
  change add (mul [(1, -674463161010)] (minor tbl 0x5216410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x4216410, [(1, 2876583888)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, -38803004576), (12, 280758348290), (18, -97330303098), (20, 964793693322), (27, -201535530212), (28, -487611443760), (30, -668698943267), (42, -18241259078), (44, 1270386332057), (45, 165204573107), (50, -1495708313451), (52, -64995616212), (63, -2389564681183), (66, -664020890169), (68, -800815400274), (70, -1831023593327), (75, -68867923436), (78, -1284748899432), (98, 875474683637), (99, 2362581214244), (102, 2395107793014), (105, 1732022453026), (110, -1150626930713), (125, 606339908215), (130, 1580103668894), (147, 766988722030), (154, -514301104931), (165, -638786803712), (170, -319549802064), (175, 72526713648), (182, -7811558040), (195, -337237505209), (231, 83484084228), (238, 800815400274), (242, -592342705332), (245, -1450186751133), (255, 3669203904), (273, 674463161010), (275, 509468167590), (286, 1354679489796), (325, -204255754117), (343, 29088732257), (363, -208766888712), (374, 7338407808), (385, 734537194946), (425, 63176119632), (429, -674463161010), (442, -1348926322020), (455, 304739697103), (539, -472716187940), (595, -3669203904), (605, 103444505544), (715, 6057833442), (847, 22907733720)] := by
  change add (mul [(1, 2876583888)] (minor tbl 0x4216410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x6315410, [(1, -3669203904)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -38803004576), (12, 277089144386), (18, -104668710906), (20, 964793693322), (27, -201535530212), (28, -494949851568), (30, -668698943267), (42, -10902851270), (44, 1277724739865), (45, 168873777011), (50, -1495708313451), (52, -64995616212), (63, -2389564681183), (66, -667690094073), (68, -800815400274), (70, -1827354389423), (75, -68867923436), (78, -1284748899432), (98, 882813091445), (99, 2366250418148), (102, 2402446200822), (105, 1724684045218), (110, -1157965338521), (125, 606339908215), (130, 1580103668894), (147, 763319518126), (154, -521639512739), (165, -631448395904), (170, -315880598160), (175, 72526713648), (182, -7811558040), (195, -337237505209), (231, 87153288132), (238, 800815400274), (242, -585004297524), (245, -1453855955037), (273, 674463161010), (275, 509468167590), (286, 1354679489796), (325, -204255754117), (343, 29088732257), (363, -212436092616), (385, 738206398850), (425, 63176119632), (429, -674463161010), (442, -1348926322020), (455, 304739697103), (539, -472716187940), (605, 99775301640), (715, 6057833442), (847, 22907733720)] := by
  change add (mul [(1, -3669203904)] (minor tbl 0x6315410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x4315410, [(1, 365758626254)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -404561630830), (12, 642847770640), (18, -104668710906), (20, 964793693322), (27, -201535530212), (28, 602326027194), (30, -668698943267), (42, 720614401238), (44, 1643483366119), (45, 168873777011), (50, -1495708313451), (52, -64995616212), (63, -2389564681183), (66, -667690094073), (68, -800815400274), (70, -2193113015677), (75, -68867923436), (78, -2016266151940), (98, -214462787317), (99, 2732009044402), (102, 2402446200822), (105, 1358925418964), (110, -792206712267), (125, 606339908215), (130, 1214345042640), (147, 397560891872), (154, -1253156765247), (165, -997207022158), (170, -315880598160), (175, 72526713648), (182, -7811558040), (195, 28521121045), (231, 87153288132), (238, 800815400274), (242, -950762923778), (245, -356580076275), (273, 674463161010), (275, 509468167590), (286, 2086196742304), (325, -204255754117), (343, 394847358511), (363, -578194718870), (385, 372447772596), (425, 63176119632), (429, -674463161010), (442, -1348926322020), (455, -61018929151), (539, -838474814194), (605, 99775301640), (715, 6057833442), (847, 388666359974)] := by
  change add (mul [(1, 365758626254)] (minor tbl 0x4315410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x6215410, [(1, 674463161010)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -404561630830), (12, 642847770640), (18, 569794450104), (20, 964793693322), (27, -875998691222), (28, 1276789188204), (30, 5764217743), (42, -1302775081792), (44, 294557044099), (45, 843336938021), (50, -1495708313451), (52, -64995616212), (63, -1040638359163), (66, 2704625710977), (68, -126352239264), (70, -844186693657), (75, -68867923436), (78, -2690729312950), (98, -888925948327), (99, 1383082722382), (102, 379056717792), (105, 684462257954), (110, -2141133034287), (125, 606339908215), (130, 1214345042640), (147, 1072024052882), (154, -578693604237), (165, -997207022158), (170, -315880598160), (175, 72526713648), (182, -7811558040), (195, 28521121045), (231, 87153288132), (238, 126352239264), (242, -276299762768), (245, -356580076275), (275, 509468167590), (286, 737270420284), (325, -204255754117), (343, 394847358511), (363, -578194718870), (385, 372447772596), (425, 63176119632), (455, -61018929151), (539, -838474814194), (605, 99775301640), (715, 6057833442), (847, 388666359974)] := by
  change add (mul [(1, 674463161010)] (minor tbl 0x6215410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x6316310, [(1, 2029678392)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -408620987614), (12, 642847770640), (18, 569794450104), (20, 964793693322), (27, -875998691222), (28, 1284907901772), (30, 17942288095), (42, -1302775081792), (44, 294557044099), (45, 839277581237), (50, -1495708313451), (52, -64995616212), (63, -1040638359163), (66, 2704625710977), (68, -126352239264), (70, -844186693657), (75, -72927280220), (78, -2690729312950), (98, -892985305111), (99, 1383082722382), (102, 379056717792), (105, 688521614738), (110, -2141133034287), (125, 606339908215), (130, 1214345042640), (147, 1072024052882), (154, -578693604237), (165, -997207022158), (170, -315880598160), (175, 72526713648), (182, -7811558040), (195, 28521121045), (231, 87153288132), (238, 126352239264), (242, -276299762768), (245, -356580076275), (275, 509468167590), (286, 737270420284), (325, -204255754117), (343, 394847358511), (363, -578194718870), (385, 372447772596), (425, 63176119632), (455, -61018929151), (539, -838474814194), (605, 99775301640), (715, 6057833442), (847, 388666359974)] := by
  change add (mul [(1, 2029678392)] (minor tbl 0x6316310)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5316310, [(1, -63176119632)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, -534973226878), (12, 642847770640), (18, 569794450104), (20, 1027969812954), (27, -875998691222), (28, 1537612380300), (30, -171586070801), (42, -1302775081792), (44, 294557044099), (45, 839277581237), (50, -1495708313451), (52, -64995616212), (63, -1040638359163), (66, 2704625710977), (68, -126352239264), (70, -970538932921), (75, -9751160588), (78, -2690729312950), (98, -1019337544375), (99, 1383082722382), (102, 379056717792), (105, 625345495106), (110, -2330661393183), (125, 606339908215), (130, 1214345042640), (147, 1072024052882), (154, -578693604237), (165, -870854782894), (170, -63176119632), (175, 72526713648), (182, -7811558040), (195, 28521121045), (231, 87153288132), (238, 126352239264), (242, -276299762768), (245, -293403956643), (275, 572644287222), (286, 737270420284), (325, -204255754117), (343, 394847358511), (363, -578194718870), (385, 309271652964), (455, -61018929151), (539, -838474814194), (605, 99775301640), (715, 6057833442), (847, 388666359974)] := by
  change add (mul [(1, -63176119632)] (minor tbl 0x5316310)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x4316310, [(1, -235218196929)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, -534973226878), (12, 1113284164498), (18, 569794450104), (20, 1263188009883), (27, -875998691222), (28, 1537612380300), (30, -877240661588), (42, -1773211475650), (44, -175879349759), (45, 604059384308), (50, -1495708313451), (52, -64995616212), (63, -1040638359163), (66, 2704625710977), (68, -126352239264), (70, -1911411720637), (75, 225467036341), (78, -2690729312950), (98, -1019337544375), (99, 1383082722382), (102, 379056717792), (105, 1331000085893), (110, -1389788605467), (125, 606339908215), (130, 1214345042640), (147, 1072024052882), (154, -108257210379), (165, -1106072979823), (170, -63176119632), (175, 307744910577), (182, -7811558040), (195, 28521121045), (231, 87153288132), (238, 126352239264), (242, -276299762768), (245, -528622153572), (275, 337426090293), (286, 737270420284), (325, -204255754117), (343, 394847358511), (363, -578194718870), (385, 309271652964), (455, -61018929151), (539, -838474814194), (605, 99775301640), (715, 6057833442), (847, 388666359974)] := by
  change add (mul [(1, -235218196929)] (minor tbl 0x4316310)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x6216310, [(1, 11317724232)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, -534973226878), (12, 1079330991802), (18, 615065347032), (20, 1285823458347), (27, -887316415454), (28, 1537612380300), (30, -854605213124), (42, -1784529199882), (44, -175879349759), (45, 581423935844), (50, -1495708313451), (52, -64995616212), (63, -1029320634931), (66, 2704625710977), (68, -126352239264), (70, -1934047169101), (75, 236784760573), (78, -2690729312950), (98, -1019337544375), (99, 1383082722382), (102, 379056717792), (105, 1331000085893), (110, -1389788605467), (125, 606339908215), (130, 1214345042640), (147, 1072024052882), (154, -108257210379), (165, -1106072979823), (170, -63176119632), (175, 307744910577), (182, -7811558040), (195, 28521121045), (231, 87153288132), (238, 126352239264), (242, -276299762768), (245, -528622153572), (275, 337426090293), (286, 737270420284), (325, -204255754117), (343, 394847358511), (363, -578194718870), (385, 309271652964), (455, -61018929151), (539, -838474814194), (605, 99775301640), (715, 6057833442), (847, 388666359974)] := by
  change add (mul [(1, 11317724232)] (minor tbl 0x6216310)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5216310, [(1, 325915969521)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, -534973226878), (12, 2057078900365), (18, 940981316553), (20, 633991519305), (27, -887316415454), (28, 1537612380300), (30, -1180521182645), (42, -3088193077966), (44, -175879349759), (45, 581423935844), (50, -1169792343930), (52, -64995616212), (63, -703404665410), (66, 3356457650019), (68, -126352239264), (70, -1282215230059), (75, 236784760573), (78, -2690729312950), (98, -1019337544375), (99, 1057166752861), (102, -272775221250), (105, 1982832024935), (110, -1063872635946), (125, 606339908215), (130, 1214345042640), (147, 746108083361), (154, -760089149421), (165, -1757904918865), (170, -389092089153), (175, -18171058944), (182, -7811558040), (195, 28521121045), (231, 413069257653), (238, 778184178306), (242, -276299762768), (245, -528622153572), (275, 663342059814), (286, 737270420284), (325, -204255754117), (343, 394847358511), (363, -578194718870), (385, 309271652964), (455, -61018929151), (539, -838474814194), (605, 99775301640), (715, 6057833442), (847, 388666359974)] := by
  change add (mul [(1, 325915969521)] (minor tbl 0x5216310)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x4216310, [(1, -442539309681)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, -534973226878), (12, 2057078900365), (18, 1826059935915), (20, 633991519305), (27, -1329855725135), (28, 1537612380300), (30, -1623060492326), (42, -3530732387647), (44, -175879349759), (45, -303654683518), (50, -1612331653611), (52, -64995616212), (63, 181673953952), (66, 2913918340338), (68, -126352239264), (70, -1724754539740), (75, 679324070254), (78, -2690729312950), (98, -134258925013), (99, 1057166752861), (102, -272775221250), (105, 2867910644297), (110, 263745293097), (125, 606339908215), (130, 1214345042640), (147, 303568773680), (154, -1645167768783), (165, -1757904918865), (170, -389092089153), (175, -460710368625), (182, -7811558040), (195, 28521121045), (231, 413069257653), (238, 778184178306), (242, -276299762768), (245, -528622153572), (275, 663342059814), (286, 737270420284), (325, -204255754117), (343, 394847358511), (363, -578194718870), (385, 309271652964), (455, -61018929151), (539, -838474814194), (605, 99775301640), (715, 6057833442), (847, 388666359974)] := by
  change add (mul [(1, -442539309681)] (minor tbl 0x4216310)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x3216310, [(1, 430054414689)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, -534973226878), (12, 2917187729743), (18, 1826059935915), (20, 1064045933994), (27, -1329855725135), (28, 677503550922), (30, -4203386980460), (42, -4390841217025), (44, -175879349759), (45, 126399731171), (50, 107886005145), (52, -64995616212), (63, 181673953952), (66, 2913918340338), (68, -126352239264), (70, -2154808954429), (75, 1539432899632), (78, -2690729312950), (98, 725849904365), (99, 1057166752861), (102, -272775221250), (105, 2437856229608), (110, 263745293097), (125, 176285493526), (130, 1214345042640), (147, 303568773680), (154, -1645167768783), (165, -1757904918865), (170, -389092089153), (175, -460710368625), (182, -7811558040), (195, 28521121045), (231, 413069257653), (238, 778184178306), (242, -276299762768), (245, -528622153572), (275, 663342059814), (286, 737270420284), (325, -204255754117), (343, 394847358511), (363, -578194718870), (385, 309271652964), (455, -61018929151), (539, -838474814194), (605, 99775301640), (715, 6057833442), (847, 388666359974)] := by
  change add (mul [(1, 430054414689)] (minor tbl 0x3216310)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x5315310, [(1, 234850713745)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, -1004674654368), (12, 2917187729743), (18, 1826059935915), (20, 1064045933994), (27, -1329855725135), (28, 1616906405902), (30, -4203386980460), (42, -4390841217025), (44, -175879349759), (45, 126399731171), (50, 107886005145), (52, -64995616212), (63, 181673953952), (66, 2913918340338), (68, -126352239264), (70, -2154808954429), (75, 1539432899632), (78, -2690729312950), (98, 256148476875), (99, 1057166752861), (102, -272775221250), (105, 2437856229608), (110, 1672849575567), (125, 176285493526), (130, 1214345042640), (147, 303568773680), (154, -1645167768783), (165, -1757904918865), (170, -389092089153), (175, -460710368625), (182, -7811558040), (195, 28521121045), (231, 413069257653), (238, 778184178306), (242, -276299762768), (245, -528622153572), (275, 193640632324), (286, 737270420284), (325, -204255754117), (343, 394847358511), (363, -578194718870), (385, 778973080454), (455, -61018929151), (539, -838474814194), (605, -369926125850), (715, 6057833442), (847, 388666359974)] := by
  change add (mul [(1, 234850713745)] (minor tbl 0x5315310)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x4315310, [(1, -18740234124)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, -1004674654368), (12, 2879707261495), (18, 1826059935915), (20, 1082786168118), (27, -1329855725135), (28, 1616906405902), (30, -4203386980460), (42, -4353360748777), (44, -138398881511), (45, 126399731171), (50, 107886005145), (52, -64995616212), (63, 181673953952), (66, 2913918340338), (68, -126352239264), (70, -2229769890925), (75, 1539432899632), (78, -2690729312950), (98, 256148476875), (99, 1057166752861), (102, -272775221250), (105, 2437856229608), (110, 1616628873195), (125, 176285493526), (130, 1289305979136), (147, 303568773680), (154, -1682648237031), (165, -1776645152989), (170, -389092089153), (175, -441970134501), (182, -7811558040), (195, 28521121045), (231, 413069257653), (238, 778184178306), (242, -276299762768), (245, -547362387696), (275, 212380866448), (286, 737270420284), (325, -222995988241), (343, 394847358511), (363, -578194718870), (385, 835193782826), (455, -61018929151), (539, -838474814194), (605, -388666359974), (715, 6057833442), (847, 388666359974)] := by
  change add (mul [(1, -18740234124)] (minor tbl 0x4315310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x6215310, [(1, -389092089153)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, -1393766743521), (12, 3657891439801), (18, 1436967846762), (20, 304601989812), (27, -1329855725135), (28, 2395090584208), (30, -4592479069613), (42, -4742452837930), (44, 250693207642), (45, 515491820324), (50, 107886005145), (52, -64995616212), (63, -207418135201), (66, 2135734162032), (68, -126352239264), (70, -1451585712619), (75, 1150340810479), (78, -2690729312950), (98, -132943612278), (99, 1446258842014), (102, 505408957056), (105, 2437856229608), (110, 1227536784042), (125, 176285493526), (130, 1289305979136), (147, 692660862833), (154, -1293556147878), (165, -1387553063836), (175, -441970134501), (182, -7811558040), (195, 28521121045), (231, 23977168500), (242, -276299762768), (245, -547362387696), (275, 212380866448), (286, 737270420284), (325, -222995988241), (343, 394847358511), (363, -578194718870), (385, 835193782826), (455, -61018929151), (539, -838474814194), (605, -388666359974), (715, 6057833442), (847, 388666359974)] := by
  change add (mul [(1, -389092089153)] (minor tbl 0x6215310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x5215310, [(1, -388666359974)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, -1005100383547), (12, 3269225079827), (18, 1436967846762), (20, 1081934709760), (27, -1329855725135), (28, 1229091504286), (30, -4203812709639), (42, -4742452837930), (44, -137973152332), (45, 515491820324), (50, -280780354829), (52, -64995616212), (63, -207418135201), (66, 1358401442084), (68, -126352239264), (70, -2228918432567), (75, 1150340810479), (78, -2690729312950), (98, 1033055467644), (99, 1446258842014), (102, 505408957056), (105, 2049189869634), (110, 838870424068), (125, 176285493526), (130, 1289305979136), (147, 1081327222807), (154, -127557067956), (165, -998886703862), (175, -53303774527), (182, -7811558040), (195, 28521121045), (231, -753355551448), (242, -276299762768), (245, -547362387696), (275, -176285493526), (286, 737270420284), (325, -222995988241), (343, 6180998537), (363, -189528358896), (385, 446527422852), (455, -61018929151), (539, -61142094246), (715, 6057833442)] := by
  change add (mul [(1, -388666359974)] (minor tbl 0x5215310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x4215310, [(1, 67199927688)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, -1005100383547), (12, 3269225079827), (18, 1369767919074), (20, 1081934709760), (27, -1329855725135), (28, 1296291431974), (30, -4136612781951), (42, -4742452837930), (44, -205173080020), (45, 582691748012), (50, -213580427141), (52, -64995616212), (63, -274618062889), (66, 1492801297460), (68, -126352239264), (70, -2161718504879), (75, 1083140882791), (78, -2825129168326), (98, 898655612268), (99, 1513458769702), (102, 505408957056), (105, 1981989941946), (110, 704470568692), (125, 176285493526), (130, 1222106051448), (147, 1215727078183), (154, -127557067956), (165, -931686776174), (175, 13896153161), (182, 126588297336), (195, 28521121045), (231, -887755406824), (242, -209099835080), (245, -547362387696), (275, -176285493526), (286, 737270420284), (325, -222995988241), (343, -61018929151), (363, -189528358896), (385, 379327495164), (455, -61018929151), (539, 6057833442), (715, 6057833442)] := by
  change add (mul [(1, 67199927688)] (minor tbl 0x4215310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x3215310, [(1, 176285493526)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -1005100383547), (12, 2916654092775), (18, 1369767919074), (20, 1258220203286), (27, -1329855725135), (28, 1648862419026), (30, -4665469262529), (42, -4389881850878), (44, -205173080020), (45, 582691748012), (50, 491561546963), (52, -64995616212), (63, -274618062889), (66, 1492801297460), (68, -126352239264), (70, -2514289491931), (75, 1259426376317), (78, -2825129168326), (98, 546084625216), (99, 1513458769702), (102, 505408957056), (105, 1805704448420), (110, 351899581640), (130, 1222106051448), (147, 1215727078183), (154, -127557067956), (165, -755401282648), (175, 13896153161), (182, 126588297336), (195, 28521121045), (231, -887755406824), (242, -209099835080), (245, -371076894170), (286, 737270420284), (325, -222995988241), (343, -61018929151), (363, -189528358896), (385, 203042001638), (455, -61018929151), (539, 6057833442), (715, 6057833442)] := by
  change add (mul [(1, 176285493526)] (minor tbl 0x3215310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4314310, [(1, -104549917540)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, -1005100383547), (12, 2916654092775), (18, 1578867754154), (20, 1467320038366), (27, -1329855725135), (28, 1648862419026), (30, -4874569097609), (42, -4389881850878), (44, -205173080020), (45, 582691748012), (50, 491561546963), (52, -64995616212), (63, -274618062889), (66, 1074601627300), (68, -126352239264), (70, -2932489162091), (75, 1259426376317), (78, -2825129168326), (98, 546084625216), (99, 1513458769702), (102, 505408957056), (105, 1596604613340), (110, 142799746560), (130, 1222106051448), (147, 1215727078183), (154, -127557067956), (165, -546301447568), (175, 222995988241), (182, 126588297336), (195, 28521121045), (231, -887755406824), (245, -161977059090), (286, 737270420284), (325, -222995988241), (343, -61018929151), (363, -189528358896), (385, -6057833442), (455, -61018929151), (539, 6057833442), (715, 6057833442)] := by
  change add (mul [(1, -104549917540)] (minor tbl 0x4314310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x6214310, [(1, 26439974664)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, -978660408883), (12, 2837334168783), (18, 1605307728818), (20, 1467320038366), (27, -1303415750471), (28, 1595982469698), (30, -4848129122945), (42, -4284121952222), (44, -205173080020), (45, 556251773348), (50, 491561546963), (52, -12115666884), (63, -327498012217), (66, 1021721677972), (68, -126352239264), (70, -2906049187427), (75, 1259426376317), (78, -2825129168326), (98, 519644650552), (99, 1513458769702), (102, 505408957056), (105, 1570164638676), (110, 116359771896), (130, 1222106051448), (147, 1242167052847), (154, -74677118628), (165, -546301447568), (175, 222995988241), (182, 73708348008), (195, 54961095709), (231, -887755406824), (245, -161977059090), (286, 737270420284), (325, -222995988241), (343, -61018929151), (363, -189528358896), (385, -6057833442), (455, -61018929151), (539, 6057833442), (715, 6057833442)] := by
  change add (mul [(1, 26439974664)] (minor tbl 0x6214310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x5214310, [(1, -6057833442)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, -972602575441), (12, 2825218501899), (18, 1599249895376), (20, 1467320038366), (27, -1303415750471), (28, 1577808969372), (30, -4842071289503), (42, -4272006285338), (44, -205173080020), (45, 556251773348), (50, 491561546963), (63, -321440178775), (66, 1015663844530), (68, -126352239264), (70, -2906049187427), (75, 1259426376317), (78, -2813013501442), (98, 537818150878), (99, 1507400936260), (102, 505408957056), (105, 1564106805234), (110, 110301938454), (130, 1222106051448), (147, 1230051385963), (154, -68619285186), (165, -540243614126), (175, 222995988241), (182, 49477014240), (195, 54961095709), (231, -875639739940), (245, -168034892532), (286, 737270420284), (325, -222995988241), (343, -54961095709), (363, -189528358896), (455, -54961095709)] := by
  change add (mul [(1, -6057833442)] (minor tbl 0x5214310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4214310, [(1, 54961095709)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, -972602575441), (12, 2825218501899), (18, 1544288799667), (20, 1467320038366), (27, -1358376846180), (28, 1632770065081), (30, -4897032385212), (42, -4326967381047), (44, -260134175729), (45, 611212869057), (50, 491561546963), (63, -156556891648), (66, 1180547131657), (68, -126352239264), (70, -2851088091718), (75, 1259426376317), (78, -2703091310024), (98, 427895959460), (99, 1507400936260), (102, 505408957056), (105, 1564106805234), (110, 110301938454), (130, 1277067147157), (147, 1065168098836), (154, -13658189477), (165, -540243614126), (175, 222995988241), (182, 49477014240), (231, -875639739940), (245, -222995988241), (286, 627348228866), (325, -222995988241), (363, -189528358896)] := by
  change add (mul [(1, 54961095709)] (minor tbl 0x4214310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x3214310, [(1, -222995988241)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, -972602575441), (12, 2825218501899), (18, 1098296823185), (20, 1021328061884), (27, -1358376846180), (28, 1632770065081), (30, -4005048432248), (42, -3880975404565), (44, -260134175729), (45, 834208857298), (50, 491561546963), (63, -156556891648), (66, 1626539108139), (68, -126352239264), (70, -2182100126995), (75, 1036430388076), (78, -2703091310024), (98, 427895959460), (99, 1507400936260), (102, 505408957056), (105, 1118114828752), (110, 333297926695), (130, 385083194193), (147, 1065168098836), (154, -459650165959), (165, -540243614126), (182, 49477014240), (231, -875639739940), (286, 627348228866), (363, -189528358896)] := by
  change add (mul [(1, -222995988241)] (minor tbl 0x3214310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x6216210, [(1, -3766400784)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, -972602575441), (12, 2832751303467), (18, 1083231220049), (20, 1021328061884), (27, -1350844044612), (28, 1632770065081), (30, -4027646836952), (42, -3880975404565), (44, -260134175729), (45, 834208857298), (50, 499094348531), (63, -156556891648), (66, 1626539108139), (68, -126352239264), (70, -2182100126995), (75, 1036430388076), (78, -2703091310024), (98, 427895959460), (99, 1507400936260), (102, 505408957056), (105, 1118114828752), (110, 333297926695), (130, 385083194193), (147, 1065168098836), (154, -459650165959), (165, -540243614126), (182, 49477014240), (231, -875639739940), (286, 627348228866), (363, -189528358896)] := by
  change add (mul [(1, -3766400784)] (minor tbl 0x6216210)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x5216210, [(1, 126352239264)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, -972602575441), (12, 2959103542731), (18, 956878980785), (20, 894975822620), (27, -1350844044612), (28, 1632770065081), (30, -3395885640632), (42, -4133679883093), (44, -386486414993), (45, 834208857298), (50, 246389870003), (63, 96147586880), (66, 2005595825931), (70, -2055747887731), (75, 1036430388076), (78, -2703091310024), (98, 427895959460), (99, 1254696457732), (105, 1118114828752), (110, 459650165959), (130, 385083194193), (147, 1065168098836), (154, -459650165959), (165, -540243614126), (182, 49477014240), (231, -875639739940), (286, 627348228866), (363, -189528358896)] := by
  change add (mul [(1, 126352239264)] (minor tbl 0x5216210)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x4216210, [(1, 675422022306)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, -972602575441), (12, 3634525565037), (18, -1069387086133), (20, 219553800314), (28, 957348042775), (30, -1369619573714), (42, -2107413816175), (44, 288935607313), (45, 834208857298), (50, 246389870003), (63, -1254696457732), (66, -696092263293), (70, -1380325865425), (75, 1036430388076), (78, -676825243106), (98, 427895959460), (99, 1254696457732), (105, 1118114828752), (110, 459650165959), (130, -965760850419), (147, 1065168098836), (154, -459650165959), (165, -540243614126), (182, 49477014240), (231, -875639739940), (286, 627348228866), (363, -189528358896)] := by
  change add (mul [(1, 675422022306)] (minor tbl 0x4216210)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x3216210, [(1, -706040035962)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -266562539479), (12, 810365421189), (18, 1048733021753), (20, 219553800314), (28, 251308006813), (30, -1369619573714), (42, -1401373780213), (44, 288935607313), (45, -577871214626), (50, -459650165959), (63, -1254696457732), (66, -696092263293), (70, 31754206499), (75, 1036430388076), (78, -676825243106), (98, 427895959460), (99, 1254696457732), (105, 1118114828752), (110, 459650165959), (130, -965760850419), (147, 1065168098836), (154, -459650165959), (165, -540243614126), (182, 49477014240), (231, -875639739940), (286, 627348228866), (363, -189528358896)] := by
  change add (mul [(1, -706040035962)] (minor tbl 0x3216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x5215210, [(1, -94764179448)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -266562539479), (12, 810365421189), (18, 1238261380649), (20, 409082159210), (28, 251308006813), (30, -1748676291506), (42, -1590902139109), (44, 288935607313), (45, -577871214626), (50, -270121807063), (63, -1254696457732), (66, -885620622189), (70, -157774152397), (75, 1036430388076), (78, -676825243106), (98, 427895959460), (99, 1254696457732), (105, 1118114828752), (110, 270121807063), (130, -965760850419), (147, 1254696457732), (154, -270121807063), (165, -540243614126), (182, 49477014240), (231, -1254696457732), (286, 627348228866)] := by
  change add (mul [(1, -94764179448)] (minor tbl 0x5215210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x4215210, [(1, -627348228866)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, -266562539479), (12, 810365421189), (18, 1865609609515), (20, 1036430388076), (28, 251308006813), (30, -3630720978104), (42, -2845598596841), (44, 288935607313), (45, -577871214626), (50, -270121807063), (66, -885620622189), (70, -785122381263), (75, 1036430388076), (78, 577871214626), (98, 1055244188326), (105, 1118114828752), (110, 270121807063), (130, 288935607313), (154, -270121807063), (165, -540243614126), (182, -577871214626)] := by
  change add (mul [(1, -627348228866)] (minor tbl 0x4215210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x3215210, [(1, 270121807063)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 3559267584), (18, 1325365995389), (20, 1036430388076), (28, -288935607313), (30, -2820355556915), (42, -1494989561526), (44, 288935607313), (45, -577871214626), (66, -1155742429252), (70, -1325365995389), (75, 1036430388076), (78, 577871214626), (98, 1325365995389), (105, 577871214626), (130, 288935607313), (182, -577871214626)] := by
  change add (mul [(1, 270121807063)] (minor tbl 0x3215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, -288935607313)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 3559267584), (18, 1036430388076), (20, 1036430388076), (30, -3109291164228), (42, -2072860776152), (70, -1036430388076), (75, 1036430388076), (98, 1036430388076)] := by
  change add (mul [(1, -288935607313)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 518215194038)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 3559267584)] := by
  change add (mul [(1, 518215194038)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x6958895663043288, scale := 3559267584,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 3559267584) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core10119Spokes012346

#print axioms Core10119Spokes012346.all_checked
#print axioms Core10119Spokes012346.no_realization

namespace Core10119Spokes016234

private abbrev tbl := table 7 7 0x4750995663043288

private theorem minor_0 : minor tbl 0x3213210 = [(18, -2), (20, -2), (30, 6), (42, 4), (70, 2), (75, -2), (98, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(18, 1), (28, -1), (30, 1), (42, 2), (44, 1), (45, -2), (66, -4), (70, -1), (78, 2), (98, 1), (105, 2), (130, 1), (182, -2)] := by decide +kernel
private theorem minor_2 : minor tbl 0x4214210 = [(27, -2), (52, -2), (63, 4), (78, 6), (147, -2), (182, 2), (338, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x3215210 = [(8, 1), (12, -3), (18, -2), (28, -2), (30, 3), (42, 5), (50, 1), (66, -1), (70, -2), (98, 1), (105, -2), (110, -1), (154, 1), (165, 2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x4215210 = [(18, -1), (20, -1), (30, 3), (42, 2), (63, -2), (70, 1), (78, -2), (98, -1), (99, 2), (130, -2), (147, 2), (182, 1), (231, -2), (286, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x5215210 = [(18, -2), (20, -2), (30, 4), (42, 2), (50, -2), (66, 2), (70, 2), (110, 2), (147, -2), (154, -2), (231, 4), (363, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x3216210 = [(8, -1), (12, 4), (18, -3), (20, 1), (30, -6), (42, 3), (45, 2), (102, 2), (170, 1), (238, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x4216210 = [(12, 1), (18, -3), (27, 2), (42, -1), (63, -2), (68, -1), (78, 3), (102, 3), (238, 1), (442, -2)] := by decide +kernel
private theorem minor_8 : minor tbl 0x5216210 = [(12, 1), (18, -1), (30, 3), (42, -2), (63, 2), (66, -1), (68, -1), (99, -2), (102, 2), (170, -2), (238, 1), (374, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x3214310 = [(18, 2), (20, 2), (30, -4), (42, -2), (45, -1), (66, -2), (70, -3), (75, 1), (105, 2), (110, -1), (130, 4), (154, 2), (175, 1), (245, -1), (325, -1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4214310 = [(18, -1), (27, -1), (28, 1), (30, -1), (42, -1), (44, -1), (45, 1), (63, 3), (66, 3), (70, 1), (78, 2), (98, -2), (130, 1), (147, -3), (154, 1), (195, -1), (245, -1), (286, -2), (343, 1), (455, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x5214310 = [(8, -1), (12, 2), (18, 1), (28, 3), (30, -1), (42, -2), (52, -2), (63, -1), (66, 1), (78, -2), (98, -3), (99, 1), (105, 1), (110, 1), (147, 2), (154, -1), (165, -1), (182, 4), (231, -2), (245, 1), (343, -1), (385, -1), (455, -1), (539, 1), (715, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x6214310 = [(8, 1), (12, -3), (18, 1), (20, -1), (27, 1), (28, -1), (30, 4), (42, -1), (45, -1), (52, 2), (63, -2), (70, 1), (105, -1), (130, -2), (147, 1), (195, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4314310 = [(18, -2), (20, -2), (30, 2), (66, 4), (70, 4), (105, 2), (110, 2), (165, -2), (175, -2), (242, -2), (245, -2), (385, 2)] := by decide +kernel
private theorem minor_14 : minor tbl 0x3215310 = [(12, -2), (20, 1), (28, 2), (30, -3), (42, 2), (50, 4), (70, -2), (75, 1), (98, -2), (105, -1), (110, -2), (125, -1), (165, 1), (245, 1), (275, 1), (385, -1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x4215310 = [(18, -1), (28, 1), (30, 1), (44, -1), (45, 1), (50, 1), (63, -1), (66, 2), (70, 1), (75, -1), (78, -2), (98, -2), (99, 1), (105, -1), (110, -2), (130, -1), (147, 2), (165, 1), (175, 1), (182, 2), (231, -2), (242, 1), (343, -1), (385, -1), (539, 1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x5215310 = [(8, -1), (12, 1), (20, -2), (28, 3), (30, -1), (44, 1), (50, 1), (66, 2), (70, 2), (98, -3), (105, 1), (110, 1), (147, -1), (154, -3), (165, -1), (175, -1), (231, 2), (275, 1), (343, 1), (363, -1), (385, 1), (539, -2), (605, -1), (847, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x6215310 = [(8, 1), (12, -2), (18, 1), (20, 1), (28, -1), (30, 3), (42, -1), (44, -1), (45, -1), (50, -2), (63, 1), (70, 1), (75, 1), (99, -1), (110, 1), (147, -1), (165, -1), (231, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x4315310 = [(12, 2), (20, -1), (42, -2), (44, -2), (70, 4), (110, 3), (130, -4), (154, 2), (165, 1), (175, -1), (245, 1), (275, -1), (325, 1), (385, -3), (605, 1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x5315310 = [(8, -2), (28, 4), (98, -2), (110, 6), (275, -2), (385, 2), (605, -2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x3216310 = [(12, 2), (20, 1), (28, -2), (30, -8), (45, 1), (50, -1), (70, 2), (75, 2), (105, -1), (170, 4), (425, -1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x4216310 = [(18, -2), (27, 1), (30, -1), (42, -1), (45, 2), (63, -2), (66, 3), (102, 2), (105, -2), (147, 1), (170, 1), (255, -1), (374, -2), (595, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5216310 = [(12, 3), (18, 1), (30, -1), (42, -4), (63, 1), (68, -2), (99, -1), (105, 2), (147, -1), (165, -2), (170, 1), (231, 1), (238, 2), (595, -1), (935, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x6216310 = [(12, -3), (18, 4), (27, -1), (30, 5), (42, -4), (45, -2), (63, 1), (68, 2), (170, -2), (255, 1)] := by decide +kernel
private theorem minor_24 : minor tbl 0x4316310 = [(12, -2), (20, -1), (30, 5), (44, 2), (45, 1), (50, 1), (70, -1), (75, -2), (105, -2), (110, -2), (165, 1), (175, 1)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5316310 = [(8, 2), (20, -3), (28, -2), (30, 3), (50, 1), (70, 3), (75, -1), (105, 1), (110, -1), (165, -2), (175, -1), (275, 1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x6316310 = [(8, -2), (20, 4), (30, 6), (45, -2), (50, -2)] := by decide +kernel
private theorem minor_27 : minor tbl 0x4215410 = [(18, -1), (20, -1), (27, 1), (30, 2), (42, 2), (45, -1), (52, 2), (63, -3), (70, 2), (78, -4), (98, -1), (99, 2), (105, 2), (147, 1), (182, -3), (231, -2), (245, -1), (273, 1), (286, -1), (338, 2), (343, 1), (429, -1), (637, -1), (1001, 1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x6215410 = [(18, 1), (27, -1), (30, 1), (42, -1), (45, 1), (63, 2), (78, -1), (99, -2), (105, -1), (147, 1), (273, -1), (429, 1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x4315410 = [(8, -1), (12, 1), (28, 3), (42, 2), (44, 1), (70, -1), (78, -2), (98, -3), (99, 1), (105, -1), (110, 1), (130, -1), (147, -1), (154, -2), (165, -1), (195, 1), (242, -1), (245, 3), (286, 2), (343, 1), (363, -1), (385, -1), (455, -1), (539, -1), (847, 1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x6315410 = [(12, 1), (18, 2), (42, -2), (45, -1), (66, -1), (99, -1), (105, 2), (147, 1), (165, -1), (231, -1), (363, 1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x4216410 = [(12, 1), (18, -2), (27, 3), (42, -2), (63, -4), (68, -1), (78, -1), (102, 2), (117, -1), (147, 1), (153, -1), (238, 2), (273, 1), (357, 2), (833, -1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x5216410 = [(12, 1), (42, -3), (63, 3), (66, -1), (68, -1), (78, 2), (99, -3), (102, 1), (147, -1), (231, 1), (238, 2), (273, -1), (357, -1), (374, 1), (429, 1), (442, -2), (561, 1), (833, 1), (1309, -1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x6216410 = [(12, -2), (18, 5), (27, -3), (42, 2), (63, 1), (78, -4), (102, 1), (117, 1), (153, 1), (357, -1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x4316410 = [(8, 1), (12, -2), (18, 2), (20, -1), (27, 1), (28, -2), (30, 3), (42, -2), (45, -2), (63, -1), (66, -1), (70, 2), (98, 1), (99, -1), (105, 1), (231, 1), (245, -1)] := by decide +kernel
private theorem minor_35 : minor tbl 0x5316410 = [(8, 1), (12, -1), (18, 1), (20, -1), (28, -2), (30, 2), (42, 1), (44, -1), (45, -1), (52, 2), (63, 1), (66, -2), (70, 2), (98, -1), (99, -1), (105, -1), (110, 1), (130, -2), (154, 1), (195, 1), (231, -1), (245, 1), (363, 1), (385, -1)] := by decide +kernel
private theorem minor_36 : minor tbl 0x6316410 = [(12, -1), (18, 3), (27, -1), (30, 3), (42, 1), (45, -2), (66, -4), (99, 1), (105, 1)] := by decide +kernel
private theorem minor_37 : minor tbl 0x5416410 = [(18, 1), (27, -1), (42, -1), (63, 2), (78, 1), (99, -2), (117, 1), (147, 1), (273, -1)] := by decide +kernel
private theorem minor_38 : minor tbl 0x6416410 = [(12, -2), (18, 4), (27, -4), (42, 4), (63, 4), (147, -2)] := by decide +kernel
private theorem minor_39 : minor tbl 0x5216510 = [(12, 1), (18, 1), (30, -1), (42, -3), (63, 1), (66, -2), (68, -1), (99, -1), (105, -1), (147, 2), (165, 1), (231, -3), (238, 2), (363, 1), (374, 2), (833, -1), (1309, 2), (2057, -1)] := by decide +kernel
private theorem minor_40 : minor tbl 0x6216510 = [(12, -2), (18, 3), (27, -1), (30, -4), (42, 2), (45, 1), (63, -2), (66, 2), (99, 1), (102, 1), (357, 1), (561, -1)] := by decide +kernel
private theorem minor_41 : minor tbl 0x5316510 = [(8, 1), (12, -1), (20, -1), (28, -2), (30, 1), (44, -2), (66, 1), (70, 2), (98, 1), (105, -1), (110, 2), (147, 1), (154, -2), (165, -1), (231, -1), (242, 1), (245, -1), (385, 2), (605, -1)] := by decide +kernel
private theorem minor_42 : minor tbl 0x6316510 = [(12, -5), (18, 1), (30, 3), (42, 3), (45, -1), (63, -1), (66, 1), (105, -1), (165, 1)] := by decide +kernel
private theorem minor_43 : minor tbl 0x5416510 = [(18, 1), (42, -1), (63, -1), (78, -1), (99, -1), (147, 3), (231, -1), (273, -1), (429, 1)] := by decide +kernel
private theorem minor_44 : minor tbl 0x6416510 = [(12, -2), (18, 2), (27, -1), (42, 4), (63, -3), (66, 2), (78, -4), (99, 2), (117, 1), (147, 2), (231, -2)] := by decide +kernel
private theorem minor_45 : minor tbl 0x6516510 = [(12, -2), (42, 4), (63, -2), (66, 4), (147, -2), (231, 4), (363, -2)] := by decide +kernel
private theorem minor_46 : minor tbl 0x3214320 = [(27, -1), (42, 1), (45, 2), (63, 3), (66, -1), (70, 1), (75, -1), (98, -1), (105, -2), (110, -1), (130, 2), (147, -3), (154, 1), (165, 2), (175, 1), (195, -1), (245, -2), (325, -1), (343, 1), (455, 1)] := by decide +kernel
private theorem minor_47 : minor tbl 0x5214320 = [(18, -2), (27, -1), (30, 1), (42, 2), (45, 2), (50, 1), (52, -1), (63, 3), (70, -1), (75, -1), (78, -1), (105, -4), (147, -1), (175, -1), (182, 2), (195, 1), (245, 2), (325, 1), (343, -1), (455, -1)] := by decide +kernel
private theorem minor_48 : minor tbl 0x6214320 = [(18, 1), (27, -1), (30, -1), (42, -1), (45, -1), (52, 1), (63, 2), (102, 1), (105, 3), (130, -1), (147, -1), (153, 1), (170, 1), (195, -1), (238, -1), (255, -1), (357, -2), (595, -1), (833, 1), (1105, 1)] := by decide +kernel
private theorem minor_49 : minor tbl 0x4314320 = [(27, 1), (42, -1), (45, -2), (63, -2), (66, 1), (70, -1), (75, 1), (99, -1), (105, 3), (110, 1), (130, 2), (147, 1), (154, 1), (165, -3), (175, -1), (195, 1), (231, 2), (242, -1), (245, 1), (325, -1), (385, 1), (455, -2), (539, -1), (715, 1)] := by decide +kernel
private theorem minor_50 : minor tbl 0x5314320 = [(18, -1), (28, 1), (30, -1), (42, 2), (44, -1), (45, -1), (50, 2), (63, 1), (75, 2), (98, -2), (110, 1), (125, -1), (130, -2), (147, -2), (154, 1), (165, -1), (175, -3), (195, 1), (245, 3), (275, 1), (325, 1), (343, 1), (385, -1), (455, -1)] := by decide +kernel
private theorem minor_51 : minor tbl 0x6314320 = [(18, 1), (28, -1), (30, -1), (42, -2), (44, 1), (45, -2), (98, 1), (105, 4), (110, -1), (165, -1), (170, 2), (175, 1), (245, -1), (255, 1), (425, -1), (595, -2), (935, 1)] := by decide +kernel
private theorem minor_52 : minor tbl 0x6414320 = [(18, 1), (27, -1), (30, -1), (42, -2), (45, -1), (52, -1), (63, 1), (66, 1), (78, -1), (99, 1), (102, 1), (105, 3), (130, 1), (153, 1), (170, 1), (182, 1), (195, 1), (231, -1), (255, -1), (357, -1), (374, -1), (455, -1), (561, -1), (595, -1), (1309, 1)] := by decide +kernel
private theorem minor_53 : minor tbl 0x6514320 = [(12, 1), (18, 2), (20, -1), (30, -2), (42, -2), (45, -1), (50, 1), (52, 1), (63, -1), (68, -1), (70, 1), (75, 1), (98, -1), (102, -1), (105, 2), (130, -1), (147, 1), (170, 1), (175, -1), (195, -1), (238, 2), (245, 1), (357, 1), (595, -2), (833, -1), (1105, 1)] := by decide +kernel
private theorem minor_54 : minor tbl 0x3215320 = [(12, -1), (18, -1), (20, -1), (28, 1), (30, 3), (42, 3), (45, 1), (50, 2), (63, -1), (75, -2), (98, -2), (99, 1), (125, -1), (147, 2), (165, -2), (175, 1), (231, -2), (245, 1), (275, 1), (343, -1), (385, -2), (539, 1)] := by decide +kernel
private theorem minor_55 : minor tbl 0x5215320 = [(12, -1), (18, -1), (20, -1), (28, 1), (30, 1), (42, 1), (45, 1), (50, 2), (63, -1), (66, 2), (75, -2), (98, -2), (99, 1), (125, 1), (147, 2), (165, -2), (175, -1), (231, -2), (245, -1), (275, -1), (343, 1), (385, 2), (539, -1)] := by decide +kernel
private theorem minor_56 : minor tbl 0x6215320 = [(12, 1), (18, -1), (20, 1), (28, -1), (30, -2), (42, 3), (45, 1), (50, -1), (63, -1), (66, -2), (70, 1), (75, -1), (99, 1), (102, 1), (105, -2), (147, 1), (165, 3), (170, 1), (231, -1), (238, -1), (255, -1), (357, 1), (425, 1), (561, -1), (833, -1), (935, -1), (1309, 1)] := by decide +kernel
private theorem minor_57 : minor tbl 0x4315320 = [(12, 1), (18, 1), (20, 1), (30, -3), (42, -2), (44, -1), (45, -1), (63, 1), (66, -1), (75, 1), (99, -1), (130, 1), (147, -1), (154, 2), (165, 2), (195, 1), (275, -1), (363, 1), (539, 1), (605, 1), (715, -2), (847, -1)] := by decide +kernel
private theorem minor_58 : minor tbl 0x5315320 = [(8, -1), (12, -1), (20, 1), (28, 3), (30, -2), (50, 3), (66, 1), (70, -2), (75, 1), (98, -1), (105, -2), (110, 1), (125, -1), (147, 1), (154, -1), (165, 1), (175, 1), (231, -1), (245, 1), (275, -3), (343, -1), (385, 2), (539, 1)] := by decide +kernel
private theorem minor_59 : minor tbl 0x6315320 = [(8, 1), (12, 1), (20, -1), (28, -2), (30, -4), (42, 1), (66, -1), (70, 3), (75, 1), (98, -1), (105, -2), (110, -1), (154, 1), (165, 3), (170, 3), (175, -1), (245, 1), (275, 1), (385, -1), (425, -1), (595, 1), (935, -2)] := by decide +kernel
private theorem minor_60 : minor tbl 0x5415320 = [(12, -1), (18, -1), (28, 1), (30, 1), (45, 1), (50, 1), (63, -1), (66, 3), (75, -1), (98, -1), (99, 1), (110, -1), (147, 1), (154, -1), (165, -2), (182, 1), (195, -1), (275, -1), (286, -1), (325, 1), (363, -1), (539, 1), (605, 1), (637, -1), (715, 1), (847, -1), (1001, 1)] := by decide +kernel
private theorem minor_61 : minor tbl 0x6415320 = [(12, 1), (18, -1), (28, -1), (30, -2), (42, 2), (45, 1), (63, -1), (66, -1), (70, 1), (99, 1), (102, 1), (105, -2), (165, 3), (170, 1), (182, -1), (195, -1), (231, 1), (255, -1), (286, 1), (357, 1), (363, -1), (374, -1), (455, 1), (561, -1), (715, -1), (935, -1), (1105, 1), (1309, -1), (2057, 1)] := by decide +kernel
private theorem minor_62 : minor tbl 0x6515320 = [(12, 2), (20, -1), (28, -1), (30, -2), (42, 1), (50, 1), (66, -2), (68, -1), (98, 1), (110, 1), (147, -1), (154, -1), (165, 2), (170, 1), (175, 1), (231, 1), (245, -1), (275, -1), (374, 1), (385, 1), (595, -1), (833, 1), (935, -1), (1309, -1)] := by decide +kernel
private theorem minor_63 : minor tbl 0x5325320 = [(12, -2), (18, -2), (30, 4), (42, 4), (50, 2), (70, -4), (75, 2), (98, 2), (105, -4), (125, -4), (147, 2), (175, 4), (245, 4), (343, -4)] := by decide +kernel

private def tail_64 : List WeightedMinor := []
private theorem value_64 : sumTerms tbl tail_64 = [] := rfl
private def tail_63 : List WeightedMinor := (0x5325320, [(1, 692719975088)]) :: tail_64
private theorem value_63 : sumTerms tbl tail_63 = [(12, -1385439950176), (18, -1385439950176), (30, 2770879900352), (42, 2770879900352), (50, 1385439950176), (70, -2770879900352), (75, 1385439950176), (98, 1385439950176), (105, -2770879900352), (125, -2770879900352), (147, 1385439950176), (175, 2770879900352), (245, 2770879900352), (343, -2770879900352)] := by
  change add (mul [(1, 692719975088)] (minor tbl 0x5325320)) (sumTerms tbl tail_64) = _
  rw [minor_63, value_64] <;> decide +kernel
private def tail_62 : List WeightedMinor := (0x6515320, [(1, 726164258574)]) :: tail_63
private theorem value_62 : sumTerms tbl tail_62 = [(12, 66888566972), (18, -1385439950176), (20, -726164258574), (28, -726164258574), (30, 1318551383204), (42, 3497044158926), (50, 2111604208750), (66, -1452328517148), (68, -726164258574), (70, -2770879900352), (75, 1385439950176), (98, 2111604208750), (105, -2770879900352), (110, 726164258574), (125, -2770879900352), (147, 659275691602), (154, -726164258574), (165, 1452328517148), (170, 726164258574), (175, 3497044158926), (231, 726164258574), (245, 2044715641778), (275, -726164258574), (343, -2770879900352), (374, 726164258574), (385, 726164258574), (595, -726164258574), (833, 726164258574), (935, -726164258574), (1309, -726164258574)] := by
  change add (mul [(1, 726164258574)] (minor tbl 0x6515320)) (sumTerms tbl tail_63) = _
  rw [minor_62, value_63] <;> decide +kernel
private def tail_61 : List WeightedMinor := (0x6415320, [(1, 1257758728206)]) :: tail_62
private theorem value_61 : sumTerms tbl tail_61 = [(12, 1324647295178), (18, -2643198678382), (20, -726164258574), (28, -1983922986780), (30, -1196966073208), (42, 6012561615338), (45, 1257758728206), (50, 2111604208750), (63, -1257758728206), (66, -2710087245354), (68, -726164258574), (70, -1513121172146), (75, 1385439950176), (98, 2111604208750), (99, 1257758728206), (102, 1257758728206), (105, -5286397356764), (110, 726164258574), (125, -2770879900352), (147, 659275691602), (154, -726164258574), (165, 5225604701766), (170, 1983922986780), (175, 3497044158926), (182, -1257758728206), (195, -1257758728206), (231, 1983922986780), (245, 2044715641778), (255, -1257758728206), (275, -726164258574), (286, 1257758728206), (343, -2770879900352), (357, 1257758728206), (363, -1257758728206), (374, -531594469632), (385, 726164258574), (455, 1257758728206), (561, -1257758728206), (595, -726164258574), (715, -1257758728206), (833, 726164258574), (935, -1983922986780), (1105, 1257758728206), (1309, -1983922986780), (2057, 1257758728206)] := by
  change add (mul [(1, 1257758728206)] (minor tbl 0x6415320)) (sumTerms tbl tail_62) = _
  rw [minor_61, value_62] <;> decide +kernel
private def tail_60 : List WeightedMinor := (0x5415320, [(1, 1493809425174)]) :: tail_61
private theorem value_60 : sumTerms tbl tail_60 = [(12, -169162129996), (18, -4137008103556), (20, -726164258574), (28, -490113561606), (30, 296843351966), (42, 6012561615338), (45, 2751568153380), (50, 3605413633924), (63, -2751568153380), (66, 1771341030168), (68, -726164258574), (70, -1513121172146), (75, -108369474998), (98, 617794783576), (99, 2751568153380), (102, 1257758728206), (105, -5286397356764), (110, -767645166600), (125, -2770879900352), (147, 2153085116776), (154, -2219973683748), (165, 2237985851418), (170, 1983922986780), (175, 3497044158926), (182, 236050696968), (195, -2751568153380), (231, 1983922986780), (245, 2044715641778), (255, -1257758728206), (275, -2219973683748), (286, -236050696968), (325, 1493809425174), (343, -2770879900352), (357, 1257758728206), (363, -2751568153380), (374, -531594469632), (385, 726164258574), (455, 1257758728206), (539, 1493809425174), (561, -1257758728206), (595, -726164258574), (605, 1493809425174), (637, -1493809425174), (715, 236050696968), (833, 726164258574), (847, -1493809425174), (935, -1983922986780), (1001, 1493809425174), (1105, 1257758728206), (1309, -1983922986780), (2057, 1257758728206)] := by
  change add (mul [(1, 1493809425174)] (minor tbl 0x5415320)) (sumTerms tbl tail_61) = _
  rw [minor_60, value_61] <;> decide +kernel
private def tail_59 : List WeightedMinor := (0x6315320, [(1, -572988642248)]) :: tail_60
private theorem value_59 : sumTerms tbl tail_59 = [(8, -572988642248), (12, -742150772244), (18, -4137008103556), (20, -153175616326), (28, 655863722890), (30, 2588797920958), (42, 5439572973090), (45, 2751568153380), (50, 3605413633924), (63, -2751568153380), (66, 2344329672416), (68, -726164258574), (70, -3232087098890), (75, -681358117246), (98, 1190783425824), (99, 2751568153380), (102, 1257758728206), (105, -4140420072268), (110, -194656524352), (125, -2770879900352), (147, 2153085116776), (154, -2792962325996), (165, 519019924674), (170, 264957060036), (175, 4070032801174), (182, 236050696968), (195, -2751568153380), (231, 1983922986780), (245, 1471726999530), (255, -1257758728206), (275, -2792962325996), (286, -236050696968), (325, 1493809425174), (343, -2770879900352), (357, 1257758728206), (363, -2751568153380), (374, -531594469632), (385, 1299152900822), (425, 572988642248), (455, 1257758728206), (539, 1493809425174), (561, -1257758728206), (595, -1299152900822), (605, 1493809425174), (637, -1493809425174), (715, 236050696968), (833, 726164258574), (847, -1493809425174), (935, -837945702284), (1001, 1493809425174), (1105, 1257758728206), (1309, -1983922986780), (2057, 1257758728206)] := by
  change add (mul [(1, -572988642248)] (minor tbl 0x6315320)) (sumTerms tbl tail_60) = _
  rw [minor_59, value_60] <;> decide +kernel
private def tail_58 : List WeightedMinor := (0x5315320, [(1, -1061422996792)]) :: tail_59
private theorem value_58 : sumTerms tbl tail_58 = [(8, 488434354544), (12, 319272224548), (18, -4137008103556), (20, -1214598613118), (28, -2528405267486), (30, 4711643914542), (42, 5439572973090), (45, 2751568153380), (50, 421144643548), (63, -2751568153380), (66, 1282906675624), (68, -726164258574), (70, -1109241105306), (75, -1742781114038), (98, 2252206422616), (99, 2751568153380), (102, 1257758728206), (105, -2017574078684), (110, -1256079521144), (125, -1709456903560), (147, 1091662119984), (154, -1731539329204), (165, -542403072118), (170, 264957060036), (175, 3008609804382), (182, 236050696968), (195, -2751568153380), (231, 3045345983572), (245, 410304002738), (255, -1257758728206), (275, 391306664380), (286, -236050696968), (325, 1493809425174), (343, -1709456903560), (357, 1257758728206), (363, -2751568153380), (374, -531594469632), (385, -823693092762), (425, 572988642248), (455, 1257758728206), (539, 432386428382), (561, -1257758728206), (595, -1299152900822), (605, 1493809425174), (637, -1493809425174), (715, 236050696968), (833, 726164258574), (847, -1493809425174), (935, -837945702284), (1001, 1493809425174), (1105, 1257758728206), (1309, -1983922986780), (2057, 1257758728206)] := by
  change add (mul [(1, -1061422996792)] (minor tbl 0x5315320)) (sumTerms tbl tail_59) = _
  rw [minor_58, value_59] <;> decide +kernel
private def tail_57 : List WeightedMinor := (0x4315320, [(1, 665495185464)]) :: tail_58
private theorem value_57 : sumTerms tbl tail_57 = [(8, 488434354544), (12, 984767410012), (18, -3471512918092), (20, -549103427654), (28, -2528405267486), (30, 2715158358150), (42, 4108582602162), (44, -665495185464), (45, 2086072967916), (50, 421144643548), (63, -2086072967916), (66, 617411490160), (68, -726164258574), (70, -1109241105306), (75, -1077285928574), (98, 2252206422616), (99, 2086072967916), (102, 1257758728206), (105, -2017574078684), (110, -1256079521144), (125, -1709456903560), (130, 665495185464), (147, 426166934520), (154, -400548958276), (165, 788587298810), (170, 264957060036), (175, 3008609804382), (182, 236050696968), (195, -2086072967916), (231, 3045345983572), (245, 410304002738), (255, -1257758728206), (275, -274188521084), (286, -236050696968), (325, 1493809425174), (343, -1709456903560), (357, 1257758728206), (363, -2086072967916), (374, -531594469632), (385, -823693092762), (425, 572988642248), (455, 1257758728206), (539, 1097881613846), (561, -1257758728206), (595, -1299152900822), (605, 2159304610638), (637, -1493809425174), (715, -1094939673960), (833, 726164258574), (847, -2159304610638), (935, -837945702284), (1001, 1493809425174), (1105, 1257758728206), (1309, -1983922986780), (2057, 1257758728206)] := by
  change add (mul [(1, 665495185464)] (minor tbl 0x4315320)) (sumTerms tbl tail_58) = _
  rw [minor_57, value_58] <;> decide +kernel
private def tail_56 : List WeightedMinor := (0x6215320, [(1, -1982128348608)]) :: tail_57
private theorem value_56 : sumTerms tbl tail_56 = [(8, 488434354544), (12, -997360938596), (18, -1489384569484), (20, -2531231776262), (28, -546276918878), (30, 6679415055366), (42, -1837802443662), (44, -665495185464), (45, 103944619308), (50, 2403272992156), (63, -103944619308), (66, 4581668187376), (68, -726164258574), (70, -3091369453914), (75, 904842420034), (98, 2252206422616), (99, 103944619308), (102, -724369620402), (105, 1946682618532), (110, -1256079521144), (125, -1709456903560), (130, 665495185464), (147, -1555961414088), (154, -400548958276), (165, -5157797747014), (170, -1717171288572), (175, 3008609804382), (182, 236050696968), (195, -2086072967916), (231, 5027474332180), (238, 1982128348608), (245, 410304002738), (255, 724369620402), (275, -274188521084), (286, -236050696968), (325, 1493809425174), (343, -1709456903560), (357, -724369620402), (363, -2086072967916), (374, -531594469632), (385, -823693092762), (425, -1409139706360), (455, 1257758728206), (539, 1097881613846), (561, 724369620402), (595, -1299152900822), (605, 2159304610638), (637, -1493809425174), (715, -1094939673960), (833, 2708292607182), (847, -2159304610638), (935, 1144182646324), (1001, 1493809425174), (1105, 1257758728206), (1309, -3966051335388), (2057, 1257758728206)] := by
  change add (mul [(1, -1982128348608)] (minor tbl 0x6215320)) (sumTerms tbl tail_57) = _
  rw [minor_56, value_57] <;> decide +kernel
private def tail_55 : List WeightedMinor := (0x5215320, [(1, 294945813048)]) :: tail_56
private theorem value_55 : sumTerms tbl tail_55 = [(8, 488434354544), (12, -1292306751644), (18, -1784330382532), (20, -2826177589310), (28, -251331105830), (30, 6974360868414), (42, -1542856630614), (44, -665495185464), (45, 398890432356), (50, 2993164618252), (63, -398890432356), (66, 5171559813472), (68, -726164258574), (70, -3091369453914), (75, 314950793938), (98, 1662314796520), (99, 398890432356), (102, -724369620402), (105, 1946682618532), (110, -1256079521144), (125, -1414511090512), (130, 665495185464), (147, -966069787992), (154, -400548958276), (165, -5747689373110), (170, -1717171288572), (175, 2713663991334), (182, 236050696968), (195, -2086072967916), (231, 4437582706084), (238, 1982128348608), (245, 115358189690), (255, 724369620402), (275, -569134334132), (286, -236050696968), (325, 1493809425174), (343, -1414511090512), (357, -724369620402), (363, -2086072967916), (374, -531594469632), (385, -233801466666), (425, -1409139706360), (455, 1257758728206), (539, 802935800798), (561, 724369620402), (595, -1299152900822), (605, 2159304610638), (637, -1493809425174), (715, -1094939673960), (833, 2708292607182), (847, -2159304610638), (935, 1144182646324), (1001, 1493809425174), (1105, 1257758728206), (1309, -3966051335388), (2057, 1257758728206)] := by
  change add (mul [(1, 294945813048)] (minor tbl 0x5215320)) (sumTerms tbl tail_56) = _
  rw [minor_55, value_56] <;> decide +kernel
private def tail_54 : List WeightedMinor := (0x3215320, [(1, -573654441110)]) :: tail_55
private theorem value_54 : sumTerms tbl tail_54 = [(8, 488434354544), (12, -718652310534), (18, -1210675941422), (20, -2252523148200), (28, -824985546940), (30, 5253397545084), (42, -3263819953944), (44, -665495185464), (45, -174764008754), (50, 1845855736032), (63, 174764008754), (66, 5171559813472), (68, -726164258574), (70, -3091369453914), (75, 1462259676158), (98, 2809623678740), (99, -174764008754), (102, -724369620402), (105, 1946682618532), (110, -1256079521144), (125, -840856649402), (130, 665495185464), (147, -2113378670212), (154, -400548958276), (165, -4600380490890), (170, -1717171288572), (175, 2140009550224), (182, 236050696968), (195, -2086072967916), (231, 5584891588304), (238, 1982128348608), (245, -458296251420), (255, 724369620402), (275, -1142788775242), (286, -236050696968), (325, 1493809425174), (343, -840856649402), (357, -724369620402), (363, -2086072967916), (374, -531594469632), (385, 913507415554), (425, -1409139706360), (455, 1257758728206), (539, 229281359688), (561, 724369620402), (595, -1299152900822), (605, 2159304610638), (637, -1493809425174), (715, -1094939673960), (833, 2708292607182), (847, -2159304610638), (935, 1144182646324), (1001, 1493809425174), (1105, 1257758728206), (1309, -3966051335388), (2057, 1257758728206)] := by
  change add (mul [(1, -573654441110)] (minor tbl 0x3215320)) (sumTerms tbl tail_55) = _
  rw [minor_54, value_55] <;> decide +kernel
private def tail_53 : List WeightedMinor := (0x6514320, [(1, -301625487442)]) :: tail_54
private theorem value_53 : sumTerms tbl tail_53 = [(8, 488434354544), (12, -1020277797976), (18, -1813926916306), (20, -1950897660758), (28, -824985546940), (30, 5856648519968), (42, -2660568979060), (44, -665495185464), (45, 126861478688), (50, 1544230248590), (52, -301625487442), (63, 476389496196), (66, 5171559813472), (68, -424538771132), (70, -3392994941356), (75, 1160634188716), (98, 3111249166182), (99, -174764008754), (102, -422744132960), (105, 1343431643648), (110, -1256079521144), (125, -840856649402), (130, 967120672906), (147, -2415004157654), (154, -400548958276), (165, -4600380490890), (170, -2018796776014), (175, 2441635037666), (182, 236050696968), (195, -1784447480474), (231, 5584891588304), (238, 1378877373724), (245, -759921738862), (255, 724369620402), (275, -1142788775242), (286, -236050696968), (325, 1493809425174), (343, -840856649402), (357, -1025995107844), (363, -2086072967916), (374, -531594469632), (385, 913507415554), (425, -1409139706360), (455, 1257758728206), (539, 229281359688), (561, 724369620402), (595, -695901925938), (605, 2159304610638), (637, -1493809425174), (715, -1094939673960), (833, 3009918094624), (847, -2159304610638), (935, 1144182646324), (1001, 1493809425174), (1105, 956133240764), (1309, -3966051335388), (2057, 1257758728206)] := by
  change add (mul [(1, -301625487442)] (minor tbl 0x6514320)) (sumTerms tbl tail_54) = _
  rw [minor_53, value_54] <;> decide +kernel
private def tail_52 : List WeightedMinor := (0x6414320, [(1, 1567041067896)]) :: tail_53
private theorem value_52 : sumTerms tbl tail_52 = [(8, 488434354544), (12, -1020277797976), (18, -246885848410), (20, -1950897660758), (27, -1567041067896), (28, -824985546940), (30, 4289607452072), (42, -5794651114852), (44, -665495185464), (45, -1440179589208), (50, 1544230248590), (52, -1868666555338), (63, 2043430564092), (66, 6738600881368), (68, -424538771132), (70, -3392994941356), (75, 1160634188716), (78, -1567041067896), (98, 3111249166182), (99, 1392277059142), (102, 1144296934936), (105, 6044554847336), (110, -1256079521144), (125, -840856649402), (130, 2534161740802), (147, -2415004157654), (153, 1567041067896), (154, -400548958276), (165, -4600380490890), (170, -451755708118), (175, 2441635037666), (182, 1803091764864), (195, -217406412578), (231, 4017850520408), (238, 1378877373724), (245, -759921738862), (255, -842671447494), (275, -1142788775242), (286, -236050696968), (325, 1493809425174), (343, -840856649402), (357, -2593036175740), (363, -2086072967916), (374, -2098635537528), (385, 913507415554), (425, -1409139706360), (455, -309282339690), (539, 229281359688), (561, -842671447494), (595, -2262942993834), (605, 2159304610638), (637, -1493809425174), (715, -1094939673960), (833, 3009918094624), (847, -2159304610638), (935, 1144182646324), (1001, 1493809425174), (1105, 956133240764), (1309, -2399010267492), (2057, 1257758728206)] := by
  change add (mul [(1, 1567041067896)] (minor tbl 0x6414320)) (sumTerms tbl tail_53) = _
  rw [minor_52, value_53] <;> decide +kernel
private def tail_51 : List WeightedMinor := (0x6314320, [(1, -926710550204)]) :: tail_52
private theorem value_51 : sumTerms tbl tail_51 = [(8, 488434354544), (12, -1020277797976), (18, -1173596398614), (20, -1950897660758), (27, -1567041067896), (28, 101725003264), (30, 5216318002276), (42, -3941230014444), (44, -1592205735668), (45, 413241511200), (50, 1544230248590), (52, -1868666555338), (63, 2043430564092), (66, 6738600881368), (68, -424538771132), (70, -3392994941356), (75, 1160634188716), (78, -1567041067896), (98, 2184538615978), (99, 1392277059142), (102, 1144296934936), (105, 2337712646520), (110, -329368970940), (125, -840856649402), (130, 2534161740802), (147, -2415004157654), (153, 1567041067896), (154, -400548958276), (165, -3673669940686), (170, -2305176808526), (175, 1514924487462), (182, 1803091764864), (195, -217406412578), (231, 4017850520408), (238, 1378877373724), (245, 166788811342), (255, -1769381997698), (275, -1142788775242), (286, -236050696968), (325, 1493809425174), (343, -840856649402), (357, -2593036175740), (363, -2086072967916), (374, -2098635537528), (385, 913507415554), (425, -482429156156), (455, -309282339690), (539, 229281359688), (561, -842671447494), (595, -409521893426), (605, 2159304610638), (637, -1493809425174), (715, -1094939673960), (833, 3009918094624), (847, -2159304610638), (935, 217472096120), (1001, 1493809425174), (1105, 956133240764), (1309, -2399010267492), (2057, 1257758728206)] := by
  change add (mul [(1, -926710550204)] (minor tbl 0x6314320)) (sumTerms tbl tail_52) = _
  rw [minor_51, value_52] <;> decide +kernel
private def tail_50 : List WeightedMinor := (0x5314320, [(1, 1508165888059)]) :: tail_51
private theorem value_50 : sumTerms tbl tail_50 = [(8, 488434354544), (12, -1020277797976), (18, -2681762286673), (20, -1950897660758), (27, -1567041067896), (28, 1609890891323), (30, 3708152114217), (42, -924898238326), (44, -3100371623727), (45, -1094924376859), (50, 4560562024708), (52, -1868666555338), (63, 3551596452151), (66, 6738600881368), (68, -424538771132), (70, -3392994941356), (75, 4176965964834), (78, -1567041067896), (98, -831793160140), (99, 1392277059142), (102, 1144296934936), (105, 2337712646520), (110, 1178796917119), (125, -2349022537461), (130, -482170035316), (147, -5431335933772), (153, 1567041067896), (154, 1107616929783), (165, -5181835828745), (170, -2305176808526), (175, -3009573176715), (182, 1803091764864), (195, 1290759475481), (231, 4017850520408), (238, 1378877373724), (245, 4691286475519), (255, -1769381997698), (275, 365377112817), (286, -236050696968), (325, 3001975313233), (343, 667309238657), (357, -2593036175740), (363, -2086072967916), (374, -2098635537528), (385, -594658472505), (425, -482429156156), (455, -1817448227749), (539, 229281359688), (561, -842671447494), (595, -409521893426), (605, 2159304610638), (637, -1493809425174), (715, -1094939673960), (833, 3009918094624), (847, -2159304610638), (935, 217472096120), (1001, 1493809425174), (1105, 956133240764), (1309, -2399010267492), (2057, 1257758728206)] := by
  change add (mul [(1, 1508165888059)] (minor tbl 0x5314320)) (sumTerms tbl tail_51) = _
  rw [minor_50, value_51] <;> decide +kernel
private def tail_49 : List WeightedMinor := (0x4314320, [(1, 201871465928)]) :: tail_50
private theorem value_49 : sumTerms tbl tail_49 = [(8, 488434354544), (12, -1020277797976), (18, -2681762286673), (20, -1950897660758), (27, -1365169601968), (28, 1609890891323), (30, 3708152114217), (42, -1126769704254), (44, -3100371623727), (45, -1498667308715), (50, 4560562024708), (52, -1868666555338), (63, 3147853520295), (66, 6940472347296), (68, -424538771132), (70, -3594866407284), (75, 4378837430762), (78, -1567041067896), (98, -831793160140), (99, 1190405593214), (102, 1144296934936), (105, 2943327044304), (110, 1380668383047), (125, -2349022537461), (130, -78427103460), (147, -5229464467844), (153, 1567041067896), (154, 1309488395711), (165, -5787450226529), (170, -2305176808526), (175, -3211444642643), (182, 1803091764864), (195, 1492630941409), (231, 4421593452264), (238, 1378877373724), (242, -201871465928), (245, 4893157941447), (255, -1769381997698), (275, 365377112817), (286, -236050696968), (325, 2800103847305), (343, 667309238657), (357, -2593036175740), (363, -2086072967916), (374, -2098635537528), (385, -392787006577), (425, -482429156156), (455, -2221191159605), (539, 27409893760), (561, -842671447494), (595, -409521893426), (605, 2159304610638), (637, -1493809425174), (715, -893068208032), (833, 3009918094624), (847, -2159304610638), (935, 217472096120), (1001, 1493809425174), (1105, 956133240764), (1309, -2399010267492), (2057, 1257758728206)] := by
  change add (mul [(1, 201871465928)] (minor tbl 0x4314320)) (sumTerms tbl tail_50) = _
  rw [minor_49, value_50] <;> decide +kernel
private def tail_48 : List WeightedMinor := (0x6214320, [(1, -956133240764)]) :: tail_49
private theorem value_48 : sumTerms tbl tail_48 = [(8, 488434354544), (12, -1020277797976), (18, -3637895527437), (20, -1950897660758), (27, -409036361204), (28, 1609890891323), (30, 4664285354981), (42, -170636463490), (44, -3100371623727), (45, -542534067951), (50, 4560562024708), (52, -2824799796102), (63, 1235587038767), (66, 6940472347296), (68, -424538771132), (70, -3594866407284), (75, 4378837430762), (78, -1567041067896), (98, -831793160140), (99, 1190405593214), (102, 188163694172), (105, 74927322012), (110, 1380668383047), (125, -2349022537461), (130, 877706137304), (147, -4273331227080), (153, 610907827132), (154, 1309488395711), (165, -5787450226529), (170, -3261310049290), (175, -3211444642643), (182, 1803091764864), (195, 2448764182173), (231, 4421593452264), (238, 2335010614488), (242, -201871465928), (245, 4893157941447), (255, -813248756934), (275, 365377112817), (286, -236050696968), (325, 2800103847305), (343, 667309238657), (357, -680769694212), (363, -2086072967916), (374, -2098635537528), (385, -392787006577), (425, -482429156156), (455, -2221191159605), (539, 27409893760), (561, -842671447494), (595, 546611347338), (605, 2159304610638), (637, -1493809425174), (715, -893068208032), (833, 2053784853860), (847, -2159304610638), (935, 217472096120), (1001, 1493809425174), (1309, -2399010267492), (2057, 1257758728206)] := by
  change add (mul [(1, -956133240764)] (minor tbl 0x6214320)) (sumTerms tbl tail_49) = _
  rw [minor_48, value_49] <;> decide +kernel
private def tail_47 : List WeightedMinor := (0x5214320, [(1, -3279945841238)]) :: tail_48
private theorem value_47 : sumTerms tbl tail_47 = [(8, 488434354544), (12, -1020277797976), (18, 2921996155039), (20, -1950897660758), (27, 2870909480034), (28, 1609890891323), (30, 1384339513743), (42, -6730528145966), (44, -3100371623727), (45, -7102425750427), (50, 1280616183470), (52, 455146045136), (63, -8604250484947), (66, 6940472347296), (68, -424538771132), (70, -314920566046), (75, 7658783272000), (78, 1712904773342), (98, -831793160140), (99, 1190405593214), (102, 188163694172), (105, 13194710686964), (110, 1380668383047), (125, -2349022537461), (130, 877706137304), (147, -993385385842), (153, 610907827132), (154, 1309488395711), (165, -5787450226529), (170, -3261310049290), (175, 68501198595), (182, -4756799917612), (195, -831181659065), (231, 4421593452264), (238, 2335010614488), (242, -201871465928), (245, -1666733741029), (255, -813248756934), (275, 365377112817), (286, -236050696968), (325, -479841993933), (343, 3947255079895), (357, -680769694212), (363, -2086072967916), (374, -2098635537528), (385, -392787006577), (425, -482429156156), (455, 1058754681633), (539, 27409893760), (561, -842671447494), (595, 546611347338), (605, 2159304610638), (637, -1493809425174), (715, -893068208032), (833, 2053784853860), (847, -2159304610638), (935, 217472096120), (1001, 1493809425174), (1309, -2399010267492), (2057, 1257758728206)] := by
  change add (mul [(1, -3279945841238)] (minor tbl 0x5214320)) (sumTerms tbl tail_48) = _
  rw [minor_47, value_48] <;> decide +kernel
private def tail_46 : List WeightedMinor := (0x3214320, [(1, 1197331983476)]) :: tail_47
private theorem value_46 : sumTerms tbl tail_46 = [(8, 488434354544), (12, -1020277797976), (18, 2921996155039), (20, -1950897660758), (27, 1673577496558), (28, 1609890891323), (30, 1384339513743), (42, -5533196162490), (44, -3100371623727), (45, -4707761783475), (50, 1280616183470), (52, 455146045136), (63, -5012254534519), (66, 5743140363820), (68, -424538771132), (70, 882411417430), (75, 6461451288524), (78, 1712904773342), (98, -2029125143616), (99, 1190405593214), (102, 188163694172), (105, 10800046720012), (110, 183336399571), (125, -2349022537461), (130, 3272370104256), (147, -4585381336270), (153, 610907827132), (154, 2506820379187), (165, -3392786259577), (170, -3261310049290), (175, 1265833182071), (182, -4756799917612), (195, -2028513642541), (231, 4421593452264), (238, 2335010614488), (242, -201871465928), (245, -4061397707981), (255, -813248756934), (275, 365377112817), (286, -236050696968), (325, -1677173977409), (343, 5144587063371), (357, -680769694212), (363, -2086072967916), (374, -2098635537528), (385, -392787006577), (425, -482429156156), (455, 2256086665109), (539, 27409893760), (561, -842671447494), (595, 546611347338), (605, 2159304610638), (637, -1493809425174), (715, -893068208032), (833, 2053784853860), (847, -2159304610638), (935, 217472096120), (1001, 1493809425174), (1309, -2399010267492), (2057, 1257758728206)] := by
  change add (mul [(1, 1197331983476)] (minor tbl 0x3214320)) (sumTerms tbl tail_47) = _
  rw [minor_46, value_47] <;> decide +kernel
private def tail_45 : List WeightedMinor := (0x6516510, [(1, -1081663887057)]) :: tail_46
private theorem value_45 : sumTerms tbl tail_45 = [(8, 488434354544), (12, 1143049976138), (18, 2921996155039), (20, -1950897660758), (27, 1673577496558), (28, 1609890891323), (30, 1384339513743), (42, -9859851710718), (44, -3100371623727), (45, -4707761783475), (50, 1280616183470), (52, 455146045136), (63, -2848926760405), (66, 1416484815592), (68, -424538771132), (70, 882411417430), (75, 6461451288524), (78, 1712904773342), (98, -2029125143616), (99, 1190405593214), (102, 188163694172), (105, 10800046720012), (110, 183336399571), (125, -2349022537461), (130, 3272370104256), (147, -2422053562156), (153, 610907827132), (154, 2506820379187), (165, -3392786259577), (170, -3261310049290), (175, 1265833182071), (182, -4756799917612), (195, -2028513642541), (231, 94937904036), (238, 2335010614488), (242, -201871465928), (245, -4061397707981), (255, -813248756934), (275, 365377112817), (286, -236050696968), (325, -1677173977409), (343, 5144587063371), (357, -680769694212), (363, 77254806198), (374, -2098635537528), (385, -392787006577), (425, -482429156156), (455, 2256086665109), (539, 27409893760), (561, -842671447494), (595, 546611347338), (605, 2159304610638), (637, -1493809425174), (715, -893068208032), (833, 2053784853860), (847, -2159304610638), (935, 217472096120), (1001, 1493809425174), (1309, -2399010267492), (2057, 1257758728206)] := by
  change add (mul [(1, -1081663887057)] (minor tbl 0x6516510)) (sumTerms tbl tail_46) = _
  rw [minor_45, value_46] <;> decide +kernel
private def tail_44 : List WeightedMinor := (0x6416510, [(1, -301625487442)]) :: tail_45
private theorem value_44 : sumTerms tbl tail_44 = [(8, 488434354544), (12, 1746300951022), (18, 2318745180155), (20, -1950897660758), (27, 1975202984000), (28, 1609890891323), (30, 1384339513743), (42, -11066353660486), (44, -3100371623727), (45, -4707761783475), (50, 1280616183470), (52, 455146045136), (63, -1944050298079), (66, 813233840708), (68, -424538771132), (70, 882411417430), (75, 6461451288524), (78, 2919406723110), (98, -2029125143616), (99, 587154618330), (102, 188163694172), (105, 10800046720012), (110, 183336399571), (117, -301625487442), (125, -2349022537461), (130, 3272370104256), (147, -3025304537040), (153, 610907827132), (154, 2506820379187), (165, -3392786259577), (170, -3261310049290), (175, 1265833182071), (182, -4756799917612), (195, -2028513642541), (231, 698188878920), (238, 2335010614488), (242, -201871465928), (245, -4061397707981), (255, -813248756934), (275, 365377112817), (286, -236050696968), (325, -1677173977409), (343, 5144587063371), (357, -680769694212), (363, 77254806198), (374, -2098635537528), (385, -392787006577), (425, -482429156156), (455, 2256086665109), (539, 27409893760), (561, -842671447494), (595, 546611347338), (605, 2159304610638), (637, -1493809425174), (715, -893068208032), (833, 2053784853860), (847, -2159304610638), (935, 217472096120), (1001, 1493809425174), (1309, -2399010267492), (2057, 1257758728206)] := by
  change add (mul [(1, -301625487442)] (minor tbl 0x6416510)) (sumTerms tbl tail_45) = _
  rw [minor_44, value_45] <;> decide +kernel
private def tail_43 : List WeightedMinor := (0x5416510, [(1, 2650004959846)]) :: tail_44
private theorem value_43 : sumTerms tbl tail_43 = [(8, 488434354544), (12, 1746300951022), (18, 4968750140001), (20, -1950897660758), (27, 1975202984000), (28, 1609890891323), (30, 1384339513743), (42, -13716358620332), (44, -3100371623727), (45, -4707761783475), (50, 1280616183470), (52, 455146045136), (63, -4594055257925), (66, 813233840708), (68, -424538771132), (70, 882411417430), (75, 6461451288524), (78, 269401763264), (98, -2029125143616), (99, -2062850341516), (102, 188163694172), (105, 10800046720012), (110, 183336399571), (117, -301625487442), (125, -2349022537461), (130, 3272370104256), (147, 4924710342498), (153, 610907827132), (154, 2506820379187), (165, -3392786259577), (170, -3261310049290), (175, 1265833182071), (182, -4756799917612), (195, -2028513642541), (231, -1951816080926), (238, 2335010614488), (242, -201871465928), (245, -4061397707981), (255, -813248756934), (273, -2650004959846), (275, 365377112817), (286, -236050696968), (325, -1677173977409), (343, 5144587063371), (357, -680769694212), (363, 77254806198), (374, -2098635537528), (385, -392787006577), (425, -482429156156), (429, 2650004959846), (455, 2256086665109), (539, 27409893760), (561, -842671447494), (595, 546611347338), (605, 2159304610638), (637, -1493809425174), (715, -893068208032), (833, 2053784853860), (847, -2159304610638), (935, 217472096120), (1001, 1493809425174), (1309, -2399010267492), (2057, 1257758728206)] := by
  change add (mul [(1, 2650004959846)] (minor tbl 0x5416510)) (sumTerms tbl tail_44) = _
  rw [minor_43, value_44] <;> decide +kernel
private def tail_42 : List WeightedMinor := (0x6316510, [(1, -1217826091126)]) :: tail_43
private theorem value_42 : sumTerms tbl tail_42 = [(8, 488434354544), (12, 7835431406652), (18, 3750924048875), (20, -1950897660758), (27, 1975202984000), (28, 1609890891323), (30, -2269138759635), (42, -17369836893710), (44, -3100371623727), (45, -3489935692349), (50, 1280616183470), (52, 455146045136), (63, -3376229166799), (66, -404592250418), (68, -424538771132), (70, 882411417430), (75, 6461451288524), (78, 269401763264), (98, -2029125143616), (99, -2062850341516), (102, 188163694172), (105, 12017872811138), (110, 183336399571), (117, -301625487442), (125, -2349022537461), (130, 3272370104256), (147, 4924710342498), (153, 610907827132), (154, 2506820379187), (165, -4610612350703), (170, -3261310049290), (175, 1265833182071), (182, -4756799917612), (195, -2028513642541), (231, -1951816080926), (238, 2335010614488), (242, -201871465928), (245, -4061397707981), (255, -813248756934), (273, -2650004959846), (275, 365377112817), (286, -236050696968), (325, -1677173977409), (343, 5144587063371), (357, -680769694212), (363, 77254806198), (374, -2098635537528), (385, -392787006577), (425, -482429156156), (429, 2650004959846), (455, 2256086665109), (539, 27409893760), (561, -842671447494), (595, 546611347338), (605, 2159304610638), (637, -1493809425174), (715, -893068208032), (833, 2053784853860), (847, -2159304610638), (935, 217472096120), (1001, 1493809425174), (1309, -2399010267492), (2057, 1257758728206)] := by
  change add (mul [(1, -1217826091126)] (minor tbl 0x6316510)) (sumTerms tbl tail_43) = _
  rw [minor_42, value_43] <;> decide +kernel
private def tail_41 : List WeightedMinor := (0x5316510, [(1, -586305399344)]) :: tail_42
private theorem value_41 : sumTerms tbl tail_41 = [(8, -97871044800), (12, 8421736805996), (18, 3750924048875), (20, -1364592261414), (27, 1975202984000), (28, 2782501690011), (30, -2855444158979), (42, -17369836893710), (44, -1927760825039), (45, -3489935692349), (50, 1280616183470), (52, 455146045136), (63, -3376229166799), (66, -990897649762), (68, -424538771132), (70, -290199381258), (75, 6461451288524), (78, 269401763264), (98, -2615430542960), (99, -2062850341516), (102, 188163694172), (105, 12604178210482), (110, -989274399117), (117, -301625487442), (125, -2349022537461), (130, 3272370104256), (147, 4338404943154), (153, 610907827132), (154, 3679431177875), (165, -4024306951359), (170, -3261310049290), (175, 1265833182071), (182, -4756799917612), (195, -2028513642541), (231, -1365510681582), (238, 2335010614488), (242, -788176865272), (245, -3475092308637), (255, -813248756934), (273, -2650004959846), (275, 365377112817), (286, -236050696968), (325, -1677173977409), (343, 5144587063371), (357, -680769694212), (363, 77254806198), (374, -2098635537528), (385, -1565397805265), (425, -482429156156), (429, 2650004959846), (455, 2256086665109), (539, 27409893760), (561, -842671447494), (595, 546611347338), (605, 2745610009982), (637, -1493809425174), (715, -893068208032), (833, 2053784853860), (847, -2159304610638), (935, 217472096120), (1001, 1493809425174), (1309, -2399010267492), (2057, 1257758728206)] := by
  change add (mul [(1, -586305399344)] (minor tbl 0x5316510)) (sumTerms tbl tail_42) = _
  rw [minor_41, value_42] <;> decide +kernel
private def tail_40 : List WeightedMinor := (0x6216510, [(1, -726164258574)]) :: tail_41
private theorem value_40 : sumTerms tbl tail_40 = [(8, -97871044800), (12, 9874065323144), (18, 1572431273153), (20, -1364592261414), (27, 2701367242574), (28, 2782501690011), (30, 49212875317), (42, -18822165410858), (44, -1927760825039), (45, -4216099950923), (50, 1280616183470), (52, 455146045136), (63, -1923900649651), (66, -2443226166910), (68, -424538771132), (70, -290199381258), (75, 6461451288524), (78, 269401763264), (98, -2615430542960), (99, -2789014600090), (102, -538000564402), (105, 12604178210482), (110, -989274399117), (117, -301625487442), (125, -2349022537461), (130, 3272370104256), (147, 4338404943154), (153, 610907827132), (154, 3679431177875), (165, -4024306951359), (170, -3261310049290), (175, 1265833182071), (182, -4756799917612), (195, -2028513642541), (231, -1365510681582), (238, 2335010614488), (242, -788176865272), (245, -3475092308637), (255, -813248756934), (273, -2650004959846), (275, 365377112817), (286, -236050696968), (325, -1677173977409), (343, 5144587063371), (357, -1406933952786), (363, 77254806198), (374, -2098635537528), (385, -1565397805265), (425, -482429156156), (429, 2650004959846), (455, 2256086665109), (539, 27409893760), (561, -116507188920), (595, 546611347338), (605, 2745610009982), (637, -1493809425174), (715, -893068208032), (833, 2053784853860), (847, -2159304610638), (935, 217472096120), (1001, 1493809425174), (1309, -2399010267492), (2057, 1257758728206)] := by
  change add (mul [(1, -726164258574)] (minor tbl 0x6216510)) (sumTerms tbl tail_41) = _
  rw [minor_40, value_41] <;> decide +kernel
private def tail_39 : List WeightedMinor := (0x5216510, [(1, 1257758728206)]) :: tail_40
private theorem value_39 : sumTerms tbl tail_39 = [(8, -97871044800), (12, 11131824051350), (18, 2830190001359), (20, -1364592261414), (27, 2701367242574), (28, 2782501690011), (30, -1208545852889), (42, -22595441595476), (44, -1927760825039), (45, -4216099950923), (50, 1280616183470), (52, 455146045136), (63, -666141921445), (66, -4958743623322), (68, -1682297499338), (70, -290199381258), (75, 6461451288524), (78, 269401763264), (98, -2615430542960), (99, -4046773328296), (102, -538000564402), (105, 11346419482276), (110, -989274399117), (117, -301625487442), (125, -2349022537461), (130, 3272370104256), (147, 6853922399566), (153, 610907827132), (154, 3679431177875), (165, -2766548223153), (170, -3261310049290), (175, 1265833182071), (182, -4756799917612), (195, -2028513642541), (231, -5138786866200), (238, 4850528070900), (242, -788176865272), (245, -3475092308637), (255, -813248756934), (273, -2650004959846), (275, 365377112817), (286, -236050696968), (325, -1677173977409), (343, 5144587063371), (357, -1406933952786), (363, 1335013534404), (374, 416881918884), (385, -1565397805265), (425, -482429156156), (429, 2650004959846), (455, 2256086665109), (539, 27409893760), (561, -116507188920), (595, 546611347338), (605, 2745610009982), (637, -1493809425174), (715, -893068208032), (833, 796026125654), (847, -2159304610638), (935, 217472096120), (1001, 1493809425174), (1309, 116507188920)] := by
  change add (mul [(1, 1257758728206)] (minor tbl 0x5216510)) (sumTerms tbl tail_40) = _
  rw [minor_39, value_40] <;> decide +kernel
private def tail_38 : List WeightedMinor := (0x6416410, [(1, 1724021216106)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, -97871044800), (12, 7683781619138), (18, 9726274865783), (20, -1364592261414), (27, -4194717621850), (28, 2782501690011), (30, -1208545852889), (42, -15699356731052), (44, -1927760825039), (45, -4216099950923), (50, 1280616183470), (52, 455146045136), (63, 6229942942979), (66, -4958743623322), (68, -1682297499338), (70, -290199381258), (75, 6461451288524), (78, 269401763264), (98, -2615430542960), (99, -4046773328296), (102, -538000564402), (105, 11346419482276), (110, -989274399117), (117, -301625487442), (125, -2349022537461), (130, 3272370104256), (147, 3405879967354), (153, 610907827132), (154, 3679431177875), (165, -2766548223153), (170, -3261310049290), (175, 1265833182071), (182, -4756799917612), (195, -2028513642541), (231, -5138786866200), (238, 4850528070900), (242, -788176865272), (245, -3475092308637), (255, -813248756934), (273, -2650004959846), (275, 365377112817), (286, -236050696968), (325, -1677173977409), (343, 5144587063371), (357, -1406933952786), (363, 1335013534404), (374, 416881918884), (385, -1565397805265), (425, -482429156156), (429, 2650004959846), (455, 2256086665109), (539, 27409893760), (561, -116507188920), (595, 546611347338), (605, 2745610009982), (637, -1493809425174), (715, -893068208032), (833, 796026125654), (847, -2159304610638), (935, 217472096120), (1001, 1493809425174), (1309, 116507188920)] := by
  change add (mul [(1, 1724021216106)] (minor tbl 0x6416410)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x5416410, [(1, 912533314574)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, -97871044800), (12, 7683781619138), (18, 10638808180357), (20, -1364592261414), (27, -5107250936424), (28, 2782501690011), (30, -1208545852889), (42, -16611890045626), (44, -1927760825039), (45, -4216099950923), (50, 1280616183470), (52, 455146045136), (63, 8055009572127), (66, -4958743623322), (68, -1682297499338), (70, -290199381258), (75, 6461451288524), (78, 1181935077838), (98, -2615430542960), (99, -5871839957444), (102, -538000564402), (105, 11346419482276), (110, -989274399117), (117, 610907827132), (125, -2349022537461), (130, 3272370104256), (147, 4318413281928), (153, 610907827132), (154, 3679431177875), (165, -2766548223153), (170, -3261310049290), (175, 1265833182071), (182, -4756799917612), (195, -2028513642541), (231, -5138786866200), (238, 4850528070900), (242, -788176865272), (245, -3475092308637), (255, -813248756934), (273, -3562538274420), (275, 365377112817), (286, -236050696968), (325, -1677173977409), (343, 5144587063371), (357, -1406933952786), (363, 1335013534404), (374, 416881918884), (385, -1565397805265), (425, -482429156156), (429, 2650004959846), (455, 2256086665109), (539, 27409893760), (561, -116507188920), (595, 546611347338), (605, 2745610009982), (637, -1493809425174), (715, -893068208032), (833, 796026125654), (847, -2159304610638), (935, 217472096120), (1001, 1493809425174), (1309, 116507188920)] := by
  change add (mul [(1, 912533314574)] (minor tbl 0x5416410)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x6316410, [(1, 221058322872)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, -97871044800), (12, 7462723296266), (18, 11301983148973), (20, -1364592261414), (27, -5328309259296), (28, 2782501690011), (30, -545370884273), (42, -16390831722754), (44, -1927760825039), (45, -4658216596667), (50, 1280616183470), (52, 455146045136), (63, 8055009572127), (66, -5842976914810), (68, -1682297499338), (70, -290199381258), (75, 6461451288524), (78, 1181935077838), (98, -2615430542960), (99, -5650781634572), (102, -538000564402), (105, 11567477805148), (110, -989274399117), (117, 610907827132), (125, -2349022537461), (130, 3272370104256), (147, 4318413281928), (153, 610907827132), (154, 3679431177875), (165, -2766548223153), (170, -3261310049290), (175, 1265833182071), (182, -4756799917612), (195, -2028513642541), (231, -5138786866200), (238, 4850528070900), (242, -788176865272), (245, -3475092308637), (255, -813248756934), (273, -3562538274420), (275, 365377112817), (286, -236050696968), (325, -1677173977409), (343, 5144587063371), (357, -1406933952786), (363, 1335013534404), (374, 416881918884), (385, -1565397805265), (425, -482429156156), (429, 2650004959846), (455, 2256086665109), (539, 27409893760), (561, -116507188920), (595, 546611347338), (605, 2745610009982), (637, -1493809425174), (715, -893068208032), (833, 796026125654), (847, -2159304610638), (935, 217472096120), (1001, 1493809425174), (1309, 116507188920)] := by
  change add (mul [(1, 221058322872)] (minor tbl 0x6316410)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x5316410, [(1, 1201625771822)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, 1103754727022), (12, 6261097524444), (18, 12503608920795), (20, -2566218033236), (27, -5328309259296), (28, 379250146367), (30, 1857880659371), (42, -15189205950932), (44, -3129386596861), (45, -5859842368489), (50, 1280616183470), (52, 2858397588780), (63, 9256635343949), (66, -8246228458454), (68, -1682297499338), (70, 2113052162386), (75, 6461451288524), (78, 1181935077838), (98, -3817056314782), (99, -6852407406394), (102, -538000564402), (105, 10365852033326), (110, 212351372705), (117, 610907827132), (125, -2349022537461), (130, 869118560612), (147, 4318413281928), (153, 610907827132), (154, 4881056949697), (165, -2766548223153), (170, -3261310049290), (175, 1265833182071), (182, -4756799917612), (195, -826887870719), (231, -6340412638022), (238, 4850528070900), (242, -788176865272), (245, -2273466536815), (255, -813248756934), (273, -3562538274420), (275, 365377112817), (286, -236050696968), (325, -1677173977409), (343, 5144587063371), (357, -1406933952786), (363, 2536639306226), (374, 416881918884), (385, -2767023577087), (425, -482429156156), (429, 2650004959846), (455, 2256086665109), (539, 27409893760), (561, -116507188920), (595, 546611347338), (605, 2745610009982), (637, -1493809425174), (715, -893068208032), (833, 796026125654), (847, -2159304610638), (935, 217472096120), (1001, 1493809425174), (1309, 116507188920)] := by
  change add (mul [(1, 1201625771822)] (minor tbl 0x5316410)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x4316410, [(1, -2117102189280)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, -1013347462258), (12, 10495301903004), (18, 8269404542235), (20, -449115843956), (27, -7445411448576), (28, 4613454524927), (30, -4493425908469), (42, -10955001572372), (44, -3129386596861), (45, -1625637989929), (50, 1280616183470), (52, 2858397588780), (63, 11373737533229), (66, -6129126269174), (68, -1682297499338), (70, -2121152216174), (75, 6461451288524), (78, 1181935077838), (98, -5934158504062), (99, -4735305217114), (102, -538000564402), (105, 8248749844046), (110, 212351372705), (117, 610907827132), (125, -2349022537461), (130, 869118560612), (147, 4318413281928), (153, 610907827132), (154, 4881056949697), (165, -2766548223153), (170, -3261310049290), (175, 1265833182071), (182, -4756799917612), (195, -826887870719), (231, -8457514827302), (238, 4850528070900), (242, -788176865272), (245, -156364347535), (255, -813248756934), (273, -3562538274420), (275, 365377112817), (286, -236050696968), (325, -1677173977409), (343, 5144587063371), (357, -1406933952786), (363, 2536639306226), (374, 416881918884), (385, -2767023577087), (425, -482429156156), (429, 2650004959846), (455, 2256086665109), (539, 27409893760), (561, -116507188920), (595, 546611347338), (605, 2745610009982), (637, -1493809425174), (715, -893068208032), (833, 796026125654), (847, -2159304610638), (935, 217472096120), (1001, 1493809425174), (1309, 116507188920)] := by
  change add (mul [(1, -2117102189280)] (minor tbl 0x4316410)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x6216410, [(1, 301625487442)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, -1013347462258), (12, 9892050928120), (18, 9777531979445), (20, -449115843956), (27, -8350287910902), (28, 4613454524927), (30, -4493425908469), (42, -10351750597488), (44, -3129386596861), (45, -1625637989929), (50, 1280616183470), (52, 2858397588780), (63, 11675363020671), (66, -6129126269174), (68, -1682297499338), (70, -2121152216174), (75, 6461451288524), (78, -24566871930), (98, -5934158504062), (99, -4735305217114), (102, -236375076960), (105, 8248749844046), (110, 212351372705), (117, 912533314574), (125, -2349022537461), (130, 869118560612), (147, 4318413281928), (153, 912533314574), (154, 4881056949697), (165, -2766548223153), (170, -3261310049290), (175, 1265833182071), (182, -4756799917612), (195, -826887870719), (231, -8457514827302), (238, 4850528070900), (242, -788176865272), (245, -156364347535), (255, -813248756934), (273, -3562538274420), (275, 365377112817), (286, -236050696968), (325, -1677173977409), (343, 5144587063371), (357, -1708559440228), (363, 2536639306226), (374, 416881918884), (385, -2767023577087), (425, -482429156156), (429, 2650004959846), (455, 2256086665109), (539, 27409893760), (561, -116507188920), (595, 546611347338), (605, 2745610009982), (637, -1493809425174), (715, -893068208032), (833, 796026125654), (847, -2159304610638), (935, 217472096120), (1001, 1493809425174), (1309, 116507188920)] := by
  change add (mul [(1, 301625487442)] (minor tbl 0x6216410)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x5216410, [(1, 116507188920)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, -1013347462258), (12, 10008558117040), (18, 9777531979445), (20, -449115843956), (27, -8350287910902), (28, 4613454524927), (30, -4493425908469), (42, -10701272164248), (44, -3129386596861), (45, -1625637989929), (50, 1280616183470), (52, 2858397588780), (63, 12024884587431), (66, -6245633458094), (68, -1798804688258), (70, -2121152216174), (75, 6461451288524), (78, 208447505910), (98, -5934158504062), (99, -5084826783874), (102, -119867888040), (105, 8248749844046), (110, 212351372705), (117, 912533314574), (125, -2349022537461), (130, 869118560612), (147, 4201906093008), (153, 912533314574), (154, 4881056949697), (165, -2766548223153), (170, -3261310049290), (175, 1265833182071), (182, -4756799917612), (195, -826887870719), (231, -8341007638382), (238, 5083542448740), (242, -788176865272), (245, -156364347535), (255, -813248756934), (273, -3679045463340), (275, 365377112817), (286, -236050696968), (325, -1677173977409), (343, 5144587063371), (357, -1825066629148), (363, 2536639306226), (374, 533389107804), (385, -2767023577087), (425, -482429156156), (429, 2766512148766), (442, -233014377840), (455, 2256086665109), (539, 27409893760), (595, 546611347338), (605, 2745610009982), (637, -1493809425174), (715, -893068208032), (833, 912533314574), (847, -2159304610638), (935, 217472096120), (1001, 1493809425174)] := by
  change add (mul [(1, 116507188920)] (minor tbl 0x5216410)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x4216410, [(1, 912533314574)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -1013347462258), (12, 10921091431614), (18, 7952465350297), (20, -449115843956), (27, -5612687967180), (28, 4613454524927), (30, -4493425908469), (42, -12526338793396), (44, -3129386596861), (45, -1625637989929), (50, 1280616183470), (52, 2858397588780), (63, 8374751329135), (66, -6245633458094), (68, -2711338002832), (70, -2121152216174), (75, 6461451288524), (78, -704085808664), (98, -5934158504062), (99, -5084826783874), (102, 1705198741108), (105, 8248749844046), (110, 212351372705), (125, -2349022537461), (130, 869118560612), (147, 5114439407582), (154, 4881056949697), (165, -2766548223153), (170, -3261310049290), (175, 1265833182071), (182, -4756799917612), (195, -826887870719), (231, -8341007638382), (238, 6908609077888), (242, -788176865272), (245, -156364347535), (255, -813248756934), (273, -2766512148766), (275, 365377112817), (286, -236050696968), (325, -1677173977409), (343, 5144587063371), (363, 2536639306226), (374, 533389107804), (385, -2767023577087), (425, -482429156156), (429, 2766512148766), (442, -233014377840), (455, 2256086665109), (539, 27409893760), (595, 546611347338), (605, 2745610009982), (637, -1493809425174), (715, -893068208032), (847, -2159304610638), (935, 217472096120), (1001, 1493809425174)] := by
  change add (mul [(1, 912533314574)] (minor tbl 0x4216410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x6315410, [(1, -2709680279028)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, -1013347462258), (12, 8211411152586), (18, 2533104792241), (20, -449115843956), (27, -5612687967180), (28, 4613454524927), (30, -4493425908469), (42, -7106978235340), (44, -3129386596861), (45, 1084042289099), (50, 1280616183470), (52, 2858397588780), (63, 8374751329135), (66, -3535953179066), (68, -2711338002832), (70, -2121152216174), (75, 6461451288524), (78, -704085808664), (98, -5934158504062), (99, -2375146504846), (102, 1705198741108), (105, 2829389285990), (110, 212351372705), (125, -2349022537461), (130, 869118560612), (147, 2404759128554), (154, 4881056949697), (165, -56867944125), (170, -3261310049290), (175, 1265833182071), (182, -4756799917612), (195, -826887870719), (231, -5631327359354), (238, 6908609077888), (242, -788176865272), (245, -156364347535), (255, -813248756934), (273, -2766512148766), (275, 365377112817), (286, -236050696968), (325, -1677173977409), (343, 5144587063371), (363, -173040972802), (374, 533389107804), (385, -2767023577087), (425, -482429156156), (429, 2766512148766), (442, -233014377840), (455, 2256086665109), (539, 27409893760), (595, 546611347338), (605, 2745610009982), (637, -1493809425174), (715, -893068208032), (847, -2159304610638), (935, 217472096120), (1001, 1493809425174)] := by
  change add (mul [(1, -2709680279028)] (minor tbl 0x6315410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x4315410, [(1, -77932232121)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -935415230137), (12, 8133478920465), (18, 2533104792241), (20, -449115843956), (27, -5612687967180), (28, 4379657828564), (30, -4493425908469), (42, -7262842699582), (44, -3207318828982), (45, 1084042289099), (50, 1280616183470), (52, 2858397588780), (63, 8374751329135), (66, -3535953179066), (68, -2711338002832), (70, -2043219984053), (75, 6461451288524), (78, -548221344422), (98, -5700361807699), (99, -2453078736967), (102, 1705198741108), (105, 2907321518111), (110, 134419140584), (125, -2349022537461), (130, 947050792733), (147, 2482691360675), (154, 5036921413939), (165, 21064287996), (170, -3261310049290), (175, 1265833182071), (182, -4756799917612), (195, -904820102840), (231, -5631327359354), (238, 6908609077888), (242, -710244633151), (245, -390161043898), (255, -813248756934), (273, -2766512148766), (275, 365377112817), (286, -391915161210), (325, -1677173977409), (343, 5066654831250), (363, -95108740681), (374, 533389107804), (385, -2689091344966), (425, -482429156156), (429, 2766512148766), (442, -233014377840), (455, 2334018897230), (539, 105342125881), (595, 546611347338), (605, 2745610009982), (637, -1493809425174), (715, -893068208032), (847, -2237236842759), (935, 217472096120), (1001, 1493809425174)] := by
  change add (mul [(1, -77932232121)] (minor tbl 0x4315410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x6215410, [(1, -4260321573940)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -935415230137), (12, 8133478920465), (18, -1727216781699), (20, -449115843956), (27, -1352366393240), (28, 4379657828564), (30, -8753747482409), (42, -3002521125642), (44, -3207318828982), (45, -3176279284841), (50, 1280616183470), (52, 2858397588780), (63, -145891818745), (66, -3535953179066), (68, -2711338002832), (70, -2043219984053), (75, 6461451288524), (78, 3712100229518), (98, -5700361807699), (99, 6067564410913), (102, 1705198741108), (105, 7167643092051), (110, 134419140584), (125, -2349022537461), (130, 947050792733), (147, -1777630213265), (154, 5036921413939), (165, 21064287996), (170, -3261310049290), (175, 1265833182071), (182, -4756799917612), (195, -904820102840), (231, -5631327359354), (238, 6908609077888), (242, -710244633151), (245, -390161043898), (255, -813248756934), (273, 1493809425174), (275, 365377112817), (286, -391915161210), (325, -1677173977409), (343, 5066654831250), (363, -95108740681), (374, 533389107804), (385, -2689091344966), (425, -482429156156), (429, -1493809425174), (442, -233014377840), (455, 2334018897230), (539, 105342125881), (595, 546611347338), (605, 2745610009982), (637, -1493809425174), (715, -893068208032), (847, -2237236842759), (935, 217472096120), (1001, 1493809425174)] := by
  change add (mul [(1, -4260321573940)] (minor tbl 0x6215410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x4215410, [(1, -1493809425174)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -935415230137), (12, 8133478920465), (18, -233407356525), (20, 1044693581218), (27, -2846175818414), (28, 4379657828564), (30, -11741366332757), (42, -5990139975990), (44, -3207318828982), (45, -1682469859667), (50, 1280616183470), (52, -129221261568), (63, 4335536456777), (66, -3535953179066), (68, -2711338002832), (70, -5030838834401), (75, 6461451288524), (78, 9687337930214), (98, -4206552382525), (99, 3079945560565), (102, 1705198741108), (105, 4180024241703), (110, 134419140584), (125, -2349022537461), (130, 947050792733), (147, -3271439638439), (154, 5036921413939), (165, 21064287996), (170, -3261310049290), (175, 1265833182071), (182, -275371642090), (195, -904820102840), (231, -2643708509006), (238, 6908609077888), (242, -710244633151), (245, 1103648381276), (255, -813248756934), (275, 365377112817), (286, 1101894263964), (325, -1677173977409), (338, -2987618850348), (343, 3572845406076), (363, -95108740681), (374, 533389107804), (385, -2689091344966), (425, -482429156156), (442, -233014377840), (455, 2334018897230), (539, 105342125881), (595, 546611347338), (605, 2745610009982), (715, -893068208032), (847, -2237236842759), (935, 217472096120)] := by
  change add (mul [(1, -1493809425174)] (minor tbl 0x4215410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x6316310, [(1, 123584005805)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -1182583241747), (12, 8133478920465), (18, -233407356525), (20, 1539029604438), (27, -2846175818414), (28, 4379657828564), (30, -10999862297927), (42, -5990139975990), (44, -3207318828982), (45, -1929637871277), (50, 1033448171860), (52, -129221261568), (63, 4335536456777), (66, -3535953179066), (68, -2711338002832), (70, -5030838834401), (75, 6461451288524), (78, 9687337930214), (98, -4206552382525), (99, 3079945560565), (102, 1705198741108), (105, 4180024241703), (110, 134419140584), (125, -2349022537461), (130, 947050792733), (147, -3271439638439), (154, 5036921413939), (165, 21064287996), (170, -3261310049290), (175, 1265833182071), (182, -275371642090), (195, -904820102840), (231, -2643708509006), (238, 6908609077888), (242, -710244633151), (245, 1103648381276), (255, -813248756934), (275, 365377112817), (286, 1101894263964), (325, -1677173977409), (338, -2987618850348), (343, 3572845406076), (363, -95108740681), (374, 533389107804), (385, -2689091344966), (425, -482429156156), (442, -233014377840), (455, 2334018897230), (539, 105342125881), (595, 546611347338), (605, 2745610009982), (715, -893068208032), (847, -2237236842759), (935, 217472096120)] := by
  change add (mul [(1, 123584005805)] (minor tbl 0x6316310)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5316310, [(1, 1057010110402)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 931436979057), (12, 8133478920465), (18, -233407356525), (20, -1632000726768), (27, -2846175818414), (28, 2265637607760), (30, -7828831966721), (42, -5990139975990), (44, -3207318828982), (45, -1929637871277), (50, 2090458282262), (52, -129221261568), (63, 4335536456777), (66, -3535953179066), (68, -2711338002832), (70, -1859808503195), (75, 5404441178122), (78, 9687337930214), (98, -4206552382525), (99, 3079945560565), (102, 1705198741108), (105, 5237034352105), (110, -922590969818), (125, -2349022537461), (130, 947050792733), (147, -3271439638439), (154, 5036921413939), (165, -2092955932808), (170, -3261310049290), (175, 208823071669), (182, -275371642090), (195, -904820102840), (231, -2643708509006), (238, 6908609077888), (242, -710244633151), (245, 1103648381276), (255, -813248756934), (275, 1422387223219), (286, 1101894263964), (325, -1677173977409), (338, -2987618850348), (343, 3572845406076), (363, -95108740681), (374, 533389107804), (385, -2689091344966), (425, -482429156156), (442, -233014377840), (455, 2334018897230), (539, 105342125881), (595, 546611347338), (605, 2745610009982), (715, -893068208032), (847, -2237236842759), (935, 217472096120)] := by
  change add (mul [(1, 1057010110402)] (minor tbl 0x5316310)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x4316310, [(1, 2995343115348)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 931436979057), (12, 2142792689769), (18, -233407356525), (20, -4627343842116), (27, -2846175818414), (28, 2265637607760), (30, 7147883610019), (42, -5990139975990), (44, 2783367401714), (45, 1065705244071), (50, 5085801397610), (52, -129221261568), (63, 4335536456777), (66, -3535953179066), (68, -2711338002832), (70, -4855151618543), (75, -586245052574), (78, 9687337930214), (98, -4206552382525), (99, 3079945560565), (102, 1705198741108), (105, -753651878591), (110, -6913277200514), (125, -2349022537461), (130, 947050792733), (147, -3271439638439), (154, 5036921413939), (165, 902387182540), (170, -3261310049290), (175, 3204166187017), (182, -275371642090), (195, -904820102840), (231, -2643708509006), (238, 6908609077888), (242, -710244633151), (245, 1103648381276), (255, -813248756934), (275, 1422387223219), (286, 1101894263964), (325, -1677173977409), (338, -2987618850348), (343, 3572845406076), (363, -95108740681), (374, 533389107804), (385, -2689091344966), (425, -482429156156), (442, -233014377840), (455, 2334018897230), (539, 105342125881), (595, 546611347338), (605, 2745610009982), (715, -893068208032), (847, -2237236842759), (935, 217472096120)] := by
  change add (mul [(1, 2995343115348)] (minor tbl 0x4316310)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x6216310, [(1, 49165313476)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 931436979057), (12, 1995296749341), (18, -36746102621), (20, -4627343842116), (27, -2895341131890), (28, 2265637607760), (30, 7393710177399), (42, -6186801229894), (44, 2783367401714), (45, 967374617119), (50, 5085801397610), (52, -129221261568), (63, 4384701770253), (66, -3535953179066), (68, -2613007375880), (70, -4855151618543), (75, -586245052574), (78, 9687337930214), (98, -4206552382525), (99, 3079945560565), (102, 1705198741108), (105, -753651878591), (110, -6913277200514), (125, -2349022537461), (130, 947050792733), (147, -3271439638439), (154, 5036921413939), (165, 902387182540), (170, -3359640676242), (175, 3204166187017), (182, -275371642090), (195, -904820102840), (231, -2643708509006), (238, 6908609077888), (242, -710244633151), (245, 1103648381276), (255, -764083443458), (275, 1422387223219), (286, 1101894263964), (325, -1677173977409), (338, -2987618850348), (343, 3572845406076), (363, -95108740681), (374, 533389107804), (385, -2689091344966), (425, -482429156156), (442, -233014377840), (455, 2334018897230), (539, 105342125881), (595, 546611347338), (605, 2745610009982), (715, -893068208032), (847, -2237236842759), (935, 217472096120)] := by
  change add (mul [(1, 49165313476)] (minor tbl 0x6216310)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5216310, [(1, -217472096120)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 931436979057), (12, 1342880460981), (18, -254218198741), (20, -4627343842116), (27, -2895341131890), (28, 2265637607760), (30, 7611182273519), (42, -5316912845414), (44, 2783367401714), (45, 967374617119), (50, 5085801397610), (52, -129221261568), (63, 4167229674133), (66, -3535953179066), (68, -2178063183640), (70, -4855151618543), (75, -586245052574), (78, 9687337930214), (98, -4206552382525), (99, 3297417656685), (102, 1705198741108), (105, -1188596070831), (110, -6913277200514), (125, -2349022537461), (130, 947050792733), (147, -3053967542319), (154, 5036921413939), (165, 1337331374780), (170, -3577112772362), (175, 3204166187017), (182, -275371642090), (195, -904820102840), (231, -2861180605126), (238, 6473664885648), (242, -710244633151), (245, 1103648381276), (255, -764083443458), (275, 1422387223219), (286, 1101894263964), (325, -1677173977409), (338, -2987618850348), (343, 3572845406076), (363, -95108740681), (374, 533389107804), (385, -2689091344966), (425, -482429156156), (442, -233014377840), (455, 2334018897230), (539, 105342125881), (595, 764083443458), (605, 2745610009982), (715, -893068208032), (847, -2237236842759)] := by
  change add (mul [(1, -217472096120)] (minor tbl 0x5216310)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x4216310, [(1, -764083443458)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 931436979057), (12, 1342880460981), (18, 1273948688175), (20, -4627343842116), (27, -3659424575348), (28, 2265637607760), (30, 8375265716977), (42, -4552829401956), (44, 2783367401714), (45, -560792269797), (50, 5085801397610), (52, -129221261568), (63, 5695396561049), (66, -5828203509440), (68, -2178063183640), (70, -4855151618543), (75, -586245052574), (78, 9687337930214), (98, -4206552382525), (99, 3297417656685), (102, 177031854192), (105, 339570816085), (110, -6913277200514), (125, -2349022537461), (130, 947050792733), (147, -3818050985777), (154, 5036921413939), (165, 1337331374780), (170, -4341196215820), (175, 3204166187017), (182, -275371642090), (195, -904820102840), (231, -2861180605126), (238, 6473664885648), (242, -710244633151), (245, 1103648381276), (275, 1422387223219), (286, 1101894263964), (325, -1677173977409), (338, -2987618850348), (343, 3572845406076), (363, -95108740681), (374, 2061555994720), (385, -2689091344966), (425, -482429156156), (442, -233014377840), (455, 2334018897230), (539, 105342125881), (605, 2745610009982), (715, -893068208032), (847, -2237236842759)] := by
  change add (mul [(1, -764083443458)] (minor tbl 0x4216310)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x3216310, [(1, -482429156156)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 931436979057), (12, 378022148669), (18, 1273948688175), (20, -5109772998272), (27, -3659424575348), (28, 3230495920072), (30, 12234698966225), (42, -4552829401956), (44, 2783367401714), (45, -1043221425953), (50, 5568230553766), (52, -129221261568), (63, 5695396561049), (66, -5828203509440), (68, -2178063183640), (70, -5820009930855), (75, -1551103364886), (78, 9687337930214), (98, -4206552382525), (99, 3297417656685), (102, 177031854192), (105, 821999972241), (110, -6913277200514), (125, -2349022537461), (130, 947050792733), (147, -3818050985777), (154, 5036921413939), (165, 1337331374780), (170, -6270912840444), (175, 3204166187017), (182, -275371642090), (195, -904820102840), (231, -2861180605126), (238, 6473664885648), (242, -710244633151), (245, 1103648381276), (275, 1422387223219), (286, 1101894263964), (325, -1677173977409), (338, -2987618850348), (343, 3572845406076), (363, -95108740681), (374, 2061555994720), (385, -2689091344966), (442, -233014377840), (455, 2334018897230), (539, 105342125881), (605, 2745610009982), (715, -893068208032), (847, -2237236842759)] := by
  change add (mul [(1, -482429156156)] (minor tbl 0x3216310)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x5315310, [(1, 454743673935)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 21949631187), (12, 378022148669), (18, 1273948688175), (20, -5109772998272), (27, -3659424575348), (28, 5049470615812), (30, 12234698966225), (42, -4552829401956), (44, 2783367401714), (45, -1043221425953), (50, 5568230553766), (52, -129221261568), (63, 5695396561049), (66, -5828203509440), (68, -2178063183640), (70, -5820009930855), (75, -1551103364886), (78, 9687337930214), (98, -5116039730395), (99, 3297417656685), (102, 177031854192), (105, 821999972241), (110, -4184815156904), (125, -2349022537461), (130, 947050792733), (147, -3818050985777), (154, 5036921413939), (165, 1337331374780), (170, -6270912840444), (175, 3204166187017), (182, -275371642090), (195, -904820102840), (231, -2861180605126), (238, 6473664885648), (242, -710244633151), (245, 1103648381276), (275, 512899875349), (286, 1101894263964), (325, -1677173977409), (338, -2987618850348), (343, 3572845406076), (363, -95108740681), (374, 2061555994720), (385, -1779603997096), (442, -233014377840), (455, 2334018897230), (539, 105342125881), (605, 1836122662112), (715, -893068208032), (847, -2237236842759)] := by
  change add (mul [(1, 454743673935)] (minor tbl 0x5315310)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x4315310, [(1, 401114180647)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 21949631187), (12, 1180250509963), (18, 1273948688175), (20, -5510887178919), (27, -3659424575348), (28, 5049470615812), (30, 12234698966225), (42, -5355057763250), (44, 1981139040420), (45, -1043221425953), (50, 5568230553766), (52, -129221261568), (63, 5695396561049), (66, -5828203509440), (68, -2178063183640), (70, -4215553208267), (75, -1551103364886), (78, 9687337930214), (98, -5116039730395), (99, 3297417656685), (102, 177031854192), (105, 821999972241), (110, -2981472614963), (125, -2349022537461), (130, -657405929855), (147, -3818050985777), (154, 5839149775233), (165, 1738445555427), (170, -6270912840444), (175, 2803052006370), (182, -275371642090), (195, -904820102840), (231, -2861180605126), (238, 6473664885648), (242, -710244633151), (245, 1504762561923), (275, 111785694702), (286, 1101894263964), (325, -1276059796762), (338, -2987618850348), (343, 3572845406076), (363, -95108740681), (374, 2061555994720), (385, -2982946539037), (442, -233014377840), (455, 2334018897230), (539, 105342125881), (605, 2237236842759), (715, -893068208032), (847, -2237236842759)] := by
  change add (mul [(1, 401114180647)] (minor tbl 0x4315310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x6215310, [(1, 3822069921042)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 3844019552229), (12, -6463889332121), (18, 5096018609217), (20, -1688817257877), (27, -3659424575348), (28, 1227400694770), (30, 23700908729351), (42, -9177127684292), (44, -1840930880622), (45, -4865291346995), (50, -2075909288318), (52, -129221261568), (63, 9517466482091), (66, -5828203509440), (68, -2178063183640), (70, -393483287225), (75, 2270966556156), (78, 9687337930214), (98, -5116039730395), (99, -524652264357), (102, 177031854192), (105, 821999972241), (110, 840597306079), (125, -2349022537461), (130, -657405929855), (147, -7640120906819), (154, 5839149775233), (165, -2083624365615), (170, -6270912840444), (175, 2803052006370), (182, -275371642090), (195, -904820102840), (231, 960889315916), (238, 6473664885648), (242, -710244633151), (245, 1504762561923), (275, 111785694702), (286, 1101894263964), (325, -1276059796762), (338, -2987618850348), (343, 3572845406076), (363, -95108740681), (374, 2061555994720), (385, -2982946539037), (442, -233014377840), (455, 2334018897230), (539, 105342125881), (605, 2237236842759), (715, -893068208032), (847, -2237236842759)] := by
  change add (mul [(1, 3822069921042)] (minor tbl 0x6215310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x5215310, [(1, 2237236842759)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 1606782709470), (12, -4226652489362), (18, 5096018609217), (20, -6163290943395), (27, -3659424575348), (28, 7939111223047), (30, 21463671886592), (42, -9177127684292), (44, 396305962137), (45, -4865291346995), (50, 161327554441), (52, -129221261568), (63, 9517466482091), (66, -1353729823922), (68, -2178063183640), (70, 4080990398293), (75, 2270966556156), (78, 9687337930214), (98, -11827750258672), (99, -524652264357), (102, 177031854192), (105, 3059236815000), (110, 3077834148838), (125, -2349022537461), (130, -657405929855), (147, -9877357749578), (154, -872560753044), (165, -4320861208374), (170, -6270912840444), (175, 565815163611), (182, -275371642090), (195, -904820102840), (231, 5435363001434), (238, 6473664885648), (242, -710244633151), (245, 1504762561923), (275, 2349022537461), (286, 1101894263964), (325, -1276059796762), (338, -2987618850348), (343, 5810082248835), (363, -2332345583440), (374, 2061555994720), (385, -745709696278), (442, -233014377840), (455, 2334018897230), (539, -4369131559637), (715, -893068208032)] := by
  change add (mul [(1, 2237236842759)] (minor tbl 0x5215310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x4215310, [(1, 3476063351605)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 1606782709470), (12, -4226652489362), (18, 1619955257612), (20, -6163290943395), (27, -3659424575348), (28, 11415174574652), (30, 24939735238197), (42, -9177127684292), (44, -3079757389468), (45, -1389227995390), (50, 3637390906046), (52, -129221261568), (63, 6041403130486), (66, 5598396879288), (68, -2178063183640), (70, 7557053749898), (75, -1205096795449), (78, 2735211227004), (98, -18779876961882), (99, 2951411087248), (102, 177031854192), (105, -416826536605), (110, -3874292554372), (125, -2349022537461), (130, -4133469281460), (147, -2925231046368), (154, -872560753044), (165, -844797856769), (170, -6270912840444), (175, 4041878515216), (182, 6676755061120), (195, -904820102840), (231, -1516763701776), (238, 6473664885648), (242, 2765818718454), (245, 1504762561923), (275, 2349022537461), (286, 1101894263964), (325, -1276059796762), (338, -2987618850348), (343, 2334018897230), (363, -2332345583440), (374, 2061555994720), (385, -4221773047883), (442, -233014377840), (455, 2334018897230), (539, -893068208032), (715, -893068208032)] := by
  change add (mul [(1, 3476063351605)] (minor tbl 0x4215310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x3215310, [(1, -2349022537461)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 1606782709470), (12, 471392585560), (18, 1619955257612), (20, -8512313480856), (27, -3659424575348), (28, 6717129499730), (30, 31986802850580), (42, -13875172759214), (44, -3079757389468), (45, -1389227995390), (50, -5758699243798), (52, -129221261568), (63, 6041403130486), (66, 5598396879288), (68, -2178063183640), (70, 12255098824820), (75, -3554119332910), (78, 2735211227004), (98, -14081831886960), (99, 2951411087248), (102, 177031854192), (105, 1932196000856), (110, 823752520550), (130, -4133469281460), (147, -2925231046368), (154, -872560753044), (165, -3193820394230), (170, -6270912840444), (175, 4041878515216), (182, 6676755061120), (195, -904820102840), (231, -1516763701776), (238, 6473664885648), (242, 2765818718454), (245, -844259975538), (286, 1101894263964), (325, -1276059796762), (338, -2987618850348), (343, 2334018897230), (363, -2332345583440), (374, 2061555994720), (385, -1872750510422), (442, -233014377840), (455, 2334018897230), (539, -893068208032), (715, -893068208032)] := by
  change add (mul [(1, -2349022537461)] (minor tbl 0x3215310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4314310, [(1, 1382909359227)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 1606782709470), (12, 471392585560), (18, -1145863460842), (20, -11278132199310), (27, -3659424575348), (28, 6717129499730), (30, 34752621569034), (42, -13875172759214), (44, -3079757389468), (45, -1389227995390), (50, -5758699243798), (52, -129221261568), (63, 6041403130486), (66, 11130034316196), (68, -2178063183640), (70, 17786736261728), (75, -3554119332910), (78, 2735211227004), (98, -14081831886960), (99, 2951411087248), (102, 177031854192), (105, 4698014719310), (110, 3589571239004), (130, -4133469281460), (147, -2925231046368), (154, -872560753044), (165, -5959639112684), (170, -6270912840444), (175, 1276059796762), (182, 6676755061120), (195, -904820102840), (231, -1516763701776), (238, 6473664885648), (245, -3610078693992), (286, 1101894263964), (325, -1276059796762), (338, -2987618850348), (343, 2334018897230), (363, -2332345583440), (374, 2061555994720), (385, 893068208032), (442, -233014377840), (455, 2334018897230), (539, -893068208032), (715, -893068208032)] := by
  change add (mul [(1, 1382909359227)] (minor tbl 0x4314310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x6214310, [(1, -536130586358)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 1070652123112), (12, 2079784344634), (18, -1681994047200), (20, -10742001612952), (27, -4195555161706), (28, 7253260086088), (30, 32608099223602), (42, -13339042172856), (44, -3079757389468), (45, -853097409032), (50, -5758699243798), (52, -1201482434284), (63, 7113664303202), (66, 11130034316196), (68, -2178063183640), (70, 17250605675370), (75, -3554119332910), (78, 2735211227004), (98, -14081831886960), (99, 2951411087248), (102, 177031854192), (105, 5234145305668), (110, 3589571239004), (130, -3061208108744), (147, -3461361632726), (154, -872560753044), (165, -5959639112684), (170, -6270912840444), (175, 1276059796762), (182, 6676755061120), (195, -1440950689198), (231, -1516763701776), (238, 6473664885648), (245, -3610078693992), (286, 1101894263964), (325, -1276059796762), (338, -2987618850348), (343, 2334018897230), (363, -2332345583440), (374, 2061555994720), (385, 893068208032), (442, -233014377840), (455, 2334018897230), (539, -893068208032), (715, -893068208032)] := by
  change add (mul [(1, -536130586358)] (minor tbl 0x6214310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x5214310, [(1, 893068208032)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 177583915080), (12, 3865920760698), (18, -788925839168), (20, -10742001612952), (27, -4195555161706), (28, 9932464710184), (30, 31715031015570), (42, -15125178588920), (44, -3079757389468), (45, -853097409032), (50, -5758699243798), (52, -2987618850348), (63, 6220596095170), (66, 12023102524228), (68, -2178063183640), (70, 17250605675370), (75, -3554119332910), (78, 949074810940), (98, -16761036511056), (99, 3844479295280), (102, 177031854192), (105, 6127213513700), (110, 4482639447036), (130, -3061208108744), (147, -1675225216662), (154, -1765628961076), (165, -6852707320716), (170, -6270912840444), (175, 1276059796762), (182, 10249027893248), (195, -1440950689198), (231, -3302900117840), (238, 6473664885648), (245, -2717010485960), (286, 1101894263964), (325, -1276059796762), (338, -2987618850348), (343, 1440950689198), (363, -2332345583440), (374, 2061555994720), (442, -233014377840), (455, 1440950689198)] := by
  change add (mul [(1, 893068208032)] (minor tbl 0x5214310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4214310, [(1, -1440950689198)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 177583915080), (12, 3865920760698), (18, 652024850030), (20, -10742001612952), (27, -2754604472508), (28, 8491514020986), (30, 33155981704768), (42, -13684227899722), (44, -1638806700270), (45, -2294048098230), (50, -5758699243798), (52, -2987618850348), (63, 1897744027576), (66, 7700250456634), (68, -2178063183640), (70, 15809654986172), (75, -3554119332910), (78, -1932826567456), (98, -13879135132660), (99, 3844479295280), (102, 177031854192), (105, 6127213513700), (110, 4482639447036), (130, -4502158797942), (147, 2647626850932), (154, -3206579650274), (165, -6852707320716), (170, -6270912840444), (175, 1276059796762), (182, 10249027893248), (231, -3302900117840), (238, 6473664885648), (245, -1276059796762), (286, 3983795642360), (325, -1276059796762), (338, -2987618850348), (363, -2332345583440), (374, 2061555994720), (442, -233014377840)] := by
  change add (mul [(1, -1440950689198)] (minor tbl 0x4214310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x3214310, [(1, -1276059796762)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 177583915080), (12, 3865920760698), (18, -1900094743494), (20, -13294121206476), (27, -2754604472508), (28, 8491514020986), (30, 38260220891816), (42, -11132108306198), (44, -1638806700270), (45, -1017988301468), (50, -5758699243798), (52, -2987618850348), (63, 1897744027576), (66, 10252370050158), (68, -2178063183640), (70, 19637834376458), (75, -4830179129672), (78, -1932826567456), (98, -13879135132660), (99, 3844479295280), (102, 177031854192), (105, 3575093920176), (110, 5758699243798), (130, -9606397984990), (147, 2647626850932), (154, -5758699243798), (165, -6852707320716), (170, -6270912840444), (182, 10249027893248), (231, -3302900117840), (238, 6473664885648), (286, 3983795642360), (338, -2987618850348), (363, -2332345583440), (374, 2061555994720), (442, -233014377840)] := by
  change add (mul [(1, -1276059796762)] (minor tbl 0x3214310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x5216210, [(1, -2061555994720)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 177583915080), (12, 1804364765978), (18, 161461251226), (20, -13294121206476), (27, -2754604472508), (28, 8491514020986), (30, 32075552907656), (42, -7008996316758), (44, -1638806700270), (45, -1017988301468), (50, -5758699243798), (52, -2987618850348), (63, -2225367961864), (66, 12313926044878), (68, -116507188920), (70, 19637834376458), (75, -4830179129672), (78, -1932826567456), (98, -13879135132660), (99, 7967591284720), (102, -3946080135248), (105, 3575093920176), (110, 5758699243798), (130, -9606397984990), (147, 2647626850932), (154, -5758699243798), (165, -6852707320716), (170, -2147800851004), (182, 10249027893248), (231, -3302900117840), (238, 4412108890928), (286, 3983795642360), (338, -2987618850348), (363, -2332345583440), (442, -233014377840)] := by
  change add (mul [(1, -2061555994720)] (minor tbl 0x5216210)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x4216210, [(1, -116507188920)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 177583915080), (12, 1687857577058), (18, 510982817986), (20, -13294121206476), (27, -2987618850348), (28, 8491514020986), (30, 32075552907656), (42, -6892489127838), (44, -1638806700270), (45, -1017988301468), (50, -5758699243798), (52, -2987618850348), (63, -1992353584024), (66, 12313926044878), (70, 19637834376458), (75, -4830179129672), (78, -2282348134216), (98, -13879135132660), (99, 7967591284720), (102, -4295601702008), (105, 3575093920176), (110, 5758699243798), (130, -9606397984990), (147, 2647626850932), (154, -5758699243798), (165, -6852707320716), (170, -2147800851004), (182, 10249027893248), (231, -3302900117840), (238, 4295601702008), (286, 3983795642360), (338, -2987618850348), (363, -2332345583440)] := by
  change add (mul [(1, -116507188920)] (minor tbl 0x4216210)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x3216210, [(1, 2147800851004)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, -1970216935924), (12, 10279060981074), (18, -5932419735026), (20, -11146320355472), (27, -2987618850348), (28, 8491514020986), (30, 19188747801632), (42, -449086574826), (44, -1638806700270), (45, 3277613400540), (50, -5758699243798), (52, -2987618850348), (63, -1992353584024), (66, 12313926044878), (70, 19637834376458), (75, -4830179129672), (78, -2282348134216), (98, -13879135132660), (99, 7967591284720), (105, 3575093920176), (110, 5758699243798), (130, -9606397984990), (147, 2647626850932), (154, -5758699243798), (165, -6852707320716), (182, 10249027893248), (231, -3302900117840), (286, 3983795642360), (338, -2987618850348), (363, -2332345583440)] := by
  change add (mul [(1, 2147800851004)] (minor tbl 0x3216210)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x5215210, [(1, -1166172791720)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, -1970216935924), (12, 10279060981074), (18, -3600074151586), (20, -8813974772032), (27, -2987618850348), (28, 8491514020986), (30, 14524056634752), (42, -2781432158266), (44, -1638806700270), (45, 3277613400540), (50, -3426353660358), (52, -2987618850348), (63, -1992353584024), (66, 9981580461438), (70, 17305488793018), (75, -4830179129672), (78, -2282348134216), (98, -13879135132660), (99, 7967591284720), (105, 3575093920176), (110, 3426353660358), (130, -9606397984990), (147, 4979972434372), (154, -3426353660358), (165, -6852707320716), (182, 10249027893248), (231, -7967591284720), (286, 3983795642360), (338, -2987618850348)] := by
  change add (mul [(1, -1166172791720)] (minor tbl 0x5215210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x4215210, [(1, -3983795642360)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -1970216935924), (12, 10279060981074), (18, 383721490774), (20, -4830179129672), (27, -2987618850348), (28, 8491514020986), (30, 2572669707672), (42, -10749023442986), (44, -1638806700270), (45, 3277613400540), (50, -3426353660358), (52, -2987618850348), (63, 5975237700696), (66, 9981580461438), (70, 13321693150658), (75, -4830179129672), (78, 5685243150504), (98, -9895339490300), (105, 3575093920176), (110, 3426353660358), (130, -1638806700270), (147, -2987618850348), (154, -3426353660358), (165, -6852707320716), (182, 6265232250888), (338, -2987618850348)] := by
  change add (mul [(1, -3983795642360)] (minor tbl 0x4215210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x3215210, [(1, 3426353660358)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 1456136724434), (18, -6468985829942), (20, -4830179129672), (27, -2987618850348), (28, 1638806700270), (30, 12851730688746), (42, 6382744858804), (44, -1638806700270), (45, 3277613400540), (52, -2987618850348), (63, 5975237700696), (66, 6555226801080), (70, 6468985829942), (75, -4830179129672), (78, 5685243150504), (98, -6468985829942), (105, -3277613400540), (130, -1638806700270), (147, -2987618850348), (182, 6265232250888), (338, -2987618850348)] := by
  change add (mul [(1, 3426353660358)] (minor tbl 0x3215210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x4214210, [(1, -1493809425174)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 1456136724434), (18, -6468985829942), (20, -4830179129672), (28, 1638806700270), (30, 12851730688746), (42, 6382744858804), (44, -1638806700270), (45, 3277613400540), (66, 6555226801080), (70, 6468985829942), (75, -4830179129672), (78, -3277613400540), (98, -6468985829942), (105, -3277613400540), (130, -1638806700270), (182, 3277613400540)] := by
  change add (mul [(1, -1493809425174)] (minor tbl 0x4214210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, 1638806700270)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 1456136724434), (18, -4830179129672), (20, -4830179129672), (30, 14490537389016), (42, 9660358259344), (70, 4830179129672), (75, -4830179129672), (98, -4830179129672)] := by
  change add (mul [(1, 1638806700270)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -2415089564836)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 1456136724434)] := by
  change add (mul [(1, -2415089564836)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x4750995663043288, scale := 1456136724434,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 1456136724434) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core10119Spokes016234

#print axioms Core10119Spokes016234.all_checked
#print axioms Core10119Spokes016234.no_realization

namespace Core10136Spokes000006

private abbrev tbl := table 7 7 0x6104a2241a243288

private theorem minor_0 : minor tbl 0x3213210 = [(20, -2), (27, -2), (30, 6), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3216210 = [(18, -1), (20, -1), (30, 3)] := by decide +kernel
private theorem minor_2 : minor tbl 0x6216210 = [(8, -2), (12, 8), (18, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x3216310 = [(18, -1), (20, 1), (27, 1), (45, -2), (50, -1), (75, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x6216310 = [(8, -2), (12, 6), (18, -1), (20, -1), (30, -1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x6316310 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel

private def tail_6 : List WeightedMinor := []
private theorem value_6 : sumTerms tbl tail_6 = [] := rfl
private def tail_5 : List WeightedMinor := (0x6316310, [(1, -1)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 2), (12, -4), (18, 2), (20, -4), (30, -2), (50, 2)] := by
  change add (mul [(1, -1)] (minor tbl 0x6316310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x6216310, [(1, -2)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 6), (12, -16), (18, 4), (20, -2), (50, 2)] := by
  change add (mul [(1, -2)] (minor tbl 0x6216310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x3216310, [(1, 2)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 6), (12, -16), (18, 2), (27, 2), (45, -4), (75, 2)] := by
  change add (mul [(1, 2)] (minor tbl 0x3216310)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x6216210, [(1, 2)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 2), (18, -2), (27, 2), (45, -4), (75, 2)] := by
  change add (mul [(1, 2)] (minor tbl 0x6216210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3216210, [(1, -2)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 2), (20, 2), (27, 2), (30, -6), (45, -4), (75, 2)] := by
  change add (mul [(1, -2)] (minor tbl 0x3216210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 1)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 2)] := by
  change add (mul [(1, 1)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x6104a2241a243288, scale := 2,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 2) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core10136Spokes000006

#print axioms Core10136Spokes000006.all_checked
#print axioms Core10136Spokes000006.no_realization

namespace Core10136Spokes666666

private abbrev tbl := table 7 7 0x6d34ba259a273288

private theorem minor_0 : minor tbl 0x5215210 = [(18, -2), (42, 4), (44, -2), (66, 4), (98, -2), (154, 4), (242, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x5216210 = [(18, -2), (42, 2), (44, -1), (66, 2)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215310 = [(18, -1), (20, 1), (30, -1), (42, 3), (44, -2), (66, 3), (70, -3), (98, -2), (110, 1), (154, 4), (242, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x6215310 = [(18, -1), (20, 1), (30, -1), (42, 2), (44, -1), (66, 1), (70, -2), (110, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x5315310 = [(30, -2), (42, 2), (44, -2), (63, -2), (66, 2), (70, 2), (98, -2), (105, 4), (110, 2), (154, 4), (175, -2), (242, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x5216310 = [(18, -1), (20, 1), (30, -1), (42, 1), (44, -1), (66, 2), (70, -1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x5316310 = [(30, -2), (42, 1), (44, -1), (63, -1), (66, 1), (70, 1), (105, 2), (110, 1), (175, -1)] := by decide +kernel

private def tail_7 : List WeightedMinor := []
private theorem value_7 : sumTerms tbl tail_7 = [] := rfl
private def tail_6 : List WeightedMinor := (0x5316310, [(1, -2)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(30, 4), (42, -2), (44, 2), (63, 2), (66, -2), (70, -2), (105, -4), (110, -2), (175, 2)] := by
  change add (mul [(1, -2)] (minor tbl 0x5316310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x5216310, [(1, 2)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(18, -2), (20, 2), (30, 2), (63, 2), (66, 2), (70, -4), (105, -4), (110, -2), (175, 2)] := by
  change add (mul [(1, 2)] (minor tbl 0x5216310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x5315310, [(1, 1)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(18, -2), (20, 2), (42, 2), (44, -2), (66, 4), (70, -2), (98, -2), (154, 4), (242, -2)] := by
  change add (mul [(1, 1)] (minor tbl 0x5315310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x6215310, [(1, 2)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(18, -4), (20, 4), (30, -2), (42, 6), (44, -4), (66, 6), (70, -6), (98, -2), (110, 2), (154, 4), (242, -2)] := by
  change add (mul [(1, 2)] (minor tbl 0x6215310)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215310, [(1, -2)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(18, -2), (20, 2), (98, 2), (154, -4), (242, 2)] := by
  change add (mul [(1, -2)] (minor tbl 0x5215310)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x5216210, [(1, -2)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(18, 2), (20, 2), (42, -4), (44, 2), (66, -4), (98, 2), (154, -4), (242, 2)] := by
  change add (mul [(1, -2)] (minor tbl 0x5216210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x5215210, [(1, 1)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(20, 2)] := by
  change add (mul [(1, 1)] (minor tbl 0x5215210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x6d34ba259a273288, scale := 2,
    factors := [(0, 0), (0, 0), (2, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 2) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core10136Spokes666666

#print axioms Core10136Spokes666666.all_checked
#print axioms Core10136Spokes666666.no_realization

namespace Core10136Spokes012346

private abbrev tbl := table 7 7 0x691caa245a243288

private theorem minor_0 : minor tbl 0x3213210 = [(20, -2), (27, -2), (30, 6), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(18, -1), (20, -2), (27, 2), (30, 8), (45, -4), (50, -1), (52, 1), (75, 2), (78, -4)] := by decide +kernel
private theorem minor_2 : minor tbl 0x3215210 = [(18, -1), (20, -1), (30, 3), (42, 1), (66, -1), (70, 1), (110, -1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x5215210 = [(18, -2), (42, 4), (44, -2), (66, 4), (98, -2), (154, 4), (242, -2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x3216210 = [(18, 2), (20, -1), (27, -2), (28, 1), (30, 4), (42, -4), (45, 2), (50, -1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4216210 = [(12, 1), (18, -3), (20, -2), (27, 2), (30, 9), (44, 1), (45, -2), (50, -1), (66, -4)] := by decide +kernel
private theorem minor_6 : minor tbl 0x5216210 = [(12, 1), (18, -1), (20, -1), (28, -1), (30, 2), (42, 1), (66, 3), (68, 1), (70, 2), (102, -4), (110, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x6216210 = [(12, -2), (18, 4), (27, -2), (30, 6), (50, -2)] := by decide +kernel
private theorem minor_8 : minor tbl 0x3214310 = [(18, -1), (27, 3), (30, 2), (45, -7), (50, -1), (52, 1), (75, 5), (78, -3), (125, -1), (130, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x6214310 = [(12, 1), (18, -4), (20, -1), (27, 3), (28, -1), (30, 5), (42, 3), (44, 1), (45, -4), (50, -1), (66, -3), (70, -1), (75, 1), (110, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x3215310 = [(18, -1), (20, 1), (27, 1), (42, 1), (45, -2), (50, -1), (63, 1), (66, -1), (70, -3), (75, 1), (99, -1), (105, -2), (110, 3), (165, 2), (175, 1), (275, -1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x4215310 = [(20, 1), (27, -1), (30, -2), (42, 1), (45, 2), (52, -1), (63, -1), (66, -1), (70, -3), (75, -1), (78, 2), (99, 1), (105, 2), (110, 3), (165, -2), (175, -1), (182, 2), (275, 1), (286, -2)] := by decide +kernel
private theorem minor_12 : minor tbl 0x5215310 = [(18, -1), (20, 1), (30, -1), (42, 3), (44, -2), (66, 3), (70, -3), (98, -2), (110, 1), (154, 4), (242, -2)] := by decide +kernel
private theorem minor_13 : minor tbl 0x6215310 = [(12, 1), (18, -2), (27, 1), (28, -2), (42, 2), (45, -1), (63, 1), (66, 3), (68, 1), (70, -1), (98, 2), (99, -1), (102, -3), (105, -1), (154, -2), (165, 1), (170, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4315310 = [(18, 1), (27, -1), (30, -2), (45, 1), (50, 1), (52, -1), (63, -2), (75, 1), (78, 1), (99, 2), (105, 4), (125, -1), (130, 1), (165, -4), (175, -2), (182, 2), (275, 2), (286, -2)] := by decide +kernel
private theorem minor_15 : minor tbl 0x5315310 = [(30, -2), (42, 2), (44, -2), (63, -2), (66, 2), (70, 2), (98, -2), (105, 4), (110, 2), (154, 4), (175, -2), (242, -2)] := by decide +kernel
private theorem minor_16 : minor tbl 0x3216310 = [(18, 2), (20, -1), (28, 1), (30, -3), (42, -3), (45, -2), (50, 2), (70, 1), (75, 3), (125, -1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x5216310 = [(12, 1), (20, -1), (28, -1), (30, -1), (50, 1), (66, 3), (68, 1), (70, 1), (102, -3), (110, -2), (170, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x6216310 = [(12, -2), (18, 2), (30, 1), (42, 3), (45, -2), (70, -2), (75, 1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x4316310 = [(12, 1), (18, -3), (20, -1), (28, -1), (30, 1), (42, 2), (44, 1), (45, 3), (50, 2), (63, 1), (66, -2), (70, 2), (75, -2), (78, 3), (99, 1), (105, -2), (110, -2), (117, -1), (125, -1), (165, -2), (175, 1), (182, -2), (195, 1), (275, 1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x6316310 = [(12, -2), (30, 4), (42, 6), (63, -2), (75, -2), (98, -2), (105, 2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x6215410 = [(18, 1), (20, 1), (27, -1), (28, -1), (30, -3), (42, 2), (44, -1), (45, 1), (63, -1), (66, 3), (68, 1), (70, -3), (99, 1), (102, -3), (105, 1), (110, 2), (154, 2), (165, -1), (170, 1), (242, -2)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5315410 = [(18, -1), (42, 2), (44, -2), (50, -1), (52, 1), (63, 2), (66, 2), (70, 2), (98, -2), (105, -4), (110, 2), (154, 4), (175, 2), (182, -4), (242, -2)] := by decide +kernel
private theorem minor_23 : minor tbl 0x6216410 = [(12, -2), (18, 5), (27, -3), (30, -4), (45, 3), (50, 2), (66, 3), (75, -1), (110, -2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x6416410 = [(12, -2), (18, 4), (27, -4), (30, 2), (45, 2), (50, -2), (66, 2), (99, 2), (110, 4), (165, -2), (242, -2)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5216510 = [(12, 1), (18, 1), (20, -1), (28, -1), (42, -3), (66, -1), (68, 1), (70, 4), (98, 2), (102, -2), (154, -2), (238, -2), (374, 2)] := by decide +kernel
private theorem minor_26 : minor tbl 0x5316510 = [(12, 1), (28, -2), (30, 1), (42, -4), (63, 2), (66, -1), (68, 1), (70, 1), (98, 6), (102, -1), (105, -2), (154, -2), (170, -1), (238, -2), (374, 2)] := by decide +kernel
private theorem minor_27 : minor tbl 0x6316510 = [(12, -2), (18, 1), (30, 2), (42, 2), (45, -1), (66, -4), (98, 2), (99, 1), (102, 3), (105, -1), (153, -1), (238, -2), (255, 1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x6416510 = [(12, -2), (18, 2), (27, -1), (30, 1), (42, 3), (63, -2), (66, -3), (70, -2), (99, 1), (102, 1), (105, 1), (153, 1), (154, 2), (170, 2), (255, -1), (374, -2)] := by decide +kernel
private theorem minor_29 : minor tbl 0x3214320 = [(27, -1), (30, -2), (45, 8), (50, 2), (75, -7), (78, 1), (117, -2), (195, 2)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5214320 = [(27, -1), (30, -1), (45, 4), (50, 1), (63, 1), (75, -3), (99, -1), (175, -1), (275, 1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x6214320 = [(18, 1), (27, -1), (30, -2), (45, 7), (50, 1), (63, -2), (66, 1), (70, -1), (75, -7), (99, -2), (105, 2), (125, 1), (165, 2)] := by decide +kernel
private theorem minor_32 : minor tbl 0x5215320 = [(27, -1), (30, 1), (45, 1), (63, 2), (66, -2), (70, -1), (99, 2), (105, -2), (110, 1), (147, -1), (165, -2), (231, 2), (245, 1), (363, -1), (385, -2), (605, 1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x6215320 = [(18, 1), (27, -1), (42, -2), (45, 2), (63, 1), (70, -1), (75, -1), (98, 1), (99, 1), (102, 1), (110, 1), (153, -2), (154, -1), (165, -2), (175, -1), (255, 2), (275, 1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x5315320 = [(45, -1), (50, -1), (63, 1), (66, -2), (70, 1), (75, 1), (99, 1), (105, -2), (110, 3), (147, -1), (175, 1), (231, 2), (245, 1), (275, -1), (363, -1), (385, -2), (605, 1)] := by decide +kernel

private def tail_35 : List WeightedMinor := []
private theorem value_35 : sumTerms tbl tail_35 = [] := rfl
private def tail_34 : List WeightedMinor := (0x5315320, [(1, -150)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(45, 150), (50, 150), (63, -150), (66, 300), (70, -150), (75, -150), (99, -150), (105, 300), (110, -450), (147, 150), (175, -150), (231, -300), (245, -150), (275, 150), (363, 150), (385, 300), (605, -150)] := by
  change add (mul [(1, -150)] (minor tbl 0x5315320)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x6215320, [(1, -40)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(18, -40), (27, 40), (42, 80), (45, 70), (50, 150), (63, -190), (66, 300), (70, -110), (75, -110), (98, -40), (99, -190), (102, -40), (105, 300), (110, -490), (147, 150), (153, 80), (154, 40), (165, 80), (175, -110), (231, -300), (245, -150), (255, -80), (275, 110), (363, 150), (385, 300), (605, -150)] := by
  change add (mul [(1, -40)] (minor tbl 0x6215320)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x5215320, [(1, 150)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(18, -40), (27, -110), (30, 150), (42, 80), (45, 220), (50, 150), (63, 110), (70, -260), (75, -110), (98, -40), (99, 110), (102, -40), (110, -340), (153, 80), (154, 40), (165, -220), (175, -110), (255, -80), (275, 110)] := by
  change add (mul [(1, 150)] (minor tbl 0x5215320)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x6214320, [(1, 250)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(18, 210), (27, -360), (30, -350), (42, 80), (45, 1970), (50, 400), (63, -390), (66, 250), (70, -510), (75, -1860), (98, -40), (99, -390), (102, -40), (105, 500), (110, -340), (125, 250), (153, 80), (154, 40), (165, 280), (175, -110), (255, -80), (275, 110)] := by
  change add (mul [(1, 250)] (minor tbl 0x6214320)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5214320, [(1, -65)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(18, 210), (27, -295), (30, -285), (42, 80), (45, 1710), (50, 335), (63, -455), (66, 250), (70, -510), (75, -1665), (98, -40), (99, -325), (102, -40), (105, 500), (110, -340), (125, 250), (153, 80), (154, 40), (165, 280), (175, -45), (255, -80), (275, 45)] := by
  change add (mul [(1, -65)] (minor tbl 0x5214320)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x3214320, [(1, -160)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(18, 210), (27, -135), (30, 35), (42, 80), (45, 430), (50, 15), (63, -455), (66, 250), (70, -510), (75, -545), (78, -160), (98, -40), (99, -325), (102, -40), (105, 500), (110, -340), (117, 320), (125, 250), (153, 80), (154, 40), (165, 280), (175, -45), (195, -320), (255, -80), (275, 45)] := by
  change add (mul [(1, -160)] (minor tbl 0x3214320)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x6416510, [(1, -40)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(12, 80), (18, 130), (27, -95), (30, -5), (42, -40), (45, 430), (50, 15), (63, -375), (66, 370), (70, -430), (75, -545), (78, -160), (98, -40), (99, -365), (102, -80), (105, 460), (110, -340), (117, 320), (125, 250), (153, 40), (154, -40), (165, 280), (170, -80), (175, -45), (195, -320), (255, -40), (275, 45), (374, 80)] := by
  change add (mul [(1, -40)] (minor tbl 0x6416510)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x6316510, [(1, 40)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(18, 170), (27, -95), (30, 75), (42, 40), (45, 390), (50, 15), (63, -375), (66, 210), (70, -430), (75, -545), (78, -160), (98, 40), (99, -325), (102, 40), (105, 420), (110, -340), (117, 320), (125, 250), (154, -40), (165, 280), (170, -80), (175, -45), (195, -320), (238, -80), (275, 45), (374, 80)] := by
  change add (mul [(1, 40)] (minor tbl 0x6316510)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x5316510, [(1, -20)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(12, -20), (18, 170), (27, -95), (28, 40), (30, 55), (42, 120), (45, 390), (50, 15), (63, -415), (66, 230), (68, -20), (70, -450), (75, -545), (78, -160), (98, -80), (99, -325), (102, 60), (105, 460), (110, -340), (117, 320), (125, 250), (165, 280), (170, -60), (175, -45), (195, -320), (238, -40), (275, 45), (374, 40)] := by
  change add (mul [(1, -20)] (minor tbl 0x5316510)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5216510, [(1, -20)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(12, -40), (18, 150), (20, 20), (27, -95), (28, 60), (30, 55), (42, 180), (45, 390), (50, 15), (63, -415), (66, 250), (68, -40), (70, -530), (75, -545), (78, -160), (98, -120), (99, -325), (102, 100), (105, 460), (110, -340), (117, 320), (125, 250), (154, 40), (165, 280), (170, -60), (175, -45), (195, -320), (275, 45)] := by
  change add (mul [(1, -20)] (minor tbl 0x5216510)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x6416410, [(1, 165)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(12, -370), (18, 810), (20, 20), (27, -755), (28, 60), (30, 385), (42, 180), (45, 720), (50, -315), (63, -415), (66, 580), (68, -40), (70, -530), (75, -545), (78, -160), (98, -120), (99, 5), (102, 100), (105, 460), (110, 320), (117, 320), (125, 250), (154, 40), (165, -50), (170, -60), (175, -45), (195, -320), (242, -330), (275, 45)] := by
  change add (mul [(1, 165)] (minor tbl 0x6416410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x6216410, [(1, -386)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(12, 402), (18, -1120), (20, 20), (27, 403), (28, 60), (30, 1929), (42, 180), (45, -438), (50, -1087), (63, -415), (66, -578), (68, -40), (70, -530), (75, -159), (78, -160), (98, -120), (99, 5), (102, 100), (105, 460), (110, 1092), (117, 320), (125, 250), (154, 40), (165, -50), (170, -60), (175, -45), (195, -320), (242, -330), (275, 45)] := by
  change add (mul [(1, -386)] (minor tbl 0x6216410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5315410, [(1, -160)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(12, 402), (18, -960), (20, 20), (27, 403), (28, 60), (30, 1929), (42, -140), (44, 320), (45, -438), (50, -927), (52, -160), (63, -735), (66, -898), (68, -40), (70, -850), (75, -159), (78, -160), (98, 200), (99, 5), (102, 100), (105, 1100), (110, 772), (117, 320), (125, 250), (154, -600), (165, -50), (170, -60), (175, -365), (182, 640), (195, -320), (242, -10), (275, 45)] := by
  change add (mul [(1, -160)] (minor tbl 0x5315410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x6215410, [(1, -135)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(12, 402), (18, -1095), (20, -115), (27, 538), (28, 195), (30, 2334), (42, -410), (44, 455), (45, -573), (50, -927), (52, -160), (63, -600), (66, -1303), (68, -175), (70, -445), (75, -159), (78, -160), (98, 200), (99, -130), (102, 505), (105, 965), (110, 502), (117, 320), (125, 250), (154, -870), (165, 85), (170, -195), (175, -365), (182, 640), (195, -320), (242, 260), (275, 45)] := by
  change add (mul [(1, -135)] (minor tbl 0x6215410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x6316310, [(1, -205)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(12, 812), (18, -1095), (20, -115), (27, 538), (28, 195), (30, 1514), (42, -1640), (44, 455), (45, -573), (50, -927), (52, -160), (63, -190), (66, -1303), (68, -175), (70, -445), (75, 251), (78, -160), (98, 610), (99, -130), (102, 505), (105, 555), (110, 502), (117, 320), (125, 250), (154, -870), (165, 85), (170, -195), (175, -365), (182, 640), (195, -320), (242, 260), (275, 45)] := by
  change add (mul [(1, -205)] (minor tbl 0x6316310)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x4316310, [(1, 320)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(12, 1132), (18, -2055), (20, -435), (27, 538), (28, -125), (30, 1834), (42, -1000), (44, 775), (45, 387), (50, -287), (52, -160), (63, 130), (66, -1943), (68, -175), (70, 195), (75, -389), (78, 800), (98, 610), (99, 190), (102, 505), (105, -85), (110, -138), (125, -70), (154, -870), (165, -555), (170, -195), (175, -45), (242, 260), (275, 365)] := by
  change add (mul [(1, 320)] (minor tbl 0x4316310)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x6216310, [(1, 266)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(12, 600), (18, -1523), (20, -435), (27, 538), (28, -125), (30, 2100), (42, -202), (44, 775), (45, -145), (50, -287), (52, -160), (63, 130), (66, -1943), (68, -175), (70, -337), (75, -123), (78, 800), (98, 610), (99, 190), (102, 505), (105, -85), (110, -138), (125, -70), (154, -870), (165, -555), (170, -195), (175, -45), (242, 260), (275, 365)] := by
  change add (mul [(1, 266)] (minor tbl 0x6216310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x5216310, [(1, 370)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(12, 970), (18, -1523), (20, -805), (27, 538), (28, -495), (30, 1730), (42, -202), (44, 775), (45, -145), (50, 83), (52, -160), (63, 130), (66, -833), (68, 195), (70, 33), (75, -123), (78, 800), (98, 610), (99, 190), (102, -605), (105, -85), (110, -878), (125, -70), (154, -870), (165, -555), (170, 175), (175, -45), (242, 260), (275, 365)] := by
  change add (mul [(1, 370)] (minor tbl 0x5216310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x3216310, [(1, -70)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(12, 970), (18, -1663), (20, -735), (27, 538), (28, -565), (30, 1940), (42, 8), (44, 775), (45, -5), (50, -57), (52, -160), (63, 130), (66, -833), (68, 195), (70, -37), (75, -333), (78, 800), (98, 610), (99, 190), (102, -605), (105, -85), (110, -878), (154, -870), (165, -555), (170, 175), (175, -45), (242, 260), (275, 365)] := by
  change add (mul [(1, -70)] (minor tbl 0x3216310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x5315310, [(1, 160)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(12, 970), (18, -1663), (20, -735), (27, 538), (28, -565), (30, 1620), (42, 328), (44, 455), (45, -5), (50, -57), (52, -160), (63, -190), (66, -513), (68, 195), (70, 283), (75, -333), (78, 800), (98, 290), (99, 190), (102, -605), (105, 555), (110, -558), (154, -230), (165, -555), (170, 175), (175, -365), (242, -60), (275, 365)] := by
  change add (mul [(1, 160)] (minor tbl 0x5315310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4315310, [(1, 80)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(12, 970), (18, -1583), (20, -735), (27, 458), (28, -565), (30, 1460), (42, 328), (44, 455), (45, 75), (50, 23), (52, -240), (63, -350), (66, -513), (68, 195), (70, 283), (75, -253), (78, 880), (98, 290), (99, 350), (102, -605), (105, 875), (110, -558), (125, -80), (130, 80), (154, -230), (165, -875), (170, 175), (175, -525), (182, 160), (242, -60), (275, 525), (286, -160)] := by
  change add (mul [(1, 80)] (minor tbl 0x4315310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x6215310, [(1, -175)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(12, 795), (18, -1233), (20, -735), (27, 283), (28, -215), (30, 1460), (42, -22), (44, 455), (45, 250), (50, 23), (52, -240), (63, -525), (66, -1038), (68, 20), (70, 458), (75, -253), (78, 880), (98, -60), (99, 525), (102, -80), (105, 1050), (110, -558), (125, -80), (130, 80), (154, 120), (165, -1050), (175, -525), (182, 160), (242, -60), (275, 525), (286, -160)] := by
  change add (mul [(1, -175)] (minor tbl 0x6215310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x5215310, [(1, -50)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(12, 795), (18, -1183), (20, -785), (27, 283), (28, -215), (30, 1510), (42, -172), (44, 555), (45, 250), (50, 23), (52, -240), (63, -525), (66, -1188), (68, 20), (70, 608), (75, -253), (78, 880), (98, 40), (99, 525), (102, -80), (105, 1050), (110, -608), (125, -80), (130, 80), (154, -80), (165, -1050), (175, -525), (182, 160), (242, 40), (275, 525), (286, -160)] := by
  change add (mul [(1, -50)] (minor tbl 0x5215310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x4215310, [(1, -80)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(12, 795), (18, -1183), (20, -865), (27, 363), (28, -215), (30, 1670), (42, -252), (44, 555), (45, 90), (50, 23), (52, -160), (63, -445), (66, -1108), (68, 20), (70, 848), (75, -173), (78, 720), (98, 40), (99, 445), (102, -80), (105, 890), (110, -848), (125, -80), (130, 80), (154, -80), (165, -890), (175, -445), (242, 40), (275, 445)] := by
  change add (mul [(1, -80)] (minor tbl 0x4215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x3215310, [(1, 445)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(12, 795), (18, -1628), (20, -420), (27, 808), (28, -215), (30, 1670), (42, 193), (44, 555), (45, -800), (50, -422), (52, -160), (66, -1553), (68, 20), (70, -487), (75, 272), (78, 720), (98, 40), (102, -80), (110, 487), (125, -80), (130, 80), (154, -80), (242, 40)] := by
  change add (mul [(1, 445)] (minor tbl 0x3215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x6214310, [(1, -462)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(12, 333), (18, 220), (20, 42), (27, -578), (28, 247), (30, -640), (42, -1193), (44, 93), (45, 1048), (50, 40), (52, -160), (66, -167), (68, 20), (70, -25), (75, -190), (78, 720), (98, 40), (102, -80), (110, 25), (125, -80), (130, 80), (154, -80), (242, 40)] := by
  change add (mul [(1, -462)] (minor tbl 0x6214310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x3214310, [(1, -80)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(12, 333), (18, 300), (20, 42), (27, -818), (28, 247), (30, -800), (42, -1193), (44, 93), (45, 1608), (50, 120), (52, -240), (66, -167), (68, 20), (70, -25), (75, -590), (78, 960), (98, 40), (102, -80), (110, 25), (154, -80), (242, 40)] := by
  change add (mul [(1, -80)] (minor tbl 0x3214310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x6216210, [(1, 100)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(12, 133), (18, 700), (20, 42), (27, -1018), (28, 247), (30, -200), (42, -1193), (44, 93), (45, 1608), (50, -80), (52, -240), (66, -167), (68, 20), (70, -25), (75, -590), (78, 960), (98, 40), (102, -80), (110, 25), (154, -80), (242, 40)] := by
  change add (mul [(1, 100)] (minor tbl 0x6216210)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x5216210, [(1, -20)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(12, 113), (18, 720), (20, 62), (27, -1018), (28, 267), (30, -240), (42, -1213), (44, 93), (45, 1608), (50, -80), (52, -240), (66, -227), (70, -65), (75, -590), (78, 960), (98, 40), (110, 65), (154, -80), (242, 40)] := by
  change add (mul [(1, -20)] (minor tbl 0x5216210)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4216210, [(1, -53)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(12, 60), (18, 879), (20, 168), (27, -1124), (28, 267), (30, -717), (42, -1213), (44, 40), (45, 1714), (50, -27), (52, -240), (66, -15), (70, -65), (75, -590), (78, 960), (98, 40), (110, 65), (154, -80), (242, 40)] := by
  change add (mul [(1, -53)] (minor tbl 0x4216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x3216210, [(1, -267)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(12, 60), (18, 345), (20, 435), (27, -590), (30, -1785), (42, -145), (44, 40), (45, 1180), (50, 240), (52, -240), (66, -15), (70, -65), (75, -590), (78, 960), (98, 40), (110, 65), (154, -80), (242, 40)] := by
  change add (mul [(1, -267)] (minor tbl 0x3216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x5215210, [(1, 20)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(12, 60), (18, 305), (20, 435), (27, -590), (30, -1785), (42, -65), (45, 1180), (50, 240), (52, -240), (66, 65), (70, -65), (75, -590), (78, 960), (110, 65)] := by
  change add (mul [(1, 20)] (minor tbl 0x5215210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x3215210, [(1, 65)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(12, 60), (18, 240), (20, 370), (27, -590), (30, -1590), (45, 1180), (50, 240), (52, -240), (75, -590), (78, 960)] := by
  change add (mul [(1, 65)] (minor tbl 0x3215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, 240)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(12, 60), (20, -110), (27, -110), (30, 330), (45, 220), (75, -110)] := by
  change add (mul [(1, 240)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -55)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(12, 60)] := by
  change add (mul [(1, -55)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x691caa245a243288, scale := 60,
    factors := [(0, 0), (0, 0), (1, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 60) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core10136Spokes012346

#print axioms Core10136Spokes012346.all_checked
#print axioms Core10136Spokes012346.no_realization

namespace Core10136Spokes016234

private abbrev tbl := table 7 7 0x4714ba245a243288

private theorem minor_0 : minor tbl 0x3213210 = [(20, -2), (27, -2), (30, 6), (45, 4), (75, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3214210 = [(18, -1), (20, -2), (27, 2), (30, 8), (45, -4), (50, -1), (52, 1), (75, 2), (78, -4)] := by decide +kernel
private theorem minor_2 : minor tbl 0x3215210 = [(18, -1), (20, -1), (30, 3), (42, 1), (66, -1), (70, 1), (110, -1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x5215210 = [(18, -2), (42, 4), (44, -2), (66, 4), (98, -2), (154, 4), (242, -2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x3216210 = [(18, 2), (20, 1), (27, -2), (30, -3), (45, 2), (68, -1), (102, 3), (170, -1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4216210 = [(12, 1), (18, -3), (20, -1), (27, 2), (28, 1), (30, 6), (42, -4), (45, -2), (68, -1), (102, 3), (170, -1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x5216210 = [(12, 1), (18, -1), (28, -1), (42, 1), (44, 1), (66, -1), (68, -1), (102, 2), (238, 2), (374, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x3214310 = [(18, -1), (27, 3), (30, 2), (45, -7), (50, -1), (52, 1), (75, 5), (78, -3), (125, -1), (130, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x6214310 = [(12, 1), (18, -4), (20, -2), (27, 3), (28, 1), (30, 8), (42, -3), (45, -4), (50, -2), (70, 1), (75, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x3215310 = [(18, -1), (20, 1), (27, 1), (42, 1), (45, -2), (50, -1), (63, 1), (66, -1), (70, -3), (75, 1), (99, -1), (105, -2), (110, 3), (165, 2), (175, 1), (275, -1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4215310 = [(20, 1), (27, -1), (30, -2), (42, 1), (45, 2), (52, -1), (63, -1), (66, -1), (70, -3), (75, -1), (78, 2), (99, 1), (105, 2), (110, 3), (165, -2), (175, -1), (182, 2), (275, 1), (286, -2)] := by decide +kernel
private theorem minor_11 : minor tbl 0x5215310 = [(18, -1), (20, 1), (30, -1), (42, 3), (44, -2), (66, 3), (70, -3), (98, -2), (110, 1), (154, 4), (242, -2)] := by decide +kernel
private theorem minor_12 : minor tbl 0x6215310 = [(12, 1), (18, -2), (20, -1), (27, 1), (28, -1), (30, 2), (44, 1), (45, -1), (63, 1), (70, 1), (99, -1), (105, -1), (110, -1), (165, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4315310 = [(18, 1), (27, -1), (30, -2), (45, 1), (50, 1), (52, -1), (63, -2), (75, 1), (78, 1), (99, 2), (105, 4), (125, -1), (130, 1), (165, -4), (175, -2), (182, 2), (275, 2), (286, -2)] := by decide +kernel
private theorem minor_14 : minor tbl 0x3216310 = [(18, 2), (20, 1), (30, -8), (45, -1), (50, 1), (68, -1), (75, 1), (102, 2), (153, -1), (170, 2), (255, 2), (425, -1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x5216310 = [(12, 1), (28, -1), (30, -2), (44, 1), (68, -1), (70, -1), (102, 1), (110, 1), (170, 1), (238, 2), (374, -2)] := by decide +kernel
private theorem minor_16 : minor tbl 0x6216310 = [(12, -2), (18, 2), (30, 1), (45, -1), (102, 3), (153, -1), (170, -2), (255, 1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x5316310 = [(12, 1), (18, -1), (20, -1), (28, -1), (30, 1), (42, -1), (44, 1), (45, 1), (50, 1), (66, 1), (70, 4), (75, -1), (105, 1), (110, -4), (165, -1), (175, -1), (275, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x6316310 = [(12, -2), (30, 10), (45, -2), (50, -2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x6215410 = [(18, 1), (20, 1), (27, -1), (28, -2), (30, -3), (42, 4), (44, 1), (45, 1), (63, -1), (66, -2), (70, -3), (98, 2), (99, 1), (105, 1), (110, 3), (154, -2), (165, -1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x6315410 = [(18, 1), (20, 1), (28, -2), (30, -1), (42, 2), (44, 1), (45, -1), (50, -1), (66, -1), (70, 1), (75, 1), (78, -1), (98, 2), (105, -1), (154, -2), (165, 1), (175, 1), (182, -2), (275, -1), (286, 2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x6216410 = [(12, -2), (18, 5), (27, -3), (30, -5), (42, 3), (45, 2), (102, 1), (153, 1), (170, 2), (238, -2), (255, -1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5216510 = [(12, 1), (18, 1), (28, -1), (42, -3), (44, 1), (66, -3), (68, -1), (98, 2), (154, -4), (238, 4), (242, 2)] := by decide +kernel
private theorem minor_23 : minor tbl 0x6216510 = [(12, -2), (18, 3), (27, -1), (42, 1), (63, -1), (66, -1), (99, 1), (102, 1), (238, 2), (374, -2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5316510 = [(12, 1), (20, -1), (28, -1), (30, 1), (42, -4), (44, 1), (63, 2), (66, -2), (70, 5), (98, 2), (105, -2), (110, -1), (154, -4), (242, 2)] := by decide +kernel
private theorem minor_25 : minor tbl 0x6316510 = [(12, -2), (18, 1), (30, 3), (42, 1), (45, -1), (66, -1), (70, 2), (105, -1), (110, -2), (165, 1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x5214320 = [(27, -1), (30, -1), (45, 4), (50, 1), (63, 1), (75, -3), (99, -1), (175, -1), (275, 1)] := by decide +kernel
private theorem minor_27 : minor tbl 0x6214320 = [(18, 1), (27, -1), (30, -1), (42, 1), (45, 2), (50, -1), (63, -2), (75, -1), (102, -1), (105, 2), (153, 3), (170, 1), (255, -4), (425, 1)] := by decide +kernel
private theorem minor_28 : minor tbl 0x5215320 = [(27, -1), (30, 1), (45, 1), (63, 2), (66, -2), (70, -1), (99, 2), (105, -2), (110, 1), (147, -1), (165, -2), (231, 2), (245, 1), (363, -1), (385, -2), (605, 1)] := by decide +kernel
private theorem minor_29 : minor tbl 0x6215320 = [(18, 1), (27, -1), (30, -1), (42, -1), (45, 1), (63, 1), (66, 1), (70, 1), (99, -1), (105, -1), (110, -1), (153, 1), (165, 1), (238, -1), (255, -1), (357, 1), (374, 1), (561, -1), (595, -1), (935, 1)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5315320 = [(45, -1), (50, -1), (63, 1), (66, -2), (70, 1), (75, 1), (99, 1), (105, -2), (110, 3), (147, -1), (175, 1), (231, 2), (245, 1), (275, -1), (363, -1), (385, -2), (605, 1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x6315320 = [(18, 1), (30, -3), (42, -1), (45, -1), (50, 1), (66, 1), (70, 3), (75, 1), (110, -3), (170, 1), (238, -1), (255, 1), (357, 1), (374, 1), (425, -1), (561, -1), (595, -1), (935, 1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x3216320 = [(20, -2), (30, 5), (45, -3), (102, -1), (153, 1), (170, 2), (255, -1)] := by decide +kernel

private def tail_33 : List WeightedMinor := []
private theorem value_33 : sumTerms tbl tail_33 = [] := rfl
private def tail_32 : List WeightedMinor := (0x3216320, [(1, 8)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(20, -16), (30, 40), (45, -24), (102, -8), (153, 8), (170, 16), (255, -8)] := by
  change add (mul [(1, 8)] (minor tbl 0x3216320)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x6315320, [(1, -6)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(18, -6), (20, -16), (30, 58), (42, 6), (45, -18), (50, -6), (66, -6), (70, -18), (75, -6), (102, -8), (110, 18), (153, 8), (170, 10), (238, 6), (255, -14), (357, -6), (374, -6), (425, 6), (561, 6), (595, 6), (935, -6)] := by
  change add (mul [(1, -6)] (minor tbl 0x6315320)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5315320, [(1, 18)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(18, -6), (20, -16), (30, 58), (42, 6), (45, -36), (50, -24), (63, 18), (66, -42), (75, 12), (99, 18), (102, -8), (105, -36), (110, 72), (147, -18), (153, 8), (170, 10), (175, 18), (231, 36), (238, 6), (245, 18), (255, -14), (275, -18), (357, -6), (363, -18), (374, -6), (385, -36), (425, 6), (561, 6), (595, 6), (605, 18), (935, -6)] := by
  change add (mul [(1, 18)] (minor tbl 0x5315320)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x6215320, [(1, 6)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(20, -16), (27, -6), (30, 52), (45, -30), (50, -24), (63, 24), (66, -36), (70, 6), (75, 12), (99, 12), (102, -8), (105, -42), (110, 66), (147, -18), (153, 14), (165, 6), (170, 10), (175, 18), (231, 36), (245, 18), (255, -20), (275, -18), (363, -18), (385, -36), (425, 6), (605, 18)] := by
  change add (mul [(1, 6)] (minor tbl 0x6215320)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x5215320, [(1, -18)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(20, -16), (27, 12), (30, 34), (45, -48), (50, -24), (63, -12), (70, 24), (75, 12), (99, -24), (102, -8), (105, -6), (110, 48), (153, 14), (165, 42), (170, 10), (175, 18), (255, -20), (275, -18), (425, 6)] := by
  change add (mul [(1, -18)] (minor tbl 0x5215320)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x6214320, [(1, -32)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(18, -32), (20, -16), (27, 44), (30, 66), (42, -32), (45, -112), (50, 8), (63, 52), (70, 24), (75, 44), (99, -24), (102, 24), (105, -70), (110, 48), (153, -82), (165, 42), (170, -22), (175, 18), (255, 108), (275, -18), (425, -26)] := by
  change add (mul [(1, -32)] (minor tbl 0x6214320)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x5214320, [(1, -8)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(18, -32), (20, -16), (27, 52), (30, 74), (42, -32), (45, -144), (63, 44), (70, 24), (75, 68), (99, -16), (102, 24), (105, -70), (110, 48), (153, -82), (165, 42), (170, -22), (175, 26), (255, 108), (275, -26), (425, -26)] := by
  change add (mul [(1, -8)] (minor tbl 0x5214320)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x6316510, [(1, 38)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(12, -76), (18, 6), (20, -16), (27, 52), (30, 188), (42, 6), (45, -182), (63, 44), (66, -38), (70, 100), (75, 68), (99, -16), (102, 24), (105, -108), (110, -28), (153, -82), (165, 80), (170, -22), (175, 26), (255, 108), (275, -26), (425, -26)] := by
  change add (mul [(1, 38)] (minor tbl 0x6316510)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5316510, [(1, -14)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(12, -90), (18, 6), (20, -2), (27, 52), (28, 14), (30, 174), (42, 62), (44, -14), (45, -182), (63, 16), (66, -10), (70, 30), (75, 68), (98, -28), (99, -16), (102, 24), (105, -80), (110, -14), (153, -82), (154, 56), (165, 80), (170, -22), (175, 26), (242, -28), (255, 108), (275, -26), (425, -26)] := by
  change add (mul [(1, -14)] (minor tbl 0x5316510)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x6216510, [(1, -38)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(12, -14), (18, -108), (20, -2), (27, 90), (28, 14), (30, 174), (42, 24), (44, -14), (45, -182), (63, 54), (66, 28), (70, 30), (75, 68), (98, -28), (99, -54), (102, -14), (105, -80), (110, -14), (153, -82), (154, 56), (165, 80), (170, -22), (175, 26), (238, -76), (242, -28), (255, 108), (275, -26), (374, 76), (425, -26)] := by
  change add (mul [(1, -38)] (minor tbl 0x6216510)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5216510, [(1, 24)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(12, 10), (18, -84), (20, -2), (27, 90), (28, -10), (30, 174), (42, -48), (44, 10), (45, -182), (63, 54), (66, -44), (68, -24), (70, 30), (75, 68), (98, 20), (99, -54), (102, -14), (105, -80), (110, -14), (153, -82), (154, -40), (165, 80), (170, -22), (175, 26), (238, 20), (242, 20), (255, 108), (275, -26), (374, 76), (425, -26)] := by
  change add (mul [(1, 24)] (minor tbl 0x5216510)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x6216410, [(1, 48)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(12, -86), (18, 156), (20, -2), (27, -54), (28, -10), (30, -66), (42, 96), (44, 10), (45, -86), (63, 54), (66, -44), (68, -24), (70, 30), (75, 68), (98, 20), (99, -54), (102, 34), (105, -80), (110, -14), (153, -34), (154, -40), (165, 80), (170, 74), (175, 26), (238, -76), (242, 20), (255, 60), (275, -26), (374, 76), (425, -26)] := by
  change add (mul [(1, 48)] (minor tbl 0x6216410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x6315410, [(1, 18)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(12, -86), (18, 174), (20, 16), (27, -54), (28, -46), (30, -84), (42, 132), (44, 28), (45, -104), (50, -18), (63, 54), (66, -62), (68, -24), (70, 48), (75, 86), (78, -18), (98, 56), (99, -54), (102, 34), (105, -98), (110, -14), (153, -34), (154, -76), (165, 98), (170, 74), (175, 44), (182, -36), (238, -76), (242, 20), (255, 60), (275, -44), (286, 36), (374, 76), (425, -26)] := by
  change add (mul [(1, 18)] (minor tbl 0x6315410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x6215410, [(1, -18)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(12, -86), (18, 156), (20, -2), (27, -36), (28, -10), (30, -30), (42, 60), (44, 10), (45, -122), (50, -18), (63, 72), (66, -26), (68, -24), (70, 102), (75, 86), (78, -18), (98, 20), (99, -72), (102, 34), (105, -116), (110, -68), (153, -34), (154, -40), (165, 116), (170, 74), (175, 44), (182, -36), (238, -76), (242, 20), (255, 60), (275, -44), (286, 36), (374, 76), (425, -26)] := by
  change add (mul [(1, -18)] (minor tbl 0x6215410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x6316310, [(1, -32)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(12, -22), (18, 156), (20, -2), (27, -36), (28, -10), (30, -350), (42, 60), (44, 10), (45, -58), (50, 46), (63, 72), (66, -26), (68, -24), (70, 102), (75, 86), (78, -18), (98, 20), (99, -72), (102, 34), (105, -116), (110, -68), (153, -34), (154, -40), (165, 116), (170, 74), (175, 44), (182, -36), (238, -76), (242, 20), (255, 60), (275, -44), (286, 36), (374, 76), (425, -26)] := by
  change add (mul [(1, -32)] (minor tbl 0x6316310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x5316310, [(1, -6)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(12, -28), (18, 162), (20, 4), (27, -36), (28, -4), (30, -356), (42, 66), (44, 4), (45, -64), (50, 40), (63, 72), (66, -32), (68, -24), (70, 78), (75, 92), (78, -18), (98, 20), (99, -72), (102, 34), (105, -122), (110, -44), (153, -34), (154, -40), (165, 122), (170, 74), (175, 50), (182, -36), (238, -76), (242, 20), (255, 60), (275, -50), (286, 36), (374, 76), (425, -26)] := by
  change add (mul [(1, -6)] (minor tbl 0x5316310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x6216310, [(1, -8)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(12, -12), (18, 146), (20, 4), (27, -36), (28, -4), (30, -364), (42, 66), (44, 4), (45, -56), (50, 40), (63, 72), (66, -32), (68, -24), (70, 78), (75, 92), (78, -18), (98, 20), (99, -72), (102, 10), (105, -122), (110, -44), (153, -26), (154, -40), (165, 122), (170, 90), (175, 50), (182, -36), (238, -76), (242, 20), (255, 52), (275, -50), (286, 36), (374, 76), (425, -26)] := by
  change add (mul [(1, -8)] (minor tbl 0x6216310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x5216310, [(1, -74)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(12, -86), (18, 146), (20, 4), (27, -36), (28, 70), (30, -216), (42, 66), (44, -70), (45, -56), (50, 40), (63, 72), (66, -32), (68, 50), (70, 152), (75, 92), (78, -18), (98, 20), (99, -72), (102, -64), (105, -122), (110, -118), (153, -26), (154, -40), (165, 122), (170, 16), (175, 50), (182, -36), (238, -224), (242, 20), (255, 52), (275, -50), (286, 36), (374, 224), (425, -26)] := by
  change add (mul [(1, -74)] (minor tbl 0x5216310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x3216310, [(1, -26)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(12, -86), (18, 94), (20, -22), (27, -36), (28, 70), (30, -8), (42, 66), (44, -70), (45, -30), (50, 14), (63, 72), (66, -32), (68, 76), (70, 152), (75, 66), (78, -18), (98, 20), (99, -72), (102, -116), (105, -122), (110, -118), (154, -40), (165, 122), (170, -36), (175, 50), (182, -36), (238, -224), (242, 20), (275, -50), (286, 36), (374, 224)] := by
  change add (mul [(1, -26)] (minor tbl 0x3216310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4315310, [(1, -27)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(12, -86), (18, 67), (20, -22), (27, -9), (28, 70), (30, 46), (42, 66), (44, -70), (45, -57), (50, -13), (52, 27), (63, 126), (66, -32), (68, 76), (70, 152), (75, 39), (78, -45), (98, 20), (99, -126), (102, -116), (105, -230), (110, -118), (125, 27), (130, -27), (154, -40), (165, 230), (170, -36), (175, 104), (182, -90), (238, -224), (242, 20), (275, -104), (286, 90), (374, 224)] := by
  change add (mul [(1, -27)] (minor tbl 0x4315310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x6215310, [(1, -22)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(12, -108), (18, 111), (27, -31), (28, 92), (30, 2), (42, 66), (44, -92), (45, -35), (50, -13), (52, 27), (63, 104), (66, -32), (68, 76), (70, 130), (75, 39), (78, -45), (98, 20), (99, -104), (102, -116), (105, -208), (110, -96), (125, 27), (130, -27), (154, -40), (165, 208), (170, -36), (175, 104), (182, -90), (238, -224), (242, 20), (275, -104), (286, 90), (374, 224)] := by
  change add (mul [(1, -22)] (minor tbl 0x6215310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x5215310, [(1, 24)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(12, -108), (18, 87), (20, 24), (27, -31), (28, 92), (30, -22), (42, 138), (44, -140), (45, -35), (50, -13), (52, 27), (63, 104), (66, 40), (68, 76), (70, 58), (75, 39), (78, -45), (98, -28), (99, -104), (102, -116), (105, -208), (110, -72), (125, 27), (130, -27), (154, 56), (165, 208), (170, -36), (175, 104), (182, -90), (238, -224), (242, -28), (275, -104), (286, 90), (374, 224)] := by
  change add (mul [(1, 24)] (minor tbl 0x5215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4215310, [(1, 45)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(12, -108), (18, 87), (20, 69), (27, -76), (28, 92), (30, -112), (42, 183), (44, -140), (45, 55), (50, -13), (52, -18), (63, 59), (66, -5), (68, 76), (70, -77), (75, -6), (78, 45), (98, -28), (99, -59), (102, -116), (105, -118), (110, 63), (125, 27), (130, -27), (154, 56), (165, 118), (170, -36), (175, 59), (238, -224), (242, -28), (275, -59), (374, 224)] := by
  change add (mul [(1, 45)] (minor tbl 0x4215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x3215310, [(1, -59)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(12, -108), (18, 146), (20, 10), (27, -135), (28, 92), (30, -112), (42, 124), (44, -140), (45, 173), (50, 46), (52, -18), (66, 54), (68, 76), (70, 100), (75, -65), (78, 45), (98, -28), (102, -116), (110, -114), (125, 27), (130, -27), (154, 56), (170, -36), (238, -224), (242, -28), (374, 224)] := by
  change add (mul [(1, -59)] (minor tbl 0x3215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x6214310, [(1, 14)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(12, -94), (18, 90), (20, -18), (27, -93), (28, 106), (42, 82), (44, -140), (45, 117), (50, 18), (52, -18), (66, 54), (68, 76), (70, 114), (75, -51), (78, 45), (98, -28), (102, -116), (110, -114), (125, 27), (130, -27), (154, 56), (170, -36), (238, -224), (242, -28), (374, 224)] := by
  change add (mul [(1, 14)] (minor tbl 0x6214310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x3214310, [(1, 27)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(12, -94), (18, 63), (20, -18), (27, -12), (28, 106), (30, 54), (42, 82), (44, -140), (45, -72), (50, -9), (52, 9), (66, 54), (68, 76), (70, 114), (75, 84), (78, -36), (98, -28), (102, -116), (110, -114), (154, 56), (170, -36), (238, -224), (242, -28), (374, 224)] := by
  change add (mul [(1, 27)] (minor tbl 0x3214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x5216210, [(1, 112)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(12, 18), (18, -49), (20, -18), (27, -12), (28, -6), (30, 54), (42, 194), (44, -28), (45, -72), (50, -9), (52, 9), (66, -58), (68, -36), (70, 114), (75, 84), (78, -36), (98, -28), (102, 108), (110, -114), (154, 56), (170, -36), (242, -28)] := by
  change add (mul [(1, 112)] (minor tbl 0x5216210)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4216210, [(1, 6)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(12, 24), (18, -67), (20, -24), (30, 90), (42, 170), (44, -28), (45, -84), (50, -9), (52, 9), (66, -58), (68, -42), (70, 114), (75, 84), (78, -36), (98, -28), (102, 126), (110, -114), (154, 56), (170, -42), (242, -28)] := by
  change add (mul [(1, 6)] (minor tbl 0x4216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x3216210, [(1, -42)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(12, 24), (18, -151), (20, -66), (27, 84), (30, 216), (42, 170), (44, -28), (45, -168), (50, -9), (52, 9), (66, -58), (70, 114), (75, 84), (78, -36), (98, -28), (110, -114), (154, 56), (242, -28)] := by
  change add (mul [(1, -42)] (minor tbl 0x3216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x5215210, [(1, -14)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(12, 24), (18, -123), (20, -66), (27, 84), (30, 216), (42, 114), (45, -168), (50, -9), (52, 9), (66, -114), (70, 114), (75, 84), (78, -36), (110, -114)] := by
  change add (mul [(1, -14)] (minor tbl 0x5215210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x3215210, [(1, -114)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(12, 24), (18, -9), (20, 48), (27, 84), (30, -126), (45, -168), (50, -9), (52, 9), (75, 84), (78, -36)] := by
  change add (mul [(1, -114)] (minor tbl 0x3215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3214210, [(1, -9)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(12, 24), (20, 66), (27, 66), (30, -198), (45, -132), (75, 66)] := by
  change add (mul [(1, -9)] (minor tbl 0x3214210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 33)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(12, 24)] := by
  change add (mul [(1, 33)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x4714ba245a243288, scale := 24,
    factors := [(0, 0), (0, 0), (1, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 24) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core10136Spokes016234

#print axioms Core10136Spokes016234.all_checked
#print axioms Core10136Spokes016234.no_realization

end Erdos132.ObserverGramCertificates
