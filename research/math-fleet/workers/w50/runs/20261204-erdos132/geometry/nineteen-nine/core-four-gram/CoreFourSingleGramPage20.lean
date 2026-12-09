import ReflectedGramSoundness
import PatternRestriction

namespace Erdos132.CoreFourSingleGram

open Erdos132.ReflectedSparse Erdos132.ReflectedPattern
open Erdos132.PatternRestriction

set_option maxHeartbeats 0
set_option maxRecDepth 150000

namespace Core4Spokes663534

private abbrev tbl := table 7 7 0x47698da180470000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x3216210 = [(12, 1), (18, -1), (28, -2), (30, 1), (42, 2), (68, 2), (70, 2), (78, -4), (102, 2), (105, -1), (117, 1), (153, -1), (170, -2), (255, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x6216210 = [(12, -2), (42, 2), (98, -2), (102, 6), (153, -2), (238, 4), (578, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x6214310 = [(8, -1), (12, 1), (28, 2), (30, -1), (42, -2), (50, 1), (52, 2), (68, -4), (70, -2), (78, 1), (102, 1), (105, 1), (130, -2), (170, 4), (255, -1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x6215310 = [(8, -1), (12, 1), (30, -1), (44, 2), (52, 2), (66, -2), (68, -4), (70, 1), (78, 1), (102, 1), (110, -2), (165, 1), (170, 2), (182, -2), (238, 2), (255, -1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x3216310 = [(20, -1), (30, -1), (50, 1), (52, 2), (68, -2), (70, 4), (78, -2), (102, 2), (130, -2), (170, -2), (175, -1), (195, 1), (255, -1), (425, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4216310 = [(8, -1), (20, 1), (28, 4), (30, -1), (42, -2), (66, 1), (68, -4), (70, -1), (102, 2), (105, 1), (154, -2), (170, 1), (255, -1), (374, 2)] := by decide +kernel
private theorem minor_14 : minor tbl 0x5216310 = [(8, -1), (18, 1), (20, 1), (28, 2), (30, -1), (42, -2), (44, 2), (66, -2), (68, -4), (70, 1), (102, 4), (110, -2), (165, 1), (170, 1), (255, -1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x6216310 = [(8, 1), (12, -1), (20, -1), (68, -4), (70, 1), (78, 1), (102, 3), (170, 3), (182, -2), (238, 2), (255, -2), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_16 : minor tbl 0x4316310 = [(20, 1), (50, -1), (52, 2), (68, -2), (70, -4), (110, 1), (130, 1), (170, 3), (175, 1), (286, -2), (374, 2), (425, -1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x6215410 = [(20, -1), (28, 3), (42, 1), (44, -2), (66, -1), (98, -2), (110, 2), (170, -2), (238, 2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x6315410 = [(12, 1), (28, 2), (42, -2), (44, -3), (70, 1), (102, 2), (110, -1), (242, 2), (374, -2)] := by decide +kernel
private theorem minor_23 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x4216410 = [(8, 1), (12, -1), (20, -1), (28, 1), (42, -1), (68, -1), (70, 2), (102, 1), (170, -2)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5216410 = [(8, 1), (12, -1), (20, -1), (28, 3), (44, -2), (66, -1), (68, -1), (78, 1), (102, 1), (110, 2), (170, -2), (182, -2), (442, 2)] := by decide +kernel
private theorem minor_26 : minor tbl 0x6216410 = [(8, -1), (12, -1), (20, 1), (28, 1), (42, 1), (68, 3), (98, -2), (102, 1), (170, -4), (238, 4), (578, -2)] := by decide +kernel
private theorem minor_27 : minor tbl 0x4316410 = [(8, 1), (20, -1), (28, -2), (44, -1), (52, 3), (68, -1), (70, -1), (154, 2), (170, 1), (374, -2)] := by decide +kernel
private theorem minor_28 : minor tbl 0x5316410 = [(8, 1), (20, -1), (44, -3), (52, 3), (68, -1), (110, -1), (130, 1), (170, 1), (242, 2), (338, -2), (374, -2), (442, 2)] := by decide +kernel
private theorem minor_29 : minor tbl 0x6316410 = [(8, -1), (20, -1), (44, 1), (52, 1), (68, 3), (70, 1), (170, 1), (182, -2), (238, 2), (374, -4), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5416410 = [(28, 3), (44, -3), (52, 1), (182, -2), (442, 2)] := by decide +kernel
private theorem minor_31 : minor tbl 0x6416410 = [(8, -2), (28, 2), (68, 4), (98, -2), (238, 4), (578, -2)] := by decide +kernel
private theorem minor_32 : minor tbl 0x5216510 = [(8, 1), (12, -1), (28, 2), (44, -2), (66, -1), (68, -1), (102, 1), (154, 2), (238, -2)] := by decide +kernel
private theorem minor_33 : minor tbl 0x6216510 = [(8, -1), (12, -1), (28, 2), (66, 1), (68, 3), (102, 1), (154, -2), (238, -2), (374, 2), (578, -2)] := by decide +kernel
private theorem minor_34 : minor tbl 0x5316510 = [(8, 1), (12, -1), (20, -1), (44, -2), (52, 3), (66, 2), (68, -1), (102, -2), (110, -1), (170, 1)] := by decide +kernel

private def tail_35 : List WeightedMinor := []
private theorem value_35 : sumTerms tbl tail_35 = [] := rfl
private def tail_34 : List WeightedMinor := (0x5316510, [(1, 477)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 477), (12, -477), (20, -477), (44, -954), (52, 1431), (66, 954), (68, -477), (102, -954), (110, -477), (170, 477)] := by
  change add (mul [(1, 477)] (minor tbl 0x5316510)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x6216510, [(1, -774)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 1251), (12, 297), (20, -477), (28, -1548), (44, -954), (52, 1431), (66, 180), (68, -2799), (102, -1728), (110, -477), (154, 1548), (170, 477), (238, 1548), (374, -1548), (578, 1548)] := by
  change add (mul [(1, -774)] (minor tbl 0x6216510)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x5216510, [(1, -126)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 1125), (12, 423), (20, -477), (28, -1800), (44, -702), (52, 1431), (66, 306), (68, -2673), (102, -1854), (110, -477), (154, 1296), (170, 477), (238, 1800), (374, -1548), (578, 1548)] := by
  change add (mul [(1, -126)] (minor tbl 0x5216510)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x6416410, [(1, 2016)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -2907), (12, 423), (20, -477), (28, 2232), (44, -702), (52, 1431), (66, 306), (68, 5391), (98, -4032), (102, -1854), (110, -477), (154, 1296), (170, 477), (238, 9864), (374, -1548), (578, -2484)] := by
  change add (mul [(1, 2016)] (minor tbl 0x6416410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5416410, [(1, -1074)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, -2907), (12, 423), (20, -477), (28, -990), (44, 2520), (52, 357), (66, 306), (68, 5391), (98, -4032), (102, -1854), (110, -477), (154, 1296), (170, 477), (182, 2148), (238, 9864), (374, -1548), (442, -2148), (578, -2484)] := by
  change add (mul [(1, -1074)] (minor tbl 0x5416410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x6316410, [(1, 261)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -3168), (12, 423), (20, -738), (28, -990), (44, 2781), (52, 618), (66, 306), (68, 6174), (70, 261), (98, -4032), (102, -1854), (110, -477), (154, 1296), (170, 738), (182, 1626), (238, 10386), (374, -2592), (442, -1626), (578, -3006)] := by
  change add (mul [(1, 261)] (minor tbl 0x6316410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x5316410, [(1, 195)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -2973), (12, 423), (20, -933), (28, -990), (44, 2196), (52, 1203), (66, 306), (68, 5979), (70, 261), (98, -4032), (102, -1854), (110, -672), (130, 195), (154, 1296), (170, 933), (182, 1626), (238, 10386), (242, 390), (338, -390), (374, -2982), (442, -1236), (578, -3006)] := by
  change add (mul [(1, 195)] (minor tbl 0x5316410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x4316410, [(1, -813)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -3786), (12, 423), (20, -120), (28, 636), (44, 3009), (52, -1236), (66, 306), (68, 6792), (70, 1074), (98, -4032), (102, -1854), (110, -672), (130, 195), (154, -330), (170, 120), (182, 1626), (238, 10386), (242, 390), (338, -390), (374, -1356), (442, -1236), (578, -3006)] := by
  change add (mul [(1, -813)] (minor tbl 0x4316410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x6216410, [(1, -3393)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -393), (12, 3816), (20, -3513), (28, -2757), (42, -3393), (44, 3009), (52, -1236), (66, 306), (68, -3387), (70, 1074), (98, 2754), (102, -5247), (110, -672), (130, 195), (154, -330), (170, 13692), (182, 1626), (238, -3186), (242, 390), (338, -390), (374, -1356), (442, -1236), (578, 3780)] := by
  change add (mul [(1, -3393)] (minor tbl 0x6216410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5216410, [(1, 753)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 360), (12, 3063), (20, -4266), (28, -498), (42, -3393), (44, 1503), (52, -1236), (66, -447), (68, -4140), (70, 1074), (78, 753), (98, 2754), (102, -4494), (110, 834), (130, 195), (154, -330), (170, 12186), (182, 120), (238, -3186), (242, 390), (338, -390), (374, -1356), (442, 270), (578, 3780)] := by
  change add (mul [(1, 753)] (minor tbl 0x5216410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x4216410, [(1, 3420)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 3780), (12, -357), (20, -7686), (28, 2922), (42, -6813), (44, 1503), (52, -1236), (66, -447), (68, -7560), (70, 7914), (78, 753), (98, 2754), (102, -1074), (110, 834), (130, 195), (154, -330), (170, 5346), (182, 120), (238, -3186), (242, 390), (338, -390), (374, -1356), (442, 270), (578, 3780)] := by
  change add (mul [(1, 3420)] (minor tbl 0x4216410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x5415410, [(1, -195)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 3780), (12, -357), (20, -7686), (28, 2922), (42, -6813), (44, 1503), (52, -2406), (66, -447), (68, -7560), (70, 7914), (78, 753), (98, 2754), (102, -1074), (110, 834), (130, 195), (154, -330), (170, 5346), (182, 120), (238, -3186), (242, 390), (374, -1356), (442, 270), (578, 3780)] := by
  change add (mul [(1, -195)] (minor tbl 0x5415410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x6315410, [(1, -270)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 3780), (12, -627), (20, -7686), (28, 2382), (42, -6273), (44, 2313), (52, -2406), (66, -447), (68, -7560), (70, 7644), (78, 753), (98, 2754), (102, -1614), (110, 1104), (130, 195), (154, -330), (170, 5346), (182, 120), (238, -3186), (242, -150), (374, -816), (442, 270), (578, 3780)] := by
  change add (mul [(1, -270)] (minor tbl 0x6315410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x5315410, [(1, 607)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 3780), (12, 1194), (20, -7686), (28, 2382), (42, -6273), (44, 492), (52, -1192), (66, -447), (68, -7560), (70, 7644), (78, -461), (98, 2754), (102, -1614), (110, 1104), (130, 802), (154, -330), (170, 5346), (182, 120), (238, -3186), (242, -150), (374, -816), (442, 270), (578, 3780)] := by
  change add (mul [(1, 607)] (minor tbl 0x5315410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x4315410, [(1, 270)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 3780), (12, 2004), (20, -7686), (28, 2382), (42, -6273), (44, -318), (52, -1732), (66, -447), (68, -7560), (70, 7644), (78, -461), (98, 2754), (102, -1614), (110, 1104), (130, 532), (154, -330), (170, 5346), (182, 120), (238, -3186), (242, -150), (286, 540), (374, -816), (442, 270), (578, 3780)] := by
  change add (mul [(1, 270)] (minor tbl 0x4315410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x6215410, [(1, -1875)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 3780), (12, 2004), (20, -5811), (28, -3243), (42, -8148), (44, 3432), (52, -1732), (66, 1428), (68, -7560), (70, 7644), (78, -461), (98, 6504), (102, -1614), (110, -2646), (130, 532), (154, -330), (170, 9096), (182, 120), (238, -6936), (242, -150), (286, 540), (374, -816), (442, 270), (578, 3780)] := by
  change add (mul [(1, -1875)] (minor tbl 0x6215410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x5215410, [(1, 642)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 3780), (12, 2004), (20, -7737), (28, -1317), (42, -8148), (44, 3432), (52, -448), (66, 1428), (68, -7560), (70, 7644), (78, 181), (98, 6504), (102, -1614), (110, -2646), (130, 532), (154, -330), (170, 9096), (182, -1164), (238, -6936), (242, -150), (286, 540), (374, -816), (442, 270), (578, 3780)] := by
  change add (mul [(1, 642)] (minor tbl 0x5215410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x4215410, [(1, -4589)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 3780), (12, 2004), (20, 6030), (28, -15084), (42, -8148), (44, 3432), (52, 8730), (66, 1428), (68, -7560), (70, 7644), (78, 4770), (98, 6504), (102, -1614), (110, -2646), (130, -8646), (154, -330), (170, 9096), (182, -1164), (238, -6936), (242, -150), (286, 540), (374, -816), (442, 270), (578, 3780)] := by
  change add (mul [(1, -4589)] (minor tbl 0x4215410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x4316310, [(1, 270)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 3780), (12, 2004), (20, 6300), (28, -15084), (42, -8148), (44, 3432), (50, -270), (52, 9270), (66, 1428), (68, -8100), (70, 6564), (78, 4770), (98, 6504), (102, -1614), (110, -2376), (130, -8376), (154, -330), (170, 9906), (175, 270), (182, -1164), (238, -6936), (242, -150), (374, -276), (425, -270), (442, 270), (578, 3780)] := by
  change add (mul [(1, 270)] (minor tbl 0x4316310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x6216310, [(1, -135)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 3645), (12, 2139), (20, 6435), (28, -15084), (42, -8148), (44, 3432), (50, -270), (52, 9270), (66, 1428), (68, -7560), (70, 6429), (78, 4635), (98, 6504), (102, -2019), (110, -2376), (130, -8376), (154, -330), (170, 9501), (175, 270), (182, -894), (238, -7206), (242, -150), (255, 270), (374, -276), (425, -270), (578, 4050)] := by
  change add (mul [(1, -135)] (minor tbl 0x6216310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x5216310, [(1, 447)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 3198), (12, 2139), (18, 447), (20, 6882), (28, -14190), (30, -447), (42, -9042), (44, 4326), (50, -270), (52, 9270), (66, 534), (68, -9348), (70, 6876), (78, 4635), (98, 6504), (102, -231), (110, -3270), (130, -8376), (154, -330), (165, 447), (170, 9948), (175, 270), (182, -894), (238, -7206), (242, -150), (255, -177), (374, -276), (425, -270), (578, 4050)] := by
  change add (mul [(1, 447)] (minor tbl 0x5216310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4216310, [(1, 138)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 3060), (12, 2139), (18, 447), (20, 7020), (28, -13638), (30, -585), (42, -9318), (44, 4326), (50, -270), (52, 9270), (66, 672), (68, -9900), (70, 6738), (78, 4635), (98, 6504), (102, 45), (105, 138), (110, -3270), (130, -8376), (154, -606), (165, 447), (170, 10086), (175, 270), (182, -894), (238, -7206), (242, -150), (255, -315), (425, -270), (578, 4050)] := by
  change add (mul [(1, 138)] (minor tbl 0x4216310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x3216310, [(1, 270)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 3060), (12, 2139), (18, 447), (20, 6750), (28, -13638), (30, -855), (42, -9318), (44, 4326), (52, 9810), (66, 672), (68, -10440), (70, 7818), (78, 4095), (98, 6504), (102, 585), (105, 138), (110, -3270), (130, -8916), (154, -606), (165, 447), (170, 9546), (182, -894), (195, 270), (238, -7206), (242, -150), (255, -585), (578, 4050)] := by
  change add (mul [(1, 270)] (minor tbl 0x3216310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x6215310, [(1, -447)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 3507), (12, 1692), (18, 447), (20, 6750), (28, -13638), (30, -408), (42, -9318), (44, 3432), (52, 8916), (66, 1566), (68, -8652), (70, 7371), (78, 3648), (98, 6504), (102, 138), (105, 138), (110, -2376), (130, -8916), (154, -606), (170, 8652), (195, 270), (238, -8100), (242, -150), (255, -138), (578, 4050)] := by
  change add (mul [(1, -447)] (minor tbl 0x6215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x5215310, [(1, 756)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, -273), (12, 4716), (18, 1203), (20, 8262), (28, -12126), (30, -1920), (42, -10830), (44, 3432), (52, 8916), (66, 1566), (68, -8652), (70, 8127), (78, 3648), (98, 6504), (102, 138), (105, 138), (110, -2376), (130, -8916), (154, -606), (170, 8652), (195, 270), (238, -8100), (242, -150), (255, -138), (578, 4050)] := by
  change add (mul [(1, 756)] (minor tbl 0x5215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4215310, [(1, -303)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 1242), (12, 4110), (18, 1203), (20, 7656), (28, -12732), (30, -1314), (42, -10830), (44, 2826), (52, 8310), (66, 1263), (68, -8652), (70, 7824), (78, 4254), (98, 6504), (102, 138), (105, 138), (110, -2376), (130, -8310), (170, 8652), (195, -33), (238, -8100), (242, -150), (255, -138), (578, 4050)] := by
  change add (mul [(1, -303)] (minor tbl 0x4215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4314310, [(1, -75)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 1392), (12, 4110), (18, 1203), (20, 7356), (28, -12732), (30, -1314), (42, -10830), (44, 2526), (50, 150), (52, 8310), (66, 1263), (68, -8652), (70, 7824), (78, 4254), (98, 6504), (102, 138), (105, 138), (110, -2526), (130, -8310), (170, 8652), (195, -33), (238, -8100), (255, -138), (578, 4050)] := by
  change add (mul [(1, -75)] (minor tbl 0x4314310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x6214310, [(1, -4188)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 5580), (12, -78), (18, 1203), (20, 7356), (28, -21108), (30, 2874), (42, -2454), (44, 2526), (50, -4038), (52, -66), (66, 1263), (68, 8100), (70, 16200), (78, 66), (98, 6504), (102, -4050), (105, -4050), (110, -2526), (130, 66), (170, -8100), (195, -33), (238, -8100), (255, 4050), (578, 4050)] := by
  change add (mul [(1, -4188)] (minor tbl 0x6214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x5214310, [(1, 33)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 5415), (12, 54), (18, 1236), (20, 7488), (28, -21108), (30, 2742), (42, -2454), (44, 2526), (50, -4005), (66, 1263), (68, 8100), (70, 16200), (98, 6504), (102, -4050), (105, -4050), (110, -2526), (170, -8100), (238, -8100), (255, 4050), (578, 4050)] := by
  change add (mul [(1, 33)] (minor tbl 0x5214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4214310, [(1, -1263)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 11730), (12, -2472), (18, 1236), (20, 2436), (28, -21108), (30, 5268), (42, -2454), (50, -5268), (68, 8100), (70, 16200), (98, 6504), (102, -4050), (105, -4050), (170, -8100), (238, -8100), (255, 4050), (578, 4050)] := by
  change add (mul [(1, -1263)] (minor tbl 0x4214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x6216210, [(1, 2025)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 11730), (12, -6522), (18, 1236), (20, 2436), (28, -21108), (30, 5268), (42, 1596), (50, -5268), (68, 8100), (70, 16200), (98, 2454), (102, 8100), (105, -4050), (153, -4050), (170, -8100), (255, 4050)] := by
  change add (mul [(1, 2025)] (minor tbl 0x6216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x3216210, [(1, -4050)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 11730), (12, -10572), (18, 5286), (20, 2436), (28, -13008), (30, 1218), (42, -6504), (50, -5268), (70, 8100), (78, 16200), (98, 2454), (117, -4050)] := by
  change add (mul [(1, -4050)] (minor tbl 0x3216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, 1227)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 9276), (12, -5664), (18, 2832), (20, 2436), (28, -8100), (30, 1218), (42, -4050), (50, -5268), (70, 8100), (78, 16200), (117, -4050)] := by
  change add (mul [(1, 1227)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x4215210, [(1, 4050)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 1176), (12, 10536), (18, -5268), (20, 10536), (30, 5268), (50, -5268)] := by
  change add (mul [(1, 4050)] (minor tbl 0x4215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -2634)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 6444)] := by
  change add (mul [(1, -2634)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x47698da180470000, scale := 6444,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 6444) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes663534

#print axioms Core4Spokes663534.all_checked
#print axioms Core4Spokes663534.no_realization

namespace Core4Spokes664355

private abbrev tbl := table 7 7 0x5b5991a180470000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x4216210 = [(12, 1), (18, -1), (30, 1), (44, 2), (66, 1), (68, -2), (78, -4), (102, 3), (110, -2), (117, 1), (153, -1), (170, 2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x5216210 = [(12, 1), (18, -1), (42, 1), (44, 2), (66, 1), (68, -2), (78, -4), (102, 3), (117, 1), (153, -1), (154, -2), (238, 2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x6216210 = [(12, -2), (66, 2), (102, 6), (153, -2), (242, -2), (374, 4), (578, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x6214310 = [(8, -1), (12, 1), (28, 2), (30, -1), (42, 1), (50, 1), (52, 2), (68, -4), (70, -2), (78, -2), (102, 1), (130, -2), (170, 4), (195, 1), (255, -1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x6215310 = [(8, -1), (12, 1), (28, 2), (30, -1), (42, 1), (52, 2), (68, -4), (70, 1), (78, -2), (98, -2), (102, 1), (130, -2), (170, 2), (195, 1), (238, 2), (255, -1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4216310 = [(8, -1), (20, 1), (30, -1), (44, 2), (52, 2), (66, 1), (68, -4), (78, -2), (102, 2), (110, 1), (130, -2), (170, 1), (195, 1), (242, -2), (255, -1), (374, 2)] := by decide +kernel
private theorem minor_15 : minor tbl 0x5216310 = [(8, -1), (18, 1), (20, 1), (30, -1), (44, 2), (52, 2), (66, -2), (68, -4), (78, -2), (102, 4), (110, 1), (130, -2), (170, 1), (195, 1), (255, -1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x6216310 = [(8, 1), (12, -1), (20, -1), (42, 1), (68, -4), (102, 3), (110, 1), (154, -2), (170, 3), (238, 2), (255, -2), (374, 2), (578, -2)] := by decide +kernel
private theorem minor_17 : minor tbl 0x4316310 = [(20, 1), (28, 2), (50, -1), (68, -2), (70, 1), (110, 1), (130, -4), (154, -2), (170, 3), (325, 1), (374, 2), (425, -1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x5316310 = [(20, 1), (28, 2), (30, 1), (42, -2), (50, -1), (68, -2), (70, 1), (102, 2), (130, -4), (170, 3), (325, 1), (425, -1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x6316310 = [(20, -2), (70, 2), (98, -2), (170, 6), (238, 4), (425, -2), (578, -2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x6215410 = [(20, -1), (28, 1), (130, 2), (170, -2), (182, -2), (238, 2)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5216410 = [(8, 1), (12, -1), (20, -1), (44, 3), (52, -2), (68, -1), (102, 1), (130, 2), (170, -2), (286, -2), (442, 2)] := by decide +kernel
private theorem minor_23 : minor tbl 0x6216410 = [(8, -1), (12, -1), (20, 1), (44, 1), (68, 3), (78, 1), (102, 1), (170, -4), (286, -2), (374, 2), (442, 2), (578, -2)] := by decide +kernel

private def tail_24 : List WeightedMinor := []
private theorem value_24 : sumTerms tbl tail_24 = [] := rfl
private def tail_23 : List WeightedMinor := (0x6216410, [(1, 260)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, -260), (12, -260), (20, 260), (44, 260), (68, 780), (78, 260), (102, 260), (170, -1040), (286, -520), (374, 520), (442, 520), (578, -520)] := by
  change add (mul [(1, 260)] (minor tbl 0x6216410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5216410, [(1, -260)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, -520), (20, 520), (44, -520), (52, 520), (68, 1040), (78, 260), (130, -520), (170, -520), (374, 520), (578, -520)] := by
  change add (mul [(1, -260)] (minor tbl 0x5216410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x6215410, [(1, 260)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, -520), (20, 260), (28, 260), (44, -520), (52, 520), (68, 1040), (78, 260), (170, -1040), (182, -520), (238, 520), (374, 520), (578, -520)] := by
  change add (mul [(1, 260)] (minor tbl 0x6215410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x5215410, [(1, -260)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, -520), (20, 1040), (28, -520), (44, -520), (68, 1040), (170, -1040), (238, 520), (374, 520), (578, -520)] := by
  change add (mul [(1, -260)] (minor tbl 0x5215410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x6316310, [(1, -45)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, -520), (20, 1130), (28, -520), (44, -520), (68, 1040), (70, -90), (98, 90), (170, -1310), (238, 340), (374, 520), (425, 90), (578, -430)] := by
  change add (mul [(1, -45)] (minor tbl 0x6316310)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x5316310, [(1, 18)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, -520), (20, 1148), (28, -484), (30, 18), (42, -36), (44, -520), (50, -18), (68, 1004), (70, -72), (98, 90), (102, 36), (130, -72), (170, -1256), (238, 340), (325, 18), (374, 520), (425, 72), (578, -430)] := by
  change add (mul [(1, 18)] (minor tbl 0x5316310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x4316310, [(1, 72)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, -520), (20, 1220), (28, -340), (30, 18), (42, -36), (44, -520), (50, -90), (68, 860), (98, 90), (102, 36), (110, 72), (130, -360), (154, -144), (170, -1040), (238, 340), (325, 90), (374, 664), (578, -430)] := by
  change add (mul [(1, 72)] (minor tbl 0x4316310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x6216310, [(1, -40)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, -560), (12, 40), (20, 1260), (28, -340), (30, 18), (42, -76), (44, -520), (50, -90), (68, 1020), (98, 90), (102, -84), (110, 32), (130, -360), (154, -64), (170, -1160), (238, 260), (255, 80), (325, 90), (374, 584), (578, -350)] := by
  change add (mul [(1, -40)] (minor tbl 0x6216310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x5216310, [(1, -18)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, -542), (12, 40), (18, -18), (20, 1242), (28, -340), (30, 36), (42, -76), (44, -556), (50, -90), (52, -36), (66, 36), (68, 1092), (78, 36), (98, 90), (102, -156), (110, 14), (130, -324), (154, -64), (170, -1178), (195, -18), (238, 260), (255, 98), (325, 90), (374, 584), (578, -350)] := by
  change add (mul [(1, -18)] (minor tbl 0x5216310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4216310, [(1, 58)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -600), (12, 40), (18, -18), (20, 1300), (28, -340), (30, -22), (42, -76), (44, -440), (50, -90), (52, 80), (66, 94), (68, 860), (78, -80), (98, 90), (102, -40), (110, 72), (130, -440), (154, -64), (170, -1120), (195, 40), (238, 260), (242, -116), (255, 40), (325, 90), (374, 700), (578, -350)] := by
  change add (mul [(1, 58)] (minor tbl 0x4216310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4315310, [(1, -90)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, -420), (12, -140), (18, -18), (20, 940), (28, -340), (30, -112), (42, -76), (44, -620), (50, 90), (52, 80), (66, 274), (68, 860), (78, -80), (98, 90), (102, -40), (110, -18), (130, -80), (154, -64), (170, -1120), (195, 40), (238, 260), (242, -116), (255, 40), (374, 700), (578, -350)] := by
  change add (mul [(1, -90)] (minor tbl 0x4315310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x6215310, [(1, -202)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, -218), (12, -342), (18, -18), (20, 940), (28, -744), (30, 90), (42, -278), (44, -620), (50, 90), (52, -324), (66, 274), (68, 1668), (70, -202), (78, 324), (98, 494), (102, -242), (110, -18), (130, 324), (154, -64), (170, -1524), (195, -162), (238, -144), (242, -116), (255, 242), (374, 700), (578, -350)] := by
  change add (mul [(1, -202)] (minor tbl 0x6215310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x5215310, [(1, 90)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, -668), (12, 18), (18, 72), (20, 1120), (28, -564), (30, -90), (42, -458), (44, -620), (50, 90), (52, -324), (66, 274), (68, 1668), (70, -112), (78, 324), (98, 494), (102, -242), (110, -18), (130, 324), (154, -64), (170, -1524), (195, -162), (238, -144), (242, -116), (255, 242), (374, 700), (578, -350)] := by
  change add (mul [(1, 90)] (minor tbl 0x5215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4215310, [(1, -104)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, -148), (12, -190), (18, 72), (20, 912), (28, -772), (30, 118), (42, -458), (44, -828), (50, 90), (52, -532), (66, 170), (68, 1668), (70, -216), (78, 532), (98, 494), (102, -242), (110, -18), (130, 532), (154, 144), (170, -1524), (195, -266), (238, -144), (242, -116), (255, 242), (374, 700), (578, -350)] := by
  change add (mul [(1, -104)] (minor tbl 0x4215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4314310, [(1, 117)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, -382), (12, -190), (18, 72), (20, 1380), (28, -772), (30, 118), (42, -458), (44, -360), (50, -144), (52, -532), (66, 170), (68, 1668), (70, -216), (78, 532), (98, 494), (102, -242), (110, 216), (130, 532), (154, 144), (170, -1524), (195, -266), (238, -144), (242, -350), (255, 242), (374, 700), (578, -350)] := by
  change add (mul [(1, 117)] (minor tbl 0x4314310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x6214310, [(1, 242)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, -624), (12, 52), (18, 72), (20, 1380), (28, -288), (30, -124), (42, -216), (44, -360), (50, 98), (52, -48), (66, 170), (68, 700), (70, -700), (78, 48), (98, 494), (110, 216), (130, 48), (154, 144), (170, -556), (195, -24), (238, -144), (242, -350), (374, 700), (578, -350)] := by
  change add (mul [(1, 242)] (minor tbl 0x6214310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x5214310, [(1, 24)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, -744), (12, 148), (18, 96), (20, 1476), (28, -288), (30, -220), (42, -216), (44, -360), (50, 122), (66, 170), (68, 700), (70, -700), (98, 494), (110, 216), (154, 144), (170, -556), (238, -144), (242, -350), (374, 700), (578, -350)] := by
  change add (mul [(1, 24)] (minor tbl 0x5214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x4214310, [(1, -170)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 106), (12, -192), (18, 96), (20, 796), (28, -288), (30, 120), (42, -216), (44, -700), (50, -48), (68, 700), (70, -700), (98, 494), (110, 556), (154, 144), (170, -556), (238, -144), (242, -350), (374, 700), (578, -350)] := by
  change add (mul [(1, -170)] (minor tbl 0x4214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x6216210, [(1, -175)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 106), (12, 158), (18, 96), (20, 796), (28, -288), (30, 120), (42, -216), (44, -700), (50, -48), (66, -350), (68, 700), (70, -700), (98, 494), (102, -1050), (110, 556), (153, 350), (154, 144), (170, -556), (238, -144)] := by
  change add (mul [(1, -175)] (minor tbl 0x6216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x5216210, [(1, 72)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 106), (12, 230), (18, 24), (20, 796), (28, -288), (30, 120), (42, -144), (44, -556), (50, -48), (66, -278), (68, 556), (70, -700), (78, -288), (98, 494), (102, -834), (110, 556), (117, 72), (153, 278), (170, -556)] := by
  change add (mul [(1, 72)] (minor tbl 0x5216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x4216210, [(1, 278)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 106), (12, 508), (18, -254), (20, 796), (28, -288), (30, 398), (42, -144), (50, -48), (70, -700), (78, -1400), (98, 494), (117, 350)] := by
  change add (mul [(1, 278)] (minor tbl 0x4216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, 247)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -388), (12, 1496), (18, -748), (20, 796), (28, 700), (30, 398), (42, 350), (50, -48), (70, -700), (78, -1400), (117, 350)] := by
  change add (mul [(1, 247)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x4215210, [(1, -350)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 312), (12, 96), (18, -48), (20, 96), (30, 48), (50, -48)] := by
  change add (mul [(1, -350)] (minor tbl 0x4215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -24)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 360)] := by
  change add (mul [(1, -24)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x5b5991a180470000, scale := 360,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 360) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes664355

#print axioms Core4Spokes664355.all_checked
#print axioms Core4Spokes664355.no_realization

namespace Core4Spokes664530

private abbrev tbl := table 7 7 0x76991a180470000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5216210 = [(12, -3), (42, 1), (44, 2), (66, 1), (68, -2), (102, 3), (153, -1), (154, -2), (238, 2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x6216210 = [(12, -2), (66, 2), (102, 6), (153, -2), (242, -2), (374, 4), (578, -2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x6214310 = [(8, -1), (12, 1), (28, 2), (30, -1), (42, -2), (50, 1), (52, 2), (68, -4), (70, -2), (78, 1), (102, 1), (105, 1), (130, -2), (170, 4), (255, -1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x6215310 = [(8, 1), (12, -1), (20, -2), (52, 2), (68, -4), (70, 1), (78, 1), (102, 1), (170, 2), (182, -2), (238, 2), (255, -1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x4216310 = [(8, -1), (20, 1), (28, 2), (30, -1), (42, -2), (44, 2), (66, 1), (68, -4), (70, -2), (102, 2), (105, 1), (110, 1), (170, 1), (242, -2), (255, -1), (374, 2)] := by decide +kernel
private theorem minor_12 : minor tbl 0x5216310 = [(8, 1), (12, -2), (18, 1), (20, -1), (44, 2), (66, -2), (68, -4), (102, 4), (110, 1), (170, 1), (255, -1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x6216310 = [(8, 1), (12, -1), (20, -1), (68, -4), (78, 1), (102, 3), (110, 1), (170, 3), (255, -2), (286, -2), (374, 2), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_14 : minor tbl 0x5316310 = [(20, -3), (30, 1), (52, 2), (68, -2), (78, -2), (102, 2), (130, 1), (170, 3), (425, -1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x6316310 = [(20, -2), (130, 2), (170, 6), (338, -2), (425, -2), (442, 4), (578, -2)] := by decide +kernel
private theorem minor_16 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_17 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x6215410 = [(8, -2), (12, -1), (20, 1), (28, 3), (42, 1), (98, -2), (170, -2), (238, 2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x6315410 = [(8, -2), (12, 1), (20, -1), (28, 2), (42, -2), (44, 1), (70, 1), (102, 2), (374, -2)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_23 : minor tbl 0x4216410 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, -1), (44, 3), (68, -1), (70, 2), (102, 1), (170, -2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5216410 = [(8, -1), (12, -2), (20, 1), (44, 3), (68, -1), (78, 1), (102, 1), (170, -2), (286, -2), (442, 2)] := by decide +kernel
private theorem minor_25 : minor tbl 0x6216410 = [(8, -1), (12, -1), (20, 1), (42, 1), (44, 1), (68, 3), (102, 1), (154, -2), (170, -4), (238, 2), (374, 2), (578, -2)] := by decide +kernel
private theorem minor_26 : minor tbl 0x4316410 = [(8, 1), (20, -1), (28, -2), (44, -1), (52, 3), (68, -1), (70, -1), (154, 2), (170, 1), (374, -2)] := by decide +kernel
private theorem minor_27 : minor tbl 0x5316410 = [(8, -1), (20, -2), (44, 1), (52, 3), (68, -1), (130, 1), (170, 1), (338, -2), (374, -2), (442, 2)] := by decide +kernel
private theorem minor_28 : minor tbl 0x6316410 = [(8, -1), (20, -1), (44, 1), (52, 1), (68, 3), (70, 1), (170, 1), (182, -2), (238, 2), (374, -4), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_29 : minor tbl 0x5416410 = [(8, -3), (28, 3), (52, 1), (182, -2), (442, 2)] := by decide +kernel
private theorem minor_30 : minor tbl 0x6416410 = [(8, -2), (28, 2), (68, 4), (98, -2), (238, 4), (578, -2)] := by decide +kernel
private theorem minor_31 : minor tbl 0x5216510 = [(8, -1), (12, -2), (28, 1), (44, 3), (68, -1), (102, 1), (238, -2)] := by decide +kernel
private theorem minor_32 : minor tbl 0x6216510 = [(8, -1), (28, 1), (44, -1), (68, 5), (102, 1), (238, -4), (374, 2), (578, -2)] := by decide +kernel

private def tail_33 : List WeightedMinor := []
private theorem value_33 : sumTerms tbl tail_33 = [] := rfl
private def tail_32 : List WeightedMinor := (0x6216510, [(1, -693)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 693), (28, -693), (44, 693), (68, -3465), (102, -693), (238, 2772), (374, -1386), (578, 1386)] := by
  change add (mul [(1, -693)] (minor tbl 0x6216510)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x5216510, [(1, 2136)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -1443), (12, -4272), (28, 1443), (44, 7101), (68, -5601), (102, 1443), (238, -1500), (374, -1386), (578, 1386)] := by
  change add (mul [(1, 2136)] (minor tbl 0x5216510)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x6416410, [(1, 2335)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, -6113), (12, -4272), (28, 6113), (44, 7101), (68, 3739), (98, -4670), (102, 1443), (238, 7840), (374, -1386), (578, -3284)] := by
  change add (mul [(1, 2335)] (minor tbl 0x6416410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x5416410, [(1, -1964)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -221), (12, -4272), (28, 221), (44, 7101), (52, -1964), (68, 3739), (98, -4670), (102, 1443), (182, 3928), (238, 7840), (374, -1386), (442, -3928), (578, -3284)] := by
  change add (mul [(1, -1964)] (minor tbl 0x5416410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x6316410, [(1, 509)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -730), (12, -4272), (20, -509), (28, 221), (44, 7610), (52, -1455), (68, 5266), (70, 509), (98, -4670), (102, 1443), (170, 509), (182, 2910), (238, 8858), (374, -3422), (442, -2910), (578, -4302)] := by
  change add (mul [(1, 509)] (minor tbl 0x6316410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x5316410, [(1, -4649)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 3919), (12, -4272), (20, 8789), (28, 221), (44, 2961), (52, -15402), (68, 9915), (70, 509), (98, -4670), (102, 1443), (130, -4649), (170, -4140), (182, 2910), (238, 8858), (338, 9298), (374, 5876), (442, -12208), (578, -4302)] := by
  change add (mul [(1, -4649)] (minor tbl 0x5316410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x4316410, [(1, 50)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 3969), (12, -4272), (20, 8739), (28, 121), (44, 2911), (52, -15252), (68, 9865), (70, 459), (98, -4670), (102, 1443), (130, -4649), (154, 100), (170, -4090), (182, 2910), (238, 8858), (338, 9298), (374, 5776), (442, -12208), (578, -4302)] := by
  change add (mul [(1, 50)] (minor tbl 0x4316410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x6216410, [(1, -2686)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 6655), (12, -1586), (20, 6053), (28, 121), (42, -2686), (44, 225), (52, -15252), (68, 1807), (70, 459), (98, -4670), (102, -1243), (130, -4649), (154, 5472), (170, 6654), (182, 2910), (238, 3486), (338, 9298), (374, 404), (442, -12208), (578, 1070)] := by
  change add (mul [(1, -2686)] (minor tbl 0x6216410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5216410, [(1, 3427)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 3228), (12, -8440), (20, 9480), (28, 121), (42, -2686), (44, 10506), (52, -15252), (68, -1620), (70, 459), (78, 3427), (98, -4670), (102, 2184), (130, -4649), (154, 5472), (170, -200), (182, 2910), (238, 3486), (286, -6854), (338, 9298), (374, 404), (442, -5354), (578, 1070)] := by
  change add (mul [(1, 3427)] (minor tbl 0x5216410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x4216410, [(1, 520)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 3748), (12, -8960), (20, 8960), (28, -919), (42, -3206), (44, 12066), (52, -15252), (68, -2140), (70, 1499), (78, 3427), (98, -4670), (102, 2704), (130, -4649), (154, 5472), (170, -1240), (182, 2910), (238, 3486), (286, -6854), (338, 9298), (374, 404), (442, -5354), (578, 1070)] := by
  change add (mul [(1, 520)] (minor tbl 0x4216410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5415410, [(1, 3127)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 3748), (12, -8960), (20, 8960), (28, -919), (42, -3206), (44, 12066), (52, 3510), (68, -2140), (70, 1499), (78, 3427), (98, -4670), (102, 2704), (130, -4649), (154, 5472), (170, -1240), (182, 2910), (238, 3486), (286, -6854), (338, 3044), (374, 404), (442, -5354), (578, 1070)] := by
  change add (mul [(1, 3127)] (minor tbl 0x5415410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x6315410, [(1, -731)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 5210), (12, -9691), (20, 9691), (28, -2381), (42, -1744), (44, 11335), (52, 3510), (68, -2140), (70, 768), (78, 3427), (98, -4670), (102, 1242), (130, -4649), (154, 5472), (170, -1240), (182, 2910), (238, 3486), (286, -6854), (338, 3044), (374, 1866), (442, -5354), (578, 1070)] := by
  change add (mul [(1, -731)] (minor tbl 0x6315410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x5315410, [(1, 4499)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 5210), (12, 3806), (20, 9691), (28, -2381), (42, -1744), (44, -2162), (52, 12508), (68, -2140), (70, 768), (78, -5571), (98, -4670), (102, 1242), (130, -150), (154, 5472), (170, -1240), (182, 2910), (238, 3486), (286, -6854), (338, 3044), (374, 1866), (442, -5354), (578, 1070)] := by
  change add (mul [(1, 4499)] (minor tbl 0x5315410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x4315410, [(1, 3060)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 5210), (12, 12986), (20, 9691), (28, -2381), (42, -1744), (44, -11342), (52, 6388), (68, -2140), (70, 768), (78, -5571), (98, -4670), (102, 1242), (130, -3210), (154, 5472), (170, -1240), (182, 2910), (238, 3486), (286, -734), (338, 3044), (374, 1866), (442, -5354), (578, 1070)] := by
  change add (mul [(1, 3060)] (minor tbl 0x4315410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x6215410, [(1, -2204)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 9618), (12, 15190), (20, 7487), (28, -8993), (42, -3948), (44, -11342), (52, 6388), (68, -2140), (70, 768), (78, -5571), (98, -262), (102, 1242), (130, -3210), (154, 5472), (170, 3168), (182, 2910), (238, -922), (286, -734), (338, 3044), (374, 1866), (442, -5354), (578, 1070)] := by
  change add (mul [(1, -2204)] (minor tbl 0x6215410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x5215410, [(1, 2234)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 9618), (12, 15190), (20, 785), (28, -2291), (42, -3948), (44, -11342), (52, 10856), (68, -2140), (70, 768), (78, -3337), (98, -262), (102, 1242), (130, -3210), (154, 5472), (170, 3168), (182, -1558), (238, -922), (286, -734), (338, 3044), (374, 1866), (442, -5354), (578, 1070)] := by
  change add (mul [(1, 2234)] (minor tbl 0x5215410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x4215410, [(1, 931)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 9618), (12, 15190), (20, -2008), (28, 502), (42, -3948), (44, -11342), (52, 8994), (68, -2140), (70, 768), (78, -4268), (98, -262), (102, 1242), (130, -1348), (154, 5472), (170, 3168), (182, -1558), (238, -922), (286, -734), (338, 3044), (374, 1866), (442, -5354), (578, 1070)] := by
  change add (mul [(1, 931)] (minor tbl 0x4215410)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x6316310, [(1, 1522)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 9618), (12, 15190), (20, -5052), (28, 502), (42, -3948), (44, -11342), (52, 8994), (68, -2140), (70, 768), (78, -4268), (98, -262), (102, 1242), (130, 1696), (154, 5472), (170, 12300), (182, -1558), (238, -922), (286, -734), (374, 1866), (425, -3044), (442, 734), (578, -1974)] := by
  change add (mul [(1, 1522)] (minor tbl 0x6316310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x5316310, [(1, -3044)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 9618), (12, 15190), (20, 4080), (28, 502), (30, -3044), (42, -3948), (44, -11342), (52, 2906), (68, 3948), (70, 768), (78, 1820), (98, -262), (102, -4846), (130, -1348), (154, 5472), (170, 3168), (182, -1558), (238, -922), (286, -734), (374, 1866), (442, 734), (578, -1974)] := by
  change add (mul [(1, -3044)] (minor tbl 0x5316310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x6216310, [(1, -367)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 9251), (12, 15557), (20, 4447), (28, 502), (30, -3044), (42, -3948), (44, -11342), (52, 2906), (68, 5416), (70, 768), (78, 1453), (98, -262), (102, -5947), (110, -367), (130, -1348), (154, 5472), (170, 2067), (182, -1558), (238, -922), (255, 734), (374, 1132), (578, -1240)] := by
  change add (mul [(1, -367)] (minor tbl 0x6216310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x5216310, [(1, 1513)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 10764), (12, 12531), (18, 1513), (20, 2934), (28, 502), (30, -3044), (42, -3948), (44, -8316), (52, 2906), (66, -3026), (68, -636), (70, 768), (78, 1453), (98, -262), (102, 105), (110, 1146), (130, -1348), (154, 5472), (170, 3580), (182, -1558), (238, -922), (255, -779), (374, 1132), (578, -1240)] := by
  change add (mul [(1, 1513)] (minor tbl 0x5216310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x4216310, [(1, 674)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 10090), (12, 12531), (18, 1513), (20, 3608), (28, 1850), (30, -3718), (42, -5296), (44, -6968), (52, 2906), (66, -2352), (68, -3332), (70, -580), (78, 1453), (98, -262), (102, 1453), (105, 674), (110, 1820), (130, -1348), (154, 5472), (170, 4254), (182, -1558), (238, -922), (242, -1348), (255, -1453), (374, 2480), (578, -1240)] := by
  change add (mul [(1, 674)] (minor tbl 0x4216310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x6215310, [(1, -779)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 9311), (12, 13310), (18, 1513), (20, 5166), (28, 1850), (30, -3718), (42, -5296), (44, -6968), (52, 1348), (66, -2352), (68, -216), (70, -1359), (78, 674), (98, -262), (102, 674), (105, 674), (110, 1820), (130, -1348), (154, 5472), (170, 2696), (238, -2480), (242, -1348), (255, -674), (374, 2480), (578, -1240)] := by
  change add (mul [(1, -779)] (minor tbl 0x6215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x5215310, [(1, -1485)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 16736), (12, 7370), (18, 28), (20, 2196), (28, -1120), (30, -748), (42, -2326), (44, -6968), (52, 1348), (66, -2352), (68, -216), (70, -2844), (78, 674), (98, -262), (102, 674), (105, 674), (110, 1820), (130, -1348), (154, 5472), (170, 2696), (238, -2480), (242, -1348), (255, -674), (374, 2480), (578, -1240)] := by
  change add (mul [(1, -1485)] (minor tbl 0x5215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4215310, [(1, 1496)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 9256), (12, 10362), (18, 28), (20, 5188), (28, 1872), (30, -3740), (42, -2326), (44, -3976), (52, 4340), (66, -856), (68, -216), (70, -1348), (78, -2318), (98, -262), (102, 674), (105, 674), (110, 1820), (130, -4340), (154, 2480), (170, 2696), (195, 1496), (238, -2480), (242, -1348), (255, -674), (374, 2480), (578, -1240)] := by
  change add (mul [(1, 1496)] (minor tbl 0x4215310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x4314310, [(1, -54)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 9364), (12, 10362), (18, 28), (20, 4972), (28, 1872), (30, -3740), (42, -2326), (44, -4192), (50, 108), (52, 4340), (66, -856), (68, -216), (70, -1348), (78, -2318), (98, -262), (102, 674), (105, 674), (110, 1712), (130, -4340), (154, 2480), (170, 2696), (195, 1496), (238, -2480), (242, -1240), (255, -674), (374, 2480), (578, -1240)] := by
  change add (mul [(1, -54)] (minor tbl 0x4314310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x6214310, [(1, -674)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 10038), (12, 9688), (18, 28), (20, 4972), (28, 524), (30, -3066), (42, -978), (44, -4192), (50, -566), (52, 2992), (66, -856), (68, 2480), (78, -2992), (98, -262), (110, 1712), (130, -2992), (154, 2480), (195, 1496), (238, -2480), (242, -1240), (374, 2480), (578, -1240)] := by
  change add (mul [(1, -674)] (minor tbl 0x6214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x5214310, [(1, -1496)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 17518), (12, 3704), (18, -1468), (20, -1012), (28, 524), (30, 2918), (42, -978), (44, -4192), (50, -2062), (66, -856), (68, 2480), (98, -262), (110, 1712), (154, 2480), (238, -2480), (242, -1240), (374, 2480), (578, -1240)] := by
  change add (mul [(1, -1496)] (minor tbl 0x5214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x4214310, [(1, 856)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 13238), (12, 5416), (18, -1468), (20, 2412), (28, 524), (30, 1206), (42, -978), (44, -2480), (50, -1206), (68, 2480), (98, -262), (154, 2480), (238, -2480), (242, -1240), (374, 2480), (578, -1240)] := by
  change add (mul [(1, 856)] (minor tbl 0x4214310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x6216210, [(1, -620)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 13238), (12, 6656), (18, -1468), (20, 2412), (28, 524), (30, 1206), (42, -978), (44, -2480), (50, -1206), (66, -1240), (68, 2480), (98, -262), (102, -3720), (153, 1240), (154, 2480), (238, -2480)] := by
  change add (mul [(1, -620)] (minor tbl 0x6216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5216210, [(1, 1240)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 13238), (12, 2936), (18, -1468), (20, 2412), (28, 524), (30, 1206), (42, 262), (50, -1206), (98, -262)] := by
  change add (mul [(1, 1240)] (minor tbl 0x5216210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x5215210, [(1, -131)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 13500), (12, 2412), (18, -1206), (20, 2412), (30, 1206), (50, -1206)] := by
  change add (mul [(1, -131)] (minor tbl 0x5215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -603)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 14706)] := by
  change add (mul [(1, -603)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x76991a180470000, scale := 14706,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 14706) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes664530

#print axioms Core4Spokes664530.all_checked
#print axioms Core4Spokes664530.no_realization

namespace Core4Spokes664531

private abbrev tbl := table 7 7 0x176991a180470000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x3215210 = [(8, 2), (12, 3), (18, -6), (20, -2), (27, 1), (28, -2), (30, 2), (42, 2), (70, 2), (105, -1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x5216210 = [(12, 1), (18, -5), (27, 1), (42, 1), (44, 2), (66, 1), (68, -2), (102, 3), (153, -1), (154, -2), (238, 2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x6216210 = [(12, -2), (66, 2), (102, 6), (153, -2), (242, -2), (374, 4), (578, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x6214310 = [(8, -1), (12, 1), (28, 2), (30, -1), (42, -2), (50, 1), (52, 2), (68, -4), (70, -2), (78, 1), (102, 1), (105, 1), (130, -2), (170, 4), (255, -1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_9 : minor tbl 0x3215310 = [(8, -2), (12, 4), (18, -2), (20, -3), (30, -4), (45, 1), (50, 2), (70, 4), (175, -1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x6215310 = [(8, -1), (12, 3), (18, -2), (30, -3), (45, 1), (52, 2), (68, -4), (70, 1), (78, 1), (102, 1), (170, 2), (182, -2), (238, 2), (255, -1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4216310 = [(8, -1), (20, 1), (28, 2), (30, -1), (42, -2), (44, 2), (66, 1), (68, -4), (70, -2), (102, 2), (105, 1), (110, 1), (170, 1), (242, -2), (255, -1), (374, 2)] := by decide +kernel
private theorem minor_14 : minor tbl 0x5216310 = [(8, -1), (12, 2), (18, -1), (20, 1), (30, -3), (44, 2), (45, 1), (66, -2), (68, -4), (102, 4), (110, 1), (170, 1), (255, -1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x6216310 = [(8, 1), (12, -1), (20, -1), (68, -4), (78, 1), (102, 3), (110, 1), (170, 3), (255, -2), (286, -2), (374, 2), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_16 : minor tbl 0x4316310 = [(20, 1), (50, -1), (52, 2), (68, -2), (70, -4), (110, 1), (130, 1), (170, 3), (175, 1), (286, -2), (374, 2), (425, -1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x6316310 = [(20, -2), (130, 2), (170, 6), (338, -2), (425, -2), (442, 4), (578, -2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x6215410 = [(12, -2), (18, -1), (20, -1), (28, 3), (30, 2), (42, 1), (98, -2), (170, -2), (238, 2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x6315410 = [(12, -1), (28, 2), (30, -1), (42, -2), (44, -1), (66, 2), (70, 1), (102, 2), (374, -2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_25 : minor tbl 0x4216410 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, -1), (44, 3), (68, -1), (70, 2), (102, 1), (170, -2)] := by decide +kernel
private theorem minor_26 : minor tbl 0x5216410 = [(8, 1), (12, -3), (18, -1), (20, -1), (30, 2), (44, 3), (68, -1), (78, 1), (102, 1), (170, -2), (286, -2), (442, 2)] := by decide +kernel
private theorem minor_27 : minor tbl 0x6216410 = [(8, -1), (12, -1), (20, 1), (42, 1), (44, 1), (68, 3), (102, 1), (154, -2), (170, -4), (238, 2), (374, 2), (578, -2)] := by decide +kernel
private theorem minor_28 : minor tbl 0x4316410 = [(8, 1), (20, -1), (28, -2), (44, -1), (52, 3), (68, -1), (70, -1), (154, 2), (170, 1), (374, -2)] := by decide +kernel
private theorem minor_29 : minor tbl 0x5316410 = [(8, 1), (12, -2), (20, -1), (30, -1), (44, -1), (52, 3), (66, 2), (68, -1), (130, 1), (170, 1), (338, -2), (374, -2), (442, 2)] := by decide +kernel
private theorem minor_30 : minor tbl 0x6316410 = [(8, -1), (20, -1), (44, 1), (52, 1), (68, 3), (70, 1), (170, 1), (182, -2), (238, 2), (374, -4), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_31 : minor tbl 0x5416410 = [(12, -3), (28, 3), (52, 1), (182, -2), (442, 2)] := by decide +kernel
private theorem minor_32 : minor tbl 0x6416410 = [(8, -2), (28, 2), (68, 4), (98, -2), (238, 4), (578, -2)] := by decide +kernel
private theorem minor_33 : minor tbl 0x5216510 = [(8, 1), (12, -3), (18, -1), (28, -1), (42, 2), (44, 3), (68, -1), (102, 1), (238, -2)] := by decide +kernel
private theorem minor_34 : minor tbl 0x6216510 = [(8, -1), (12, -1), (18, 1), (28, 1), (44, 1), (66, -2), (68, 3), (102, 3), (238, -4), (374, 2), (578, -2)] := by decide +kernel
private theorem minor_35 : minor tbl 0x5316510 = [(8, 1), (12, -3), (18, 2), (20, -1), (30, -1), (52, 3), (68, -1), (102, -2), (170, 1)] := by decide +kernel

private def tail_36 : List WeightedMinor := []
private theorem value_36 : sumTerms tbl tail_36 = [] := rfl
private def tail_35 : List WeightedMinor := (0x5316510, [(1, -7752)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, -7752), (12, 23256), (18, -15504), (20, 7752), (30, 7752), (52, -23256), (68, 7752), (102, 15504), (170, -7752)] := by
  change add (mul [(1, -7752)] (minor tbl 0x5316510)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x6216510, [(1, 19179)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, -26931), (12, 4077), (18, 3675), (20, 7752), (28, 19179), (30, 7752), (44, 19179), (52, -23256), (66, -38358), (68, 65289), (102, 73041), (170, -7752), (238, -76716), (374, 38358), (578, -38358)] := by
  change add (mul [(1, 19179)] (minor tbl 0x6216510)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x5216510, [(1, -46251)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, -73182), (12, 142830), (18, 49926), (20, 7752), (28, 65430), (30, 7752), (42, -92502), (44, -119574), (52, -23256), (66, -38358), (68, 111540), (102, 26790), (170, -7752), (238, 15786), (374, 38358), (578, -38358)] := by
  change add (mul [(1, -46251)] (minor tbl 0x5216510)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x6416410, [(1, -11650)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, -49882), (12, 142830), (18, 49926), (20, 7752), (28, 42130), (30, 7752), (42, -92502), (44, -119574), (52, -23256), (66, -38358), (68, 64940), (98, 23300), (102, 26790), (170, -7752), (238, -30814), (374, 38358), (578, -15058)] := by
  change add (mul [(1, -11650)] (minor tbl 0x6416410)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x5416410, [(1, 9346)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -49882), (12, 114792), (18, 49926), (20, 7752), (28, 70168), (30, 7752), (42, -92502), (44, -119574), (52, -13910), (66, -38358), (68, 64940), (98, 23300), (102, 26790), (170, -7752), (182, -18692), (238, -30814), (374, 38358), (442, 18692), (578, -15058)] := by
  change add (mul [(1, 9346)] (minor tbl 0x5416410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x6316410, [(1, -12940)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, -36942), (12, 114792), (18, 49926), (20, 20692), (28, 70168), (30, 7752), (42, -92502), (44, -132514), (52, -26850), (66, -38358), (68, 26120), (70, -12940), (98, 23300), (102, 26790), (170, -20692), (182, 7188), (238, -56694), (374, 90118), (442, -7188), (578, 10822)] := by
  change add (mul [(1, -12940)] (minor tbl 0x6316410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x5316410, [(1, 4854)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -32088), (12, 105084), (18, 49926), (20, 15838), (28, 70168), (30, 2898), (42, -92502), (44, -137368), (52, -12288), (66, -28650), (68, 21266), (70, -12940), (98, 23300), (102, 26790), (130, 4854), (170, -15838), (182, 7188), (238, -56694), (338, -9708), (374, 80410), (442, 2520), (578, 10822)] := by
  change add (mul [(1, 4854)] (minor tbl 0x5316410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x4316410, [(1, 7654)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -24434), (12, 105084), (18, 49926), (20, 8184), (28, 54860), (30, 2898), (42, -92502), (44, -145022), (52, 10674), (66, -28650), (68, 13612), (70, -20594), (98, 23300), (102, 26790), (130, 4854), (154, 15308), (170, -8184), (182, 7188), (238, -56694), (338, -9708), (374, 65102), (442, 2520), (578, 10822)] := by
  change add (mul [(1, 7654)] (minor tbl 0x4316410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x6216410, [(1, 5411)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -29845), (12, 99673), (18, 49926), (20, 13595), (28, 54860), (30, 2898), (42, -87091), (44, -139611), (52, 10674), (66, -28650), (68, 29845), (70, -20594), (98, 23300), (102, 32201), (130, 4854), (154, 4486), (170, -29828), (182, 7188), (238, -45872), (338, -9708), (374, 75924), (442, 2520)] := by
  change add (mul [(1, 5411)] (minor tbl 0x6216410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x5216410, [(1, -2550)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -32395), (12, 107323), (18, 52476), (20, 16145), (28, 54860), (30, -2202), (42, -87091), (44, -147261), (52, 10674), (66, -28650), (68, 32395), (70, -20594), (78, -2550), (98, 23300), (102, 29651), (130, 4854), (154, 4486), (170, -24728), (182, 7188), (238, -45872), (286, 5100), (338, -9708), (374, 75924), (442, -2580)] := by
  change add (mul [(1, -2550)] (minor tbl 0x5216410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x4216410, [(1, 32395)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(12, 74928), (18, 52476), (20, -16250), (28, -9930), (30, -2202), (42, -119486), (44, -50076), (52, 10674), (66, -28650), (70, 44196), (78, -2550), (98, 23300), (102, 62046), (130, 4854), (154, 4486), (170, -89518), (182, 7188), (238, -45872), (286, 5100), (338, -9708), (374, 75924), (442, -2580)] := by
  change add (mul [(1, 32395)] (minor tbl 0x4216410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5415410, [(1, -777)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(12, 74928), (18, 52476), (20, -16250), (28, -9930), (30, -2202), (42, -119486), (44, -50076), (52, 6012), (66, -28650), (70, 44196), (78, -2550), (98, 23300), (102, 62046), (130, 4854), (154, 4486), (170, -89518), (182, 7188), (238, -45872), (286, 5100), (338, -8154), (374, 75924), (442, -2580)] := by
  change add (mul [(1, -777)] (minor tbl 0x5415410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x6315410, [(1, 8014)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(12, 66914), (18, 52476), (20, -16250), (28, 6098), (30, -10216), (42, -135514), (44, -58090), (52, 6012), (66, -12622), (70, 52210), (78, -2550), (98, 23300), (102, 78074), (130, 4854), (154, 4486), (170, -89518), (182, 7188), (238, -45872), (286, 5100), (338, -8154), (374, 59896), (442, -2580)] := by
  change add (mul [(1, 8014)] (minor tbl 0x6315410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5315410, [(1, 3594)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(12, 77696), (18, 52476), (20, -16250), (28, 6098), (30, -10216), (42, -135514), (44, -68872), (52, 13200), (66, -12622), (70, 52210), (78, -9738), (98, 23300), (102, 78074), (130, 8448), (154, 4486), (170, -89518), (182, 7188), (238, -45872), (286, 5100), (338, -8154), (374, 59896), (442, -2580)] := by
  change add (mul [(1, 3594)] (minor tbl 0x5315410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x4315410, [(1, 15048)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(12, 122840), (18, 52476), (20, -16250), (28, 6098), (30, -10216), (42, -135514), (44, -114016), (52, -16896), (66, -12622), (70, 52210), (78, -9738), (98, 23300), (102, 78074), (130, -6600), (154, 4486), (170, -89518), (182, 7188), (238, -45872), (286, 35196), (338, -8154), (374, 59896), (442, -2580)] := by
  change add (mul [(1, 15048)] (minor tbl 0x4315410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x6215410, [(1, 3454)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(12, 115932), (18, 49022), (20, -19704), (28, 16460), (30, -3308), (42, -132060), (44, -114016), (52, -16896), (66, -12622), (70, 52210), (78, -9738), (98, 16392), (102, 78074), (130, -6600), (154, 4486), (170, -96426), (182, 7188), (238, -38964), (286, 35196), (338, -8154), (374, 59896), (442, -2580)] := by
  change add (mul [(1, 3454)] (minor tbl 0x6215410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x5215410, [(1, -5154)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(12, 115932), (18, 49022), (20, -4242), (28, 998), (30, -3308), (42, -132060), (44, -114016), (52, -27204), (66, -12622), (70, 52210), (78, -14892), (98, 16392), (102, 78074), (130, -6600), (154, 4486), (170, -96426), (182, 17496), (238, -38964), (286, 35196), (338, -8154), (374, 59896), (442, -2580)] := by
  change add (mul [(1, -5154)] (minor tbl 0x5215410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x4215410, [(1, 29378)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(12, 115932), (18, 49022), (20, -92376), (28, 89132), (30, -3308), (42, -132060), (44, -114016), (52, -85960), (66, -12622), (70, 52210), (78, -44270), (98, 16392), (102, 78074), (130, 52156), (154, 4486), (170, -96426), (182, 17496), (238, -38964), (286, 35196), (338, -8154), (374, 59896), (442, -2580)] := by
  change add (mul [(1, 29378)] (minor tbl 0x4215410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x6316310, [(1, -4077)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(12, 115932), (18, 49022), (20, -84222), (28, 89132), (30, -3308), (42, -132060), (44, -114016), (52, -85960), (66, -12622), (70, 52210), (78, -44270), (98, 16392), (102, 78074), (130, 44002), (154, 4486), (170, -120888), (182, 17496), (238, -38964), (286, 35196), (374, 59896), (425, 8154), (442, -18888), (578, 8154)] := by
  change add (mul [(1, -4077)] (minor tbl 0x6316310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x4316310, [(1, 8154)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(12, 115932), (18, 49022), (20, -76068), (28, 89132), (30, -3308), (42, -132060), (44, -114016), (50, -8154), (52, -69652), (66, -12622), (68, -16308), (70, 19594), (78, -44270), (98, 16392), (102, 78074), (110, 8154), (130, 52156), (154, 4486), (170, -96426), (175, 8154), (182, 17496), (238, -38964), (286, 18888), (374, 76204), (442, -18888), (578, 8154)] := by
  change add (mul [(1, 8154)] (minor tbl 0x4316310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x6216310, [(1, 9444)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 9444), (12, 106488), (18, 49022), (20, -85512), (28, 89132), (30, -3308), (42, -132060), (44, -114016), (50, -8154), (52, -69652), (66, -12622), (68, -54084), (70, 19594), (78, -34826), (98, 16392), (102, 106406), (110, 17598), (130, 52156), (154, 4486), (170, -68094), (175, 8154), (182, 17496), (238, -38964), (255, -18888), (374, 95092), (578, -10734)] := by
  change add (mul [(1, 9444)] (minor tbl 0x6216310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x5216310, [(1, -16902)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 26346), (12, 72684), (18, 65924), (20, -102414), (28, 89132), (30, 47398), (42, -132060), (44, -147820), (45, -16902), (50, -8154), (52, -69652), (66, 21182), (68, 13524), (70, 19594), (78, -34826), (98, 16392), (102, 38798), (110, 696), (130, 52156), (154, 4486), (170, -84996), (175, 8154), (182, 17496), (238, -38964), (255, -1986), (374, 95092), (578, -10734)] := by
  change add (mul [(1, -16902)] (minor tbl 0x5216310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4216310, [(1, -36812)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 63158), (12, 72684), (18, 65924), (20, -139226), (28, 15508), (30, 84210), (42, -58436), (44, -221444), (45, -16902), (50, -8154), (52, -69652), (66, -15630), (68, 160772), (70, 93218), (78, -34826), (98, 16392), (102, -34826), (105, -36812), (110, -36116), (130, 52156), (154, 4486), (170, -121808), (175, 8154), (182, 17496), (238, -38964), (242, 73624), (255, 34826), (374, 21468), (578, -10734)] := by
  change add (mul [(1, -36812)] (minor tbl 0x4216310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x6215310, [(1, 8748)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 54410), (12, 98928), (18, 48428), (20, -139226), (28, 15508), (30, 57966), (42, -58436), (44, -221444), (45, -8154), (50, -8154), (52, -52156), (66, -15630), (68, 125780), (70, 101966), (78, -26078), (98, 16392), (102, -26078), (105, -36812), (110, -36116), (130, 52156), (154, 4486), (170, -104312), (175, 8154), (238, -21468), (242, 73624), (255, 26078), (374, 21468), (578, -10734)] := by
  change add (mul [(1, 8748)] (minor tbl 0x6215310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x5215310, [(1, -52467)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 316745), (12, -110940), (18, -4039), (20, -244160), (28, -89426), (30, 162900), (42, 46498), (44, -221444), (45, -8154), (50, -8154), (52, -52156), (66, -15630), (68, 125780), (70, 49499), (78, -26078), (98, 16392), (102, -26078), (105, -36812), (110, -36116), (130, 52156), (154, 4486), (170, -104312), (175, 8154), (238, -21468), (242, 73624), (255, 26078), (374, 21468), (578, -10734)] := by
  change add (mul [(1, -52467)] (minor tbl 0x5215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4215310, [(1, -8491)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 359200), (12, -127922), (18, -4039), (20, -261142), (28, -106408), (30, 179882), (42, 46498), (44, -238426), (45, -8154), (50, -8154), (52, -69138), (66, -24121), (68, 125780), (70, 41008), (78, -9096), (98, 16392), (102, -26078), (105, -36812), (110, -36116), (130, 69138), (154, 21468), (170, -104312), (175, 8154), (195, -8491), (238, -21468), (242, 73624), (255, 26078), (374, 21468), (578, -10734)] := by
  change add (mul [(1, -8491)] (minor tbl 0x4215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x3215310, [(1, 8154)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 342892), (12, -95306), (18, -20347), (20, -285604), (28, -106408), (30, 147266), (42, 46498), (44, -238426), (50, 8154), (52, -69138), (66, -24121), (68, 125780), (70, 73624), (78, -9096), (98, 16392), (102, -26078), (105, -36812), (110, -36116), (130, 69138), (154, 21468), (170, -104312), (195, -8491), (238, -21468), (242, 73624), (255, 26078), (374, 21468), (578, -10734)] := by
  change add (mul [(1, 8154)] (minor tbl 0x3215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4314310, [(1, 42179)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 258534), (12, -95306), (18, -20347), (20, -116888), (28, -106408), (30, 147266), (42, 46498), (44, -69710), (50, -76204), (52, -69138), (66, -24121), (68, 125780), (70, 73624), (78, -9096), (98, 16392), (102, -26078), (105, -36812), (110, 48242), (130, 69138), (154, 21468), (170, -104312), (195, -8491), (238, -21468), (242, -10734), (255, 26078), (374, 21468), (578, -10734)] := by
  change add (mul [(1, 42179)] (minor tbl 0x4314310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x6214310, [(1, 26078)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 232456), (12, -69228), (18, -20347), (20, -116888), (28, -54252), (30, 121188), (42, -5658), (44, -69710), (50, -50126), (52, -16982), (66, -24121), (68, 21468), (70, 21468), (78, 16982), (98, 16392), (105, -10734), (110, 48242), (130, 16982), (154, 21468), (195, -8491), (238, -21468), (242, -10734), (374, 21468), (578, -10734)] := by
  change add (mul [(1, 26078)] (minor tbl 0x6214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x5214310, [(1, 8491)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 190001), (12, -35264), (18, -11856), (20, -82924), (28, -54252), (30, 87224), (42, -5658), (44, -69710), (50, -41635), (66, -24121), (68, 21468), (70, 21468), (98, 16392), (105, -10734), (110, 48242), (154, 21468), (238, -21468), (242, -10734), (374, 21468), (578, -10734)] := by
  change add (mul [(1, 8491)] (minor tbl 0x5214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4214310, [(1, 24121)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 69396), (12, 12978), (18, -11856), (20, 13560), (28, -54252), (30, 38982), (42, -5658), (44, -21468), (50, -17514), (68, 21468), (70, 21468), (98, 16392), (105, -10734), (154, 21468), (238, -21468), (242, -10734), (374, 21468), (578, -10734)] := by
  change add (mul [(1, 24121)] (minor tbl 0x4214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x6216210, [(1, -5367)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 69396), (12, 23712), (18, -11856), (20, 13560), (28, -54252), (30, 38982), (42, -5658), (44, -21468), (50, -17514), (66, -10734), (68, 21468), (70, 21468), (98, 16392), (102, -32202), (105, -10734), (153, 10734), (154, 21468), (238, -21468)] := by
  change add (mul [(1, -5367)] (minor tbl 0x6216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x5216210, [(1, 10734)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 69396), (12, 34446), (18, -65526), (20, 13560), (27, 10734), (28, -54252), (30, 38982), (42, 5076), (50, -17514), (70, 21468), (98, 16392), (105, -10734)] := by
  change add (mul [(1, 10734)] (minor tbl 0x5216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, 8196)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 53004), (12, 67230), (18, -81918), (20, 13560), (27, 10734), (28, -21468), (30, 38982), (42, 21468), (50, -17514), (70, 21468), (105, -10734)] := by
  change add (mul [(1, 8196)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x3215210, [(1, -10734)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 31536), (12, 35028), (18, -17514), (20, 35028), (30, 17514), (50, -17514)] := by
  change add (mul [(1, -10734)] (minor tbl 0x3215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -8757)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 49050)] := by
  change add (mul [(1, -8757)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x176991a180470000, scale := 49050,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 49050) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes664531

#print axioms Core4Spokes664531.all_checked
#print axioms Core4Spokes664531.no_realization

namespace Core4Spokes664532

private abbrev tbl := table 7 7 0x276991a180470000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x3216210 = [(12, 1), (18, -1), (30, 1), (44, -2), (66, 2), (68, 2), (78, -4), (102, 2), (110, 2), (117, 1), (153, -1), (165, -1), (170, -2), (255, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x5216210 = [(12, 1), (18, -1), (30, -4), (42, 1), (44, 2), (45, 1), (66, 1), (68, -2), (102, 3), (153, -1), (154, -2), (238, 2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x6216210 = [(12, -2), (66, 2), (102, 6), (153, -2), (242, -2), (374, 4), (578, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x3214310 = [(8, -2), (12, 2), (20, -3), (30, -2), (44, 2), (50, 6), (66, -2), (110, -2), (125, -1), (165, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_8 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x6214310 = [(8, -1), (12, 1), (28, 2), (30, -1), (42, -2), (50, 1), (52, 2), (68, -4), (70, -2), (78, 1), (102, 1), (105, 1), (130, -2), (170, 4), (255, -1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_11 : minor tbl 0x3215310 = [(8, -2), (12, 4), (18, -2), (20, -3), (30, -4), (45, 1), (50, 2), (70, 4), (175, -1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x6215310 = [(8, -1), (12, 1), (20, 2), (30, -3), (50, -2), (52, 2), (68, -4), (70, 1), (75, 1), (78, 1), (102, 1), (170, 2), (182, -2), (238, 2), (255, -1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x4216310 = [(8, -1), (20, 1), (28, 2), (30, -1), (42, -2), (44, 2), (66, 1), (68, -4), (70, -2), (102, 2), (105, 1), (110, 1), (170, 1), (242, -2), (255, -1), (374, 2)] := by decide +kernel
private theorem minor_16 : minor tbl 0x5216310 = [(8, -1), (18, 1), (20, 3), (30, -3), (44, 2), (50, -2), (66, -2), (68, -4), (75, 1), (102, 4), (110, 1), (170, 1), (255, -1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x6216310 = [(8, 1), (12, -1), (20, -1), (68, -4), (78, 1), (102, 3), (110, 1), (170, 3), (255, -2), (286, -2), (374, 2), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x4316310 = [(20, 1), (50, -1), (52, 2), (68, -2), (70, -4), (110, 1), (130, 1), (170, 3), (175, 1), (286, -2), (374, 2), (425, -1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x5316310 = [(20, 1), (30, 1), (50, -5), (52, 2), (68, -2), (78, -2), (102, 2), (125, 1), (130, 1), (170, 3), (425, -1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x6316310 = [(20, -2), (130, 2), (170, 6), (338, -2), (425, -2), (442, 4), (578, -2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_23 : minor tbl 0x6215410 = [(20, -3), (28, 3), (30, -1), (42, 1), (50, 2), (98, -2), (170, -2), (238, 2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_26 : minor tbl 0x6315410 = [(12, 1), (20, -2), (28, 2), (42, -2), (44, -1), (50, -1), (70, 1), (102, 2), (110, 2), (374, -2)] := by decide +kernel
private theorem minor_27 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_28 : minor tbl 0x4216410 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, -1), (44, 3), (68, -1), (70, 2), (102, 1), (170, -2)] := by decide +kernel
private theorem minor_29 : minor tbl 0x5216410 = [(8, 1), (12, -1), (20, -3), (30, -1), (44, 3), (50, 2), (68, -1), (78, 1), (102, 1), (170, -2), (286, -2), (442, 2)] := by decide +kernel
private theorem minor_30 : minor tbl 0x6216410 = [(8, -1), (12, -1), (20, 1), (42, 1), (44, 1), (68, 3), (102, 1), (154, -2), (170, -4), (238, 2), (374, 2), (578, -2)] := by decide +kernel
private theorem minor_31 : minor tbl 0x4316410 = [(8, 1), (20, -1), (28, -2), (44, -1), (52, 3), (68, -1), (70, -1), (154, 2), (170, 1), (374, -2)] := by decide +kernel
private theorem minor_32 : minor tbl 0x5316410 = [(8, 1), (20, -3), (44, -1), (50, -1), (52, 3), (68, -1), (110, 2), (130, 1), (170, 1), (338, -2), (374, -2), (442, 2)] := by decide +kernel
private theorem minor_33 : minor tbl 0x6316410 = [(8, -1), (20, -1), (44, 1), (52, 1), (68, 3), (70, 1), (170, 1), (182, -2), (238, 2), (374, -4), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_34 : minor tbl 0x5416410 = [(20, -3), (28, 3), (52, 1), (182, -2), (442, 2)] := by decide +kernel
private theorem minor_35 : minor tbl 0x6416410 = [(8, -2), (28, 2), (68, 4), (98, -2), (238, 4), (578, -2)] := by decide +kernel
private theorem minor_36 : minor tbl 0x6216510 = [(8, -1), (12, -1), (28, 1), (30, 1), (44, 1), (68, 3), (102, 1), (110, -2), (170, 2), (238, -4), (374, 2), (578, -2)] := by decide +kernel
private theorem minor_37 : minor tbl 0x6316510 = [(8, -1), (12, 1), (20, -1), (50, 1), (52, 1), (68, 3), (102, -4), (130, -2), (170, 3), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_38 : minor tbl 0x6416510 = [(8, -2), (20, 1), (28, 1), (52, 1), (68, 4), (70, -2), (170, 2), (238, 2), (442, -4), (578, -2)] := by decide +kernel

private def tail_39 : List WeightedMinor := []
private theorem value_39 : sumTerms tbl tail_39 = [] := rfl
private def tail_38 : List WeightedMinor := (0x6416510, [(1, -978)]) :: tail_39
private theorem value_38 : sumTerms tbl tail_38 = [(8, 1956), (20, -978), (28, -978), (52, -978), (68, -3912), (70, 1956), (170, -1956), (238, -1956), (442, 3912), (578, 1956)] := by
  change add (mul [(1, -978)] (minor tbl 0x6416510)) (sumTerms tbl tail_39) = _
  rw [minor_38, value_39] <;> decide +kernel
private def tail_37 : List WeightedMinor := (0x6316510, [(1, 3009)]) :: tail_38
private theorem value_37 : sumTerms tbl tail_37 = [(8, -1053), (12, 3009), (20, -3987), (28, -978), (50, 3009), (52, 2031), (68, 5115), (70, 1956), (102, -12036), (130, -6018), (170, 7071), (238, -1956), (442, 9930), (578, -4062)] := by
  change add (mul [(1, 3009)] (minor tbl 0x6316510)) (sumTerms tbl tail_38) = _
  rw [minor_37, value_38] <;> decide +kernel
private def tail_36 : List WeightedMinor := (0x6216510, [(1, 6267)]) :: tail_37
private theorem value_36 : sumTerms tbl tail_36 = [(8, -7320), (12, -3258), (20, -3987), (28, 5289), (30, 6267), (44, 6267), (50, 3009), (52, 2031), (68, 23916), (70, 1956), (102, -5769), (110, -12534), (130, -6018), (170, 19605), (238, -27024), (374, 12534), (442, 9930), (578, -16596)] := by
  change add (mul [(1, 6267)] (minor tbl 0x6216510)) (sumTerms tbl tail_37) = _
  rw [minor_36, value_37] <;> decide +kernel
private def tail_35 : List WeightedMinor := (0x6416410, [(1, -1014)]) :: tail_36
private theorem value_35 : sumTerms tbl tail_35 = [(8, -5292), (12, -3258), (20, -3987), (28, 3261), (30, 6267), (44, 6267), (50, 3009), (52, 2031), (68, 19860), (70, 1956), (98, 2028), (102, -5769), (110, -12534), (130, -6018), (170, 19605), (238, -31080), (374, 12534), (442, 9930), (578, -14568)] := by
  change add (mul [(1, -1014)] (minor tbl 0x6416410)) (sumTerms tbl tail_36) = _
  rw [minor_35, value_36] <;> decide +kernel
private def tail_34 : List WeightedMinor := (0x5416410, [(1, -3032)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, -5292), (12, -3258), (20, 5109), (28, -5835), (30, 6267), (44, 6267), (50, 3009), (52, -1001), (68, 19860), (70, 1956), (98, 2028), (102, -5769), (110, -12534), (130, -6018), (170, 19605), (182, 6064), (238, -31080), (374, 12534), (442, 3866), (578, -14568)] := by
  change add (mul [(1, -3032)] (minor tbl 0x5416410)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x6316410, [(1, -6993)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 1701), (12, -3258), (20, 12102), (28, -5835), (30, 6267), (44, -726), (50, 3009), (52, -7994), (68, -1119), (70, -5037), (98, 2028), (102, -5769), (110, -12534), (130, -6018), (170, 12612), (182, 20050), (238, -45066), (374, 40506), (442, -10120), (578, -582)] := by
  change add (mul [(1, -6993)] (minor tbl 0x6316410)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x5316410, [(1, -2993)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, -1292), (12, -3258), (20, 21081), (28, -5835), (30, 6267), (44, 2267), (50, 6002), (52, -16973), (68, 1874), (70, -5037), (98, 2028), (102, -5769), (110, -18520), (130, -9011), (170, 9619), (182, 20050), (238, -45066), (338, 5986), (374, 46492), (442, -16106), (578, -582)] := by
  change add (mul [(1, -2993)] (minor tbl 0x5316410)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x4316410, [(1, -2983)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -4275), (12, -3258), (20, 24064), (28, 131), (30, 6267), (44, 5250), (50, 6002), (52, -25922), (68, 4857), (70, -2054), (98, 2028), (102, -5769), (110, -18520), (130, -9011), (154, -5966), (170, 6636), (182, 20050), (238, -45066), (338, 5986), (374, 52458), (442, -16106), (578, -582)] := by
  change add (mul [(1, -2983)] (minor tbl 0x4316410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x6216410, [(1, 1701)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, -5976), (12, -4959), (20, 25765), (28, 131), (30, 6267), (42, 1701), (44, 6951), (50, 6002), (52, -25922), (68, 9960), (70, -2054), (98, 2028), (102, -4068), (110, -18520), (130, -9011), (154, -9368), (170, -168), (182, 20050), (238, -41664), (338, 5986), (374, 55860), (442, -16106), (578, -3984)] := by
  change add (mul [(1, 1701)] (minor tbl 0x6216410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x5216410, [(1, 4069)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -1907), (12, -9028), (20, 13558), (28, 131), (30, 2198), (42, 1701), (44, 19158), (50, 14140), (52, -25922), (68, 5891), (70, -2054), (78, 4069), (98, 2028), (102, 1), (110, -18520), (130, -9011), (154, -9368), (170, -8306), (182, 20050), (238, -41664), (286, -8138), (338, 5986), (374, 55860), (442, -7968), (578, -3984)] := by
  change add (mul [(1, 4069)] (minor tbl 0x5216410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x4216410, [(1, -2077)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -3984), (12, -6951), (20, 15635), (28, 4285), (30, 2198), (42, 3778), (44, 12927), (50, 14140), (52, -25922), (68, 7968), (70, -6208), (78, 4069), (98, 2028), (102, -2076), (110, -18520), (130, -9011), (154, -9368), (170, -4152), (182, 20050), (238, -41664), (286, -8138), (338, 5986), (374, 55860), (442, -7968), (578, -3984)] := by
  change add (mul [(1, -2077)] (minor tbl 0x4216410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x5415410, [(1, 1997)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -3984), (12, -6951), (20, 15635), (28, 4285), (30, 2198), (42, 3778), (44, 12927), (50, 14140), (52, -13940), (68, 7968), (70, -6208), (78, 4069), (98, 2028), (102, -2076), (110, -18520), (130, -9011), (154, -9368), (170, -4152), (182, 20050), (238, -41664), (286, -8138), (338, 1992), (374, 55860), (442, -7968), (578, -3984)] := by
  change add (mul [(1, 1997)] (minor tbl 0x5415410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x6315410, [(1, 10320)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -3984), (12, 3369), (20, -5005), (28, 24925), (30, 2198), (42, -16862), (44, 2607), (50, 3820), (52, -13940), (68, 7968), (70, 4112), (78, 4069), (98, 2028), (102, 18564), (110, 2120), (130, -9011), (154, -9368), (170, -4152), (182, 20050), (238, -41664), (286, -8138), (338, 1992), (374, 35220), (442, -7968), (578, -3984)] := by
  change add (mul [(1, 10320)] (minor tbl 0x6315410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5315410, [(1, 2380)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, -3984), (12, 10509), (20, -5005), (28, 24925), (30, 2198), (42, -16862), (44, -4533), (50, 3820), (52, -9180), (68, 7968), (70, 4112), (78, -691), (98, 2028), (102, 18564), (110, 2120), (130, -6631), (154, -9368), (170, -4152), (182, 20050), (238, -41664), (286, -8138), (338, 1992), (374, 35220), (442, -7968), (578, -3984)] := by
  change add (mul [(1, 2380)] (minor tbl 0x5315410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x4315410, [(1, 85)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, -3984), (12, 10764), (20, -5005), (28, 24925), (30, 2198), (42, -16862), (44, -4788), (50, 3820), (52, -9350), (68, 7968), (70, 4112), (78, -691), (98, 2028), (102, 18564), (110, 2120), (130, -6716), (154, -9368), (170, -4152), (182, 20050), (238, -41664), (286, -7968), (338, 1992), (374, 35220), (442, -7968), (578, -3984)] := by
  change add (mul [(1, 85)] (minor tbl 0x4315410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x6215410, [(1, 6570)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, -3984), (12, 10764), (20, -24715), (28, 44635), (30, -4372), (42, -10292), (44, -4788), (50, 16960), (52, -9350), (68, 7968), (70, 4112), (78, -691), (98, -11112), (102, 18564), (110, 2120), (130, -6716), (154, -9368), (170, -17292), (182, 20050), (238, -28524), (286, -7968), (338, 1992), (374, 35220), (442, -7968), (578, -3984)] := by
  change add (mul [(1, 6570)] (minor tbl 0x6215410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5215410, [(1, 1739)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, -3984), (12, 10764), (20, -29932), (28, 49852), (30, -4372), (42, -10292), (44, -4788), (50, 16960), (52, -5872), (68, 7968), (70, 4112), (78, 1048), (98, -11112), (102, 18564), (110, 2120), (130, -6716), (154, -9368), (170, -17292), (182, 16572), (238, -28524), (286, -7968), (338, 1992), (374, 35220), (442, -7968), (578, -3984)] := by
  change add (mul [(1, 1739)] (minor tbl 0x5215410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x4215410, [(1, 7024)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, -3984), (12, 10764), (20, -51004), (28, 70924), (30, -4372), (42, -10292), (44, -4788), (50, 16960), (52, -19920), (68, 7968), (70, 4112), (78, -5976), (98, -11112), (102, 18564), (110, 2120), (130, 7332), (154, -9368), (170, -17292), (182, 16572), (238, -28524), (286, -7968), (338, 1992), (374, 35220), (442, -7968), (578, -3984)] := by
  change add (mul [(1, 7024)] (minor tbl 0x4215410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x6316310, [(1, 996)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, -3984), (12, 10764), (20, -52996), (28, 70924), (30, -4372), (42, -10292), (44, -4788), (50, 16960), (52, -19920), (68, 7968), (70, 4112), (78, -5976), (98, -11112), (102, 18564), (110, 2120), (130, 9324), (154, -9368), (170, -11316), (182, 16572), (238, -28524), (286, -7968), (374, 35220), (425, -1992), (442, -3984), (578, -5976)] := by
  change add (mul [(1, 996)] (minor tbl 0x6316310)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x5316310, [(1, 3984)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, -3984), (12, 10764), (20, -49012), (28, 70924), (30, -388), (42, -10292), (44, -4788), (50, -2960), (52, -11952), (70, 4112), (78, -13944), (98, -11112), (102, 26532), (110, 2120), (125, 3984), (130, 13308), (154, -9368), (170, 636), (182, 16572), (238, -28524), (286, -7968), (374, 35220), (425, -5976), (442, -3984), (578, -5976)] := by
  change add (mul [(1, 3984)] (minor tbl 0x5316310)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x4316310, [(1, -5976)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, -3984), (12, 10764), (20, -54988), (28, 70924), (30, -388), (42, -10292), (44, -4788), (50, 3016), (52, -23904), (68, 11952), (70, 28016), (78, -13944), (98, -11112), (102, 26532), (110, -3856), (125, 3984), (130, 7332), (154, -9368), (170, -17292), (175, -5976), (182, 16572), (238, -28524), (286, 3984), (374, 23268), (442, -3984), (578, -5976)] := by
  change add (mul [(1, -5976)] (minor tbl 0x4316310)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x6216310, [(1, 1992)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, -1992), (12, 8772), (20, -56980), (28, 70924), (30, -388), (42, -10292), (44, -4788), (50, 3016), (52, -23904), (68, 3984), (70, 28016), (78, -11952), (98, -11112), (102, 32508), (110, -1864), (125, 3984), (130, 7332), (154, -9368), (170, -11316), (175, -5976), (182, 16572), (238, -28524), (255, -3984), (374, 27252), (578, -9960)] := by
  change add (mul [(1, 1992)] (minor tbl 0x6216310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x5216310, [(1, -8286)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 6294), (12, 8772), (18, -8286), (20, -81838), (28, 70924), (30, 24470), (42, -10292), (44, -21360), (50, 19588), (52, -23904), (66, 16572), (68, 37128), (70, 28016), (75, -8286), (78, -11952), (98, -11112), (102, -636), (110, -10150), (125, 3984), (130, 7332), (154, -9368), (170, -19602), (175, -5976), (182, 16572), (238, -28524), (255, 4302), (374, 27252), (578, -9960)] := by
  change add (mul [(1, -8286)] (minor tbl 0x5216310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x4216310, [(1, -3666)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 9960), (12, 8772), (18, -8286), (20, -85504), (28, 63592), (30, 28136), (42, -2960), (44, -28692), (50, 19588), (52, -23904), (66, 12906), (68, 51792), (70, 35348), (75, -8286), (78, -11952), (98, -11112), (102, -7968), (105, -3666), (110, -13816), (125, 3984), (130, 7332), (154, -9368), (170, -23268), (175, -5976), (182, 16572), (238, -28524), (242, 7332), (255, 7968), (374, 19920), (578, -9960)] := by
  change add (mul [(1, -3666)] (minor tbl 0x4216310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x6215310, [(1, 8286)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 1674), (12, 17058), (18, -8286), (20, -68932), (28, 63592), (30, 3278), (42, -2960), (44, -28692), (50, 3016), (52, -7332), (66, 12906), (68, 18648), (70, 43634), (78, -3666), (98, -11112), (102, 318), (105, -3666), (110, -13816), (125, 3984), (130, 7332), (154, -9368), (170, -6696), (175, -5976), (238, -11952), (242, 7332), (255, -318), (374, 19920), (578, -9960)] := by
  change add (mul [(1, 8286)] (minor tbl 0x6215310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x5215310, [(1, -9706)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 50204), (12, -21766), (18, -17992), (20, -88344), (28, 44180), (30, 22690), (42, 16452), (44, -28692), (50, 3016), (52, -7332), (66, 12906), (68, 18648), (70, 33928), (78, -3666), (98, -11112), (102, 318), (105, -3666), (110, -13816), (125, 3984), (130, 7332), (154, -9368), (170, -6696), (175, -5976), (238, -11952), (242, 7332), (255, -318), (374, 19920), (578, -9960)] := by
  change add (mul [(1, -9706)] (minor tbl 0x5215310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4215310, [(1, -10660)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 103504), (12, -43086), (18, -17992), (20, -109664), (28, 22860), (30, 44010), (42, 16452), (44, -50012), (50, 3016), (52, -28652), (66, 2246), (68, 18648), (70, 23268), (78, 17654), (98, -11112), (102, 318), (105, -3666), (110, -13816), (125, 3984), (130, 28652), (154, 11952), (170, -6696), (175, -5976), (195, -10660), (238, -11952), (242, 7332), (255, -318), (374, 19920), (578, -9960)] := by
  change add (mul [(1, -10660)] (minor tbl 0x4215310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x3215310, [(1, -5976)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 115456), (12, -66990), (18, -6040), (20, -91736), (28, 22860), (30, 67914), (42, 16452), (44, -50012), (45, -5976), (50, -8936), (52, -28652), (66, 2246), (68, 18648), (70, -636), (78, 17654), (98, -11112), (102, 318), (105, -3666), (110, -13816), (125, 3984), (130, 28652), (154, 11952), (170, -6696), (195, -10660), (238, -11952), (242, 7332), (255, -318), (374, 19920), (578, -9960)] := by
  change add (mul [(1, -5976)] (minor tbl 0x3215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4314310, [(1, 8646)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 98164), (12, -66990), (18, -6040), (20, -57152), (28, 22860), (30, 67914), (42, 16452), (44, -15428), (45, -5976), (50, -26228), (52, -28652), (66, 2246), (68, 18648), (70, -636), (78, 17654), (98, -11112), (102, 318), (105, -3666), (110, 3476), (125, 3984), (130, 28652), (154, 11952), (170, -6696), (195, -10660), (238, -11952), (242, -9960), (255, -318), (374, 19920), (578, -9960)] := by
  change add (mul [(1, 8646)] (minor tbl 0x4314310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x6214310, [(1, 3666)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 94498), (12, -63324), (18, -6040), (20, -57152), (28, 30192), (30, 64248), (42, 9120), (44, -15428), (45, -5976), (50, -22562), (52, -21320), (66, 2246), (68, 3984), (70, -7968), (78, 21320), (98, -11112), (102, 3984), (110, 3476), (125, 3984), (130, 21320), (154, 11952), (170, 7968), (195, -10660), (238, -11952), (242, -9960), (255, -3984), (374, 19920), (578, -9960)] := by
  change add (mul [(1, 3666)] (minor tbl 0x6214310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x5214310, [(1, 10660)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 41198), (12, -20684), (18, 4620), (20, -14512), (28, 30192), (30, 21608), (42, 9120), (44, -15428), (45, -5976), (50, -11902), (66, 2246), (68, 3984), (70, -7968), (98, -11112), (102, 3984), (110, 3476), (125, 3984), (154, 11952), (170, 7968), (238, -11952), (242, -9960), (255, -3984), (374, 19920), (578, -9960)] := by
  change add (mul [(1, 10660)] (minor tbl 0x5214310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x4214310, [(1, 1738)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 32508), (12, -17208), (18, 4620), (20, -7560), (28, 30192), (30, 18132), (42, 9120), (44, -11952), (45, -5976), (50, -10164), (66, 3984), (68, 3984), (70, -7968), (98, -11112), (102, 3984), (125, 3984), (154, 11952), (170, 7968), (238, -11952), (242, -9960), (255, -3984), (374, 19920), (578, -9960)] := by
  change add (mul [(1, 1738)] (minor tbl 0x4214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x3214310, [(1, 3984)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 24540), (12, -9240), (18, 4620), (20, -19512), (28, 30192), (30, 10164), (42, 9120), (44, -3984), (45, -5976), (50, 13740), (66, -3984), (68, 3984), (70, -7968), (98, -11112), (102, 3984), (110, -7968), (154, 11952), (165, 3984), (170, 7968), (238, -11952), (242, -9960), (255, -3984), (374, 19920), (578, -9960)] := by
  change add (mul [(1, 3984)] (minor tbl 0x3214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x6216210, [(1, -4980)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 24540), (12, 720), (18, 4620), (20, -19512), (28, 30192), (30, 10164), (42, 9120), (44, -3984), (45, -5976), (50, 13740), (66, -13944), (68, 3984), (70, -7968), (98, -11112), (102, -25896), (110, -7968), (153, 9960), (154, 11952), (165, 3984), (170, 7968), (238, -11952), (255, -3984)] := by
  change add (mul [(1, -4980)] (minor tbl 0x6216210)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x5216210, [(1, 5976)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 24540), (12, 6696), (18, -1356), (20, -19512), (28, 30192), (30, -13740), (42, 15096), (44, 7968), (50, 13740), (66, -7968), (68, -7968), (70, -7968), (98, -11112), (102, -7968), (110, -7968), (153, 3984), (165, 3984), (170, 7968), (255, -3984)] := by
  change add (mul [(1, 5976)] (minor tbl 0x5216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x3216210, [(1, 3984)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 24540), (12, 10680), (18, -5340), (20, -19512), (28, 30192), (30, -9756), (42, 15096), (50, 13740), (70, -7968), (78, -15936), (98, -11112), (117, 3984)] := by
  change add (mul [(1, 3984)] (minor tbl 0x3216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, -5556)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 35652), (12, -11544), (18, 5772), (20, -19512), (28, 7968), (30, -9756), (42, 3984), (50, 13740), (70, -7968), (78, -15936), (117, 3984)] := by
  change add (mul [(1, -5556)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x4215210, [(1, -3984)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 43620), (12, -27480), (18, 13740), (20, -27480), (30, -13740), (50, 13740)] := by
  change add (mul [(1, -3984)] (minor tbl 0x4215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 6870)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 29880)] := by
  change add (mul [(1, 6870)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x276991a180470000, scale := 29880,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 29880) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes664532

#print axioms Core4Spokes664532.all_checked
#print axioms Core4Spokes664532.no_realization

namespace Core4Spokes664533

private abbrev tbl := table 7 7 0x376991a180470000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_2 : minor tbl 0x4216210 = [(12, 1), (18, -1), (30, 1), (42, -4), (44, 2), (63, 1), (66, 1), (68, -2), (102, 3), (110, -2), (153, -1), (170, 2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x5216210 = [(12, 1), (18, -1), (42, -3), (44, 2), (63, 1), (66, 1), (68, -2), (102, 3), (153, -1), (154, -2), (238, 2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x6214310 = [(8, -1), (12, 1), (28, 2), (30, -1), (42, -2), (50, 1), (52, 2), (68, -4), (70, -2), (78, 1), (102, 1), (105, 1), (130, -2), (170, 4), (255, -1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x6215310 = [(8, -1), (12, 1), (28, 2), (30, -1), (42, -2), (52, 2), (68, -4), (70, -1), (78, 1), (102, 1), (105, 1), (170, 2), (182, -2), (238, 2), (255, -1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x4216310 = [(8, -1), (20, 1), (28, 2), (30, -1), (42, -2), (44, 2), (66, 1), (68, -4), (70, -2), (102, 2), (105, 1), (110, 1), (170, 1), (242, -2), (255, -1), (374, 2)] := by decide +kernel
private theorem minor_12 : minor tbl 0x5216310 = [(8, -1), (18, 1), (20, 1), (28, 2), (30, -1), (42, -2), (44, 2), (66, -2), (68, -4), (70, -2), (102, 4), (105, 1), (110, 1), (170, 1), (255, -1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4316310 = [(20, 1), (50, -1), (52, 2), (68, -2), (70, -4), (110, 1), (130, 1), (170, 3), (175, 1), (286, -2), (374, 2), (425, -1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x5316310 = [(20, 1), (30, 1), (50, -1), (52, 2), (68, -2), (70, -4), (78, -2), (102, 2), (130, 1), (170, 3), (175, 1), (425, -1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_16 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_17 : minor tbl 0x6215410 = [(20, -1), (28, 1), (70, 2), (98, -2), (170, -2), (238, 2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_20 : minor tbl 0x6315410 = [(12, 1), (42, -2), (44, -1), (102, 2), (154, 2), (374, -2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_22 : minor tbl 0x4216410 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, -1), (44, 3), (68, -1), (70, 2), (102, 1), (170, -2)] := by decide +kernel
private theorem minor_23 : minor tbl 0x5216410 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, -1), (44, 3), (68, -1), (70, 2), (78, 1), (102, 1), (170, -2), (286, -2), (442, 2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x6216410 = [(8, -1), (12, -1), (20, 1), (42, 1), (44, 1), (68, 3), (102, 1), (154, -2), (170, -4), (238, 2), (374, 2), (578, -2)] := by decide +kernel
private theorem minor_25 : minor tbl 0x4316410 = [(8, 1), (20, -1), (28, -2), (44, -1), (52, 3), (68, -1), (70, -1), (154, 2), (170, 1), (374, -2)] := by decide +kernel
private theorem minor_26 : minor tbl 0x5316410 = [(8, 1), (20, -1), (28, -2), (44, -1), (52, 3), (68, -1), (70, -1), (130, 1), (154, 2), (170, 1), (338, -2), (374, -2), (442, 2)] := by decide +kernel
private theorem minor_27 : minor tbl 0x6316410 = [(8, -1), (20, -1), (44, 1), (52, 1), (68, 3), (70, 1), (170, 1), (182, -2), (238, 2), (374, -4), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_28 : minor tbl 0x6416410 = [(8, -2), (28, 2), (68, 4), (98, -2), (238, 4), (578, -2)] := by decide +kernel
private theorem minor_29 : minor tbl 0x6216510 = [(8, -1), (12, -1), (28, 1), (42, 1), (44, 1), (68, 3), (102, 1), (154, -2), (238, -2), (374, 2), (578, -2)] := by decide +kernel
private theorem minor_30 : minor tbl 0x4314320 = [(8, 2), (20, -4), (44, 3), (50, 2), (66, -4), (110, 4), (242, -2), (275, -1), (363, 1)] := by decide +kernel
private theorem minor_31 : minor tbl 0x6414320 = [(20, 1), (42, 2), (44, -3), (50, -1), (52, 2), (66, 1), (70, -4), (78, -2), (110, 2), (130, 1), (154, 2), (170, 1), (175, 1), (231, -1), (242, -1), (374, -1), (425, -1), (561, 1)] := by decide +kernel
private theorem minor_32 : minor tbl 0x4215320 = [(8, -2), (12, 2), (20, -3), (42, -2), (44, 2), (50, 2), (52, 2), (66, -2), (70, 4), (78, 1), (130, -2), (154, -2), (175, -1), (231, 1)] := by decide +kernel
private theorem minor_33 : minor tbl 0x3216320 = [(8, -1), (12, 1), (20, 1), (44, 2), (52, 2), (66, -2), (68, -4), (78, 1), (102, 1), (110, 1), (130, -2), (170, 1)] := by decide +kernel
private theorem minor_34 : minor tbl 0x4216320 = [(12, 1), (20, -1), (28, 2), (42, 1), (50, 1), (66, -3), (68, -2), (70, -2), (102, 1), (110, 4), (170, -2), (242, -2), (275, -1), (363, 1), (374, 2), (425, 1), (561, -1)] := by decide +kernel

private def tail_35 : List WeightedMinor := []
private theorem value_35 : sumTerms tbl tail_35 = [] := rfl
private def tail_34 : List WeightedMinor := (0x4216320, [(1, -84)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(12, -84), (20, 84), (28, -168), (42, -84), (50, -84), (66, 252), (68, 168), (70, 168), (102, -84), (110, -336), (170, 168), (242, 168), (275, 84), (363, -84), (374, -168), (425, -84), (561, 84)] := by
  change add (mul [(1, -84)] (minor tbl 0x4216320)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x3216320, [(1, -147)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 147), (12, -231), (20, -63), (28, -168), (42, -84), (44, -294), (50, -84), (52, -294), (66, 546), (68, 756), (70, 168), (78, -147), (102, -231), (110, -483), (130, 294), (170, 21), (242, 168), (275, 84), (363, -84), (374, -168), (425, -84), (561, 84)] := by
  change add (mul [(1, -147)] (minor tbl 0x3216320)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x4215320, [(1, -84)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, 315), (12, -399), (20, 189), (28, -168), (42, 84), (44, -462), (50, -252), (52, -462), (66, 714), (68, 756), (70, -168), (78, -231), (102, -231), (110, -483), (130, 462), (154, 168), (170, 21), (175, 84), (231, -84), (242, 168), (275, 84), (363, -84), (374, -168), (425, -84), (561, 84)] := by
  change add (mul [(1, -84)] (minor tbl 0x4215320)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x6414320, [(1, -84)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, 315), (12, -399), (20, 105), (28, -168), (42, -84), (44, -210), (50, -168), (52, -630), (66, 630), (68, 756), (70, 168), (78, -63), (102, -231), (110, -651), (130, 378), (170, -63), (242, 252), (275, 84), (363, -84), (374, -84)] := by
  change add (mul [(1, -84)] (minor tbl 0x6414320)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x4314320, [(1, 84)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 483), (12, -399), (20, -231), (28, -168), (42, -84), (44, 42), (52, -630), (66, 294), (68, 756), (70, 168), (78, -63), (102, -231), (110, -315), (130, 378), (170, -63), (242, 84), (374, -84)] := by
  change add (mul [(1, 84)] (minor tbl 0x4314320)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x6216510, [(1, 1203)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -720), (12, -1602), (20, -231), (28, 1035), (42, 1119), (44, 1245), (52, -630), (66, 294), (68, 4365), (70, 168), (78, -63), (102, 972), (110, -315), (130, 378), (154, -2406), (170, -63), (238, -2406), (242, 84), (374, 2322), (578, -2406)] := by
  change add (mul [(1, 1203)] (minor tbl 0x6216510)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x6416410, [(1, -231)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -258), (12, -1602), (20, -231), (28, 573), (42, 1119), (44, 1245), (52, -630), (66, 294), (68, 3441), (70, 168), (78, -63), (98, 462), (102, 972), (110, -315), (130, 378), (154, -2406), (170, -63), (238, -3330), (242, 84), (374, 2322), (578, -1944)] := by
  change add (mul [(1, -231)] (minor tbl 0x6416410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x6316410, [(1, -798)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 540), (12, -1602), (20, 567), (28, 573), (42, 1119), (44, 447), (52, -1428), (66, 294), (68, 1047), (70, -630), (78, -63), (98, 462), (102, 972), (110, -315), (130, 378), (154, -2406), (170, -861), (182, 1596), (238, -4926), (242, 84), (374, 5514), (442, -1596), (578, -348)] := by
  change add (mul [(1, -798)] (minor tbl 0x6316410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x5316410, [(1, 651)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 1191), (12, -1602), (20, -84), (28, -729), (42, 1119), (44, -204), (52, 525), (66, 294), (68, 396), (70, -1281), (78, -63), (98, 462), (102, 972), (110, -315), (130, 1029), (154, -1104), (170, -210), (182, 1596), (238, -4926), (242, 84), (338, -1302), (374, 4212), (442, -294), (578, -348)] := by
  change add (mul [(1, 651)] (minor tbl 0x5316410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x4316410, [(1, -483)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 708), (12, -1602), (20, 399), (28, 237), (42, 1119), (44, 279), (52, -924), (66, 294), (68, 879), (70, -798), (78, -63), (98, 462), (102, 972), (110, -315), (130, 1029), (154, -2070), (170, -693), (182, 1596), (238, -4926), (242, 84), (338, -1302), (374, 5178), (442, -294), (578, -348)] := by
  change add (mul [(1, -483)] (minor tbl 0x4316410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x6216410, [(1, -174)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 882), (12, -1428), (20, 225), (28, 237), (42, 945), (44, 105), (52, -924), (66, 294), (68, 357), (70, -798), (78, -63), (98, 462), (102, 798), (110, -315), (130, 1029), (154, -1722), (170, 3), (182, 1596), (238, -5274), (242, 84), (338, -1302), (374, 4830), (442, -294)] := by
  change add (mul [(1, -174)] (minor tbl 0x6216410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x5216410, [(1, 147)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 1029), (12, -1575), (20, 78), (28, -57), (42, 798), (44, 546), (52, -924), (66, 294), (68, 210), (70, -504), (78, 84), (98, 462), (102, 945), (110, -315), (130, 1029), (154, -1722), (170, -291), (182, 1596), (238, -5274), (242, 84), (286, -294), (338, -1302), (374, 4830)] := by
  change add (mul [(1, 147)] (minor tbl 0x5216410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x4216410, [(1, 210)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 1239), (12, -1785), (20, -132), (28, -477), (42, 588), (44, 1176), (52, -924), (66, 294), (70, -84), (78, 84), (98, 462), (102, 1155), (110, -315), (130, 1029), (154, -1722), (170, -711), (182, 1596), (238, -5274), (242, 84), (286, -294), (338, -1302), (374, 4830)] := by
  change add (mul [(1, 210)] (minor tbl 0x4216410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x5415410, [(1, -651)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 1239), (12, -1785), (20, -132), (28, -477), (42, 588), (44, 1176), (52, -4830), (66, 294), (70, -84), (78, 84), (98, 462), (102, 1155), (110, -315), (130, 1029), (154, -1722), (170, -711), (182, 1596), (238, -5274), (242, 84), (286, -294), (374, 4830)] := by
  change add (mul [(1, -651)] (minor tbl 0x5415410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x6315410, [(1, 1043)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 1239), (12, -742), (20, -132), (28, -477), (42, -1498), (44, 133), (52, -4830), (66, 294), (70, -84), (78, 84), (98, 462), (102, 3241), (110, -315), (130, 1029), (154, 364), (170, -711), (182, 1596), (238, -5274), (242, 84), (286, -294), (374, 2744)] := by
  change add (mul [(1, 1043)] (minor tbl 0x6315410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x5315410, [(1, 1288)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 1239), (12, 3122), (20, -132), (28, -477), (42, -1498), (44, -3731), (52, -2254), (66, 294), (70, -84), (78, -2492), (98, 462), (102, 3241), (110, -315), (130, 2317), (154, 364), (170, -711), (182, 1596), (238, -5274), (242, 84), (286, -294), (374, 2744)] := by
  change add (mul [(1, 1288)] (minor tbl 0x5315410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x4315410, [(1, 553)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 1239), (12, 4781), (20, -132), (28, -477), (42, -1498), (44, -5390), (52, -3360), (66, 294), (70, -84), (78, -2492), (98, 462), (102, 3241), (110, -315), (130, 1764), (154, 364), (170, -711), (182, 1596), (238, -5274), (242, 84), (286, 812), (374, 2744)] := by
  change add (mul [(1, 553)] (minor tbl 0x4315410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x6215410, [(1, 2924)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 1239), (12, 4781), (20, -3056), (28, 2447), (42, -1498), (44, -5390), (52, -3360), (66, 294), (70, 5764), (78, -2492), (98, -5386), (102, 3241), (110, -315), (130, 1764), (154, 364), (170, -6559), (182, 1596), (238, 574), (242, 84), (286, 812), (374, 2744)] := by
  change add (mul [(1, 2924)] (minor tbl 0x6215410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x5215410, [(1, 2563)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 1239), (12, 4781), (20, -10745), (28, 10136), (42, -1498), (44, -5390), (52, 1766), (66, 294), (70, 5764), (78, 71), (98, -5386), (102, 3241), (110, -315), (130, 1764), (154, 364), (170, -6559), (182, -3530), (238, 574), (242, 84), (286, 812), (374, 2744)] := by
  change add (mul [(1, 2563)] (minor tbl 0x5215410)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x4215410, [(1, 2878)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 1239), (12, 4781), (20, -19379), (28, 18770), (42, -1498), (44, -5390), (52, -3990), (66, 294), (70, 5764), (78, -2807), (98, -5386), (102, 3241), (110, -315), (130, 7520), (154, 364), (170, -6559), (182, -3530), (238, 574), (242, 84), (286, 812), (374, 2744)] := by
  change add (mul [(1, 2878)] (minor tbl 0x4215410)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x5316310, [(1, -406)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 1239), (12, 4781), (20, -19785), (28, 18770), (30, -406), (42, -1498), (44, -5390), (50, 406), (52, -4802), (66, 294), (68, 812), (70, 7388), (78, -1995), (98, -5386), (102, 2429), (110, -315), (130, 7114), (154, 364), (170, -7777), (175, -406), (182, -3530), (238, 574), (242, 84), (286, 812), (374, 2744), (425, 406)] := by
  change add (mul [(1, -406)] (minor tbl 0x5316310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4316310, [(1, 406)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 1239), (12, 4781), (20, -19379), (28, 18770), (30, -406), (42, -1498), (44, -5390), (52, -3990), (66, 294), (70, 5764), (78, -1995), (98, -5386), (102, 2429), (110, 91), (130, 7520), (154, 364), (170, -6559), (182, -3530), (238, 574), (242, 84), (374, 3556)] := by
  change add (mul [(1, 406)] (minor tbl 0x4316310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x5216310, [(1, -217)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 1456), (12, 4781), (18, -217), (20, -19596), (28, 18336), (30, -189), (42, -1064), (44, -5824), (52, -3990), (66, 728), (68, 868), (70, 6198), (78, -1995), (98, -5386), (102, 1561), (105, -217), (110, -126), (130, 7520), (154, 364), (170, -6776), (182, -3530), (238, 574), (242, 84), (255, 217), (374, 3556)] := by
  change add (mul [(1, -217)] (minor tbl 0x5216310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x4216310, [(1, -1778)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 3234), (12, 4781), (18, -217), (20, -21374), (28, 14780), (30, 1589), (42, 2492), (44, -9380), (52, -3990), (66, -1050), (68, 7980), (70, 9754), (78, -1995), (98, -5386), (102, -1995), (105, -1995), (110, -1904), (130, 7520), (154, 364), (170, -8554), (182, -3530), (238, 574), (242, 3640), (255, 1995)] := by
  change add (mul [(1, -1778)] (minor tbl 0x4216310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x6215310, [(1, -1765)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 4999), (12, 3016), (18, -217), (20, -21374), (28, 11250), (30, 3354), (42, 6022), (44, -9380), (52, -7520), (66, -1050), (68, 15040), (70, 11519), (78, -3760), (98, -5386), (102, -3760), (105, -3760), (110, -1904), (130, 7520), (154, 364), (170, -12084), (238, -2956), (242, 3640), (255, 3760)] := by
  change add (mul [(1, -1765)] (minor tbl 0x6215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x5215310, [(1, -2703)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 18514), (12, -7796), (18, -2920), (20, -26780), (28, 5844), (30, 8760), (42, 11428), (44, -9380), (52, -7520), (66, -1050), (68, 15040), (70, 8816), (78, -3760), (98, -5386), (102, -3760), (105, -3760), (110, -1904), (130, 7520), (154, 364), (170, -12084), (238, -2956), (242, 3640), (255, 3760)] := by
  change add (mul [(1, -2703)] (minor tbl 0x5215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4215310, [(1, -1296)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 24994), (12, -10388), (18, -2920), (20, -29372), (28, 3252), (30, 11352), (42, 11428), (44, -11972), (52, -10112), (66, -2346), (68, 15040), (70, 7520), (78, -1168), (98, -5386), (102, -3760), (105, -3760), (110, -1904), (130, 10112), (154, 2956), (170, -12084), (195, -1296), (238, -2956), (242, 3640), (255, 3760)] := by
  change add (mul [(1, -1296)] (minor tbl 0x4215310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x4314310, [(1, 1820)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 21354), (12, -10388), (18, -2920), (20, -22092), (28, 3252), (30, 11352), (42, 11428), (44, -4692), (50, -3640), (52, -10112), (66, -2346), (68, 15040), (70, 7520), (78, -1168), (98, -5386), (102, -3760), (105, -3760), (110, 1736), (130, 10112), (154, 2956), (170, -12084), (195, -1296), (238, -2956), (255, 3760)] := by
  change add (mul [(1, 1820)] (minor tbl 0x4314310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x6214310, [(1, 3760)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 17594), (12, -6628), (18, -2920), (20, -22092), (28, 10772), (30, 7592), (42, 3908), (44, -4692), (50, 120), (52, -2592), (66, -2346), (78, 2592), (98, -5386), (110, 1736), (130, 2592), (154, 2956), (170, 2956), (195, -1296), (238, -2956)] := by
  change add (mul [(1, 3760)] (minor tbl 0x6214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x5214310, [(1, 1296)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 11114), (12, -1444), (18, -1624), (20, -16908), (28, 10772), (30, 2408), (42, 3908), (44, -4692), (50, 1416), (66, -2346), (98, -5386), (110, 1736), (154, 2956), (170, 2956), (238, -2956)] := by
  change add (mul [(1, 1296)] (minor tbl 0x5214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x4214310, [(1, 2346)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, -616), (12, 3248), (18, -1624), (20, -7524), (28, 10772), (30, -2284), (42, 3908), (50, 3762), (98, -5386), (110, -2956), (154, 2956), (170, 2956), (238, -2956)] := by
  change add (mul [(1, 2346)] (minor tbl 0x4214310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x5216210, [(1, 1478)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, -616), (12, 4726), (18, -3102), (20, -7524), (28, 10772), (30, -2284), (42, -526), (44, 2956), (50, 3762), (63, 1478), (66, 1478), (68, -2956), (98, -5386), (102, 4434), (110, -2956), (153, -1478), (170, 2956)] := by
  change add (mul [(1, 1478)] (minor tbl 0x5216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x4216210, [(1, -1478)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, -616), (12, 3248), (18, -1624), (20, -7524), (28, 10772), (30, -3762), (42, 5386), (50, 3762), (98, -5386)] := by
  change add (mul [(1, -1478)] (minor tbl 0x4216210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x5215210, [(1, -2693)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 4770), (12, -7524), (18, 3762), (20, -7524), (30, -3762), (50, 3762)] := by
  change add (mul [(1, -2693)] (minor tbl 0x5215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 1881)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 1008)] := by
  change add (mul [(1, 1881)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x376991a180470000, scale := 1008,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 1008) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes664533

#print axioms Core4Spokes664533.all_checked
#print axioms Core4Spokes664533.no_realization

namespace Core4Spokes664534

private abbrev tbl := table 7 7 0x476991a180470000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x3216210 = [(12, 1), (18, -1), (30, 1), (44, -2), (66, 2), (68, 2), (78, -4), (102, 2), (110, 2), (117, 1), (153, -1), (165, -1), (170, -2), (255, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x6216210 = [(12, -2), (66, 2), (102, 6), (153, -2), (242, -2), (374, 4), (578, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x6214310 = [(8, -1), (12, 1), (28, 2), (30, -1), (42, -2), (50, 1), (52, 2), (68, -4), (70, -2), (78, 1), (102, 1), (105, 1), (130, -2), (170, 4), (255, -1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x6215310 = [(8, -1), (12, 1), (30, -1), (44, 2), (52, 2), (66, -2), (68, -4), (70, 1), (78, 1), (102, 1), (110, -2), (165, 1), (170, 2), (182, -2), (238, 2), (255, -1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x3216310 = [(20, -1), (30, -1), (50, 1), (52, 2), (68, -2), (78, -2), (102, 2), (110, 4), (130, -2), (170, -2), (195, 1), (255, -1), (275, -1), (425, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4216310 = [(8, -1), (20, 1), (28, 2), (30, -1), (42, -2), (44, 2), (66, 1), (68, -4), (70, -2), (102, 2), (105, 1), (110, 1), (170, 1), (242, -2), (255, -1), (374, 2)] := by decide +kernel
private theorem minor_14 : minor tbl 0x5216310 = [(8, -1), (18, 1), (20, 1), (30, -1), (44, 4), (66, -4), (68, -4), (102, 4), (110, -1), (165, 1), (170, 1), (255, -1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x6216310 = [(8, 1), (12, -1), (20, -1), (68, -4), (78, 1), (102, 3), (110, 1), (170, 3), (255, -2), (286, -2), (374, 2), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_16 : minor tbl 0x5316310 = [(20, 1), (30, 1), (50, -1), (52, 2), (68, -2), (78, -2), (102, 2), (110, -4), (130, 1), (170, 3), (275, 1), (425, -1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x6215410 = [(20, -1), (28, 3), (42, 1), (44, -2), (66, -1), (98, -2), (110, 2), (170, -2), (238, 2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x6315410 = [(12, 1), (28, 2), (42, -2), (44, -3), (70, 1), (102, 2), (110, -1), (242, 2), (374, -2)] := by decide +kernel
private theorem minor_23 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x4216410 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, -1), (44, 3), (68, -1), (70, 2), (102, 1), (170, -2)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5216410 = [(8, 1), (12, -1), (20, -1), (44, 1), (66, -1), (68, -1), (78, 1), (102, 1), (110, 2), (170, -2), (286, -2), (442, 2)] := by decide +kernel
private theorem minor_26 : minor tbl 0x6216410 = [(8, -1), (12, -1), (20, 1), (42, 1), (44, 1), (68, 3), (102, 1), (154, -2), (170, -4), (238, 2), (374, 2), (578, -2)] := by decide +kernel
private theorem minor_27 : minor tbl 0x4316410 = [(8, 1), (20, -1), (28, -2), (44, -1), (52, 3), (68, -1), (70, -1), (154, 2), (170, 1), (374, -2)] := by decide +kernel
private theorem minor_28 : minor tbl 0x5316410 = [(8, 1), (20, -1), (44, -3), (52, 3), (68, -1), (110, -1), (130, 1), (170, 1), (242, 2), (338, -2), (374, -2), (442, 2)] := by decide +kernel
private theorem minor_29 : minor tbl 0x6316410 = [(8, -1), (20, -1), (44, 1), (52, 1), (68, 3), (70, 1), (170, 1), (182, -2), (238, 2), (374, -4), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5416410 = [(28, 3), (44, -3), (52, 1), (182, -2), (442, 2)] := by decide +kernel
private theorem minor_31 : minor tbl 0x6416410 = [(8, -2), (28, 2), (68, 4), (98, -2), (238, 4), (578, -2)] := by decide +kernel
private theorem minor_32 : minor tbl 0x5216510 = [(8, 1), (12, -1), (28, -1), (44, 1), (66, -1), (68, -1), (102, 1), (154, 2), (238, -2)] := by decide +kernel
private theorem minor_33 : minor tbl 0x6216510 = [(8, -1), (12, -1), (28, 1), (44, 1), (66, 1), (68, 3), (102, 1), (238, -4), (242, -2), (374, 4), (578, -2)] := by decide +kernel
private theorem minor_34 : minor tbl 0x5316510 = [(8, 1), (12, -1), (20, -1), (44, -2), (52, 3), (66, 2), (68, -1), (102, -2), (110, -1), (170, 1)] := by decide +kernel

private def tail_35 : List WeightedMinor := []
private theorem value_35 : sumTerms tbl tail_35 = [] := rfl
private def tail_34 : List WeightedMinor := (0x5316510, [(1, 18240)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 18240), (12, -18240), (20, -18240), (44, -36480), (52, 54720), (66, 36480), (68, -18240), (102, -36480), (110, -18240), (170, 18240)] := by
  change add (mul [(1, 18240)] (minor tbl 0x5316510)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x6216510, [(1, 1953)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, 16287), (12, -20193), (20, -18240), (28, 1953), (44, -34527), (52, 54720), (66, 38433), (68, -12381), (102, -34527), (110, -18240), (170, 18240), (238, -7812), (242, -3906), (374, 7812), (578, -3906)] := by
  change add (mul [(1, 1953)] (minor tbl 0x6216510)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x5216510, [(1, -23427)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, -7140), (12, 3234), (20, -18240), (28, 25380), (44, -57954), (52, 54720), (66, 61860), (68, 11046), (102, -57954), (110, -18240), (154, -46854), (170, 18240), (238, 39042), (242, -3906), (374, 7812), (578, -3906)] := by
  change add (mul [(1, -23427)] (minor tbl 0x5216510)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x6416410, [(1, 74)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -7288), (12, 3234), (20, -18240), (28, 25528), (44, -57954), (52, 54720), (66, 61860), (68, 11342), (98, -148), (102, -57954), (110, -18240), (154, -46854), (170, 18240), (238, 39338), (242, -3906), (374, 7812), (578, -4054)] := by
  change add (mul [(1, 74)] (minor tbl 0x6416410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5416410, [(1, 1738)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, -7288), (12, 3234), (20, -18240), (28, 30742), (44, -63168), (52, 56458), (66, 61860), (68, 11342), (98, -148), (102, -57954), (110, -18240), (154, -46854), (170, 18240), (182, -3476), (238, 39338), (242, -3906), (374, 7812), (442, 3476), (578, -4054)] := by
  change add (mul [(1, 1738)] (minor tbl 0x5416410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x6316410, [(1, 1169)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -8457), (12, 3234), (20, -19409), (28, 30742), (44, -61999), (52, 57627), (66, 61860), (68, 14849), (70, 1169), (98, -148), (102, -57954), (110, -18240), (154, -46854), (170, 19409), (182, -5814), (238, 41676), (242, -3906), (374, 3136), (442, 5814), (578, -6392)] := by
  change add (mul [(1, 1169)] (minor tbl 0x6316410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x5316410, [(1, -1200)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -9657), (12, 3234), (20, -18209), (28, 30742), (44, -58399), (52, 54027), (66, 61860), (68, 16049), (70, 1169), (98, -148), (102, -57954), (110, -17040), (130, -1200), (154, -46854), (170, 18209), (182, -5814), (238, 41676), (242, -6306), (338, 2400), (374, 5536), (442, 3414), (578, -6392)] := by
  change add (mul [(1, -1200)] (minor tbl 0x5316410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x4316410, [(1, -16871)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -26528), (12, 3234), (20, -1338), (28, 64484), (44, -41528), (52, 3414), (66, 61860), (68, 32920), (70, 18040), (98, -148), (102, -57954), (110, -17040), (130, -1200), (154, -80596), (170, 1338), (182, -5814), (238, 41676), (242, -6306), (338, 2400), (374, 39278), (442, 3414), (578, -6392)] := by
  change add (mul [(1, -16871)] (minor tbl 0x4316410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x6216410, [(1, -3565)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -22963), (12, 6799), (20, -4903), (28, 64484), (42, -3565), (44, -45093), (52, 3414), (66, 61860), (68, 22225), (70, 18040), (98, -148), (102, -61519), (110, -17040), (130, -1200), (154, -73466), (170, 15598), (182, -5814), (238, 34546), (242, -6306), (338, 2400), (374, 32148), (442, 3414), (578, 738)] := by
  change add (mul [(1, -3565)] (minor tbl 0x6216410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5216410, [(1, -243)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, -23206), (12, 7042), (20, -4660), (28, 64484), (42, -3565), (44, -45336), (52, 3414), (66, 62103), (68, 22468), (70, 18040), (78, -243), (98, -148), (102, -61762), (110, -17526), (130, -1200), (154, -73466), (170, 16084), (182, -5814), (238, 34546), (242, -6306), (286, 486), (338, 2400), (374, 32148), (442, 2928), (578, 738)] := by
  change add (mul [(1, -243)] (minor tbl 0x5216410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x4216410, [(1, 23944)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 738), (12, -16902), (20, -28604), (28, 16596), (42, -27509), (44, 26496), (52, 3414), (66, 62103), (68, -1476), (70, 65928), (78, -243), (98, -148), (102, -37818), (110, -17526), (130, -1200), (154, -73466), (170, -31804), (182, -5814), (238, 34546), (242, -6306), (286, 486), (338, 2400), (374, 32148), (442, 2928), (578, 738)] := by
  change add (mul [(1, 23944)] (minor tbl 0x4216410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x5415410, [(1, 1200)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 738), (12, -16902), (20, -28604), (28, 16596), (42, -27509), (44, 26496), (52, 10614), (66, 62103), (68, -1476), (70, 65928), (78, -243), (98, -148), (102, -37818), (110, -17526), (130, -1200), (154, -73466), (170, -31804), (182, -5814), (238, 34546), (242, -6306), (286, 486), (374, 32148), (442, 2928), (578, 738)] := by
  change add (mul [(1, 1200)] (minor tbl 0x5415410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x6315410, [(1, 7588)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 738), (12, -9314), (20, -28604), (28, 31772), (42, -42685), (44, 3732), (52, 10614), (66, 62103), (68, -1476), (70, 73516), (78, -243), (98, -148), (102, -22642), (110, -25114), (130, -1200), (154, -73466), (170, -31804), (182, -5814), (238, 34546), (242, 8870), (286, 486), (374, 16972), (442, 2928), (578, 738)] := by
  change add (mul [(1, 7588)] (minor tbl 0x6315410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x5315410, [(1, -5835)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 738), (12, -26819), (20, -28604), (28, 31772), (42, -42685), (44, 21237), (52, -1056), (66, 62103), (68, -1476), (70, 73516), (78, 11427), (98, -148), (102, -22642), (110, -25114), (130, -7035), (154, -73466), (170, -31804), (182, -5814), (238, 34546), (242, 8870), (286, 486), (374, 16972), (442, 2928), (578, 738)] := by
  change add (mul [(1, -5835)] (minor tbl 0x5315410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x4315410, [(1, -1707)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 738), (12, -31940), (20, -28604), (28, 31772), (42, -42685), (44, 26358), (52, 2358), (66, 62103), (68, -1476), (70, 73516), (78, 11427), (98, -148), (102, -22642), (110, -25114), (130, -5328), (154, -73466), (170, -31804), (182, -5814), (238, 34546), (242, 8870), (286, -2928), (374, 16972), (442, 2928), (578, 738)] := by
  change add (mul [(1, -1707)] (minor tbl 0x4315410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x6215410, [(1, -4937)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 738), (12, -31940), (20, -23667), (28, 16961), (42, -47622), (44, 36232), (52, 2358), (66, 67040), (68, -1476), (70, 73516), (78, 11427), (98, 9726), (102, -22642), (110, -34988), (130, -5328), (154, -73466), (170, -21930), (182, -5814), (238, 24672), (242, 8870), (286, -2928), (374, 16972), (442, 2928), (578, 738)] := by
  change add (mul [(1, -4937)] (minor tbl 0x6215410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x5215410, [(1, 9429)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 738), (12, -31940), (20, -51954), (28, 45248), (42, -47622), (44, 36232), (52, 21216), (66, 67040), (68, -1476), (70, 73516), (78, 20856), (98, 9726), (102, -22642), (110, -34988), (130, -5328), (154, -73466), (170, -21930), (182, -24672), (238, 24672), (242, 8870), (286, -2928), (374, 16972), (442, 2928), (578, 738)] := by
  change add (mul [(1, 9429)] (minor tbl 0x5215410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x4215410, [(1, 11888)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 738), (12, -31940), (20, -87618), (28, 80912), (42, -47622), (44, 36232), (52, -2560), (66, 67040), (68, -1476), (70, 73516), (78, 8968), (98, 9726), (102, -22642), (110, -34988), (130, 18448), (154, -73466), (170, -21930), (182, -24672), (238, 24672), (242, 8870), (286, -2928), (374, 16972), (442, 2928), (578, 738)] := by
  change add (mul [(1, 11888)] (minor tbl 0x4215410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x5316310, [(1, 2928)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 738), (12, -31940), (20, -84690), (28, 80912), (30, 2928), (42, -47622), (44, 36232), (50, -2928), (52, 3296), (66, 67040), (68, -7332), (70, 73516), (78, 3112), (98, 9726), (102, -16786), (110, -46700), (130, 21376), (154, -73466), (170, -13146), (182, -24672), (238, 24672), (242, 8870), (275, 2928), (286, -2928), (374, 16972), (425, -2928), (442, 2928), (578, 738)] := by
  change add (mul [(1, 2928)] (minor tbl 0x5316310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x6216310, [(1, -1464)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, -726), (12, -30476), (20, -83226), (28, 80912), (30, 2928), (42, -47622), (44, 36232), (50, -2928), (52, 3296), (66, 67040), (68, -1476), (70, 73516), (78, 1648), (98, 9726), (102, -21178), (110, -48164), (130, 21376), (154, -73466), (170, -17538), (182, -24672), (238, 24672), (242, 8870), (255, 2928), (275, 2928), (374, 14044), (425, -2928), (578, 3666)] := by
  change add (mul [(1, -1464)] (minor tbl 0x6216310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x5216310, [(1, 8670)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -9396), (12, -30476), (18, 8670), (20, -74556), (28, 80912), (30, -5742), (42, -47622), (44, 70912), (50, -2928), (52, 3296), (66, 32360), (68, -36156), (70, 73516), (78, 1648), (98, 9726), (102, 13502), (110, -56834), (130, 21376), (154, -73466), (165, 8670), (170, -8868), (182, -24672), (238, 24672), (242, 8870), (255, -5742), (275, 2928), (374, 14044), (425, -2928), (578, 3666)] := by
  change add (mul [(1, 8670)] (minor tbl 0x5216310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4216310, [(1, -10688)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 1292), (12, -30476), (18, 8670), (20, -85244), (28, 59536), (30, 4946), (42, -26246), (44, 49536), (50, -2928), (52, 3296), (66, 21672), (68, 6596), (70, 94892), (78, 1648), (98, 9726), (102, -7874), (105, -10688), (110, -67522), (130, 21376), (154, -73466), (165, 8670), (170, -19556), (182, -24672), (238, 24672), (242, 30246), (255, 4946), (275, 2928), (374, -7332), (425, -2928), (578, 3666)] := by
  change add (mul [(1, -10688)] (minor tbl 0x4216310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x3216310, [(1, 2928)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 1292), (12, -30476), (18, 8670), (20, -88172), (28, 59536), (30, 2018), (42, -26246), (44, 49536), (52, 9152), (66, 21672), (68, 740), (70, 94892), (78, -4208), (98, 9726), (102, -2018), (105, -10688), (110, -55810), (130, 15520), (154, -73466), (165, 8670), (170, -25412), (182, -24672), (195, 2928), (238, 24672), (242, 30246), (255, 2018), (374, -7332), (578, 3666)] := by
  change add (mul [(1, 2928)] (minor tbl 0x3216310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x6215310, [(1, -12336)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 13628), (12, -42812), (18, 8670), (20, -88172), (28, 59536), (30, 14354), (42, -26246), (44, 24864), (52, -15520), (66, 46344), (68, 50084), (70, 82556), (78, -16544), (98, 9726), (102, -14354), (105, -10688), (110, -31138), (130, 15520), (154, -73466), (165, -3666), (170, -50084), (195, 2928), (242, 30246), (255, 14354), (374, -7332), (578, 3666)] := by
  change add (mul [(1, -12336)] (minor tbl 0x6215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x5215310, [(1, -17115)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 99203), (12, -111272), (18, -8445), (20, -122402), (28, 25306), (30, 48584), (42, 7984), (44, 24864), (52, -15520), (66, 46344), (68, 50084), (70, 65441), (78, -16544), (98, 9726), (102, -14354), (105, -10688), (110, -31138), (130, 15520), (154, -73466), (165, -3666), (170, -50084), (195, 2928), (242, 30246), (255, 14354), (374, -7332), (578, 3666)] := by
  change add (mul [(1, -17115)] (minor tbl 0x5215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4215310, [(1, -36733)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 282868), (12, -184738), (18, -8445), (20, -195868), (28, -48160), (30, 122050), (42, 7984), (44, -48602), (52, -88986), (66, 9611), (68, 50084), (70, 28708), (78, 56922), (98, 9726), (102, -14354), (105, -10688), (110, -31138), (130, 88986), (165, -3666), (170, -50084), (195, -33805), (242, 30246), (255, 14354), (374, -7332), (578, 3666)] := by
  change add (mul [(1, -36733)] (minor tbl 0x4215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4314310, [(1, 13290)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 256288), (12, -184738), (18, -8445), (20, -142708), (28, -48160), (30, 122050), (42, 7984), (44, 4558), (50, -26580), (52, -88986), (66, 9611), (68, 50084), (70, 28708), (78, 56922), (98, 9726), (102, -14354), (105, -10688), (110, -4558), (130, 88986), (165, -3666), (170, -50084), (195, -33805), (242, 3666), (255, 14354), (374, -7332), (578, 3666)] := by
  change add (mul [(1, 13290)] (minor tbl 0x4314310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x6214310, [(1, 10688)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 245600), (12, -174050), (18, -8445), (20, -142708), (28, -26784), (30, 111362), (42, -13392), (44, 4558), (50, -15892), (52, -67610), (66, 9611), (68, 7332), (70, 7332), (78, 67610), (98, 9726), (102, -3666), (110, -4558), (130, 67610), (165, -3666), (170, -7332), (195, -33805), (242, 3666), (255, 3666), (374, -7332), (578, 3666)] := by
  change add (mul [(1, 10688)] (minor tbl 0x6214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x5214310, [(1, 33805)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 76575), (12, -38830), (18, 25360), (20, -7488), (28, -26784), (30, -23858), (42, -13392), (44, 4558), (50, 17913), (66, 9611), (68, 7332), (70, 7332), (98, 9726), (102, -3666), (110, -4558), (165, -3666), (170, -7332), (242, 3666), (255, 3666), (374, -7332), (578, 3666)] := by
  change add (mul [(1, 33805)] (minor tbl 0x5214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4214310, [(1, -5945)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 106300), (12, -50720), (18, 25360), (20, -31268), (28, -26784), (30, -11968), (42, -13392), (44, -7332), (50, 11968), (66, 3666), (68, 7332), (70, 7332), (98, 9726), (102, -3666), (110, 7332), (165, -3666), (170, -7332), (242, 3666), (255, 3666), (374, -7332), (578, 3666)] := by
  change add (mul [(1, -5945)] (minor tbl 0x4214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x6216210, [(1, 1833)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 106300), (12, -54386), (18, 25360), (20, -31268), (28, -26784), (30, -11968), (42, -13392), (44, -7332), (50, 11968), (66, 7332), (68, 7332), (70, 7332), (98, 9726), (102, 7332), (110, 7332), (153, -3666), (165, -3666), (170, -7332), (255, 3666)] := by
  change add (mul [(1, 1833)] (minor tbl 0x6216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x3216210, [(1, -3666)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 106300), (12, -58052), (18, 29026), (20, -31268), (28, -26784), (30, -15634), (42, -13392), (50, 11968), (70, 7332), (78, 14664), (98, 9726), (117, -3666)] := by
  change add (mul [(1, -3666)] (minor tbl 0x3216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, 4863)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 96574), (12, -38600), (18, 19300), (20, -31268), (28, -7332), (30, -15634), (42, -3666), (50, 11968), (70, 7332), (78, 14664), (117, -3666)] := by
  change add (mul [(1, 4863)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x4215210, [(1, 3666)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 89242), (12, -23936), (18, 11968), (20, -23936), (30, -11968), (50, 11968)] := by
  change add (mul [(1, 3666)] (minor tbl 0x4215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 5984)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 77274)] := by
  change add (mul [(1, 5984)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x476991a180470000, scale := 77274,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 77274) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes664534

#print axioms Core4Spokes664534.all_checked
#print axioms Core4Spokes664534.no_realization

namespace Core4Spokes664535

private abbrev tbl := table 7 7 0x576991a180470000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x5216210 = [(12, 1), (18, -1), (42, 1), (44, 2), (66, 1), (68, -2), (78, -4), (102, 3), (117, 1), (153, -1), (154, -2), (238, 2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x6216210 = [(12, -2), (66, 2), (102, 6), (153, -2), (242, -2), (374, 4), (578, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x6214310 = [(8, -1), (12, 1), (28, 2), (30, -1), (42, -2), (50, 1), (52, 2), (68, -4), (70, -2), (78, 1), (102, 1), (105, 1), (130, -2), (170, 4), (255, -1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x6215310 = [(8, -1), (12, 1), (30, -1), (52, 4), (68, -4), (70, 1), (78, -1), (102, 1), (130, -2), (170, 2), (182, -2), (195, 1), (238, 2), (255, -1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4216310 = [(8, -1), (20, 1), (28, 2), (30, -1), (42, -2), (44, 2), (66, 1), (68, -4), (70, -2), (102, 2), (105, 1), (110, 1), (170, 1), (242, -2), (255, -1), (374, 2)] := by decide +kernel
private theorem minor_14 : minor tbl 0x5216310 = [(8, -1), (18, 1), (20, 1), (30, -1), (44, 2), (52, 2), (66, -2), (68, -4), (78, -2), (102, 4), (110, 1), (130, -2), (170, 1), (195, 1), (255, -1)] := by decide +kernel
private theorem minor_15 : minor tbl 0x6216310 = [(8, 1), (12, -1), (20, -1), (68, -4), (78, 1), (102, 3), (110, 1), (170, 3), (255, -2), (286, -2), (374, 2), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_16 : minor tbl 0x5316310 = [(20, 1), (30, 1), (50, -1), (52, 2), (68, -2), (78, -2), (102, 2), (130, -3), (170, 3), (325, 1), (425, -1)] := by decide +kernel
private theorem minor_17 : minor tbl 0x6316310 = [(20, -2), (130, 2), (170, 6), (338, -2), (425, -2), (442, 4), (578, -2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x6215410 = [(20, -1), (28, 3), (42, 1), (52, -2), (78, -1), (98, -2), (130, 2), (170, -2), (238, 2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_23 : minor tbl 0x6315410 = [(12, 1), (28, 2), (42, -2), (44, -1), (52, -2), (70, 1), (102, 2), (130, -1), (286, 2), (374, -2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_25 : minor tbl 0x4216410 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, -1), (44, 3), (68, -1), (70, 2), (102, 1), (170, -2)] := by decide +kernel
private theorem minor_26 : minor tbl 0x5216410 = [(8, 1), (12, -1), (20, -1), (44, 3), (52, -2), (68, -1), (102, 1), (130, 2), (170, -2), (286, -2), (442, 2)] := by decide +kernel
private theorem minor_27 : minor tbl 0x6216410 = [(8, -1), (12, -1), (20, 1), (42, 1), (44, 1), (68, 3), (102, 1), (154, -2), (170, -4), (238, 2), (374, 2), (578, -2)] := by decide +kernel
private theorem minor_28 : minor tbl 0x4316410 = [(8, 1), (20, -1), (28, -2), (44, -1), (52, 3), (68, -1), (70, -1), (154, 2), (170, 1), (374, -2)] := by decide +kernel
private theorem minor_29 : minor tbl 0x5316410 = [(8, 1), (20, -1), (44, -1), (52, 1), (68, -1), (170, 1), (286, 2), (338, -2), (374, -2), (442, 2)] := by decide +kernel
private theorem minor_30 : minor tbl 0x6316410 = [(8, -1), (20, -1), (44, 1), (52, 1), (68, 3), (70, 1), (170, 1), (182, -2), (238, 2), (374, -4), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_31 : minor tbl 0x5416410 = [(28, 3), (52, -2), (182, -2), (442, 2)] := by decide +kernel
private theorem minor_32 : minor tbl 0x6416410 = [(8, -2), (28, 2), (68, 4), (98, -2), (238, 4), (578, -2)] := by decide +kernel
private theorem minor_33 : minor tbl 0x5216510 = [(8, 1), (12, -1), (28, -1), (44, 3), (52, -2), (68, -1), (78, -1), (102, 1), (182, 2), (238, -2)] := by decide +kernel
private theorem minor_34 : minor tbl 0x6216510 = [(8, -1), (12, -1), (28, 1), (44, 1), (68, 3), (78, 1), (102, 1), (238, -4), (286, -2), (374, 2), (442, 2), (578, -2)] := by decide +kernel

private def tail_35 : List WeightedMinor := []
private theorem value_35 : sumTerms tbl tail_35 = [] := rfl
private def tail_34 : List WeightedMinor := (0x6216510, [(1, 927)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, -927), (12, -927), (28, 927), (44, 927), (68, 2781), (78, 927), (102, 927), (238, -3708), (286, -1854), (374, 1854), (442, 1854), (578, -1854)] := by
  change add (mul [(1, 927)] (minor tbl 0x6216510)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x5216510, [(1, 765)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, -162), (12, -1692), (28, 162), (44, 3222), (52, -1530), (68, 2016), (78, 162), (102, 1692), (182, 1530), (238, -5238), (286, -1854), (374, 1854), (442, 1854), (578, -1854)] := by
  change add (mul [(1, 765)] (minor tbl 0x5216510)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x6416410, [(1, 493)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, -1148), (12, -1692), (28, 1148), (44, 3222), (52, -1530), (68, 3988), (78, 162), (98, -986), (102, 1692), (182, 1530), (238, -3266), (286, -1854), (374, 1854), (442, 1854), (578, -2840)] := by
  change add (mul [(1, 493)] (minor tbl 0x6416410)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x5416410, [(1, -416)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -1148), (12, -1692), (28, -100), (44, 3222), (52, -698), (68, 3988), (78, 162), (98, -986), (102, 1692), (182, 2362), (238, -3266), (286, -1854), (374, 1854), (442, 1022), (578, -2840)] := by
  change add (mul [(1, -416)] (minor tbl 0x5416410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x6316410, [(1, -1898)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 750), (12, -1692), (20, 1898), (28, -100), (44, 1324), (52, -2596), (68, -1706), (70, -1898), (78, 162), (98, -986), (102, 1692), (170, -1898), (182, 6158), (238, -7062), (286, -1854), (374, 9446), (442, -2774), (578, 956)] := by
  change add (mul [(1, -1898)] (minor tbl 0x6316410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x5316410, [(1, -2344)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -1594), (12, -1692), (20, 4242), (28, -100), (44, 3668), (52, -4940), (68, 638), (70, -1898), (78, 162), (98, -986), (102, 1692), (170, -4242), (182, 6158), (238, -7062), (286, -6542), (338, 4688), (374, 14134), (442, -7462), (578, 956)] := by
  change add (mul [(1, -2344)] (minor tbl 0x5316410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x4316410, [(1, -632)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -2226), (12, -1692), (20, 4874), (28, 1164), (44, 4300), (52, -6836), (68, 1270), (70, -1266), (78, 162), (98, -986), (102, 1692), (154, -1264), (170, -4874), (182, 6158), (238, -7062), (286, -6542), (338, 4688), (374, 15398), (442, -7462), (578, 956)] := by
  change add (mul [(1, -632)] (minor tbl 0x4316410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x6216410, [(1, 61)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -2287), (12, -1753), (20, 4935), (28, 1164), (42, 61), (44, 4361), (52, -6836), (68, 1453), (70, -1266), (78, 162), (98, -986), (102, 1753), (154, -1386), (170, -5118), (182, 6158), (238, -6940), (286, -6542), (338, 4688), (374, 15520), (442, -7462), (578, 834)] := by
  change add (mul [(1, 61)] (minor tbl 0x6216410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x5216410, [(1, 2684)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 397), (12, -4437), (20, 2251), (28, 1164), (42, 61), (44, 12413), (52, -12204), (68, -1231), (70, -1266), (78, 162), (98, -986), (102, 4437), (130, 5368), (154, -1386), (170, -10486), (182, 6158), (238, -6940), (286, -11910), (338, 4688), (374, 15520), (442, -2094), (578, 834)] := by
  change add (mul [(1, 2684)] (minor tbl 0x5216410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x4216410, [(1, 437)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 834), (12, -4874), (20, 1814), (28, 290), (42, -376), (44, 13724), (52, -12204), (68, -1668), (70, -392), (78, 162), (98, -986), (102, 4874), (130, 5368), (154, -1386), (170, -11360), (182, 6158), (238, -6940), (286, -11910), (338, 4688), (374, 15520), (442, -2094), (578, 834)] := by
  change add (mul [(1, 437)] (minor tbl 0x4216410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5415410, [(1, 2005)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 834), (12, -4874), (20, 1814), (28, 290), (42, -376), (44, 13724), (52, -174), (68, -1668), (70, -392), (78, 162), (98, -986), (102, 4874), (130, 5368), (154, -1386), (170, -11360), (182, 6158), (238, -6940), (286, -11910), (338, 678), (374, 15520), (442, -2094), (578, 834)] := by
  change add (mul [(1, 2005)] (minor tbl 0x5415410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x6315410, [(1, 3710)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 834), (12, -1164), (20, 1814), (28, 7710), (42, -7796), (44, 10014), (52, -7594), (68, -1668), (70, 3318), (78, 162), (98, -986), (102, 12294), (130, 1658), (154, -1386), (170, -11360), (182, 6158), (238, -6940), (286, -4490), (338, 678), (374, 8100), (442, -2094), (578, 834)] := by
  change add (mul [(1, 3710)] (minor tbl 0x6315410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5315410, [(1, 2992)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 834), (12, 7812), (20, 1814), (28, 7710), (42, -7796), (44, 1038), (52, -1610), (68, -1668), (70, 3318), (78, -5822), (98, -986), (102, 12294), (130, 4650), (154, -1386), (170, -11360), (182, 6158), (238, -6940), (286, -4490), (338, 678), (374, 8100), (442, -2094), (578, 834)] := by
  change add (mul [(1, 2992)] (minor tbl 0x5315410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x4315410, [(1, 2614)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 834), (12, 15654), (20, 1814), (28, 7710), (42, -7796), (44, -6804), (52, -6838), (68, -1668), (70, 3318), (78, -5822), (98, -986), (102, 12294), (130, 2036), (154, -1386), (170, -11360), (182, 6158), (238, -6940), (286, 738), (338, 678), (374, 8100), (442, -2094), (578, 834)] := by
  change add (mul [(1, 2614)] (minor tbl 0x4315410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x6215410, [(1, 1136)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 834), (12, 15654), (20, 678), (28, 11118), (42, -6660), (44, -6804), (52, -9110), (68, -1668), (70, 3318), (78, -6958), (98, -3258), (102, 12294), (130, 4308), (154, -1386), (170, -13632), (182, 6158), (238, -4668), (286, 738), (338, 678), (374, 8100), (442, -2094), (578, 834)] := by
  change add (mul [(1, 1136)] (minor tbl 0x6215410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x5215410, [(1, 1327)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 834), (12, 15654), (20, -3303), (28, 15099), (42, -6660), (44, -6804), (52, -6456), (68, -1668), (70, 3318), (78, -5631), (98, -3258), (102, 12294), (130, 4308), (154, -1386), (170, -13632), (182, 3504), (238, -4668), (286, 738), (338, 678), (374, 8100), (442, -2094), (578, 834)] := by
  change add (mul [(1, 1327)] (minor tbl 0x5215410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x4215410, [(1, 1683)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 834), (12, 15654), (20, -8352), (28, 20148), (42, -6660), (44, -6804), (52, -9822), (68, -1668), (70, 3318), (78, -7314), (98, -3258), (102, 12294), (130, 7674), (154, -1386), (170, -13632), (182, 3504), (238, -4668), (286, 738), (338, 678), (374, 8100), (442, -2094), (578, 834)] := by
  change add (mul [(1, 1683)] (minor tbl 0x4215410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x6316310, [(1, 339)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 834), (12, 15654), (20, -9030), (28, 20148), (42, -6660), (44, -6804), (52, -9822), (68, -1668), (70, 3318), (78, -7314), (98, -3258), (102, 12294), (130, 8352), (154, -1386), (170, -11598), (182, 3504), (238, -4668), (286, 738), (374, 8100), (425, -678), (442, -738), (578, 156)] := by
  change add (mul [(1, 339)] (minor tbl 0x6316310)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x5316310, [(1, -678)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 834), (12, 15654), (20, -9708), (28, 20148), (30, -678), (42, -6660), (44, -6804), (50, 678), (52, -11178), (68, -312), (70, 3318), (78, -5958), (98, -3258), (102, 10938), (130, 10386), (154, -1386), (170, -13632), (182, 3504), (238, -4668), (286, 738), (325, -678), (374, 8100), (442, -738), (578, 156)] := by
  change add (mul [(1, -678)] (minor tbl 0x5316310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x6216310, [(1, 369)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 1203), (12, 15285), (20, -10077), (28, 20148), (30, -678), (42, -6660), (44, -6804), (50, 678), (52, -11178), (68, -1788), (70, 3318), (78, -5589), (98, -3258), (102, 12045), (110, 369), (130, 10386), (154, -1386), (170, -12525), (182, 3504), (238, -4668), (255, -738), (325, -678), (374, 8838), (578, -582)] := by
  change add (mul [(1, 369)] (minor tbl 0x6216310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x5216310, [(1, -2490)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 3693), (12, 15285), (18, -2490), (20, -12567), (28, 20148), (30, 1812), (42, -6660), (44, -11784), (50, 678), (52, -16158), (66, 4980), (68, 8172), (70, 3318), (78, -609), (98, -3258), (102, 2085), (110, -2121), (130, 15366), (154, -1386), (170, -15015), (182, 3504), (195, -2490), (238, -4668), (255, 1752), (325, -678), (374, 8838), (578, -582)] := by
  change add (mul [(1, -2490)] (minor tbl 0x5216310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4216310, [(1, -3837)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 7530), (12, 15285), (18, -2490), (20, -16404), (28, 12474), (30, 5649), (42, 1014), (44, -19458), (50, 678), (52, -16158), (66, 1143), (68, 23520), (70, 10992), (78, -609), (98, -3258), (102, -5589), (105, -3837), (110, -5958), (130, 15366), (154, -1386), (170, -18852), (182, 3504), (195, -2490), (238, -4668), (242, 7674), (255, 5589), (325, -678), (374, 1164), (578, -582)] := by
  change add (mul [(1, -3837)] (minor tbl 0x4216310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4315310, [(1, 678)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 6174), (12, 16641), (18, -2490), (20, -13692), (28, 12474), (30, 6327), (42, 1014), (44, -18102), (50, -678), (52, -16158), (66, -213), (68, 23520), (70, 10992), (78, -609), (98, -3258), (102, -5589), (105, -3837), (110, -5280), (130, 12654), (154, -1386), (170, -18852), (182, 3504), (195, -2490), (238, -4668), (242, 7674), (255, 5589), (374, 1164), (578, -582)] := by
  change add (mul [(1, 678)] (minor tbl 0x4315310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x6215310, [(1, 1752)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 4422), (12, 18393), (18, -2490), (20, -13692), (28, 12474), (30, 4575), (42, 1014), (44, -18102), (50, -678), (52, -9150), (66, -213), (68, 16512), (70, 12744), (78, -2361), (98, -3258), (102, -3837), (105, -3837), (110, -5280), (130, 9150), (154, -1386), (170, -15348), (195, -738), (238, -1164), (242, 7674), (255, 3837), (374, 1164), (578, -582)] := by
  change add (mul [(1, 1752)] (minor tbl 0x6215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x5215310, [(1, -4959)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 29217), (12, -1443), (18, -7449), (20, -23610), (28, 2556), (30, 14493), (42, 10932), (44, -18102), (50, -678), (52, -9150), (66, -213), (68, 16512), (70, 7785), (78, -2361), (98, -3258), (102, -3837), (105, -3837), (110, -5280), (130, 9150), (154, -1386), (170, -15348), (195, -738), (238, -1164), (242, 7674), (255, 3837), (374, 1164), (578, -582)] := by
  change add (mul [(1, -4959)] (minor tbl 0x5215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4215310, [(1, -1275)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 35592), (12, -3993), (18, -7449), (20, -26160), (28, 6), (30, 17043), (42, 10932), (44, -20652), (50, -678), (52, -11700), (66, -1488), (68, 16512), (70, 6510), (78, 189), (98, -3258), (102, -3837), (105, -3837), (110, -5280), (130, 11700), (154, 1164), (170, -15348), (195, -2013), (238, -1164), (242, 7674), (255, 3837), (374, 1164), (578, -582)] := by
  change add (mul [(1, -1275)] (minor tbl 0x4215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4314310, [(1, 4128)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 27336), (12, -3993), (18, -7449), (20, -9648), (28, 6), (30, 17043), (42, 10932), (44, -4140), (50, -8934), (52, -11700), (66, -1488), (68, 16512), (70, 6510), (78, 189), (98, -3258), (102, -3837), (105, -3837), (110, 2976), (130, 11700), (154, 1164), (170, -15348), (195, -2013), (238, -1164), (242, -582), (255, 3837), (374, 1164), (578, -582)] := by
  change add (mul [(1, 4128)] (minor tbl 0x4314310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x6214310, [(1, 3837)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 23499), (12, -156), (18, -7449), (20, -9648), (28, 7680), (30, 13206), (42, 3258), (44, -4140), (50, -5097), (52, -4026), (66, -1488), (68, 1164), (70, -1164), (78, 4026), (98, -3258), (110, 2976), (130, 4026), (154, 1164), (195, -2013), (238, -1164), (242, -582), (374, 1164), (578, -582)] := by
  change add (mul [(1, 3837)] (minor tbl 0x6214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x5214310, [(1, 2013)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 13434), (12, 7896), (18, -5436), (20, -1596), (28, 7680), (30, 5154), (42, 3258), (44, -4140), (50, -3084), (66, -1488), (68, 1164), (70, -1164), (98, -3258), (110, 2976), (154, 1164), (238, -1164), (242, -582), (374, 1164), (578, -582)] := by
  change add (mul [(1, 2013)] (minor tbl 0x5214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4214310, [(1, 1488)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 5994), (12, 10872), (18, -5436), (20, 4356), (28, 7680), (30, 2178), (42, 3258), (44, -1164), (50, -1596), (68, 1164), (70, -1164), (98, -3258), (154, 1164), (238, -1164), (242, -582), (374, 1164), (578, -582)] := by
  change add (mul [(1, 1488)] (minor tbl 0x4214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x6216210, [(1, -291)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 5994), (12, 11454), (18, -5436), (20, 4356), (28, 7680), (30, 2178), (42, 3258), (44, -1164), (50, -1596), (66, -582), (68, 1164), (70, -1164), (98, -3258), (102, -1746), (153, 582), (154, 1164), (238, -1164)] := by
  change add (mul [(1, -291)] (minor tbl 0x6216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x5216210, [(1, 582)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 5994), (12, 12036), (18, -6018), (20, 4356), (28, 7680), (30, 2178), (42, 3840), (50, -1596), (70, -1164), (78, -2328), (98, -3258), (117, 582)] := by
  change add (mul [(1, 582)] (minor tbl 0x5216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, -1629)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 9252), (12, 5520), (18, -2760), (20, 4356), (28, 1164), (30, 2178), (42, 582), (50, -1596), (70, -1164), (78, -2328), (117, 582)] := by
  change add (mul [(1, -1629)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x4215210, [(1, -582)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 10416), (12, 3192), (18, -1596), (20, 3192), (30, 1596), (50, -1596)] := by
  change add (mul [(1, -582)] (minor tbl 0x4215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -798)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 12012)] := by
  change add (mul [(1, -798)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x576991a180470000, scale := 12012,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 12012) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes664535

#print axioms Core4Spokes664535.all_checked
#print axioms Core4Spokes664535.no_realization

namespace Core4Spokes664536

private abbrev tbl := table 7 7 0x676991a180470000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5216210 = [(12, 1), (18, -1), (42, 1), (44, 2), (66, 1), (68, -2), (102, -1), (154, -2), (238, 2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x6214310 = [(8, -1), (12, 1), (28, 2), (30, -1), (42, -2), (50, 1), (52, 2), (68, -4), (70, -2), (78, 1), (102, 1), (105, 1), (130, -2), (170, 4), (255, -1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x6215310 = [(8, -1), (12, 1), (30, -1), (52, 2), (68, -2), (70, 1), (78, 1), (102, -1), (182, -2), (238, 2)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4216310 = [(8, -1), (20, 1), (28, 2), (30, -1), (42, -2), (44, 2), (66, 1), (68, -4), (70, -2), (102, 2), (105, 1), (110, 1), (170, 1), (242, -2), (255, -1), (374, 2)] := by decide +kernel
private theorem minor_11 : minor tbl 0x5216310 = [(8, -1), (18, 1), (20, 1), (30, -1), (44, 2), (66, -2), (68, -2), (102, 2), (110, 1), (170, -1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x5316310 = [(20, 1), (30, 1), (50, -1), (52, 2), (68, -2), (78, -2), (102, 2), (130, 1), (170, -1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_14 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_15 : minor tbl 0x6215410 = [(20, -1), (28, 3), (42, 1), (68, -2), (98, -2), (102, -1), (238, 2)] := by decide +kernel
private theorem minor_16 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_17 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_18 : minor tbl 0x6315410 = [(12, 1), (28, 2), (42, -2), (44, -1), (68, -2), (70, 1), (102, 2), (170, -1)] := by decide +kernel
private theorem minor_19 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x4216410 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, -1), (44, 3), (68, -1), (70, 2), (102, 1), (170, -2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x5216410 = [(8, 1), (12, -1), (20, -1), (44, 3), (68, -3), (78, 1), (286, -2), (442, 2)] := by decide +kernel
private theorem minor_22 : minor tbl 0x6216410 = [(8, -1), (12, -1), (20, 1), (42, 1), (44, 1), (68, 3), (102, 1), (154, -2), (170, -4), (238, 2), (374, 2), (578, -2)] := by decide +kernel
private theorem minor_23 : minor tbl 0x4316410 = [(8, 1), (20, -1), (28, -2), (44, -1), (52, 3), (68, -1), (70, -1), (154, 2), (170, 1), (374, -2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5316410 = [(8, 1), (20, -1), (44, -1), (52, 3), (68, -3), (130, 1), (338, -2), (442, 2)] := by decide +kernel
private theorem minor_25 : minor tbl 0x6316410 = [(8, -1), (20, -1), (44, 1), (52, 1), (68, 3), (70, 1), (170, 1), (182, -2), (238, 2), (374, -4), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_26 : minor tbl 0x5416410 = [(28, 3), (52, 1), (68, -3), (182, -2), (442, 2)] := by decide +kernel
private theorem minor_27 : minor tbl 0x6416410 = [(8, -2), (28, 2), (68, 4), (98, -2), (238, 4), (578, -2)] := by decide +kernel
private theorem minor_28 : minor tbl 0x5216510 = [(8, 1), (12, -1), (28, -1), (44, 3), (68, -3)] := by decide +kernel
private theorem minor_29 : minor tbl 0x6216510 = [(8, -1), (12, -1), (28, 1), (44, 1), (68, 3), (102, 2), (238, -4)] := by decide +kernel

private def tail_30 : List WeightedMinor := []
private theorem value_30 : sumTerms tbl tail_30 = [] := rfl
private def tail_29 : List WeightedMinor := (0x6216510, [(1, 5421)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -5421), (12, -5421), (28, 5421), (44, 5421), (68, 16263), (102, 10842), (238, -21684)] := by
  change add (mul [(1, 5421)] (minor tbl 0x6216510)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x5216510, [(1, -3390)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, -8811), (12, -2031), (28, 8811), (44, -4749), (68, 26433), (102, 10842), (238, -21684)] := by
  change add (mul [(1, -3390)] (minor tbl 0x5216510)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x6416410, [(1, 609)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -10029), (12, -2031), (28, 10029), (44, -4749), (68, 28869), (98, -1218), (102, 10842), (238, -19248), (578, -1218)] := by
  change add (mul [(1, 609)] (minor tbl 0x6416410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x5416410, [(1, 1414)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -10029), (12, -2031), (28, 14271), (44, -4749), (52, 1414), (68, 24627), (98, -1218), (102, 10842), (182, -2828), (238, -19248), (442, 2828), (578, -1218)] := by
  change add (mul [(1, 1414)] (minor tbl 0x5416410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x6316410, [(1, -1437)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, -8592), (12, -2031), (20, 1437), (28, 14271), (44, -6186), (52, -23), (68, 20316), (70, -1437), (98, -1218), (102, 10842), (170, -1437), (182, 46), (238, -22122), (374, 5748), (442, -46), (578, 1656)] := by
  change add (mul [(1, -1437)] (minor tbl 0x6316410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5316410, [(1, -2987)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, -11579), (12, -2031), (20, 4424), (28, 14271), (44, -3199), (52, -8984), (68, 29277), (70, -1437), (98, -1218), (102, 10842), (130, -2987), (170, -1437), (182, 46), (238, -22122), (338, 5974), (374, 5748), (442, -6020), (578, 1656)] := by
  change add (mul [(1, -2987)] (minor tbl 0x5316410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x4316410, [(1, 988)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, -10591), (12, -2031), (20, 3436), (28, 12295), (44, -4187), (52, -6020), (68, 28289), (70, -2425), (98, -1218), (102, 10842), (130, -2987), (154, 1976), (170, -449), (182, 46), (238, -22122), (338, 5974), (374, 3772), (442, -6020), (578, 1656)] := by
  change add (mul [(1, 988)] (minor tbl 0x4316410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x6216410, [(1, 828)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, -11419), (12, -2859), (20, 4264), (28, 12295), (42, 828), (44, -3359), (52, -6020), (68, 30773), (70, -2425), (98, -1218), (102, 11670), (130, -2987), (154, 320), (170, -3761), (182, 46), (238, -20466), (338, 5974), (374, 5428), (442, -6020)] := by
  change add (mul [(1, 828)] (minor tbl 0x6216410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x5216410, [(1, 3010)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, -8409), (12, -5869), (20, 1254), (28, 12295), (42, 828), (44, 5671), (52, -6020), (68, 21743), (70, -2425), (78, 3010), (98, -1218), (102, 11670), (130, -2987), (154, 320), (170, -3761), (182, 46), (238, -20466), (286, -6020), (338, 5974), (374, 5428)] := by
  change add (mul [(1, 3010)] (minor tbl 0x5216410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x4216410, [(1, 2495)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, -5914), (12, -8364), (20, -1241), (28, 7305), (42, -1667), (44, 13156), (52, -6020), (68, 19248), (70, 2565), (78, 3010), (98, -1218), (102, 14165), (130, -2987), (154, 320), (170, -8751), (182, 46), (238, -20466), (286, -6020), (338, 5974), (374, 5428)] := by
  change add (mul [(1, 2495)] (minor tbl 0x4216410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x5415410, [(1, 2987)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, -5914), (12, -8364), (20, -1241), (28, 7305), (42, -1667), (44, 13156), (52, 11902), (68, 19248), (70, 2565), (78, 3010), (98, -1218), (102, 14165), (130, -2987), (154, 320), (170, -8751), (182, 46), (238, -20466), (286, -6020), (374, 5428)] := by
  change add (mul [(1, 2987)] (minor tbl 0x5415410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x6315410, [(1, 2673)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, -5914), (12, -5691), (20, -1241), (28, 12651), (42, -7013), (44, 10483), (52, 11902), (68, 13902), (70, 5238), (78, 3010), (98, -1218), (102, 19511), (130, -2987), (154, 320), (170, -11424), (182, 46), (238, -20466), (286, -6020), (374, 5428)] := by
  change add (mul [(1, 2673)] (minor tbl 0x6315410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x5315410, [(1, 2507)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, -5914), (12, 1830), (20, -1241), (28, 12651), (42, -7013), (44, 2962), (52, 16916), (68, 13902), (70, 5238), (78, -2004), (98, -1218), (102, 19511), (130, -480), (154, 320), (170, -11424), (182, 46), (238, -20466), (286, -6020), (374, 5428)] := by
  change add (mul [(1, 2507)] (minor tbl 0x5315410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x4315410, [(1, 3010)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, -5914), (12, 10860), (20, -1241), (28, 12651), (42, -7013), (44, -6068), (52, 10896), (68, 13902), (70, 5238), (78, -2004), (98, -1218), (102, 19511), (130, -3490), (154, 320), (170, -11424), (182, 46), (238, -20466), (374, 5428)] := by
  change add (mul [(1, 3010)] (minor tbl 0x4315410)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x6215410, [(1, 4131)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, -5914), (12, 10860), (20, -5372), (28, 25044), (42, -2882), (44, -6068), (52, 10896), (68, 5640), (70, 5238), (78, -2004), (98, -9480), (102, 15380), (130, -3490), (154, 320), (170, -11424), (182, 46), (238, -12204), (374, 5428)] := by
  change add (mul [(1, 4131)] (minor tbl 0x6215410)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x5215410, [(1, -2533)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -5914), (12, 10860), (20, 2227), (28, 17445), (42, -2882), (44, -6068), (52, 5830), (68, 5640), (70, 5238), (78, -4537), (98, -9480), (102, 15380), (130, -3490), (154, 320), (170, -11424), (182, 5112), (238, -12204), (374, 5428)] := by
  change add (mul [(1, -2533)] (minor tbl 0x5215410)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x4215410, [(1, 5701)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, -5914), (12, 10860), (20, -14876), (28, 34548), (42, -2882), (44, -6068), (52, -5572), (68, 5640), (70, 5238), (78, -10238), (98, -9480), (102, 15380), (130, 7912), (154, 320), (170, -11424), (182, 5112), (238, -12204), (374, 5428)] := by
  change add (mul [(1, 5701)] (minor tbl 0x4215410)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x5316310, [(1, -2484)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, -5914), (12, 10860), (20, -17360), (28, 34548), (30, -2484), (42, -2882), (44, -6068), (50, 2484), (52, -10540), (68, 10608), (70, 5238), (78, -5270), (98, -9480), (102, 10412), (130, 5428), (154, 320), (170, -8940), (182, 5112), (238, -12204), (374, 5428)] := by
  change add (mul [(1, -2484)] (minor tbl 0x5316310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x5216310, [(1, -798)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, -5116), (12, 10860), (18, -798), (20, -18158), (28, 34548), (30, -1686), (42, -2882), (44, -7664), (50, 2484), (52, -10540), (66, 1596), (68, 12204), (70, 5238), (78, -5270), (98, -9480), (102, 8816), (110, -798), (130, 5428), (154, 320), (170, -8142), (182, 5112), (238, -12204), (374, 5428)] := by
  change add (mul [(1, -798)] (minor tbl 0x5216310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4216310, [(1, -2714)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, -2402), (12, 10860), (18, -798), (20, -20872), (28, 29120), (30, 1028), (42, 2546), (44, -13092), (50, 2484), (52, -10540), (66, -1118), (68, 23060), (70, 10666), (78, -5270), (98, -9480), (102, 3388), (105, -2714), (110, -3512), (130, 5428), (154, 320), (170, -10856), (182, 5112), (238, -12204), (242, 5428), (255, 2714)] := by
  change add (mul [(1, -2714)] (minor tbl 0x4216310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x6215310, [(1, 2556)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, -4958), (12, 13416), (18, -798), (20, -20872), (28, 29120), (30, -1528), (42, 2546), (44, -13092), (50, 2484), (52, -5428), (66, -1118), (68, 17948), (70, 13222), (78, -2714), (98, -9480), (102, 832), (105, -2714), (110, -3512), (130, 5428), (154, 320), (170, -10856), (238, -7092), (242, 5428), (255, 2714)] := by
  change add (mul [(1, 2556)] (minor tbl 0x6215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x5215310, [(1, -4408)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 17082), (12, -4216), (18, -5206), (20, -29688), (28, 20304), (30, 7288), (42, 11362), (44, -13092), (50, 2484), (52, -5428), (66, -1118), (68, 17948), (70, 8814), (78, -2714), (98, -9480), (102, 832), (105, -2714), (110, -3512), (130, 5428), (154, 320), (170, -10856), (238, -7092), (242, 5428), (255, 2714)] := by
  change add (mul [(1, -4408)] (minor tbl 0x5215310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x4215310, [(1, -3386)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 34012), (12, -10988), (18, -5206), (20, -36460), (28, 13532), (30, 14060), (42, 11362), (44, -19864), (50, 2484), (52, -12200), (66, -4504), (68, 17948), (70, 5428), (78, 4058), (98, -9480), (102, 832), (105, -2714), (110, -3512), (130, 12200), (154, 7092), (170, -10856), (195, -3386), (238, -7092), (242, 5428), (255, 2714)] := by
  change add (mul [(1, -3386)] (minor tbl 0x4215310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x4314310, [(1, 2714)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 28584), (12, -10988), (18, -5206), (20, -25604), (28, 13532), (30, 14060), (42, 11362), (44, -9008), (50, -2944), (52, -12200), (66, -4504), (68, 17948), (70, 5428), (78, 4058), (98, -9480), (102, 832), (105, -2714), (110, 1916), (130, 12200), (154, 7092), (170, -10856), (195, -3386), (238, -7092), (255, 2714)] := by
  change add (mul [(1, 2714)] (minor tbl 0x4314310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x6214310, [(1, 2714)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 25870), (12, -8274), (18, -5206), (20, -25604), (28, 18960), (30, 11346), (42, 5934), (44, -9008), (50, -230), (52, -6772), (66, -4504), (68, 7092), (78, 6772), (98, -9480), (102, 3546), (110, 1916), (130, 6772), (154, 7092), (195, -3386), (238, -7092)] := by
  change add (mul [(1, 2714)] (minor tbl 0x6214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x5214310, [(1, 3386)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 8940), (12, 5270), (18, -1820), (20, -12060), (28, 18960), (30, -2198), (42, 5934), (44, -9008), (50, 3156), (66, -4504), (68, 7092), (98, -9480), (102, 3546), (110, 1916), (154, 7092), (238, -7092)] := by
  change add (mul [(1, 3386)] (minor tbl 0x5214310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x4214310, [(1, 958)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 4150), (12, 7186), (18, -1820), (20, -8228), (28, 18960), (30, -4114), (42, 5934), (44, -7092), (50, 4114), (66, -3546), (68, 7092), (98, -9480), (102, 3546), (154, 7092), (238, -7092)] := by
  change add (mul [(1, 958)] (minor tbl 0x4214310)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5216210, [(1, 3546)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 4150), (12, 10732), (18, -5366), (20, -8228), (28, 18960), (30, -4114), (42, 9480), (50, 4114), (98, -9480)] := by
  change add (mul [(1, 3546)] (minor tbl 0x5216210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x5215210, [(1, -4740)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 13630), (12, -8228), (18, 4114), (20, -8228), (30, -4114), (50, 4114)] := by
  change add (mul [(1, -4740)] (minor tbl 0x5215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 2057)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 9516)] := by
  change add (mul [(1, 2057)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x676991a180470000, scale := 9516,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 9516) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes664536

#print axioms Core4Spokes664536.all_checked
#print axioms Core4Spokes664536.no_realization

namespace Core4Spokes665534

private abbrev tbl := table 7 7 0x476995a180470000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x4215210 = [(8, -2), (12, 4), (18, -2), (20, 2), (28, 2), (30, 1), (42, 1), (70, -2), (78, -4), (117, 1)] := by decide +kernel
private theorem minor_2 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_3 : minor tbl 0x3216210 = [(12, 1), (18, -1), (30, 1), (52, -2), (68, 2), (78, -2), (102, 2), (117, 1), (130, 2), (153, -1), (170, -2), (195, -1), (255, 1)] := by decide +kernel
private theorem minor_4 : minor tbl 0x6216210 = [(12, -2), (78, 2), (102, 6), (153, -2), (338, -2), (442, 4), (578, -2)] := by decide +kernel
private theorem minor_5 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_6 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_7 : minor tbl 0x6214310 = [(8, -1), (12, 1), (28, 2), (30, -1), (42, -2), (50, 1), (52, 2), (68, -4), (70, -2), (78, 1), (102, 1), (105, 1), (130, -2), (170, 4), (255, -1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_9 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x6215310 = [(8, -1), (12, 1), (30, -1), (44, 2), (52, 2), (66, -2), (68, -4), (70, 1), (78, 1), (102, 1), (110, -2), (165, 1), (170, 2), (182, -2), (238, 2), (255, -1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_13 : minor tbl 0x3216310 = [(20, -1), (30, -1), (50, 1), (52, 2), (68, -2), (78, -2), (102, 2), (130, 2), (170, -2), (195, 1), (255, -1), (325, -1), (425, 1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x4216310 = [(8, -1), (20, 1), (28, 2), (30, -1), (42, -2), (52, 2), (66, 1), (68, -4), (70, -2), (102, 2), (105, 1), (130, 1), (170, 1), (255, -1), (286, -2), (374, 2)] := by decide +kernel
private theorem minor_15 : minor tbl 0x5216310 = [(8, -1), (18, 1), (20, 1), (30, -1), (44, 2), (52, 2), (66, -2), (68, -4), (78, -2), (102, 4), (110, -2), (130, 1), (165, 1), (170, 1), (255, -1)] := by decide +kernel
private theorem minor_16 : minor tbl 0x6316310 = [(20, -2), (130, 2), (170, 6), (338, -2), (425, -2), (442, 4), (578, -2)] := by decide +kernel
private theorem minor_17 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x6215410 = [(20, -1), (28, 3), (42, 1), (44, -2), (66, -1), (98, -2), (110, 2), (170, -2), (238, 2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_21 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_22 : minor tbl 0x6315410 = [(12, 1), (28, 2), (42, -2), (44, -3), (70, 1), (102, 2), (110, -1), (242, 2), (374, -2)] := by decide +kernel
private theorem minor_23 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x4216410 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, -1), (52, 3), (68, -1), (70, 2), (102, 1), (170, -2)] := by decide +kernel
private theorem minor_25 : minor tbl 0x5216410 = [(8, 1), (12, -1), (20, -1), (44, -2), (52, 3), (66, -1), (68, -1), (78, 1), (102, 1), (110, 2), (170, -2), (338, -2), (442, 2)] := by decide +kernel
private theorem minor_26 : minor tbl 0x6216410 = [(8, -1), (12, -1), (20, 1), (42, 1), (52, 1), (68, 3), (102, 1), (170, -4), (182, -2), (238, 2), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_27 : minor tbl 0x4316410 = [(8, 1), (20, -1), (28, -2), (44, -1), (52, 3), (68, -1), (70, -1), (154, 2), (170, 1), (374, -2)] := by decide +kernel
private theorem minor_28 : minor tbl 0x5316410 = [(8, 1), (20, -1), (44, -3), (52, 3), (68, -1), (110, -1), (130, 1), (170, 1), (242, 2), (338, -2), (374, -2), (442, 2)] := by decide +kernel
private theorem minor_29 : minor tbl 0x6316410 = [(8, -1), (20, -1), (44, 1), (52, 1), (68, 3), (70, 1), (170, 1), (182, -2), (238, 2), (374, -4), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_30 : minor tbl 0x5416410 = [(28, 3), (44, -3), (52, 1), (182, -2), (442, 2)] := by decide +kernel
private theorem minor_31 : minor tbl 0x6416410 = [(8, -2), (28, 2), (68, 4), (98, -2), (238, 4), (578, -2)] := by decide +kernel
private theorem minor_32 : minor tbl 0x5216510 = [(8, 1), (12, -1), (28, -1), (44, -2), (52, 3), (66, -1), (68, -1), (102, 1), (154, 2), (238, -2)] := by decide +kernel
private theorem minor_33 : minor tbl 0x6216510 = [(8, -1), (12, -1), (28, 1), (52, 1), (66, 1), (68, 3), (102, 1), (238, -4), (286, -2), (374, 2), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_34 : minor tbl 0x6416510 = [(8, -2), (28, 1), (44, 1), (52, 1), (68, 4), (154, -2), (238, 2), (374, 2), (442, -4), (578, -2)] := by decide +kernel

private def tail_35 : List WeightedMinor := []
private theorem value_35 : sumTerms tbl tail_35 = [] := rfl
private def tail_34 : List WeightedMinor := (0x6416510, [(1, -375)]) :: tail_35
private theorem value_34 : sumTerms tbl tail_34 = [(8, 750), (28, -375), (44, -375), (52, -375), (68, -1500), (154, 750), (238, -750), (374, -750), (442, 1500), (578, 750)] := by
  change add (mul [(1, -375)] (minor tbl 0x6416510)) (sumTerms tbl tail_35) = _
  rw [minor_34, value_35] <;> decide +kernel
private def tail_33 : List WeightedMinor := (0x6216510, [(1, 1593)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, -843), (12, -1593), (28, 1218), (44, -375), (52, 1218), (66, 1593), (68, 3279), (102, 1593), (154, 750), (238, -7122), (286, -3186), (374, 2436), (442, 4686), (578, -2436)] := by
  change add (mul [(1, 1593)] (minor tbl 0x6216510)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x5216510, [(1, -14877)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(8, -15720), (12, 13284), (28, 16095), (44, 29379), (52, -43413), (66, 16470), (68, 18156), (102, -13284), (154, -29004), (238, 22632), (286, -3186), (374, 2436), (442, 4686), (578, -2436)] := by
  change add (mul [(1, -14877)] (minor tbl 0x5216510)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x6416410, [(1, 375)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -16470), (12, 13284), (28, 16845), (44, 29379), (52, -43413), (66, 16470), (68, 19656), (98, -750), (102, -13284), (154, -29004), (238, 24132), (286, -3186), (374, 2436), (442, 4686), (578, -3186)] := by
  change add (mul [(1, 375)] (minor tbl 0x6416410)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x5416410, [(1, -2625)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, -16470), (12, 13284), (28, 8970), (44, 37254), (52, -46038), (66, 16470), (68, 19656), (98, -750), (102, -13284), (154, -29004), (182, 5250), (238, 24132), (286, -3186), (374, 2436), (442, -564), (578, -3186)] := by
  change add (mul [(1, -2625)] (minor tbl 0x5416410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x6316410, [(1, 2532)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, -19002), (12, 13284), (20, -2532), (28, 8970), (44, 39786), (52, -43506), (66, 16470), (68, 27252), (70, 2532), (98, -750), (102, -13284), (154, -29004), (170, 2532), (182, 186), (238, 29196), (286, -3186), (374, -7692), (442, 4500), (578, -8250)] := by
  change add (mul [(1, 2532)] (minor tbl 0x6316410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x5316410, [(1, 19074)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 72), (12, 13284), (20, -21606), (28, 8970), (44, -17436), (52, 13716), (66, 16470), (68, 8178), (70, 2532), (98, -750), (102, -13284), (110, -19074), (130, 19074), (154, -29004), (170, 21606), (182, 186), (238, 29196), (242, 38148), (286, -3186), (338, -38148), (374, -45840), (442, 42648), (578, -8250)] := by
  change add (mul [(1, 19074)] (minor tbl 0x5316410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x4316410, [(1, -28998)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, -28926), (12, 13284), (20, 7392), (28, 66966), (44, 11562), (52, -73278), (66, 16470), (68, 37176), (70, 31530), (98, -750), (102, -13284), (110, -19074), (130, 19074), (154, -87000), (170, -7392), (182, 186), (238, 29196), (242, 38148), (286, -3186), (338, -38148), (374, 12156), (442, 42648), (578, -8250)] := by
  change add (mul [(1, -28998)] (minor tbl 0x4316410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x6216410, [(1, -4125)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, -24801), (12, 17409), (20, 3267), (28, 66966), (42, -4125), (44, 11562), (52, -77403), (66, 16470), (68, 24801), (70, 31530), (98, -750), (102, -17409), (110, -19074), (130, 19074), (154, -87000), (170, 9108), (182, 8436), (238, 20946), (242, 38148), (286, -3186), (338, -38148), (374, 12156), (442, 34398)] := by
  change add (mul [(1, -4125)] (minor tbl 0x6216410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x5216410, [(1, -17199)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, -42000), (12, 34608), (20, 20466), (28, 66966), (42, -4125), (44, 45960), (52, -129000), (66, 33669), (68, 42000), (70, 31530), (78, -17199), (98, -750), (102, -34608), (110, -53472), (130, 19074), (154, -87000), (170, 43506), (182, 8436), (238, 20946), (242, 38148), (286, -3186), (338, -3750), (374, 12156)] := by
  change add (mul [(1, -17199)] (minor tbl 0x5216410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x4216410, [(1, 42000)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(12, -7392), (20, -21534), (28, -17034), (42, -46125), (44, 45960), (52, -3000), (66, 33669), (70, 115530), (78, -17199), (98, -750), (102, 7392), (110, -53472), (130, 19074), (154, -87000), (170, -40494), (182, 8436), (238, 20946), (242, 38148), (286, -3186), (338, -3750), (374, 12156)] := by
  change add (mul [(1, 42000)] (minor tbl 0x4216410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x5415410, [(1, -1875)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(12, -7392), (20, -21534), (28, -17034), (42, -46125), (44, 45960), (52, -14250), (66, 33669), (70, 115530), (78, -17199), (98, -750), (102, 7392), (110, -53472), (130, 19074), (154, -87000), (170, -40494), (182, 8436), (238, 20946), (242, 38148), (286, -3186), (374, 12156)] := by
  change add (mul [(1, -1875)] (minor tbl 0x5415410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x6315410, [(1, -6588)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(12, -13980), (20, -21534), (28, -30210), (42, -32949), (44, 65724), (52, -14250), (66, 33669), (70, 108942), (78, -17199), (98, -750), (102, -5784), (110, -46884), (130, 19074), (154, -87000), (170, -40494), (182, 8436), (238, 20946), (242, 24972), (286, -3186), (374, 25332)] := by
  change add (mul [(1, -6588)] (minor tbl 0x6315410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x5315410, [(1, -8977)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(12, -40911), (20, -21534), (28, -30210), (42, -32949), (44, 92655), (52, -32204), (66, 33669), (70, 108942), (78, 755), (98, -750), (102, -5784), (110, -46884), (130, 10097), (154, -87000), (170, -40494), (182, 8436), (238, 20946), (242, 24972), (286, -3186), (374, 25332)] := by
  change add (mul [(1, -8977)] (minor tbl 0x5315410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x4315410, [(1, -11073)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(12, -74130), (20, -21534), (28, -30210), (42, -32949), (44, 125874), (52, -10058), (66, 33669), (70, 108942), (78, 755), (98, -750), (102, -5784), (110, -46884), (130, 21170), (154, -87000), (170, -40494), (182, 8436), (238, 20946), (242, 24972), (286, -25332), (374, 25332)] := by
  change add (mul [(1, -11073)] (minor tbl 0x4315410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x6215410, [(1, 3111)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(12, -74130), (20, -24645), (28, -20877), (42, -29838), (44, 119652), (52, -10058), (66, 30558), (70, 108942), (78, 755), (98, -6972), (102, -5784), (110, -40662), (130, 21170), (154, -87000), (170, -46716), (182, 8436), (238, 27168), (242, 24972), (286, -25332), (374, 25332)] := by
  change add (mul [(1, 3111)] (minor tbl 0x6215410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x5215410, [(1, 17802)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(12, -74130), (20, -78051), (28, 32529), (42, -29838), (44, 119652), (52, 25546), (66, 30558), (70, 108942), (78, 18557), (98, -6972), (102, -5784), (110, -40662), (130, 21170), (154, -87000), (170, -46716), (182, -27168), (238, 27168), (242, 24972), (286, -25332), (374, 25332)] := by
  change add (mul [(1, 17802)] (minor tbl 0x5215410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x4215410, [(1, 12773)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(12, -74130), (20, -116370), (28, 70848), (42, -29838), (44, 119652), (66, 30558), (70, 108942), (78, 5784), (98, -6972), (102, -5784), (110, -40662), (130, 46716), (154, -87000), (170, -46716), (182, -27168), (238, 27168), (242, 24972), (286, -25332), (374, 25332)] := by
  change add (mul [(1, 12773)] (minor tbl 0x4215410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x6316310, [(1, -11151)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(12, -74130), (20, -94068), (28, 70848), (42, -29838), (44, 119652), (66, 30558), (70, 108942), (78, 5784), (98, -6972), (102, -5784), (110, -40662), (130, 24414), (154, -87000), (170, -113622), (182, -27168), (238, 27168), (242, 24972), (286, -25332), (338, 22302), (374, 25332), (425, 22302), (442, -44604), (578, 22302)] := by
  change add (mul [(1, -11151)] (minor tbl 0x6316310)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x5216310, [(1, 13584)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, -13584), (12, -74130), (18, 13584), (20, -80484), (28, 70848), (30, -13584), (42, -29838), (44, 146820), (52, 27168), (66, 3390), (68, -54336), (70, 108942), (78, -21384), (98, -6972), (102, 48552), (110, -67830), (130, 37998), (154, -87000), (165, 13584), (170, -100038), (182, -27168), (238, 27168), (242, 24972), (255, -13584), (286, -25332), (338, 22302), (374, 25332), (425, 22302), (442, -44604), (578, 22302)] := by
  change add (mul [(1, 13584)] (minor tbl 0x5216310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x4216310, [(1, -12666)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, -918), (12, -74130), (18, 13584), (20, -93150), (28, 45516), (30, -918), (42, -4506), (44, 146820), (52, 1836), (66, -9276), (68, -3672), (70, 134274), (78, -21384), (98, -6972), (102, 23220), (105, -12666), (110, -67830), (130, 25332), (154, -87000), (165, 13584), (170, -112704), (182, -27168), (238, 27168), (242, 24972), (255, -918), (338, 22302), (425, 22302), (442, -44604), (578, 22302)] := by
  change add (mul [(1, -12666)] (minor tbl 0x4216310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x3216310, [(1, -22302)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, -918), (12, -74130), (18, 13584), (20, -70848), (28, 45516), (30, 21384), (42, -4506), (44, 146820), (50, -22302), (52, -42768), (66, -9276), (68, 40932), (70, 134274), (78, 23220), (98, -6972), (102, -21384), (105, -12666), (110, -67830), (130, -19272), (154, -87000), (165, 13584), (170, -68100), (182, -27168), (195, -22302), (238, 27168), (242, 24972), (255, 21384), (325, 22302), (338, 22302), (442, -44604), (578, 22302)] := by
  change add (mul [(1, -22302)] (minor tbl 0x3216310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4315310, [(1, -22302)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 43686), (12, -118734), (18, 13584), (20, -160056), (28, 45516), (30, -918), (42, -4506), (44, 102216), (50, 22302), (52, -42768), (66, 35328), (68, 40932), (70, 134274), (78, 23220), (98, -6972), (102, -21384), (105, -12666), (110, -90132), (130, 69936), (154, -87000), (165, 13584), (170, -68100), (182, -27168), (195, -22302), (238, 27168), (242, 24972), (255, 21384), (338, 22302), (442, -44604), (578, 22302)] := by
  change add (mul [(1, -22302)] (minor tbl 0x4315310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x6215310, [(1, -13584)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 57270), (12, -132318), (18, 13584), (20, -160056), (28, 45516), (30, 12666), (42, -4506), (44, 75048), (50, 22302), (52, -69936), (66, 62496), (68, 95268), (70, 120690), (78, 9636), (98, -6972), (102, -34968), (105, -12666), (110, -62964), (130, 69936), (154, -87000), (170, -95268), (195, -22302), (242, 24972), (255, 34968), (338, 22302), (442, -44604), (578, 22302)] := by
  change add (mul [(1, -13584)] (minor tbl 0x6215310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x5215310, [(1, -7254)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 93540), (12, -161334), (18, 6330), (20, -174564), (28, 31008), (30, 27174), (42, 10002), (44, 75048), (50, 22302), (52, -69936), (66, 62496), (68, 95268), (70, 113436), (78, 9636), (98, -6972), (102, -34968), (105, -12666), (110, -62964), (130, 69936), (154, -87000), (170, -95268), (195, -22302), (242, 24972), (255, 34968), (338, 22302), (442, -44604), (578, 22302)] := by
  change add (mul [(1, -7254)] (minor tbl 0x5215310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x4215310, [(1, -43500)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 311040), (12, -248334), (18, 6330), (20, -261564), (28, -55992), (30, 114174), (42, 10002), (44, -11952), (50, 22302), (52, -156936), (66, 18996), (68, 95268), (70, 69936), (78, 96636), (98, -6972), (102, -34968), (105, -12666), (110, -62964), (130, 156936), (170, -95268), (195, -65802), (242, 24972), (255, 34968), (338, 22302), (442, -44604), (578, 22302)] := by
  change add (mul [(1, -43500)] (minor tbl 0x4215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x4314310, [(1, 12486)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 286068), (12, -248334), (18, 6330), (20, -211620), (28, -55992), (30, 114174), (42, 10002), (44, 37992), (50, -2670), (52, -156936), (66, 18996), (68, 95268), (70, 69936), (78, 96636), (98, -6972), (102, -34968), (105, -12666), (110, -37992), (130, 156936), (170, -95268), (195, -65802), (255, 34968), (338, 22302), (442, -44604), (578, 22302)] := by
  change add (mul [(1, 12486)] (minor tbl 0x4314310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x6214310, [(1, 12666)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 273402), (12, -235668), (18, 6330), (20, -211620), (28, -30660), (30, 101508), (42, -15330), (44, 37992), (50, 9996), (52, -131604), (66, 18996), (68, 44604), (70, 44604), (78, 109302), (98, -6972), (102, -22302), (110, -37992), (130, 131604), (170, -44604), (195, -65802), (255, 22302), (338, 22302), (442, -44604), (578, 22302)] := by
  change add (mul [(1, 12666)] (minor tbl 0x6214310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x5214310, [(1, 43500)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 55902), (12, -61668), (18, 49830), (20, -37620), (28, -30660), (30, -72492), (42, -15330), (44, 37992), (50, 53496), (52, -44604), (66, 18996), (68, 44604), (70, 44604), (78, 22302), (98, -6972), (102, -22302), (110, -37992), (130, 44604), (170, -44604), (195, -22302), (255, 22302), (338, 22302), (442, -44604), (578, 22302)] := by
  change add (mul [(1, 43500)] (minor tbl 0x5214310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x4214310, [(1, -18996)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 150882), (12, -99660), (18, 49830), (20, -113604), (28, -30660), (30, -34500), (42, -15330), (50, 34500), (52, -44604), (68, 44604), (70, 44604), (78, 22302), (98, -6972), (102, -22302), (130, 44604), (170, -44604), (195, -22302), (255, 22302), (338, 22302), (442, -44604), (578, 22302)] := by
  change add (mul [(1, -18996)] (minor tbl 0x4214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x6216210, [(1, 11151)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 150882), (12, -121962), (18, 49830), (20, -113604), (28, -30660), (30, -34500), (42, -15330), (50, 34500), (52, -44604), (68, 44604), (70, 44604), (78, 44604), (98, -6972), (102, 44604), (130, 44604), (153, -22302), (170, -44604), (195, -22302), (255, 22302)] := by
  change add (mul [(1, 11151)] (minor tbl 0x6216210)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x3216210, [(1, -22302)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 150882), (12, -144264), (18, 72132), (20, -113604), (28, -30660), (30, -56802), (42, -15330), (50, 34500), (70, 44604), (78, 89208), (98, -6972), (117, -22302)] := by
  change add (mul [(1, -22302)] (minor tbl 0x3216210)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x5215210, [(1, -3486)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 157854), (12, -158208), (18, 79104), (20, -113604), (28, -44604), (30, -56802), (42, -22302), (50, 34500), (70, 44604), (78, 89208), (117, -22302)] := by
  change add (mul [(1, -3486)] (minor tbl 0x5215210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x4215210, [(1, 22302)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 113250), (12, -69000), (18, 34500), (20, -69000), (30, -34500), (50, 34500)] := by
  change add (mul [(1, 22302)] (minor tbl 0x4215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, 17250)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 78750)] := by
  change add (mul [(1, 17250)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x476995a180470000, scale := 78750,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 78750) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes665534

#print axioms Core4Spokes665534.all_checked
#print axioms Core4Spokes665534.no_realization

namespace Core4Spokes665634

private abbrev tbl := table 7 7 0x477195a180470000

private theorem minor_0 : minor tbl 0x3213210 = [(8, -2), (12, 4), (18, -2), (20, 4), (30, 2), (50, -2)] := by decide +kernel
private theorem minor_1 : minor tbl 0x5215210 = [(8, -2), (12, 4), (18, -2), (28, 4), (42, 2), (98, -2)] := by decide +kernel
private theorem minor_2 : minor tbl 0x3216210 = [(12, 1), (18, -1), (30, 1), (52, -2), (68, 2), (78, 2), (102, -2), (130, 2), (170, -2), (195, -1), (255, 1)] := by decide +kernel
private theorem minor_3 : minor tbl 0x4214310 = [(8, -5), (12, 2), (20, 4), (30, -2), (44, 2), (50, 1), (66, 1), (110, -2)] := by decide +kernel
private theorem minor_4 : minor tbl 0x5214310 = [(8, -5), (12, 4), (18, 1), (20, 4), (30, -4), (50, 1), (52, 2), (78, -2), (130, -2), (195, 1)] := by decide +kernel
private theorem minor_5 : minor tbl 0x6214310 = [(8, -1), (12, 1), (28, 2), (30, -1), (42, -2), (50, 1), (68, -2), (70, -2), (102, 2), (105, 1), (170, 2), (255, -1)] := by decide +kernel
private theorem minor_6 : minor tbl 0x4314310 = [(8, -2), (20, 4), (44, 4), (50, -2), (110, 2), (242, -2)] := by decide +kernel
private theorem minor_7 : minor tbl 0x4215310 = [(8, -5), (12, 2), (20, 2), (28, 2), (30, -2), (44, 2), (52, 2), (66, 1), (70, 1), (78, -2), (130, -2), (154, -2), (195, 1)] := by decide +kernel
private theorem minor_8 : minor tbl 0x5215310 = [(8, -5), (12, 4), (18, 1), (20, 2), (28, 2), (30, -2), (42, -2), (70, 1)] := by decide +kernel
private theorem minor_9 : minor tbl 0x6215310 = [(8, -1), (12, 1), (30, -1), (44, 2), (66, -2), (68, -2), (70, 1), (102, 2), (110, -2), (165, 1), (170, 2), (255, -1)] := by decide +kernel
private theorem minor_10 : minor tbl 0x4315310 = [(8, -2), (12, 2), (20, 4), (30, 1), (44, 2), (50, -2), (66, -2), (110, 1), (130, -4), (325, 1)] := by decide +kernel
private theorem minor_11 : minor tbl 0x3216310 = [(20, -1), (30, -1), (50, 1), (130, 4), (170, -4), (325, -1), (425, 1)] := by decide +kernel
private theorem minor_12 : minor tbl 0x4216310 = [(8, -1), (20, 1), (28, 2), (30, -1), (42, -2), (52, 2), (66, 1), (68, -4), (70, -2), (102, 2), (105, 1), (130, 1), (170, 1), (255, -1), (286, -2), (374, 2)] := by decide +kernel
private theorem minor_13 : minor tbl 0x5216310 = [(8, -1), (18, 1), (20, 1), (30, -1), (44, 2), (52, 2), (66, -2), (68, -4), (78, -2), (102, 4), (110, -2), (130, 1), (165, 1), (170, 1), (255, -1)] := by decide +kernel
private theorem minor_14 : minor tbl 0x6216310 = [(8, 1), (12, -1), (20, -1), (68, -4), (102, 4), (130, 1), (170, 3), (255, -2)] := by decide +kernel
private theorem minor_15 : minor tbl 0x6316310 = [(20, -2), (170, 8), (425, -2)] := by decide +kernel
private theorem minor_16 : minor tbl 0x4215410 = [(20, -3), (28, 3), (52, -2), (78, -1), (130, 2)] := by decide +kernel
private theorem minor_17 : minor tbl 0x5215410 = [(20, -3), (28, 3), (52, 2), (78, 1), (182, -2)] := by decide +kernel
private theorem minor_18 : minor tbl 0x6215410 = [(20, -1), (28, 3), (42, 1), (44, -2), (66, -1), (98, -2), (110, 2), (170, -2), (238, 2)] := by decide +kernel
private theorem minor_19 : minor tbl 0x4315410 = [(12, 3), (44, -3), (52, -2), (130, -1), (286, 2)] := by decide +kernel
private theorem minor_20 : minor tbl 0x5315410 = [(12, 3), (44, -3), (52, 2), (78, -2), (130, 1)] := by decide +kernel
private theorem minor_21 : minor tbl 0x6315410 = [(12, 1), (28, 2), (42, -2), (44, -3), (70, 1), (102, 2), (110, -1), (242, 2), (374, -2)] := by decide +kernel
private theorem minor_22 : minor tbl 0x5415410 = [(52, 6), (338, -2)] := by decide +kernel
private theorem minor_23 : minor tbl 0x4216410 = [(8, 1), (12, -1), (20, -1), (28, -2), (42, -1), (52, 3), (68, -1), (70, 2), (102, 1), (170, -2)] := by decide +kernel
private theorem minor_24 : minor tbl 0x5216410 = [(8, 1), (12, -1), (20, -1), (44, -2), (52, 3), (66, -1), (68, -1), (78, 1), (102, 1), (110, 2), (170, -2), (338, -2), (442, 2)] := by decide +kernel
private theorem minor_25 : minor tbl 0x6216410 = [(8, -1), (12, -1), (20, 1), (42, 1), (52, 1), (68, 3), (102, 1), (170, -4), (182, -2), (238, 2), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_26 : minor tbl 0x4316410 = [(8, 1), (20, -1), (28, -2), (44, -1), (68, 2), (70, -1), (154, 2), (170, 1), (374, -2)] := by decide +kernel
private theorem minor_27 : minor tbl 0x5316410 = [(8, 1), (20, -1), (44, -3), (68, 2), (110, -1), (130, 1), (170, 1), (242, 2), (374, -2)] := by decide +kernel
private theorem minor_28 : minor tbl 0x6316410 = [(8, -1), (20, -1), (44, 1), (68, 4), (70, 1), (170, 1), (374, -4)] := by decide +kernel
private theorem minor_29 : minor tbl 0x5416410 = [(28, 3), (44, -3), (52, 1), (182, -2), (442, 2)] := by decide +kernel
private theorem minor_30 : minor tbl 0x6416410 = [(8, -2), (28, 2), (68, 4), (98, -2), (238, 4), (578, -2)] := by decide +kernel
private theorem minor_31 : minor tbl 0x5216510 = [(8, 1), (12, -1), (28, -1), (44, -2), (52, 3), (66, -1), (68, -1), (102, 1), (154, 2), (238, -2)] := by decide +kernel
private theorem minor_32 : minor tbl 0x6216510 = [(8, -1), (12, -1), (28, 1), (52, 1), (66, 1), (68, 3), (102, 1), (238, -4), (286, -2), (374, 2), (442, 2), (578, -2)] := by decide +kernel
private theorem minor_33 : minor tbl 0x6516510 = [(8, -2), (44, 2), (68, 4), (242, -2), (374, 4), (578, -2)] := by decide +kernel

private def tail_34 : List WeightedMinor := []
private theorem value_34 : sumTerms tbl tail_34 = [] := rfl
private def tail_33 : List WeightedMinor := (0x6516510, [(1, 1509)]) :: tail_34
private theorem value_33 : sumTerms tbl tail_33 = [(8, -3018), (44, 3018), (68, 6036), (242, -3018), (374, 6036), (578, -3018)] := by
  change add (mul [(1, 1509)] (minor tbl 0x6516510)) (sumTerms tbl tail_34) = _
  rw [minor_33, value_34] <;> decide +kernel
private def tail_32 : List WeightedMinor := (0x6216510, [(1, -3018)]) :: tail_33
private theorem value_32 : sumTerms tbl tail_32 = [(12, 3018), (28, -3018), (44, 3018), (52, -3018), (66, -3018), (68, -3018), (102, -3018), (238, 12072), (242, -3018), (286, 6036), (442, -6036), (578, 3018)] := by
  change add (mul [(1, -3018)] (minor tbl 0x6216510)) (sumTerms tbl tail_33) = _
  rw [minor_32, value_33] <;> decide +kernel
private def tail_31 : List WeightedMinor := (0x5216510, [(1, -3018)]) :: tail_32
private theorem value_31 : sumTerms tbl tail_31 = [(8, -3018), (12, 6036), (44, 9054), (52, -12072), (102, -6036), (154, -6036), (238, 18108), (242, -3018), (286, 6036), (442, -6036), (578, 3018)] := by
  change add (mul [(1, -3018)] (minor tbl 0x5216510)) (sumTerms tbl tail_32) = _
  rw [minor_31, value_32] <;> decide +kernel
private def tail_30 : List WeightedMinor := (0x6416410, [(1, -5115)]) :: tail_31
private theorem value_30 : sumTerms tbl tail_30 = [(8, 7212), (12, 6036), (28, -10230), (44, 9054), (52, -12072), (68, -20460), (98, 10230), (102, -6036), (154, -6036), (238, -2352), (242, -3018), (286, 6036), (442, -6036), (578, 13248)] := by
  change add (mul [(1, -5115)] (minor tbl 0x6416410)) (sumTerms tbl tail_31) = _
  rw [minor_30, value_31] <;> decide +kernel
private def tail_29 : List WeightedMinor := (0x5416410, [(1, -14922)]) :: tail_30
private theorem value_29 : sumTerms tbl tail_29 = [(8, 7212), (12, 6036), (28, -54996), (44, 53820), (52, -26994), (68, -20460), (98, 10230), (102, -6036), (154, -6036), (182, 29844), (238, -2352), (242, -3018), (286, 6036), (442, -35880), (578, 13248)] := by
  change add (mul [(1, -14922)] (minor tbl 0x5416410)) (sumTerms tbl tail_30) = _
  rw [minor_29, value_30] <;> decide +kernel
private def tail_28 : List WeightedMinor := (0x6316410, [(1, -13619)]) :: tail_29
private theorem value_28 : sumTerms tbl tail_28 = [(8, 20831), (12, 6036), (20, 13619), (28, -54996), (44, 40201), (52, -26994), (68, -74936), (70, -13619), (98, 10230), (102, -6036), (154, -6036), (170, -13619), (182, 29844), (238, -2352), (242, -3018), (286, 6036), (374, 54476), (442, -35880), (578, 13248)] := by
  change add (mul [(1, -13619)] (minor tbl 0x6316410)) (sumTerms tbl tail_29) = _
  rw [minor_28, value_29] <;> decide +kernel
private def tail_27 : List WeightedMinor := (0x5316410, [(1, 11872)]) :: tail_28
private theorem value_27 : sumTerms tbl tail_27 = [(8, 32703), (12, 6036), (20, 1747), (28, -54996), (44, 4585), (52, -26994), (68, -51192), (70, -13619), (98, 10230), (102, -6036), (110, -11872), (130, 11872), (154, -6036), (170, -1747), (182, 29844), (238, -2352), (242, 20726), (286, 6036), (374, 30732), (442, -35880), (578, 13248)] := by
  change add (mul [(1, 11872)] (minor tbl 0x5316410)) (sumTerms tbl tail_28) = _
  rw [minor_27, value_28] <;> decide +kernel
private def tail_26 : List WeightedMinor := (0x4316410, [(1, -6805)]) :: tail_27
private theorem value_26 : sumTerms tbl tail_26 = [(8, 25898), (12, 6036), (20, 8552), (28, -41386), (44, 11390), (52, -26994), (68, -64802), (70, -6814), (98, 10230), (102, -6036), (110, -11872), (130, 11872), (154, -19646), (170, -8552), (182, 29844), (238, -2352), (242, 20726), (286, 6036), (374, 44342), (442, -35880), (578, 13248)] := by
  change add (mul [(1, -6805)] (minor tbl 0x4316410)) (sumTerms tbl tail_27) = _
  rw [minor_26, value_27] <;> decide +kernel
private def tail_25 : List WeightedMinor := (0x6216410, [(1, 6624)]) :: tail_26
private theorem value_25 : sumTerms tbl tail_25 = [(8, 19274), (12, -588), (20, 15176), (28, -41386), (42, 6624), (44, 11390), (52, -20370), (68, -44930), (70, -6814), (98, 10230), (102, 588), (110, -11872), (130, 11872), (154, -19646), (170, -35048), (182, 16596), (238, 10896), (242, 20726), (286, 6036), (374, 44342), (442, -22632)] := by
  change add (mul [(1, 6624)] (minor tbl 0x6216410)) (sumTerms tbl tail_26) = _
  rw [minor_25, value_26] <;> decide +kernel
private def tail_24 : List WeightedMinor := (0x5216410, [(1, 11316)]) :: tail_25
private theorem value_24 : sumTerms tbl tail_24 = [(8, 30590), (12, -11904), (20, 3860), (28, -41386), (42, 6624), (44, -11242), (52, 13578), (66, -11316), (68, -56246), (70, -6814), (78, 11316), (98, 10230), (102, 11904), (110, 10760), (130, 11872), (154, -19646), (170, -57680), (182, 16596), (238, 10896), (242, 20726), (286, 6036), (338, -22632), (374, 44342)] := by
  change add (mul [(1, 11316)] (minor tbl 0x5216410)) (sumTerms tbl tail_25) = _
  rw [minor_24, value_25] <;> decide +kernel
private def tail_23 : List WeightedMinor := (0x4216410, [(1, -4818)]) :: tail_24
private theorem value_23 : sumTerms tbl tail_23 = [(8, 25772), (12, -7086), (20, 8678), (28, -31750), (42, 11442), (44, -11242), (52, -876), (66, -11316), (68, -51428), (70, -16450), (78, 11316), (98, 10230), (102, 7086), (110, 10760), (130, 11872), (154, -19646), (170, -48044), (182, 16596), (238, 10896), (242, 20726), (286, 6036), (338, -22632), (374, 44342)] := by
  change add (mul [(1, -4818)] (minor tbl 0x4216410)) (sumTerms tbl tail_24) = _
  rw [minor_23, value_24] <;> decide +kernel
private def tail_22 : List WeightedMinor := (0x5415410, [(1, -11316)]) :: tail_23
private theorem value_22 : sumTerms tbl tail_22 = [(8, 25772), (12, -7086), (20, 8678), (28, -31750), (42, 11442), (44, -11242), (52, -68772), (66, -11316), (68, -51428), (70, -16450), (78, 11316), (98, 10230), (102, 7086), (110, 10760), (130, 11872), (154, -19646), (170, -48044), (182, 16596), (238, 10896), (242, 20726), (286, 6036), (374, 44342)] := by
  change add (mul [(1, -11316)] (minor tbl 0x5415410)) (sumTerms tbl tail_23) = _
  rw [minor_22, value_23] <;> decide +kernel
private def tail_21 : List WeightedMinor := (0x6315410, [(1, 9170)]) :: tail_22
private theorem value_21 : sumTerms tbl tail_21 = [(8, 25772), (12, 2084), (20, 8678), (28, -13410), (42, -6898), (44, -38752), (52, -68772), (66, -11316), (68, -51428), (70, -7280), (78, 11316), (98, 10230), (102, 25426), (110, 1590), (130, 11872), (154, -19646), (170, -48044), (182, 16596), (238, 10896), (242, 39066), (286, 6036), (374, 26002)] := by
  change add (mul [(1, 9170)] (minor tbl 0x6315410)) (sumTerms tbl tail_22) = _
  rw [minor_21, value_22] <;> decide +kernel
private def tail_20 : List WeightedMinor := (0x5315410, [(1, 26941)]) :: tail_21
private theorem value_20 : sumTerms tbl tail_20 = [(8, 25772), (12, 82907), (20, 8678), (28, -13410), (42, -6898), (44, -119575), (52, -14890), (66, -11316), (68, -51428), (70, -7280), (78, -42566), (98, 10230), (102, 25426), (110, 1590), (130, 38813), (154, -19646), (170, -48044), (182, 16596), (238, 10896), (242, 39066), (286, 6036), (374, 26002)] := by
  change add (mul [(1, 26941)] (minor tbl 0x5315410)) (sumTerms tbl tail_21) = _
  rw [minor_20, value_21] <;> decide +kernel
private def tail_19 : List WeightedMinor := (0x4315410, [(1, -16019)]) :: tail_20
private theorem value_19 : sumTerms tbl tail_19 = [(8, 25772), (12, 34850), (20, 8678), (28, -13410), (42, -6898), (44, -71518), (52, 17148), (66, -11316), (68, -51428), (70, -7280), (78, -42566), (98, 10230), (102, 25426), (110, 1590), (130, 54832), (154, -19646), (170, -48044), (182, 16596), (238, 10896), (242, 39066), (286, -26002), (374, 26002)] := by
  change add (mul [(1, -16019)] (minor tbl 0x4315410)) (sumTerms tbl tail_20) = _
  rw [minor_19, value_20] <;> decide +kernel
private def tail_18 : List WeightedMinor := (0x6215410, [(1, -5448)]) :: tail_19
private theorem value_18 : sumTerms tbl tail_18 = [(8, 25772), (12, 34850), (20, 14126), (28, -29754), (42, -12346), (44, -60622), (52, 17148), (66, -5868), (68, -51428), (70, -7280), (78, -42566), (98, 21126), (102, 25426), (110, -9306), (130, 54832), (154, -19646), (170, -37148), (182, 16596), (242, 39066), (286, -26002), (374, 26002)] := by
  change add (mul [(1, -5448)] (minor tbl 0x6215410)) (sumTerms tbl tail_19) = _
  rw [minor_18, value_19] <;> decide +kernel
private def tail_17 : List WeightedMinor := (0x5215410, [(1, 8298)]) :: tail_18
private theorem value_17 : sumTerms tbl tail_17 = [(8, 25772), (12, 34850), (20, -10768), (28, -4860), (42, -12346), (44, -60622), (52, 33744), (66, -5868), (68, -51428), (70, -7280), (78, -34268), (98, 21126), (102, 25426), (110, -9306), (130, 54832), (154, -19646), (170, -37148), (242, 39066), (286, -26002), (374, 26002)] := by
  change add (mul [(1, 8298)] (minor tbl 0x5215410)) (sumTerms tbl tail_18) = _
  rw [minor_17, value_18] <;> decide +kernel
private def tail_16 : List WeightedMinor := (0x4215410, [(1, -8842)]) :: tail_17
private theorem value_16 : sumTerms tbl tail_16 = [(8, 25772), (12, 34850), (20, 15758), (28, -31386), (42, -12346), (44, -60622), (52, 51428), (66, -5868), (68, -51428), (70, -7280), (78, -25426), (98, 21126), (102, 25426), (110, -9306), (130, 37148), (154, -19646), (170, -37148), (242, 39066), (286, -26002), (374, 26002)] := by
  change add (mul [(1, -8842)] (minor tbl 0x4215410)) (sumTerms tbl tail_17) = _
  rw [minor_16, value_17] <;> decide +kernel
private def tail_15 : List WeightedMinor := (0x6316310, [(1, -4604)]) :: tail_16
private theorem value_15 : sumTerms tbl tail_15 = [(8, 25772), (12, 34850), (20, 24966), (28, -31386), (42, -12346), (44, -60622), (52, 51428), (66, -5868), (68, -51428), (70, -7280), (78, -25426), (98, 21126), (102, 25426), (110, -9306), (130, 37148), (154, -19646), (170, -73980), (242, 39066), (286, -26002), (374, 26002), (425, 9208)] := by
  change add (mul [(1, -4604)] (minor tbl 0x6316310)) (sumTerms tbl tail_16) = _
  rw [minor_15, value_16] <;> decide +kernel
private def tail_14 : List WeightedMinor := (0x6216310, [(1, -11434)]) :: tail_15
private theorem value_14 : sumTerms tbl tail_14 = [(8, 14338), (12, 46284), (20, 36400), (28, -31386), (42, -12346), (44, -60622), (52, 51428), (66, -5868), (68, -5692), (70, -7280), (78, -25426), (98, 21126), (102, -20310), (110, -9306), (130, 25714), (154, -19646), (170, -108282), (242, 39066), (255, 22868), (286, -26002), (374, 26002), (425, 9208)] := by
  change add (mul [(1, -11434)] (minor tbl 0x6216310)) (sumTerms tbl tail_15) = _
  rw [minor_14, value_15] <;> decide +kernel
private def tail_13 : List WeightedMinor := (0x5216310, [(1, -12713)]) :: tail_14
private theorem value_13 : sumTerms tbl tail_13 = [(8, 27051), (12, 46284), (18, -12713), (20, 23687), (28, -31386), (30, 12713), (42, -12346), (44, -86048), (52, 26002), (66, 19558), (68, 45160), (70, -7280), (98, 21126), (102, -71162), (110, 16120), (130, 13001), (154, -19646), (165, -12713), (170, -120995), (242, 39066), (255, 35581), (286, -26002), (374, 26002), (425, 9208)] := by
  change add (mul [(1, -12713)] (minor tbl 0x5216310)) (sumTerms tbl tail_14) = _
  rw [minor_13, value_14] <;> decide +kernel
private def tail_12 : List WeightedMinor := (0x4216310, [(1, -13001)]) :: tail_13
private theorem value_12 : sumTerms tbl tail_12 = [(8, 40052), (12, 46284), (18, -12713), (20, 10686), (28, -57388), (30, 25714), (42, 13656), (44, -86048), (66, 6557), (68, 97164), (70, 18722), (98, 21126), (102, -97164), (105, -13001), (110, 16120), (154, -19646), (165, -12713), (170, -133996), (242, 39066), (255, 48582), (425, 9208)] := by
  change add (mul [(1, -13001)] (minor tbl 0x4216310)) (sumTerms tbl tail_13) = _
  rw [minor_12, value_13] <;> decide +kernel
private def tail_11 : List WeightedMinor := (0x3216310, [(1, -9208)]) :: tail_12
private theorem value_11 : sumTerms tbl tail_11 = [(8, 40052), (12, 46284), (18, -12713), (20, 19894), (28, -57388), (30, 34922), (42, 13656), (44, -86048), (50, -9208), (66, 6557), (68, 97164), (70, 18722), (98, 21126), (102, -97164), (105, -13001), (110, 16120), (130, -36832), (154, -19646), (165, -12713), (170, -97164), (242, 39066), (255, 48582), (325, 9208)] := by
  change add (mul [(1, -9208)] (minor tbl 0x3216310)) (sumTerms tbl tail_12) = _
  rw [minor_11, value_12] <;> decide +kernel
private def tail_10 : List WeightedMinor := (0x4315310, [(1, -9208)]) :: tail_11
private theorem value_10 : sumTerms tbl tail_10 = [(8, 58468), (12, 27868), (18, -12713), (20, -16938), (28, -57388), (30, 25714), (42, 13656), (44, -104464), (50, 9208), (66, 24973), (68, 97164), (70, 18722), (98, 21126), (102, -97164), (105, -13001), (110, 6912), (154, -19646), (165, -12713), (170, -97164), (242, 39066), (255, 48582)] := by
  change add (mul [(1, -9208)] (minor tbl 0x4315310)) (sumTerms tbl tail_11) = _
  rw [minor_10, value_11] <;> decide +kernel
private def tail_9 : List WeightedMinor := (0x6215310, [(1, 12713)]) :: tail_10
private theorem value_9 : sumTerms tbl tail_9 = [(8, 45755), (12, 40581), (18, -12713), (20, -16938), (28, -57388), (30, 13001), (42, 13656), (44, -79038), (50, 9208), (66, -453), (68, 71738), (70, 31435), (98, 21126), (102, -71738), (105, -13001), (110, -18514), (154, -19646), (170, -71738), (242, 39066), (255, 35869)] := by
  change add (mul [(1, 12713)] (minor tbl 0x6215310)) (sumTerms tbl tail_10) = _
  rw [minor_9, value_10] <;> decide +kernel
private def tail_8 : List WeightedMinor := (0x5215310, [(1, 4390)]) :: tail_9
private theorem value_8 : sumTerms tbl tail_8 = [(8, 23805), (12, 58141), (18, -8323), (20, -8158), (28, -48608), (30, 4221), (42, 4876), (44, -79038), (50, 9208), (66, -453), (68, 71738), (70, 35825), (98, 21126), (102, -71738), (105, -13001), (110, -18514), (154, -19646), (170, -71738), (242, 39066), (255, 35869)] := by
  change add (mul [(1, 4390)] (minor tbl 0x5215310)) (sumTerms tbl tail_9) = _
  rw [minor_8, value_9] <;> decide +kernel
private def tail_7 : List WeightedMinor := (0x4215310, [(1, -9823)]) :: tail_8
private theorem value_7 : sumTerms tbl tail_7 = [(8, 72920), (12, 38495), (18, -8323), (20, -27804), (28, -68254), (30, 23867), (42, 4876), (44, -98684), (50, 9208), (52, -19646), (66, -10276), (68, 71738), (70, 26002), (78, 19646), (98, 21126), (102, -71738), (105, -13001), (110, -18514), (130, 19646), (170, -71738), (195, -9823), (242, 39066), (255, 35869)] := by
  change add (mul [(1, -9823)] (minor tbl 0x4215310)) (sumTerms tbl tail_8) = _
  rw [minor_7, value_8] <;> decide +kernel
private def tail_6 : List WeightedMinor := (0x4314310, [(1, 19533)]) :: tail_7
private theorem value_6 : sumTerms tbl tail_6 = [(8, 33854), (12, 38495), (18, -8323), (20, 50328), (28, -68254), (30, 23867), (42, 4876), (44, -20552), (50, -29858), (52, -19646), (66, -10276), (68, 71738), (70, 26002), (78, 19646), (98, 21126), (102, -71738), (105, -13001), (110, 20552), (130, 19646), (170, -71738), (195, -9823), (255, 35869)] := by
  change add (mul [(1, 19533)] (minor tbl 0x4314310)) (sumTerms tbl tail_7) = _
  rw [minor_6, value_7] <;> decide +kernel
private def tail_5 : List WeightedMinor := (0x6214310, [(1, 13001)]) :: tail_6
private theorem value_5 : sumTerms tbl tail_5 = [(8, 20853), (12, 51496), (18, -8323), (20, 50328), (28, -42252), (30, 10866), (42, -21126), (44, -20552), (50, -16857), (52, -19646), (66, -10276), (68, 45736), (78, 19646), (98, 21126), (102, -45736), (110, 20552), (130, 19646), (170, -45736), (195, -9823), (255, 22868)] := by
  change add (mul [(1, 13001)] (minor tbl 0x6214310)) (sumTerms tbl tail_6) = _
  rw [minor_5, value_6] <;> decide +kernel
private def tail_4 : List WeightedMinor := (0x5214310, [(1, -13045)]) :: tail_5
private theorem value_4 : sumTerms tbl tail_4 = [(8, 86078), (12, -684), (18, -21368), (20, -1852), (28, -42252), (30, 63046), (42, -21126), (44, -20552), (50, -29902), (52, -45736), (66, -10276), (68, 45736), (78, 45736), (98, 21126), (102, -45736), (110, 20552), (130, 45736), (170, -45736), (195, -22868), (255, 22868)] := by
  change add (mul [(1, -13045)] (minor tbl 0x5214310)) (sumTerms tbl tail_5) = _
  rw [minor_4, value_5] <;> decide +kernel
private def tail_3 : List WeightedMinor := (0x4214310, [(1, 10276)]) :: tail_4
private theorem value_3 : sumTerms tbl tail_3 = [(8, 34698), (12, 19868), (18, -21368), (20, 39252), (28, -42252), (30, 42494), (42, -21126), (50, -19626), (52, -45736), (68, 45736), (78, 45736), (98, 21126), (102, -45736), (130, 45736), (170, -45736), (195, -22868), (255, 22868)] := by
  change add (mul [(1, 10276)] (minor tbl 0x4214310)) (sumTerms tbl tail_4) = _
  rw [minor_3, value_4] <;> decide +kernel
private def tail_2 : List WeightedMinor := (0x3216210, [(1, -22868)]) :: tail_3
private theorem value_2 : sumTerms tbl tail_2 = [(8, 34698), (12, -3000), (18, 1500), (20, 39252), (28, -42252), (30, 19626), (42, -21126), (50, -19626), (98, 21126)] := by
  change add (mul [(1, -22868)] (minor tbl 0x3216210)) (sumTerms tbl tail_3) = _
  rw [minor_2, value_3] <;> decide +kernel
private def tail_1 : List WeightedMinor := (0x5215210, [(1, 10563)]) :: tail_2
private theorem value_1 : sumTerms tbl tail_1 = [(8, 13572), (12, 39252), (18, -19626), (20, 39252), (30, 19626), (50, -19626)] := by
  change add (mul [(1, 10563)] (minor tbl 0x5215210)) (sumTerms tbl tail_2) = _
  rw [minor_1, value_2] <;> decide +kernel
private def tail_0 : List WeightedMinor := (0x3213210, [(1, -9813)]) :: tail_1
private theorem value_0 : sumTerms tbl tail_0 = [(8, 33198)] := by
  change add (mul [(1, -9813)] (minor tbl 0x3213210)) (sumTerms tbl tail_1) = _
  rw [minor_0, value_1] <;> decide +kernel

def certificate : Certificate :=
  { word := 0x477195a180470000, scale := 33198,
    factors := [(0, 0), (0, 0), (0, 0)], terms := tail_0 }

theorem all_checked : checked 7 7 certificate = true := by
  change (factorsValid 7 certificate && isZero (sub (mul (constant 33198) (product primeKey certificate.factors)) (sumTerms tbl tail_0))) = true
  rw [value_0] <;> decide +kernel

def pattern : Colouring 7 7 := colour certificate.word

theorem no_realization : ¬ Realizable pattern := by
  rintro ⟨p, x, hp, hx, edges⟩
  exact excludes_realization (by decide) certificate all_checked p hp x hx edges (by decide +kernel)

end Core4Spokes665634

#print axioms Core4Spokes665634.all_checked
#print axioms Core4Spokes665634.no_realization

end Erdos132.CoreFourSingleGram
