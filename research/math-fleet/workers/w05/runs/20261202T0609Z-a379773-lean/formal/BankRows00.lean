import BankCache

namespace A379773.FiniteBank

def row0 : Row := ⟨23051952000, 282, [7, 5, 3, 2, 2]⟩
theorem row0_valid : row0.Valid := by
  change Admissible [7, 5, 3, 2, 2] ∧ value [7, 5, 3, 2, 2] = 23051952000 ∧ score [7, 5, 3, 2, 2] = 282
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [7, 5, 3, 2, 2] = 23051952000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row1 : Row := ⟨58677696000, 345, [9, 5, 3, 3, 1]⟩
theorem row1_valid : row1.Valid := by
  change Admissible [9, 5, 3, 3, 1] ∧ value [9, 5, 3, 3, 1] = 58677696000 ∧ score [9, 5, 3, 3, 1] = 345
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [9, 5, 3, 3, 1] = 58677696000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row2 : Row := ⟨80681832000, 370, [6, 5, 3, 3, 2]⟩
theorem row2_valid : row2.Valid := by
  change Admissible [6, 5, 3, 3, 2] ∧ value [6, 5, 3, 3, 2] = 80681832000 ∧ score [6, 5, 3, 3, 2] = 370
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [6, 5, 3, 3, 2] = 80681832000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row3 : Row := ⟨161363664000, 444, [7, 5, 3, 3, 2]⟩
theorem row3_valid : row3.Valid := by
  change Admissible [7, 5, 3, 3, 2] ∧ value [7, 5, 3, 3, 2] = 161363664000 ∧ score [7, 5, 3, 3, 2] = 444
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [7, 5, 3, 3, 2] = 161363664000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row4 : Row := ⟨293388480000, 450, [9, 5, 4, 3, 1]⟩
theorem row4_valid : row4.Valid := by
  change Admissible [9, 5, 4, 3, 1] ∧ value [9, 5, 4, 3, 1] = 293388480000 ∧ score [9, 5, 4, 3, 1] = 450
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [9, 5, 4, 3, 1] = 293388480000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row5 : Row := ⟨322727328000, 496, [8, 5, 3, 3, 2]⟩
theorem row5_valid : row5.Valid := by
  change Admissible [8, 5, 3, 3, 2] ∧ value [8, 5, 3, 3, 2] = 322727328000 ∧ score [8, 5, 3, 3, 2] = 496
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [8, 5, 3, 3, 2] = 322727328000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row6 : Row := ⟨645454656000, 570, [9, 5, 3, 3, 2]⟩
theorem row6_valid : row6.Valid := by
  change Admissible [9, 5, 3, 3, 2] ∧ value [9, 5, 3, 3, 2] = 645454656000 ∧ score [9, 5, 3, 3, 2] = 570
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [9, 5, 3, 3, 2] = 645454656000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row7 : Row := ⟨1290909312000, 622, [10, 5, 3, 3, 2]⟩
theorem row7_valid : row7.Valid := by
  change Admissible [10, 5, 3, 3, 2] ∧ value [10, 5, 3, 3, 2] = 1290909312000 ∧ score [10, 5, 3, 3, 2] = 622
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [10, 5, 3, 3, 2] = 1290909312000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row8 : Row := ⟨1936363968000, 664, [9, 6, 3, 3, 2]⟩
theorem row8_valid : row8.Valid := by
  change Admissible [9, 6, 3, 3, 2] ∧ value [9, 6, 3, 3, 2] = 1936363968000 ∧ score [9, 6, 3, 3, 2] = 664
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [9, 6, 3, 3, 2] = 1936363968000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row9 : Row := ⟨2581818624000, 696, [11, 5, 3, 3, 2]⟩
theorem row9_valid : row9.Valid := by
  change Admissible [11, 5, 3, 3, 2] ∧ value [11, 5, 3, 3, 2] = 2581818624000 ∧ score [11, 5, 3, 3, 2] = 696
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 5, 3, 3, 2] = 2581818624000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row10 : Row := ⟨5809091904000, 794, [9, 7, 3, 3, 2]⟩
theorem row10_valid : row10.Valid := by
  change Admissible [9, 7, 3, 3, 2] ∧ value [9, 7, 3, 3, 2] = 5809091904000 ∧ score [9, 7, 3, 3, 2] = 794
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [9, 7, 3, 3, 2] = 5809091904000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row11 : Row := ⟨7100001216000, 847, [9, 5, 3, 3, 3]⟩
theorem row11_valid : row11.Valid := by
  change Admissible [9, 5, 3, 3, 3] ∧ value [9, 5, 3, 3, 3] = 7100001216000 ∧ score [9, 5, 3, 3, 3] = 847
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [9, 5, 3, 3, 3] = 7100001216000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row12 : Row := ⟨12909093120000, 884, [11, 5, 4, 3, 2]⟩
theorem row12_valid : row12.Valid := by
  change Admissible [11, 5, 4, 3, 2] ∧ value [11, 5, 4, 3, 2] = 12909093120000 ∧ score [11, 5, 4, 3, 2] = 884
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 5, 4, 3, 2] = 12909093120000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row13 : Row := ⟨14200002432000, 928, [10, 5, 3, 3, 3]⟩
theorem row13_valid : row13.Valid := by
  change Admissible [10, 5, 3, 3, 3] ∧ value [10, 5, 3, 3, 3] = 14200002432000 ∧ score [10, 5, 3, 3, 3] = 928
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [10, 5, 3, 3, 3] = 14200002432000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row14 : Row := ⟨21300003648000, 990, [9, 6, 3, 3, 3]⟩
theorem row14_valid : row14.Valid := by
  change Admissible [9, 6, 3, 3, 3] ∧ value [9, 6, 3, 3, 3] = 21300003648000 ∧ score [9, 6, 3, 3, 3] = 990
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [9, 6, 3, 3, 3] = 21300003648000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row15 : Row := ⟨28400004864000, 1031, [11, 5, 3, 3, 3]⟩
theorem row15_valid : row15.Valid := by
  change Admissible [11, 5, 3, 3, 3] ∧ value [11, 5, 3, 3, 3] = 28400004864000 ∧ score [11, 5, 3, 3, 3] = 1031
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 5, 3, 3, 3] = 28400004864000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row16 : Row := ⟨42600007296000, 1083, [10, 6, 3, 3, 3]⟩
theorem row16_valid : row16.Valid := by
  change Admissible [10, 6, 3, 3, 3] ∧ value [10, 6, 3, 3, 3] = 42600007296000 ∧ score [10, 6, 3, 3, 3] = 1083
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [10, 6, 3, 3, 3] = 42600007296000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row17 : Row := ⟨48409099200000, 1084, [9, 6, 5, 3, 2]⟩
theorem row17_valid : row17.Valid := by
  change Admissible [9, 6, 5, 3, 2] ∧ value [9, 6, 5, 3, 2] = 48409099200000 ∧ score [9, 6, 5, 3, 2] = 1084
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [9, 6, 5, 3, 2] = 48409099200000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row18 : Row := ⟨56800009728000, 1112, [12, 5, 3, 3, 3]⟩
theorem row18_valid : row18.Valid := by
  change Admissible [12, 5, 3, 3, 3] ∧ value [12, 5, 3, 3, 3] = 56800009728000 ∧ score [12, 5, 3, 3, 3] = 1112
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 5, 3, 3, 3] = 56800009728000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row19 : Row := ⟨85200014592000, 1205, [11, 6, 3, 3, 3]⟩
theorem row19_valid : row19.Valid := by
  change Admissible [11, 6, 3, 3, 3] ∧ value [11, 6, 3, 3, 3] = 85200014592000 ∧ score [11, 6, 3, 3, 3] = 1205
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 6, 3, 3, 3] = 85200014592000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row20 : Row := ⟨177500030400000, 1349, [9, 5, 5, 3, 3]⟩
theorem row20_valid : row20.Valid := by
  change Admissible [9, 5, 5, 3, 3] ∧ value [9, 5, 5, 3, 3] = 177500030400000 ∧ score [9, 5, 5, 3, 3] = 1349
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [9, 5, 5, 3, 3] = 177500030400000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row21 : Row := ⟨299975051376000, 1512, [7, 5, 3, 3, 3, 2]⟩
theorem row21_valid : row21.Valid := by
  change Admissible [7, 5, 3, 3, 3, 2] ∧ value [7, 5, 3, 3, 3, 2] = 299975051376000 ∧ score [7, 5, 3, 3, 3, 2] = 1512
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [7, 5, 3, 3, 3, 2] = 299975051376000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row22 : Row := ⟨399966735168000, 1520, [9, 4, 3, 3, 3, 2]⟩
theorem row22_valid : row22.Valid := by
  change Admissible [9, 4, 3, 3, 3, 2] ∧ value [9, 4, 3, 3, 3, 2] = 399966735168000 ∧ score [9, 4, 3, 3, 3, 2] = 1520
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [9, 4, 3, 3, 3, 2] = 399966735168000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row23 : Row := ⟨545409184320000, 1624, [9, 5, 4, 3, 2, 2]⟩
theorem row23_valid : row23.Valid := by
  change Admissible [9, 5, 4, 3, 2, 2] ∧ value [9, 5, 4, 3, 2, 2] = 545409184320000 ∧ score [9, 5, 4, 3, 2, 2] = 1624
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [9, 5, 4, 3, 2, 2] = 545409184320000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row24 : Row := ⟨599950102752000, 1704, [8, 5, 3, 3, 3, 2]⟩
theorem row24_valid : row24.Valid := by
  change Admissible [8, 5, 3, 3, 3, 2] ∧ value [8, 5, 3, 3, 3, 2] = 599950102752000 ∧ score [8, 5, 3, 3, 3, 2] = 1704
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [8, 5, 3, 3, 3, 2] = 599950102752000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row25 : Row := ⟨1199900205504000, 1942, [9, 5, 3, 3, 3, 2]⟩
theorem row25_valid : row25.Valid := by
  change Admissible [9, 5, 3, 3, 3, 2] ∧ value [9, 5, 3, 3, 3, 2] = 1199900205504000 ∧ score [9, 5, 3, 3, 3, 2] = 1942
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [9, 5, 3, 3, 3, 2] = 1199900205504000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row26 : Row := ⟨1799850308256000, 2004, [8, 6, 3, 3, 3, 2]⟩
theorem row26_valid : row26.Valid := by
  change Admissible [8, 6, 3, 3, 3, 2] ∧ value [8, 6, 3, 3, 3, 2] = 1799850308256000 ∧ score [8, 6, 3, 3, 3, 2] = 2004
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [8, 6, 3, 3, 3, 2] = 1799850308256000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row27 : Row := ⟨2999750513760000, 2200, [8, 5, 4, 3, 3, 2]⟩
theorem row27_valid : row27.Valid := by
  change Admissible [8, 5, 4, 3, 3, 2] ∧ value [8, 5, 4, 3, 3, 2] = 2999750513760000 ∧ score [8, 5, 4, 3, 3, 2] = 2200
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [8, 5, 4, 3, 3, 2] = 2999750513760000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row28 : Row := ⟨3599700616512000, 2288, [9, 6, 3, 3, 3, 2]⟩
theorem row28_valid : row28.Valid := by
  change Admissible [9, 6, 3, 3, 3, 2] ∧ value [9, 6, 3, 3, 3, 2] = 3599700616512000 ∧ score [9, 6, 3, 3, 3, 2] = 2288
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [9, 6, 3, 3, 3, 2] = 3599700616512000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row29 : Row := ⟨4499625770640000, 2298, [7, 6, 4, 3, 3, 2]⟩
theorem row29_valid : row29.Valid := by
  change Admissible [7, 6, 4, 3, 3, 2] ∧ value [7, 6, 4, 3, 3, 2] = 4499625770640000 ∧ score [7, 6, 4, 3, 3, 2] = 2298
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [7, 6, 4, 3, 3, 2] = 4499625770640000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row30 : Row := ⟨5999501027520000, 2512, [9, 5, 4, 3, 3, 2]⟩
theorem row30_valid : row30.Valid := by
  change Admissible [9, 5, 4, 3, 3, 2] ∧ value [9, 5, 4, 3, 3, 2] = 5999501027520000 ∧ score [9, 5, 4, 3, 3, 2] = 2512
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [9, 5, 4, 3, 3, 2] = 5999501027520000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row31 : Row := ⟨11999002055040000, 2756, [10, 5, 4, 3, 3, 2]⟩
theorem row31_valid : row31.Valid := by
  change Admissible [10, 5, 4, 3, 3, 2] ∧ value [10, 5, 4, 3, 3, 2] = 11999002055040000 ∧ score [10, 5, 4, 3, 3, 2] = 2756
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [10, 5, 4, 3, 3, 2] = 11999002055040000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row32 : Row := ⟨14398802466048000, 2795, [11, 6, 3, 3, 3, 2]⟩
theorem row32_valid : row32.Valid := by
  change Admissible [11, 6, 3, 3, 3, 2] ∧ value [11, 6, 3, 3, 3, 2] = 14398802466048000 ∧ score [11, 6, 3, 3, 3, 2] = 2795
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 6, 3, 3, 3, 2] = 14398802466048000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row33 : Row := ⟨17998503082560000, 2952, [9, 6, 4, 3, 3, 2]⟩
theorem row33_valid : row33.Valid := by
  change Admissible [9, 6, 4, 3, 3, 2] ∧ value [9, 6, 4, 3, 3, 2] = 17998503082560000 ∧ score [9, 6, 4, 3, 3, 2] = 2952
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [9, 6, 4, 3, 3, 2] = 17998503082560000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row34 : Row := ⟨23998004110080000, 3068, [11, 5, 4, 3, 3, 2]⟩
theorem row34_valid : row34.Valid := by
  change Admissible [11, 5, 4, 3, 3, 2] ∧ value [11, 5, 4, 3, 3, 2] = 23998004110080000 ∧ score [11, 5, 4, 3, 3, 2] = 3068
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 5, 4, 3, 3, 2] = 23998004110080000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row35 : Row := ⟨31197405343104000, 3196, [10, 5, 3, 3, 3, 3]⟩
theorem row35_valid : row35.Valid := by
  change Admissible [10, 5, 3, 3, 3, 3] ∧ value [10, 5, 3, 3, 3, 3] = 31197405343104000 ∧ score [10, 5, 3, 3, 3, 3] = 3196
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [10, 5, 3, 3, 3, 3] = 31197405343104000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row36 : Row := ⟨38996756678880000, 3304, [8, 5, 4, 3, 3, 3]⟩
theorem row36_valid : row36.Valid := by
  change Admissible [8, 5, 4, 3, 3, 3] ∧ value [8, 5, 4, 3, 3, 3] = 38996756678880000 ∧ score [8, 5, 4, 3, 3, 3] = 3304
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [8, 5, 4, 3, 3, 3] = 38996756678880000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row37 : Row := ⟨43196407398144000, 3309, [11, 7, 3, 3, 3, 2]⟩
theorem row37_valid : row37.Valid := by
  change Admissible [11, 7, 3, 3, 3, 2] ∧ value [11, 7, 3, 3, 3, 2] = 43196407398144000 ∧ score [11, 7, 3, 3, 3, 2] = 3309
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 7, 3, 3, 3, 2] = 43196407398144000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row38 : Row := ⟨53995509247680000, 3504, [9, 7, 4, 3, 3, 2]⟩
theorem row38_valid : row38.Valid := by
  change Admissible [9, 7, 4, 3, 3, 2] ∧ value [9, 7, 4, 3, 3, 2] = 53995509247680000 ∧ score [9, 7, 4, 3, 3, 2] = 3504
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [9, 7, 4, 3, 3, 2] = 53995509247680000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row39 : Row := ⟨77993513357760000, 3748, [9, 5, 4, 3, 3, 3]⟩
theorem row39_valid : row39.Valid := by
  change Admissible [9, 5, 4, 3, 3, 3] ∧ value [9, 5, 4, 3, 3, 3] = 77993513357760000 ∧ score [9, 5, 4, 3, 3, 3] = 3748
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [9, 5, 4, 3, 3, 3] = 77993513357760000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row40 : Row := ⟨140388324043968000, 4027, [9, 7, 3, 3, 3, 3]⟩
theorem row40_valid : row40.Valid := by
  change Admissible [9, 7, 3, 3, 3, 3] ∧ value [9, 7, 3, 3, 3, 3] = 140388324043968000 ∧ score [9, 7, 3, 3, 3, 3] = 4027
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [9, 7, 3, 3, 3, 3] = 140388324043968000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row41 : Row := ⟨155987026715520000, 4124, [10, 5, 4, 3, 3, 3]⟩
theorem row41_valid : row41.Valid := by
  change Admissible [10, 5, 4, 3, 3, 3] ∧ value [10, 5, 4, 3, 3, 3] = 155987026715520000 ∧ score [10, 5, 4, 3, 3, 3] = 4124
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [10, 5, 4, 3, 3, 3] = 155987026715520000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row42 : Row := ⟨215982036990720000, 4278, [11, 7, 4, 3, 3, 2]⟩
theorem row42_valid : row42.Valid := by
  change Admissible [11, 7, 4, 3, 3, 2] ∧ value [11, 7, 4, 3, 3, 2] = 215982036990720000 ∧ score [11, 7, 4, 3, 3, 2] = 4278
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 7, 4, 3, 3, 2] = 215982036990720000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row43 : Row := ⟨269977546238400000, 4446, [9, 7, 5, 3, 3, 2]⟩
theorem row43_valid : row43.Valid := by
  change Admissible [9, 7, 5, 3, 3, 2] ∧ value [9, 7, 5, 3, 3, 2] = 269977546238400000 ∧ score [9, 7, 5, 3, 3, 2] = 4446
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [9, 7, 5, 3, 3, 2] = 269977546238400000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row44 : Row := ⟨311974053431040000, 4568, [11, 5, 4, 3, 3, 3]⟩
theorem row44_valid : row44.Valid := by
  change Admissible [11, 5, 4, 3, 3, 3] ∧ value [11, 5, 4, 3, 3, 3] = 311974053431040000 ∧ score [11, 5, 4, 3, 3, 3] = 4568
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 5, 4, 3, 3, 3] = 311974053431040000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row45 : Row := ⟨389967566788800000, 4707, [9, 5, 5, 3, 3, 3]⟩
theorem row45_valid : row45.Valid := by
  change Admissible [9, 5, 5, 3, 3, 3] ∧ value [9, 5, 5, 3, 3, 3] = 389967566788800000 ∧ score [9, 5, 5, 3, 3, 3] = 4707
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [9, 5, 5, 3, 3, 3] = 389967566788800000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row46 : Row := ⟨467961080146560000, 4854, [10, 6, 4, 3, 3, 3]⟩
theorem row46_valid : row46.Valid := by
  change Admissible [10, 6, 4, 3, 3, 3] ∧ value [10, 6, 4, 3, 3, 3] = 467961080146560000 ∧ score [10, 6, 4, 3, 3, 3] = 4854
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [10, 6, 4, 3, 3, 3] = 467961080146560000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row47 : Row := ⟨561553296175872000, 4908, [11, 7, 3, 3, 3, 3]⟩
theorem row47_valid : row47.Valid := by
  change Admissible [11, 7, 3, 3, 3, 3] ∧ value [11, 7, 3, 3, 3, 3] = 561553296175872000 ∧ score [11, 7, 3, 3, 3, 3] = 4908
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 7, 3, 3, 3, 3] = 561553296175872000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

end A379773.FiniteBank
