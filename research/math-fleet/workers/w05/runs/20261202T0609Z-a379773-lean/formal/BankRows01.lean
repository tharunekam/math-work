import BankCache

namespace A379773.FiniteBank

def row48 : Row := ⟨701941620219840000, 5196, [9, 7, 4, 3, 3, 3]⟩
theorem row48_valid : row48.Valid := by
  change Admissible [9, 7, 4, 3, 3, 3] ∧ value [9, 7, 4, 3, 3, 3] = 701941620219840000 ∧ score [9, 7, 4, 3, 3, 3] = 5196
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [9, 7, 4, 3, 3, 3] = 701941620219840000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row49 : Row := ⟨935922160293120000, 5382, [11, 6, 4, 3, 3, 3]⟩
theorem row49_valid : row49.Valid := by
  change Admissible [11, 6, 4, 3, 3, 3] ∧ value [11, 6, 4, 3, 3, 3] = 935922160293120000 ∧ score [11, 6, 4, 3, 3, 3] = 5382
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 6, 4, 3, 3, 3] = 935922160293120000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row50 : Row := ⟨1169902700366400000, 5554, [9, 6, 5, 3, 3, 3]⟩
theorem row50_valid : row50.Valid := by
  change Admissible [9, 6, 5, 3, 3, 3] ∧ value [9, 6, 5, 3, 3, 3] = 1169902700366400000 ∧ score [9, 6, 5, 3, 3, 3] = 5554
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [9, 6, 5, 3, 3, 3] = 1169902700366400000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row51 : Row := ⟨1403883240439680000, 5718, [10, 7, 4, 3, 3, 3]⟩
theorem row51_valid : row51.Valid := by
  change Admissible [10, 7, 4, 3, 3, 3] ∧ value [10, 7, 4, 3, 3, 3] = 1403883240439680000 ∧ score [10, 7, 4, 3, 3, 3] = 5718
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [10, 7, 4, 3, 3, 3] = 1403883240439680000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row52 : Row := ⟨1559870267155200000, 5733, [11, 5, 5, 3, 3, 3]⟩
theorem row52_valid : row52.Valid := by
  change Admissible [11, 5, 5, 3, 3, 3] ∧ value [11, 5, 5, 3, 3, 3] = 1559870267155200000 ∧ score [11, 5, 5, 3, 3, 3] = 5733
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 5, 5, 3, 3, 3] = 1559870267155200000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row53 : Row := ⟨1871844320586240000, 5820, [12, 6, 4, 3, 3, 3]⟩
theorem row53_valid : row53.Valid := by
  change Admissible [12, 6, 4, 3, 3, 3] ∧ value [12, 6, 4, 3, 3, 3] = 1871844320586240000 ∧ score [12, 6, 4, 3, 3, 3] = 5820
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 6, 4, 3, 3, 3] = 1871844320586240000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row54 : Row := ⟨2183818374017280000, 5872, [11, 5, 4, 4, 3, 3]⟩
theorem row54_valid : row54.Valid := by
  change Admissible [11, 5, 4, 4, 3, 3] ∧ value [11, 5, 4, 4, 3, 3] = 2183818374017280000 ∧ score [11, 5, 4, 4, 3, 3] = 5872
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 5, 4, 4, 3, 3] = 2183818374017280000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row55 : Row := ⟨2339805400732800000, 6114, [10, 6, 5, 3, 3, 3]⟩
theorem row55_valid : row55.Valid := by
  change Admissible [10, 6, 5, 3, 3, 3] ∧ value [10, 6, 5, 3, 3, 3] = 2339805400732800000 ∧ score [10, 6, 5, 3, 3, 3] = 6114
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [10, 6, 5, 3, 3, 3] = 2339805400732800000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row56 : Row := ⟨2807766480879360000, 6330, [11, 7, 4, 3, 3, 3]⟩
theorem row56_valid : row56.Valid := by
  change Admissible [11, 7, 4, 3, 3, 3] ∧ value [11, 7, 4, 3, 3, 3] = 2807766480879360000 ∧ score [11, 7, 4, 3, 3, 3] = 6330
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 7, 4, 3, 3, 3] = 2807766480879360000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row57 : Row := ⟨3509708101099200000, 6513, [9, 7, 5, 3, 3, 3]⟩
theorem row57_valid : row57.Valid := by
  change Admissible [9, 7, 5, 3, 3, 3] ∧ value [9, 7, 5, 3, 3, 3] = 3509708101099200000 ∧ score [9, 7, 5, 3, 3, 3] = 6513
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [9, 7, 5, 3, 3, 3] = 3509708101099200000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row58 : Row := ⟨4679610801465600000, 6764, [11, 6, 5, 3, 3, 3]⟩
theorem row58_valid : row58.Valid := by
  change Admissible [11, 6, 5, 3, 3, 3] ∧ value [11, 6, 5, 3, 3, 3] = 4679610801465600000 ∧ score [11, 6, 5, 3, 3, 3] = 6764
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 6, 5, 3, 3, 3] = 4679610801465600000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row59 : Row := ⟨6551455122051840000, 6900, [11, 6, 4, 4, 3, 3]⟩
theorem row59_valid : row59.Valid := by
  change Admissible [11, 6, 4, 4, 3, 3] ∧ value [11, 6, 4, 4, 3, 3] = 6551455122051840000 ∧ score [11, 6, 4, 4, 3, 3] = 6900
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 6, 4, 4, 3, 3] = 6551455122051840000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row60 : Row := ⟨7019416202198400000, 7176, [10, 7, 5, 3, 3, 3]⟩
theorem row60_valid : row60.Valid := by
  change Admissible [10, 7, 5, 3, 3, 3] ∧ value [10, 7, 5, 3, 3, 3] = 7019416202198400000 ∧ score [10, 7, 5, 3, 3, 3] = 7176
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [10, 7, 5, 3, 3, 3] = 7019416202198400000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row61 : Row := ⟨11231065923517440000, 7464, [13, 7, 4, 3, 3, 3]⟩
theorem row61_valid : row61.Valid := by
  change Admissible [13, 7, 4, 3, 3, 3] ∧ value [13, 7, 4, 3, 3, 3] = 11231065923517440000 ∧ score [13, 7, 4, 3, 3, 3] = 7464
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 7, 4, 3, 3, 3] = 11231065923517440000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row62 : Row := ⟨13524075216235584000, 7480, [9, 6, 3, 3, 3, 3, 2]⟩
theorem row62_valid : row62.Valid := by
  change Admissible [9, 6, 3, 3, 3, 3, 2] ∧ value [9, 6, 3, 3, 3, 3, 2] = 13524075216235584000 ∧ score [9, 6, 3, 3, 3, 3, 2] = 7480
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [9, 6, 3, 3, 3, 3, 2] = 13524075216235584000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row63 : Row := ⟨14038832404396800000, 7929, [11, 7, 5, 3, 3, 3]⟩
theorem row63_valid : row63.Valid := by
  change Admissible [11, 7, 5, 3, 3, 3] ∧ value [11, 7, 5, 3, 3, 3] = 14038832404396800000 ∧ score [11, 7, 5, 3, 3, 3] = 7929
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 7, 5, 3, 3, 3] = 14038832404396800000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row64 : Row := ⟨19654365366155520000, 8124, [11, 7, 4, 4, 3, 3]⟩
theorem row64_valid : row64.Valid := by
  change Admissible [11, 7, 4, 4, 3, 3] ∧ value [11, 7, 4, 4, 3, 3] = 19654365366155520000 ∧ score [11, 7, 4, 4, 3, 3] = 8124
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 7, 4, 4, 3, 3] = 19654365366155520000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row65 : Row := ⟨28077664808793600000, 8592, [12, 7, 5, 3, 3, 3]⟩
theorem row65_valid : row65.Valid := by
  change Admissible [12, 7, 5, 3, 3, 3] ∧ value [12, 7, 5, 3, 3, 3] = 28077664808793600000 ∧ score [12, 7, 5, 3, 3, 3] = 8592
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 7, 5, 3, 3, 3] = 28077664808793600000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row66 : Row := ⟨45080250720785280000, 9092, [10, 5, 4, 3, 3, 3, 2]⟩
theorem row66_valid : row66.Valid := by
  change Admissible [10, 5, 4, 3, 3, 3, 2] ∧ value [10, 5, 4, 3, 3, 3, 2] = 45080250720785280000 ∧ score [10, 5, 4, 3, 3, 3, 2] = 9092
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [10, 5, 4, 3, 3, 3, 2] = 45080250720785280000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row67 : Row := ⟨49135913415388800000, 9204, [10, 7, 5, 4, 3, 3]⟩
theorem row67_valid : row67.Valid := by
  change Admissible [10, 7, 5, 4, 3, 3] ∧ value [10, 7, 5, 4, 3, 3] = 49135913415388800000 ∧ score [10, 7, 5, 4, 3, 3] = 9204
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [10, 7, 5, 4, 3, 3] = 49135913415388800000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row68 : Row := ⟨56155329617587200000, 9345, [13, 7, 5, 3, 3, 3]⟩
theorem row68_valid : row68.Valid := by
  change Admissible [13, 7, 5, 3, 3, 3] ∧ value [13, 7, 5, 3, 3, 3] = 56155329617587200000 ∧ score [13, 7, 5, 3, 3, 3] = 9345
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 7, 5, 3, 3, 3] = 56155329617587200000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row69 : Row := ⟨67620376081177920000, 9768, [9, 6, 4, 3, 3, 3, 2]⟩
theorem row69_valid : row69.Valid := by
  change Admissible [9, 6, 4, 3, 3, 3, 2] ∧ value [9, 6, 4, 3, 3, 3, 2] = 67620376081177920000 ∧ score [9, 6, 4, 3, 3, 3, 2] = 9768
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [9, 6, 4, 3, 3, 3, 2] = 67620376081177920000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row70 : Row := ⟨112700626801963200000, 10422, [9, 5, 5, 3, 3, 3, 2]⟩
theorem row70_valid : row70.Valid := by
  change Admissible [9, 5, 5, 3, 3, 3, 2] ∧ value [9, 5, 5, 3, 3, 3, 2] = 112700626801963200000 ∧ score [9, 5, 5, 3, 3, 3, 2] = 10422
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [9, 5, 5, 3, 3, 3, 2] = 112700626801963200000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row71 : Row := ⟨135240752162355840000, 10758, [10, 6, 4, 3, 3, 3, 2]⟩
theorem row71_valid : row71.Valid := by
  change Admissible [10, 6, 4, 3, 3, 3, 2] ∧ value [10, 6, 4, 3, 3, 3, 2] = 135240752162355840000 ∧ score [10, 6, 4, 3, 3, 3, 2] = 10758
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [10, 6, 4, 3, 3, 3, 2] = 135240752162355840000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row72 : Row := ⟨202861128243533760000, 11520, [9, 7, 4, 3, 3, 3, 2]⟩
theorem row72_valid : row72.Valid := by
  change Admissible [9, 7, 4, 3, 3, 3, 2] ∧ value [9, 7, 4, 3, 3, 3, 2] = 202861128243533760000 ∧ score [9, 7, 4, 3, 3, 3, 2] = 11520
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [9, 7, 4, 3, 3, 3, 2] = 202861128243533760000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row73 : Row := ⟨338101880405889600000, 12364, [9, 6, 5, 3, 3, 3, 2]⟩
theorem row73_valid : row73.Valid := by
  change Admissible [9, 6, 5, 3, 3, 3, 2] ∧ value [9, 6, 5, 3, 3, 3, 2] = 338101880405889600000 ∧ score [9, 6, 5, 3, 3, 3, 2] = 12364
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [9, 6, 5, 3, 3, 3, 2] = 338101880405889600000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row74 : Row := ⟨450802507207852800000, 12726, [11, 5, 5, 3, 3, 3, 2]⟩
theorem row74_valid : row74.Valid := by
  change Admissible [11, 5, 5, 3, 3, 3, 2] ∧ value [11, 5, 5, 3, 3, 3, 2] = 450802507207852800000 ∧ score [11, 5, 5, 3, 3, 3, 2] = 12726
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 5, 5, 3, 3, 3, 2] = 450802507207852800000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row75 : Row := ⟨676203760811779200000, 13638, [10, 6, 5, 3, 3, 3, 2]⟩
theorem row75_valid : row75.Valid := by
  change Admissible [10, 6, 5, 3, 3, 3, 2] ∧ value [10, 6, 5, 3, 3, 3, 2] = 676203760811779200000 ∧ score [10, 6, 5, 3, 3, 3, 2] = 13638
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [10, 6, 5, 3, 3, 3, 2] = 676203760811779200000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row76 : Row := ⟨1014305641217668800000, 14538, [9, 7, 5, 3, 3, 3, 2]⟩
theorem row76_valid : row76.Valid := by
  change Admissible [9, 7, 5, 3, 3, 3, 2] ∧ value [9, 7, 5, 3, 3, 3, 2] = 1014305641217668800000 ∧ score [9, 7, 5, 3, 3, 3, 2] = 14538
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [9, 7, 5, 3, 3, 3, 2] = 1014305641217668800000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row77 : Row := ⟨1352407521623558400000, 15098, [11, 6, 5, 3, 3, 3, 2]⟩
theorem row77_valid : row77.Valid := by
  change Admissible [11, 6, 5, 3, 3, 3, 2] ∧ value [11, 6, 5, 3, 3, 3, 2] = 1352407521623558400000 ∧ score [11, 6, 5, 3, 3, 3, 2] = 15098
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 6, 5, 3, 3, 3, 2] = 1352407521623558400000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row78 : Row := ⟨1622889025948270080000, 15252, [12, 7, 4, 3, 3, 3, 2]⟩
theorem row78_valid : row78.Valid := by
  change Admissible [12, 7, 4, 3, 3, 3, 2] ∧ value [12, 7, 4, 3, 3, 3, 2] = 1622889025948270080000 ∧ score [12, 7, 4, 3, 3, 3, 2] = 15252
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 7, 4, 3, 3, 3, 2] = 1622889025948270080000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row79 : Row := ⟨1893370530272981760000, 15540, [11, 6, 4, 4, 3, 3, 2]⟩
theorem row79_valid : row79.Valid := by
  change Admissible [11, 6, 4, 4, 3, 3, 2] ∧ value [11, 6, 4, 4, 3, 3, 2] = 1893370530272981760000 ∧ score [11, 6, 4, 4, 3, 3, 2] = 15540
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 6, 4, 4, 3, 3, 2] = 1893370530272981760000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row80 : Row := ⟨2028611282435337600000, 16050, [10, 7, 5, 3, 3, 3, 2]⟩
theorem row80_valid : row80.Valid := by
  change Admissible [10, 7, 5, 3, 3, 3, 2] ∧ value [10, 7, 5, 3, 3, 3, 2] = 2028611282435337600000 ∧ score [10, 7, 5, 3, 3, 3, 2] = 16050
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [10, 7, 5, 3, 3, 3, 2] = 2028611282435337600000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row81 : Row := ⟨2704815043247116800000, 16372, [12, 6, 5, 3, 3, 3, 2]⟩
theorem row81_valid : row81.Valid := by
  change Admissible [12, 6, 5, 3, 3, 3, 2] ∧ value [12, 6, 5, 3, 3, 3, 2] = 2704815043247116800000 ∧ score [12, 6, 5, 3, 3, 3, 2] = 16372
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 6, 5, 3, 3, 3, 2] = 2704815043247116800000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row82 : Row := ⟨3448639180140073920000, 17172, [9, 7, 4, 3, 3, 3, 3]⟩
theorem row82_valid : row82.Valid := by
  change Admissible [9, 7, 4, 3, 3, 3, 3] ∧ value [9, 7, 4, 3, 3, 3, 3] = 3448639180140073920000 ∧ score [9, 7, 4, 3, 3, 3, 3] = 17172
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [9, 7, 4, 3, 3, 3, 3] = 3448639180140073920000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row83 : Row := ⟨4057222564870675200000, 17748, [11, 7, 5, 3, 3, 3, 2]⟩
theorem row83_valid : row83.Valid := by
  change Admissible [11, 7, 5, 3, 3, 3, 2] ∧ value [11, 7, 5, 3, 3, 3, 2] = 4057222564870675200000 ∧ score [11, 7, 5, 3, 3, 3, 2] = 17748
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 7, 5, 3, 3, 3, 2] = 4057222564870675200000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row84 : Row := ⟨5680111590818945280000, 18348, [11, 7, 4, 4, 3, 3, 2]⟩
theorem row84_valid : row84.Valid := by
  change Admissible [11, 7, 4, 4, 3, 3, 2] ∧ value [11, 7, 4, 4, 3, 3, 2] = 5680111590818945280000 ∧ score [11, 7, 4, 4, 3, 3, 2] = 18348
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 7, 4, 4, 3, 3, 2] = 5680111590818945280000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row85 : Row := ⟨5747731966900123200000, 18374, [9, 6, 5, 3, 3, 3, 3]⟩
theorem row85_valid : row85.Valid := by
  change Admissible [9, 6, 5, 3, 3, 3, 3] ∧ value [9, 6, 5, 3, 3, 3, 3] = 5747731966900123200000 ∧ score [9, 6, 5, 3, 3, 3, 3] = 18374
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [9, 6, 5, 3, 3, 3, 3] = 5747731966900123200000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row86 : Row := ⟨6897278360280147840000, 18966, [10, 7, 4, 3, 3, 3, 3]⟩
theorem row86_valid : row86.Valid := by
  change Admissible [10, 7, 4, 3, 3, 3, 3] ∧ value [10, 7, 4, 3, 3, 3, 3] = 6897278360280147840000 ∧ score [10, 7, 4, 3, 3, 3, 3] = 18966
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [10, 7, 4, 3, 3, 3, 3] = 6897278360280147840000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row87 : Row := ⟨8114445129741350400000, 19260, [12, 7, 5, 3, 3, 3, 2]⟩
theorem row87_valid : row87.Valid := by
  change Admissible [12, 7, 5, 3, 3, 3, 2] ∧ value [12, 7, 5, 3, 3, 3, 2] = 8114445129741350400000 ∧ score [12, 7, 5, 3, 3, 3, 2] = 19260
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 7, 5, 3, 3, 3, 2] = 8114445129741350400000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row88 : Row := ⟨9466852651364908800000, 19692, [11, 6, 5, 4, 3, 3, 2]⟩
theorem row88_valid : row88.Valid := by
  change Admissible [11, 6, 5, 4, 3, 3, 2] ∧ value [11, 6, 5, 4, 3, 3, 2] = 9466852651364908800000 ∧ score [11, 6, 5, 4, 3, 3, 2] = 19692
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 6, 5, 4, 3, 3, 2] = 9466852651364908800000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row89 : Row := ⟨13794556720560295680000, 20946, [11, 7, 4, 3, 3, 3, 3]⟩
theorem row89_valid : row89.Valid := by
  change Admissible [11, 7, 4, 3, 3, 3, 3] ∧ value [11, 7, 4, 3, 3, 3, 3] = 13794556720560295680000 ∧ score [11, 7, 4, 3, 3, 3, 3] = 20946
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 7, 4, 3, 3, 3, 3] = 13794556720560295680000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row90 : Row := ⟨16093649507320344960000, 21012, [10, 6, 4, 4, 3, 3, 3]⟩
theorem row90_valid : row90.Valid := by
  change Admissible [10, 6, 4, 4, 3, 3, 3] ∧ value [10, 6, 4, 4, 3, 3, 3] = 16093649507320344960000 ∧ score [10, 6, 4, 4, 3, 3, 3] = 21012
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [10, 6, 4, 4, 3, 3, 3] = 16093649507320344960000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row91 : Row := ⟨17243195900700369600000, 21507, [9, 7, 5, 3, 3, 3, 3]⟩
theorem row91_valid : row91.Valid := by
  change Admissible [9, 7, 5, 3, 3, 3, 3] ∧ value [9, 7, 5, 3, 3, 3, 3] = 17243195900700369600000 ∧ score [9, 7, 5, 3, 3, 3, 3] = 21507
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [9, 7, 5, 3, 3, 3, 3] = 17243195900700369600000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row92 : Row := ⟨22990927867600492800000, 22408, [11, 6, 5, 3, 3, 3, 3]⟩
theorem row92_valid : row92.Valid := by
  change Admissible [11, 6, 5, 3, 3, 3, 3] ∧ value [11, 6, 5, 3, 3, 3, 3] = 22990927867600492800000 ∧ score [11, 6, 5, 3, 3, 3, 3] = 22408
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 6, 5, 3, 3, 3, 3] = 22990927867600492800000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row93 : Row := ⟨28400557954094726400000, 23172, [11, 7, 5, 4, 3, 3, 2]⟩
theorem row93_valid : row93.Valid := by
  change Admissible [11, 7, 5, 4, 3, 3, 2] ∧ value [11, 7, 5, 4, 3, 3, 2] = 28400557954094726400000 ∧ score [11, 7, 5, 4, 3, 3, 2] = 23172
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 7, 5, 4, 3, 3, 2] = 28400557954094726400000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row94 : Row := ⟨34486391801400739200000, 23772, [10, 7, 5, 3, 3, 3, 3]⟩
theorem row94_valid : row94.Valid := by
  change Admissible [10, 7, 5, 3, 3, 3, 3] ∧ value [10, 7, 5, 3, 3, 3, 3] = 34486391801400739200000 ∧ score [10, 7, 5, 3, 3, 3, 3] = 23772
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [10, 7, 5, 3, 3, 3, 3] = 34486391801400739200000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row95 : Row := ⟨40234123768300862400000, 23928, [9, 6, 5, 4, 3, 3, 3]⟩
theorem row95_valid : row95.Valid := by
  change Admissible [9, 6, 5, 4, 3, 3, 3] ∧ value [9, 6, 5, 4, 3, 3, 3] = 40234123768300862400000 ∧ score [9, 6, 5, 4, 3, 3, 3] = 23928
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [9, 6, 5, 4, 3, 3, 3] = 40234123768300862400000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

end A379773.FiniteBank
