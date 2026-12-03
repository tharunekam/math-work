import BankCache

namespace A379773.FiniteBank

def row96 : Row := ⟨45981855735200985600000, 24332, [12, 6, 5, 3, 3, 3, 3]⟩
theorem row96_valid : row96.Valid := by
  change Admissible [12, 6, 5, 3, 3, 3, 3] ∧ value [12, 6, 5, 3, 3, 3, 3] = 45981855735200985600000 ∧ score [12, 6, 5, 3, 3, 3, 3] = 24332
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 6, 5, 3, 3, 3, 3] = 45981855735200985600000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row97 : Row := ⟨48280948521961034880000, 24684, [10, 7, 4, 4, 3, 3, 3]⟩
theorem row97_valid : row97.Valid := by
  change Admissible [10, 7, 4, 4, 3, 3, 3] ∧ value [10, 7, 4, 4, 3, 3, 3] = 48280948521961034880000 ∧ score [10, 7, 4, 4, 3, 3, 3] = 24684
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [10, 7, 4, 4, 3, 3, 3] = 48280948521961034880000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row98 : Row := ⟨56801115908189452800000, 25128, [12, 7, 5, 4, 3, 3, 2]⟩
theorem row98_valid : row98.Valid := by
  change Admissible [12, 7, 5, 4, 3, 3, 2] ∧ value [12, 7, 5, 4, 3, 3, 2] = 56801115908189452800000 ∧ score [12, 7, 5, 4, 3, 3, 2] = 25128
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 7, 5, 4, 3, 3, 2] = 56801115908189452800000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row99 : Row := ⟨68972783602801478400000, 26223, [11, 7, 5, 3, 3, 3, 3]⟩
theorem row99_valid : row99.Valid := by
  change Admissible [11, 7, 5, 3, 3, 3, 3] ∧ value [11, 7, 5, 3, 3, 3, 3] = 68972783602801478400000 ∧ score [11, 7, 5, 3, 3, 3, 3] = 26223
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 7, 5, 3, 3, 3, 3] = 68972783602801478400000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row100 : Row := ⟨96561897043922069760000, 27276, [11, 7, 4, 4, 3, 3, 3]⟩
theorem row100_valid : row100.Valid := by
  change Admissible [11, 7, 4, 4, 3, 3, 3] ∧ value [11, 7, 4, 4, 3, 3, 3] = 96561897043922069760000 ∧ score [11, 7, 4, 4, 3, 3, 3] = 27276
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 7, 4, 4, 3, 3, 3] = 96561897043922069760000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row101 : Row := ⟨120702371304902587200000, 28020, [9, 7, 5, 4, 3, 3, 3]⟩
theorem row101_valid : row101.Valid := by
  change Admissible [9, 7, 5, 4, 3, 3, 3] ∧ value [9, 7, 5, 4, 3, 3, 3] = 120702371304902587200000 ∧ score [9, 7, 5, 4, 3, 3, 3] = 28020
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [9, 7, 5, 4, 3, 3, 3] = 120702371304902587200000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row102 : Row := ⟨137945567205602956800000, 28488, [12, 7, 5, 3, 3, 3, 3]⟩
theorem row102_valid : row102.Valid := by
  change Admissible [12, 7, 5, 3, 3, 3, 3] ∧ value [12, 7, 5, 3, 3, 3, 3] = 137945567205602956800000 ∧ score [12, 7, 5, 3, 3, 3, 3] = 28488
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 7, 5, 3, 3, 3, 3] = 137945567205602956800000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row103 : Row := ⟨160936495073203449600000, 29172, [11, 6, 5, 4, 3, 3, 3]⟩
theorem row103_valid : row103.Valid := by
  change Admissible [11, 6, 5, 4, 3, 3, 3] ∧ value [11, 6, 5, 4, 3, 3, 3] = 160936495073203449600000 ∧ score [11, 6, 5, 4, 3, 3, 3] = 29172
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 6, 5, 4, 3, 3, 3] = 160936495073203449600000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row104 : Row := ⟨206918350808404435200000, 29760, [11, 8, 5, 3, 3, 3, 3]⟩
theorem row104_valid : row104.Valid := by
  change Admissible [11, 8, 5, 3, 3, 3, 3] ∧ value [11, 8, 5, 3, 3, 3, 3] = 206918350808404435200000 ∧ score [11, 8, 5, 3, 3, 3, 3] = 29760
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 8, 5, 3, 3, 3, 3] = 206918350808404435200000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row105 : Row := ⟨241404742609805174400000, 30948, [10, 7, 5, 4, 3, 3, 3]⟩
theorem row105_valid : row105.Valid := by
  change Admissible [10, 7, 5, 4, 3, 3, 3] ∧ value [10, 7, 5, 4, 3, 3, 3] = 241404742609805174400000 ∧ score [10, 7, 5, 4, 3, 3, 3] = 30948
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [10, 7, 5, 4, 3, 3, 3] = 241404742609805174400000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row106 : Row := ⟨321872990146406899200000, 31656, [12, 6, 5, 4, 3, 3, 3]⟩
theorem row106_valid : row106.Valid := by
  change Admissible [12, 6, 5, 4, 3, 3, 3] ∧ value [12, 6, 5, 4, 3, 3, 3] = 321872990146406899200000 ∧ score [12, 6, 5, 4, 3, 3, 3] = 31656
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 6, 5, 4, 3, 3, 3] = 321872990146406899200000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row107 : Row := ⟨386247588175688279040000, 32184, [13, 7, 4, 4, 3, 3, 3]⟩
theorem row107_valid : row107.Valid := by
  change Admissible [13, 7, 4, 4, 3, 3, 3] ∧ value [13, 7, 4, 4, 3, 3, 3] = 386247588175688279040000 ∧ score [13, 7, 4, 4, 3, 3, 3] = 32184
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 7, 4, 4, 3, 3, 3] = 386247588175688279040000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row108 : Row := ⟨482809485219610348800000, 34152, [11, 7, 5, 4, 3, 3, 3]⟩
theorem row108_valid : row108.Valid := by
  change Admissible [11, 7, 5, 4, 3, 3, 3] ∧ value [11, 7, 5, 4, 3, 3, 3] = 482809485219610348800000 ∧ score [11, 7, 5, 4, 3, 3, 3] = 34152
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 7, 5, 4, 3, 3, 3] = 482809485219610348800000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row109 : Row := ⟨724214227829415523200000, 35072, [10, 8, 5, 4, 3, 3, 3]⟩
theorem row109_valid : row109.Valid := by
  change Admissible [10, 8, 5, 4, 3, 3, 3] ∧ value [10, 8, 5, 4, 3, 3, 3] = 724214227829415523200000 ∧ score [10, 8, 5, 4, 3, 3, 3] = 35072
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [10, 8, 5, 4, 3, 3, 3] = 724214227829415523200000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row110 : Row := ⟨965618970439220697600000, 37080, [12, 7, 5, 4, 3, 3, 3]⟩
theorem row110_valid : row110.Valid := by
  change Admissible [12, 7, 5, 4, 3, 3, 3] ∧ value [12, 7, 5, 4, 3, 3, 3] = 965618970439220697600000 ∧ score [12, 7, 5, 4, 3, 3, 3] = 37080
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 7, 5, 4, 3, 3, 3] = 965618970439220697600000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row111 : Row := ⟨1448428455658831046400000, 38720, [11, 8, 5, 4, 3, 3, 3]⟩
theorem row111_valid : row111.Valid := by
  change Admissible [11, 8, 5, 4, 3, 3, 3] ∧ value [11, 8, 5, 4, 3, 3, 3] = 1448428455658831046400000 ∧ score [11, 8, 5, 4, 3, 3, 3] = 38720
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 8, 5, 4, 3, 3, 3] = 1448428455658831046400000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row112 : Row := ⟨1931237940878441395200000, 40284, [13, 7, 5, 4, 3, 3, 3]⟩
theorem row112_valid : row112.Valid := by
  change Admissible [13, 7, 5, 4, 3, 3, 3] ∧ value [13, 7, 5, 4, 3, 3, 3] = 1931237940878441395200000 ∧ score [13, 7, 5, 4, 3, 3, 3] = 40284
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 7, 5, 4, 3, 3, 3] = 1931237940878441395200000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row113 : Row := ⟨2896856911317662092800000, 42024, [12, 8, 5, 4, 3, 3, 3]⟩
theorem row113_valid : row113.Valid := by
  change Admissible [12, 8, 5, 4, 3, 3, 3] ∧ value [12, 8, 5, 4, 3, 3, 3] = 2896856911317662092800000 ∧ score [12, 8, 5, 4, 3, 3, 3] = 42024
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 8, 5, 4, 3, 3, 3] = 2896856911317662092800000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row114 : Row := ⟨3379666396537272441600000, 42627, [11, 7, 5, 5, 3, 3, 3]⟩
theorem row114_valid : row114.Valid := by
  change Admissible [11, 7, 5, 5, 3, 3, 3] ∧ value [11, 7, 5, 5, 3, 3, 3] = 3379666396537272441600000 ∧ score [11, 7, 5, 5, 3, 3, 3] = 42627
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 7, 5, 5, 3, 3, 3] = 3379666396537272441600000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row115 : Row := ⟨5310904337415713836800000, 44328, [11, 7, 5, 4, 4, 3, 3]⟩
theorem row115_valid : row115.Valid := by
  change Admissible [11, 7, 5, 4, 4, 3, 3] ∧ value [11, 7, 5, 4, 4, 3, 3] = 5310904337415713836800000 ∧ score [11, 7, 5, 4, 4, 3, 3] = 44328
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 7, 5, 4, 4, 3, 3] = 5310904337415713836800000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row116 : Row := ⟨6759332793074544883200000, 46308, [12, 7, 5, 5, 3, 3, 3]⟩
theorem row116_valid : row116.Valid := by
  change Admissible [12, 7, 5, 5, 3, 3, 3] ∧ value [12, 7, 5, 5, 3, 3, 3] = 6759332793074544883200000 ∧ score [12, 7, 5, 5, 3, 3, 3] = 46308
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 7, 5, 5, 3, 3, 3] = 6759332793074544883200000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row117 : Row := ⟨10621808674831427673600000, 48096, [12, 7, 5, 4, 4, 3, 3]⟩
theorem row117_valid : row117.Valid := by
  change Admissible [12, 7, 5, 4, 4, 3, 3] ∧ value [12, 7, 5, 4, 4, 3, 3] = 10621808674831427673600000 ∧ score [12, 7, 5, 4, 4, 3, 3] = 48096
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 7, 5, 4, 4, 3, 3] = 10621808674831427673600000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row118 : Row := ⟨31865426024494283020800000, 54444, [12, 8, 5, 4, 4, 3, 3]⟩
theorem row118_valid : row118.Valid := by
  change Admissible [12, 8, 5, 4, 4, 3, 3] ∧ value [12, 8, 5, 4, 4, 3, 3] = 31865426024494283020800000 ∧ score [12, 8, 5, 4, 4, 3, 3] = 54444
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 8, 5, 4, 4, 3, 3] = 31865426024494283020800000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row119 : Row := ⟨33796663965372724416000000, 54900, [12, 7, 6, 5, 3, 3, 3]⟩
theorem row119_valid : row119.Valid := by
  change Admissible [12, 7, 6, 5, 3, 3, 3] ∧ value [12, 7, 6, 5, 3, 3, 3] = 33796663965372724416000000 ∧ score [12, 7, 6, 5, 3, 3, 3] = 54900
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 7, 6, 5, 3, 3, 3] = 33796663965372724416000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row120 : Row := ⟨43452853669764931392000000, 56208, [12, 9, 6, 4, 3, 3, 3]⟩
theorem row120_valid : row120.Valid := by
  change Admissible [12, 9, 6, 4, 3, 3, 3] ∧ value [12, 9, 6, 4, 3, 3, 3] = 43452853669764931392000000 ∧ score [12, 9, 6, 4, 3, 3, 3] = 56208
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 9, 6, 4, 3, 3, 3] = 43452853669764931392000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row121 : Row := ⟨174294224164279335916800000, 74004, [11, 7, 5, 4, 3, 3, 3, 2]⟩
theorem row121_valid : row121.Valid := by
  change Admissible [11, 7, 5, 4, 3, 3, 3, 2] ∧ value [11, 7, 5, 4, 3, 3, 3, 2] = 174294224164279335916800000 ∧ score [11, 7, 5, 4, 3, 3, 3, 2] = 74004
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 7, 5, 4, 3, 3, 3, 2] = 174294224164279335916800000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row122 : Row := ⟨348588448328558671833600000, 80424, [12, 7, 5, 4, 3, 3, 3, 2]⟩
theorem row122_valid : row122.Valid := by
  change Admissible [12, 7, 5, 4, 3, 3, 3, 2] ∧ value [12, 7, 5, 4, 3, 3, 3, 2] = 348588448328558671833600000 ∧ score [12, 7, 5, 4, 3, 3, 3, 2] = 80424
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 7, 5, 4, 3, 3, 3, 2] = 348588448328558671833600000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row123 : Row := ⟨946168645463230680691200000, 90960, [12, 7, 5, 3, 3, 3, 3, 3]⟩
theorem row123_valid : row123.Valid := by
  change Admissible [12, 7, 5, 3, 3, 3, 3, 3] ∧ value [12, 7, 5, 3, 3, 3, 3, 3] = 946168645463230680691200000 ∧ score [12, 7, 5, 3, 3, 3, 3, 3] = 90960
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 7, 5, 3, 3, 3, 3, 3] = 946168645463230680691200000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row124 : Row := ⟨1045765344985676015500800000, 91344, [12, 8, 5, 4, 3, 3, 3, 2]⟩
theorem row124_valid : row124.Valid := by
  change Admissible [12, 8, 5, 4, 3, 3, 3, 2] ∧ value [12, 8, 5, 4, 3, 3, 3, 2] = 1045765344985676015500800000 ∧ score [12, 8, 5, 4, 3, 3, 3, 2] = 91344
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 8, 5, 4, 3, 3, 3, 2] = 1045765344985676015500800000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row125 : Row := ⟨1324636103648522952967680000, 95400, [12, 7, 4, 4, 3, 3, 3, 3]⟩
theorem row125_valid : row125.Valid := by
  change Admissible [12, 7, 4, 4, 3, 3, 3, 3] ∧ value [12, 7, 4, 4, 3, 3, 3, 3] = 1324636103648522952967680000 ∧ score [12, 7, 4, 4, 3, 3, 3, 3] = 95400
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 7, 4, 4, 3, 3, 3, 3] = 1324636103648522952967680000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row126 : Row := ⟨2207726839414204921612800000, 102120, [12, 6, 5, 4, 3, 3, 3, 3]⟩
theorem row126_valid : row126.Valid := by
  change Admissible [12, 6, 5, 4, 3, 3, 3, 3] ∧ value [12, 6, 5, 4, 3, 3, 3, 3] = 2207726839414204921612800000 ∧ score [12, 6, 5, 4, 3, 3, 3, 3] = 102120
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 6, 5, 4, 3, 3, 3, 3] = 2207726839414204921612800000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row127 : Row := ⟨2838505936389692042073600000, 103472, [12, 8, 5, 3, 3, 3, 3, 3]⟩
theorem row127_valid : row127.Valid := by
  change Admissible [12, 8, 5, 3, 3, 3, 3, 3] ∧ value [12, 8, 5, 3, 3, 3, 3, 3] = 2838505936389692042073600000 ∧ score [12, 8, 5, 3, 3, 3, 3, 3] = 103472
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 8, 5, 3, 3, 3, 3, 3] = 2838505936389692042073600000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row128 : Row := ⟨3311590259121307382419200000, 109824, [11, 7, 5, 4, 3, 3, 3, 3]⟩
theorem row128_valid : row128.Valid := by
  change Admissible [11, 7, 5, 4, 3, 3, 3, 3] ∧ value [11, 7, 5, 4, 3, 3, 3, 3] = 3311590259121307382419200000 ∧ score [11, 7, 5, 4, 3, 3, 3, 3] = 109824
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 7, 5, 4, 3, 3, 3, 3] = 3311590259121307382419200000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row129 : Row := ⟨6623180518242614764838400000, 119448, [12, 7, 5, 4, 3, 3, 3, 3]⟩
theorem row129_valid : row129.Valid := by
  change Admissible [12, 7, 5, 4, 3, 3, 3, 3] ∧ value [12, 7, 5, 4, 3, 3, 3, 3] = 6623180518242614764838400000 ∧ score [12, 7, 5, 4, 3, 3, 3, 3] = 119448
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 7, 5, 4, 3, 3, 3, 3] = 6623180518242614764838400000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row130 : Row := ⟨9934770777363922147257600000, 124880, [11, 8, 5, 4, 3, 3, 3, 3]⟩
theorem row130_valid : row130.Valid := by
  change Admissible [11, 8, 5, 4, 3, 3, 3, 3] ∧ value [11, 8, 5, 4, 3, 3, 3, 3] = 9934770777363922147257600000 ∧ score [11, 8, 5, 4, 3, 3, 3, 3] = 124880
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 8, 5, 4, 3, 3, 3, 3] = 9934770777363922147257600000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row131 : Row := ⟨13246361036485229529676800000, 129636, [13, 7, 5, 4, 3, 3, 3, 3]⟩
theorem row131_valid : row131.Valid := by
  change Admissible [13, 7, 5, 4, 3, 3, 3, 3] ∧ value [13, 7, 5, 4, 3, 3, 3, 3] = 13246361036485229529676800000 ∧ score [13, 7, 5, 4, 3, 3, 3, 3] = 129636
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 7, 5, 4, 3, 3, 3, 3] = 13246361036485229529676800000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row132 : Row := ⟨19869541554727844294515200000, 135792, [12, 8, 5, 4, 3, 3, 3, 3]⟩
theorem row132_valid : row132.Valid := by
  change Admissible [12, 8, 5, 4, 3, 3, 3, 3] ∧ value [12, 8, 5, 4, 3, 3, 3, 3] = 19869541554727844294515200000 ∧ score [12, 8, 5, 4, 3, 3, 3, 3] = 135792
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 8, 5, 4, 3, 3, 3, 3] = 19869541554727844294515200000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row133 : Row := ⟨33115902591213073824192000000, 142188, [12, 7, 6, 4, 3, 3, 3, 3]⟩
theorem row133_valid : row133.Valid := by
  change Admissible [12, 7, 6, 4, 3, 3, 3, 3] ∧ value [12, 7, 6, 4, 3, 3, 3, 3] = 33115902591213073824192000000 ∧ score [12, 7, 6, 4, 3, 3, 3, 3] = 142188
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 7, 6, 4, 3, 3, 3, 3] = 33115902591213073824192000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row134 : Row := ⟨39739083109455688589030400000, 147408, [13, 8, 5, 4, 3, 3, 3, 3]⟩
theorem row134_valid : row134.Valid := by
  change Admissible [13, 8, 5, 4, 3, 3, 3, 3] ∧ value [13, 8, 5, 4, 3, 3, 3, 3] = 39739083109455688589030400000 ∧ score [13, 8, 5, 4, 3, 3, 3, 3] = 147408
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 8, 5, 4, 3, 3, 3, 3] = 39739083109455688589030400000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row135 : Row := ⟨46362263627698303353868800000, 149244, [12, 7, 5, 5, 3, 3, 3, 3]⟩
theorem row135_valid : row135.Valid := by
  change Admissible [12, 7, 5, 5, 3, 3, 3, 3] ∧ value [12, 7, 5, 5, 3, 3, 3, 3] = 46362263627698303353868800000 ∧ score [12, 7, 5, 5, 3, 3, 3, 3] = 149244
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 7, 5, 5, 3, 3, 3, 3] = 46362263627698303353868800000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row136 : Row := ⟨59608624664183532883545600000, 153120, [12, 9, 5, 4, 3, 3, 3, 3]⟩
theorem row136_valid : row136.Valid := by
  change Admissible [12, 9, 5, 4, 3, 3, 3, 3] ∧ value [12, 9, 5, 4, 3, 3, 3, 3] = 59608624664183532883545600000 ∧ score [12, 9, 5, 4, 3, 3, 3, 3] = 153120
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 9, 5, 4, 3, 3, 3, 3] = 59608624664183532883545600000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row137 : Row := ⟨72854985700668762413222400000, 156528, [12, 7, 5, 4, 4, 3, 3, 3]⟩
theorem row137_valid : row137.Valid := by
  change Admissible [12, 7, 5, 4, 4, 3, 3, 3] ∧ value [12, 7, 5, 4, 4, 3, 3, 3] = 72854985700668762413222400000 ∧ score [12, 7, 5, 4, 4, 3, 3, 3] = 156528
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 7, 5, 4, 4, 3, 3, 3] = 72854985700668762413222400000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row138 : Row := ⟨99347707773639221472576000000, 161568, [12, 8, 6, 4, 3, 3, 3, 3]⟩
theorem row138_valid : row138.Valid := by
  change Admissible [12, 8, 6, 4, 3, 3, 3, 3] ∧ value [12, 8, 6, 4, 3, 3, 3, 3] = 99347707773639221472576000000 ∧ score [12, 8, 6, 4, 3, 3, 3, 3] = 161568
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 8, 6, 4, 3, 3, 3, 3] = 99347707773639221472576000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row139 : Row := ⟨109282478551003143619833600000, 163600, [11, 8, 5, 4, 4, 3, 3, 3]⟩
theorem row139_valid : row139.Valid := by
  change Admissible [11, 8, 5, 4, 4, 3, 3, 3] ∧ value [11, 8, 5, 4, 4, 3, 3, 3] = 109282478551003143619833600000 ∧ score [11, 8, 5, 4, 4, 3, 3, 3] = 163600
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 8, 5, 4, 4, 3, 3, 3] = 109282478551003143619833600000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row140 : Row := ⟨139086790883094910061606400000, 169744, [12, 8, 5, 5, 3, 3, 3, 3]⟩
theorem row140_valid : row140.Valid := by
  change Admissible [12, 8, 5, 5, 3, 3, 3, 3] ∧ value [12, 8, 5, 5, 3, 3, 3, 3] = 139086790883094910061606400000 ∧ score [12, 8, 5, 5, 3, 3, 3, 3] = 169744
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 8, 5, 5, 3, 3, 3, 3] = 139086790883094910061606400000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row141 : Row := ⟨218564957102006287239667200000, 177816, [12, 8, 5, 4, 4, 3, 3, 3]⟩
theorem row141_valid : row141.Valid := by
  change Admissible [12, 8, 5, 4, 4, 3, 3, 3] ∧ value [12, 8, 5, 4, 4, 3, 3, 3] = 218564957102006287239667200000 ∧ score [12, 8, 5, 4, 4, 3, 3, 3] = 177816
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 8, 5, 4, 4, 3, 3, 3] = 218564957102006287239667200000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row142 : Row := ⟨437129914204012574479334400000, 193080, [13, 8, 5, 4, 4, 3, 3, 3]⟩
theorem row142_valid : row142.Valid := by
  change Admissible [13, 8, 5, 4, 4, 3, 3, 3] ∧ value [13, 8, 5, 4, 4, 3, 3, 3] = 437129914204012574479334400000 ∧ score [13, 8, 5, 4, 4, 3, 3, 3] = 193080
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 8, 5, 4, 4, 3, 3, 3] = 437129914204012574479334400000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row143 : Row := ⟨655694871306018861719001600000, 200568, [12, 9, 5, 4, 4, 3, 3, 3]⟩
theorem row143_valid : row143.Valid := by
  change Admissible [12, 9, 5, 4, 4, 3, 3, 3] ∧ value [12, 9, 5, 4, 4, 3, 3, 3] = 655694871306018861719001600000 ∧ score [12, 9, 5, 4, 4, 3, 3, 3] = 200568
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 9, 5, 4, 4, 3, 3, 3] = 655694871306018861719001600000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

end A379773.FiniteBank
