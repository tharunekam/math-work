import BankCache

namespace A379773.FiniteBank

def row144 : Row := ⟨1092824785510031436198336000000, 211320, [12, 8, 6, 4, 4, 3, 3, 3]⟩
theorem row144_valid : row144.Valid := by
  change Admissible [12, 8, 6, 4, 4, 3, 3, 3] ∧ value [12, 8, 6, 4, 4, 3, 3, 3] = 1092824785510031436198336000000 ∧ score [12, 8, 6, 4, 4, 3, 3, 3] = 211320
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 8, 6, 4, 4, 3, 3, 3] = 1092824785510031436198336000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row145 : Row := ⟨1529954699714044010677670400000, 222264, [12, 8, 5, 5, 4, 3, 3, 3]⟩
theorem row145_valid : row145.Valid := by
  change Admissible [12, 8, 5, 5, 4, 3, 3, 3] ∧ value [12, 8, 5, 5, 4, 3, 3, 3] = 1529954699714044010677670400000 ∧ score [12, 8, 5, 5, 4, 3, 3, 3] = 222264
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 8, 5, 5, 4, 3, 3, 3] = 1529954699714044010677670400000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row146 : Row := ⟨2841344442326081734115673600000, 232260, [12, 8, 5, 4, 4, 4, 3, 3]⟩
theorem row146_valid : row146.Valid := by
  change Admissible [12, 8, 5, 4, 4, 4, 3, 3] ∧ value [12, 8, 5, 4, 4, 4, 3, 3] = 2841344442326081734115673600000 ∧ score [12, 8, 5, 4, 4, 4, 3, 3] = 232260
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 8, 5, 4, 4, 4, 3, 3] = 2841344442326081734115673600000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row147 : Row := ⟨3059909399428088021355340800000, 241176, [13, 8, 5, 5, 4, 3, 3, 3]⟩
theorem row147_valid : row147.Valid := by
  change Admissible [13, 8, 5, 5, 4, 3, 3, 3] ∧ value [13, 8, 5, 5, 4, 3, 3, 3] = 3059909399428088021355340800000 ∧ score [13, 8, 5, 5, 4, 3, 3, 3] = 241176
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 8, 5, 5, 4, 3, 3, 3] = 3059909399428088021355340800000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row148 : Row := ⟨3503662494150343210599513600000, 251496, [12, 7, 5, 4, 3, 3, 3, 3, 2]⟩
theorem row148_valid : row148.Valid := by
  change Admissible [12, 7, 5, 4, 3, 3, 3, 3, 2] ∧ value [12, 7, 5, 4, 3, 3, 3, 3, 2] = 3503662494150343210599513600000 ∧ score [12, 7, 5, 4, 3, 3, 3, 3, 2] = 251496
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 7, 5, 4, 3, 3, 3, 3, 2] = 3503662494150343210599513600000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row149 : Row := ⟨10510987482451029631798540800000, 286272, [12, 8, 5, 4, 3, 3, 3, 3, 2]⟩
theorem row149_valid : row149.Valid := by
  change Admissible [12, 8, 5, 4, 3, 3, 3, 3, 2] ∧ value [12, 8, 5, 4, 3, 3, 3, 3, 2] = 10510987482451029631798540800000 ∧ score [12, 8, 5, 4, 3, 3, 3, 3, 2] = 286272
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 8, 5, 4, 3, 3, 3, 3, 2] = 10510987482451029631798540800000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row150 : Row := ⟨15299546997140440106776704000000, 286848, [13, 8, 6, 5, 4, 3, 3, 3]⟩
theorem row150_valid : row150.Valid := by
  change Admissible [13, 8, 6, 5, 4, 3, 3, 3] ∧ value [13, 8, 6, 5, 4, 3, 3, 3] = 15299546997140440106776704000000 ∧ score [13, 8, 6, 5, 4, 3, 3, 3] = 286848
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 8, 6, 5, 4, 3, 3, 3] = 15299546997140440106776704000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row151 : Row := ⟨115620862306961325949783948800000, 377616, [12, 8, 5, 4, 4, 3, 3, 3, 2]⟩
theorem row151_valid : row151.Valid := by
  change Admissible [12, 8, 5, 4, 4, 3, 3, 3, 2] ∧ value [12, 8, 5, 4, 4, 3, 3, 3, 2] = 115620862306961325949783948800000 ∧ score [12, 8, 5, 4, 4, 3, 3, 3, 2] = 377616
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 8, 5, 4, 4, 3, 3, 3, 2] = 115620862306961325949783948800000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row152 : Row := ⟨231241724613922651899567897600000, 410160, [13, 8, 5, 4, 4, 3, 3, 3, 2]⟩
theorem row152_valid : row152.Valid := by
  change Admissible [13, 8, 5, 4, 4, 3, 3, 3, 2] ∧ value [13, 8, 5, 4, 4, 3, 3, 3, 2] = 231241724613922651899567897600000 ∧ score [13, 8, 5, 4, 4, 3, 3, 3, 2] = 410160
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 8, 5, 4, 4, 3, 3, 3, 2] = 231241724613922651899567897600000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row153 : Row := ⟨241752712096373681531366438400000, 427008, [12, 8, 5, 4, 3, 3, 3, 3, 3]⟩
theorem row153_valid : row153.Valid := by
  change Admissible [12, 8, 5, 4, 3, 3, 3, 3, 3] ∧ value [12, 8, 5, 4, 3, 3, 3, 3, 3] = 241752712096373681531366438400000 ∧ score [12, 8, 5, 4, 3, 3, 3, 3, 3] = 427008
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 8, 5, 4, 3, 3, 3, 3, 3] = 241752712096373681531366438400000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row154 : Row := ⟨483505424192747363062732876800000, 463200, [13, 8, 5, 4, 3, 3, 3, 3, 3]⟩
theorem row154_valid : row154.Valid := by
  change Admissible [13, 8, 5, 4, 3, 3, 3, 3, 3] ∧ value [13, 8, 5, 4, 3, 3, 3, 3, 3] = 483505424192747363062732876800000 ∧ score [13, 8, 5, 4, 3, 3, 3, 3, 3] = 463200
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 8, 5, 4, 3, 3, 3, 3, 3] = 483505424192747363062732876800000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row155 : Row := ⟨886426611020036832281676940800000, 494352, [12, 7, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row155_valid : row155.Valid := by
  change Admissible [12, 7, 5, 4, 4, 3, 3, 3, 3] ∧ value [12, 7, 5, 4, 4, 3, 3, 3, 3] = 886426611020036832281676940800000 ∧ score [12, 7, 5, 4, 4, 3, 3, 3, 3] = 494352
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 7, 5, 4, 4, 3, 3, 3, 3] = 886426611020036832281676940800000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row156 : Row := ⟨1329639916530055248422515411200000, 517120, [11, 8, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row156_valid : row156.Valid := by
  change Admissible [11, 8, 5, 4, 4, 3, 3, 3, 3] ∧ value [11, 8, 5, 4, 4, 3, 3, 3, 3] = 1329639916530055248422515411200000 ∧ score [11, 8, 5, 4, 4, 3, 3, 3, 3] = 517120
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [11, 8, 5, 4, 4, 3, 3, 3, 3] = 1329639916530055248422515411200000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row157 : Row := ⟨1772853222040073664563353881600000, 536256, [13, 7, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row157_valid : row157.Valid := by
  change Admissible [13, 7, 5, 4, 4, 3, 3, 3, 3] ∧ value [13, 7, 5, 4, 4, 3, 3, 3, 3] = 1772853222040073664563353881600000 ∧ score [13, 7, 5, 4, 4, 3, 3, 3, 3] = 536256
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 7, 5, 4, 4, 3, 3, 3, 3] = 1772853222040073664563353881600000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row158 : Row := ⟨2659279833060110496845030822400000, 562800, [12, 8, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row158_valid : row158.Valid := by
  change Admissible [12, 8, 5, 4, 4, 3, 3, 3, 3] ∧ value [12, 8, 5, 4, 4, 3, 3, 3, 3] = 2659279833060110496845030822400000 ∧ score [12, 8, 5, 4, 4, 3, 3, 3, 3] = 562800
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 8, 5, 4, 4, 3, 3, 3, 3] = 2659279833060110496845030822400000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row159 : Row := ⟨3384537969349231541439130137600000, 578808, [13, 8, 5, 5, 3, 3, 3, 3, 3]⟩
theorem row159_valid : row159.Valid := by
  change Admissible [13, 8, 5, 5, 3, 3, 3, 3, 3] ∧ value [13, 8, 5, 5, 3, 3, 3, 3, 3] = 3384537969349231541439130137600000 ∧ score [13, 8, 5, 5, 3, 3, 3, 3, 3] = 578808
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 8, 5, 5, 3, 3, 3, 3, 3] = 3384537969349231541439130137600000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row160 : Row := ⟨5318559666120220993690061644800000, 610608, [13, 8, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row160_valid : row160.Valid := by
  change Admissible [13, 8, 5, 4, 4, 3, 3, 3, 3] ∧ value [13, 8, 5, 4, 4, 3, 3, 3, 3] = 5318559666120220993690061644800000 ∧ score [13, 8, 5, 4, 4, 3, 3, 3, 3] = 610608
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 8, 5, 4, 4, 3, 3, 3, 3] = 5318559666120220993690061644800000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row161 : Row := ⟨7977839499180331490535092467200000, 634224, [12, 9, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row161_valid : row161.Valid := by
  change Admissible [12, 9, 5, 4, 4, 3, 3, 3, 3] ∧ value [12, 9, 5, 4, 4, 3, 3, 3, 3] = 7977839499180331490535092467200000 ∧ score [12, 9, 5, 4, 4, 3, 3, 3, 3] = 634224
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 9, 5, 4, 4, 3, 3, 3, 3] = 7977839499180331490535092467200000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row162 : Row := ⟨10637119332240441987380123289600000, 656288, [14, 8, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row162_valid : row162.Valid := by
  change Admissible [14, 8, 5, 4, 4, 3, 3, 3, 3] ∧ value [14, 8, 5, 4, 4, 3, 3, 3, 3] = 10637119332240441987380123289600000 ∧ score [14, 8, 5, 4, 4, 3, 3, 3, 3] = 656288
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [14, 8, 5, 4, 4, 3, 3, 3, 3] = 10637119332240441987380123289600000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row163 : Row := ⟨12409972554280515651943477171200000, 669852, [13, 7, 5, 5, 4, 3, 3, 3, 3]⟩
theorem row163_valid : row163.Valid := by
  change Admissible [13, 7, 5, 5, 4, 3, 3, 3, 3] ∧ value [13, 7, 5, 5, 4, 3, 3, 3, 3] = 12409972554280515651943477171200000 ∧ score [13, 7, 5, 5, 4, 3, 3, 3, 3] = 669852
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 7, 5, 5, 4, 3, 3, 3, 3] = 12409972554280515651943477171200000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row164 : Row := ⟨13296399165300552484225154112000000, 671184, [12, 8, 6, 4, 4, 3, 3, 3, 3]⟩
theorem row164_valid : row164.Valid := by
  change Admissible [12, 8, 6, 4, 4, 3, 3, 3, 3] ∧ value [12, 8, 6, 4, 4, 3, 3, 3, 3] = 13296399165300552484225154112000000 ∧ score [12, 8, 6, 4, 4, 3, 3, 3, 3] = 671184
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 8, 6, 4, 4, 3, 3, 3, 3] = 13296399165300552484225154112000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row165 : Row := ⟨15955678998360662981070184934400000, 687936, [13, 9, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row165_valid : row165.Valid := by
  change Admissible [13, 9, 5, 4, 4, 3, 3, 3, 3] ∧ value [13, 9, 5, 4, 4, 3, 3, 3, 3] = 15955678998360662981070184934400000 ∧ score [13, 9, 5, 4, 4, 3, 3, 3, 3] = 687936
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 9, 5, 4, 4, 3, 3, 3, 3] = 15955678998360662981070184934400000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row166 : Row := ⟨18614958831420773477915215756800000, 703536, [12, 8, 5, 5, 4, 3, 3, 3, 3]⟩
theorem row166_valid : row166.Valid := by
  change Admissible [12, 8, 5, 5, 4, 3, 3, 3, 3] ∧ value [12, 8, 5, 5, 4, 3, 3, 3, 3] = 18614958831420773477915215756800000 ∧ score [12, 8, 5, 5, 4, 3, 3, 3, 3] = 703536
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 8, 5, 5, 4, 3, 3, 3, 3] = 18614958831420773477915215756800000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row167 : Row := ⟨26592798330601104968450308224000000, 728352, [13, 8, 6, 4, 4, 3, 3, 3, 3]⟩
theorem row167_valid : row167.Valid := by
  change Admissible [13, 8, 6, 4, 4, 3, 3, 3, 3] ∧ value [13, 8, 6, 4, 4, 3, 3, 3, 3] = 26592798330601104968450308224000000 ∧ score [13, 8, 6, 4, 4, 3, 3, 3, 3] = 728352
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 8, 6, 4, 4, 3, 3, 3, 3] = 26592798330601104968450308224000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row168 : Row := ⟨34570637829781436458985400691200000, 740616, [12, 8, 5, 4, 4, 4, 3, 3, 3]⟩
theorem row168_valid : row168.Valid := by
  change Admissible [12, 8, 5, 4, 4, 4, 3, 3, 3] ∧ value [12, 8, 5, 4, 4, 4, 3, 3, 3] = 34570637829781436458985400691200000 ∧ score [12, 8, 5, 4, 4, 4, 3, 3, 3] = 740616
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 8, 5, 4, 4, 4, 3, 3, 3] = 34570637829781436458985400691200000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row169 : Row := ⟨37229917662841546955830431513600000, 762960, [13, 8, 5, 5, 4, 3, 3, 3, 3]⟩
theorem row169_valid : row169.Valid := by
  change Admissible [13, 8, 5, 5, 4, 3, 3, 3, 3] ∧ value [13, 8, 5, 5, 4, 3, 3, 3, 3] = 37229917662841546955830431513600000 ∧ score [13, 8, 5, 5, 4, 3, 3, 3, 3] = 762960
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 8, 5, 5, 4, 3, 3, 3, 3] = 37229917662841546955830431513600000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row170 : Row := ⟨62049862771402578259717385856000000, 799488, [13, 7, 6, 5, 4, 3, 3, 3, 3]⟩
theorem row170_valid : row170.Valid := by
  change Admissible [13, 7, 6, 5, 4, 3, 3, 3, 3] ∧ value [13, 7, 6, 5, 4, 3, 3, 3, 3] = 62049862771402578259717385856000000 ∧ score [13, 7, 6, 5, 4, 3, 3, 3, 3] = 799488
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 7, 6, 5, 4, 3, 3, 3, 3] = 62049862771402578259717385856000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row171 : Row := ⟨69141275659562872917970801382400000, 803688, [13, 8, 5, 4, 4, 4, 3, 3, 3]⟩
theorem row171_valid : row171.Valid := by
  change Admissible [13, 8, 5, 4, 4, 4, 3, 3, 3] ∧ value [13, 8, 5, 4, 4, 4, 3, 3, 3] = 69141275659562872917970801382400000 ∧ score [13, 8, 5, 4, 4, 4, 3, 3, 3] = 803688
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 8, 5, 4, 4, 4, 3, 3, 3] = 69141275659562872917970801382400000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row172 : Row := ⟨74459835325683093911660863027200000, 820256, [14, 8, 5, 5, 4, 3, 3, 3, 3]⟩
theorem row172_valid : row172.Valid := by
  change Admissible [14, 8, 5, 5, 4, 3, 3, 3, 3] ∧ value [14, 8, 5, 5, 4, 3, 3, 3, 3] = 74459835325683093911660863027200000 ∧ score [14, 8, 5, 5, 4, 3, 3, 3, 3] = 820256
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [14, 8, 5, 5, 4, 3, 3, 3, 3] = 74459835325683093911660863027200000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row173 : Row := ⟨93074794157103867389576078784000000, 839328, [12, 8, 6, 5, 4, 3, 3, 3, 3]⟩
theorem row173_valid : row173.Valid := by
  change Admissible [12, 8, 6, 5, 4, 3, 3, 3, 3] ∧ value [12, 8, 6, 5, 4, 3, 3, 3, 3] = 93074794157103867389576078784000000 ∧ score [12, 8, 6, 5, 4, 3, 3, 3, 3] = 839328
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 8, 6, 5, 4, 3, 3, 3, 3] = 93074794157103867389576078784000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row174 : Row := ⟨111689752988524640867491294540800000, 859044, [13, 9, 5, 5, 4, 3, 3, 3, 3]⟩
theorem row174_valid : row174.Valid := by
  change Admissible [13, 9, 5, 5, 4, 3, 3, 3, 3] ∧ value [13, 9, 5, 5, 4, 3, 3, 3, 3] = 111689752988524640867491294540800000 ∧ score [13, 9, 5, 5, 4, 3, 3, 3, 3] = 859044
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 9, 5, 5, 4, 3, 3, 3, 3] = 111689752988524640867491294540800000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row175 : Row := ⟨186149588314207734779152157568000000, 910368, [13, 8, 6, 5, 4, 3, 3, 3, 3]⟩
theorem row175_valid : row175.Valid := by
  change Admissible [13, 8, 6, 5, 4, 3, 3, 3, 3] ∧ value [13, 8, 6, 5, 4, 3, 3, 3, 3] = 186149588314207734779152157568000000 ∧ score [13, 8, 6, 5, 4, 3, 3, 3, 3] = 910368
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 8, 6, 5, 4, 3, 3, 3, 3] = 186149588314207734779152157568000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row176 : Row := ⟨345706378297814364589854006912000000, 957888, [13, 8, 6, 4, 4, 4, 3, 3, 3]⟩
theorem row176_valid : row176.Valid := by
  change Admissible [13, 8, 6, 4, 4, 4, 3, 3, 3] ∧ value [13, 8, 6, 4, 4, 4, 3, 3, 3] = 345706378297814364589854006912000000 ∧ score [13, 8, 6, 4, 4, 4, 3, 3, 3] = 957888
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 8, 6, 4, 4, 4, 3, 3, 3] = 345706378297814364589854006912000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row177 : Row := ⟨372299176628415469558304315136000000, 978576, [14, 8, 6, 5, 4, 3, 3, 3, 3]⟩
theorem row177_valid : row177.Valid := by
  change Admissible [14, 8, 6, 5, 4, 3, 3, 3, 3] ∧ value [14, 8, 6, 5, 4, 3, 3, 3, 3] = 372299176628415469558304315136000000 ∧ score [14, 8, 6, 5, 4, 3, 3, 3, 3] = 978576
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [14, 8, 6, 5, 4, 3, 3, 3, 3] = 372299176628415469558304315136000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row178 : Row := ⟨483988929616940110425795609676800000, 1004136, [13, 8, 5, 5, 4, 4, 3, 3, 3]⟩
theorem row178_valid : row178.Valid := by
  change Admissible [13, 8, 5, 5, 4, 4, 3, 3, 3] ∧ value [13, 8, 5, 5, 4, 4, 3, 3, 3] = 483988929616940110425795609676800000 ∧ score [13, 8, 5, 5, 4, 4, 3, 3, 3] = 1004136
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 8, 5, 5, 4, 4, 3, 3, 3] = 483988929616940110425795609676800000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row179 : Row := ⟨558448764942623204337456472704000000, 1025208, [13, 9, 6, 5, 4, 3, 3, 3, 3]⟩
theorem row179_valid : row179.Valid := by
  change Admissible [13, 9, 6, 5, 4, 3, 3, 3, 3] ∧ value [13, 9, 6, 5, 4, 3, 3, 3, 3] = 558448764942623204337456472704000000 ∧ score [13, 9, 6, 5, 4, 3, 3, 3, 3] = 1025208
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 9, 6, 5, 4, 3, 3, 3, 3] = 558448764942623204337456472704000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row180 : Row := ⟨806648216028233517376326016128000000, 1051920, [13, 7, 6, 5, 4, 4, 3, 3, 3]⟩
theorem row180_valid : row180.Valid := by
  change Admissible [13, 7, 6, 5, 4, 4, 3, 3, 3] ∧ value [13, 7, 6, 5, 4, 4, 3, 3, 3] = 806648216028233517376326016128000000 ∧ score [13, 7, 6, 5, 4, 4, 3, 3, 3] = 1051920
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 7, 6, 5, 4, 4, 3, 3, 3] = 806648216028233517376326016128000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row181 : Row := ⟨930747941571038673895760787840000000, 1062720, [13, 8, 7, 5, 4, 3, 3, 3, 3]⟩
theorem row181_valid : row181.Valid := by
  change Admissible [13, 8, 7, 5, 4, 3, 3, 3, 3] ∧ value [13, 8, 7, 5, 4, 3, 3, 3, 3] = 930747941571038673895760787840000000 ∧ score [13, 8, 7, 5, 4, 3, 3, 3, 3] = 1062720
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 8, 7, 5, 4, 3, 3, 3, 3] = 930747941571038673895760787840000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row182 : Row := ⟨1209972324042350276064489024192000000, 1103616, [12, 8, 6, 5, 4, 4, 3, 3, 3]⟩
theorem row182_valid : row182.Valid := by
  change Admissible [12, 8, 6, 5, 4, 4, 3, 3, 3] ∧ value [12, 8, 6, 5, 4, 4, 3, 3, 3] = 1209972324042350276064489024192000000 ∧ score [12, 8, 6, 5, 4, 4, 3, 3, 3] = 1103616
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 8, 6, 5, 4, 4, 3, 3, 3] = 1209972324042350276064489024192000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row183 : Row := ⟨2047645471456285082570673733248000000, 1136208, [13, 8, 6, 5, 5, 3, 3, 3, 3]⟩
theorem row183_valid : row183.Valid := by
  change Admissible [13, 8, 6, 5, 5, 3, 3, 3, 3] ∧ value [13, 8, 6, 5, 5, 3, 3, 3, 3] = 2047645471456285082570673733248000000 ∧ score [13, 8, 6, 5, 5, 3, 3, 3, 3] = 1136208
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 8, 6, 5, 5, 3, 3, 3, 3] = 2047645471456285082570673733248000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row184 : Row := ⟨2236454339603552927846670921638400000, 1169760, [12, 8, 5, 4, 4, 3, 3, 3, 3, 2]⟩
theorem row184_valid : row184.Valid := by
  change Admissible [12, 8, 5, 4, 4, 3, 3, 3, 3, 2] ∧ value [12, 8, 5, 4, 4, 3, 3, 3, 3, 2] = 2236454339603552927846670921638400000 ∧ score [12, 8, 5, 4, 4, 3, 3, 3, 3, 2] = 1169760
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 8, 5, 4, 4, 3, 3, 3, 3, 2] = 2236454339603552927846670921638400000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row185 : Row := ⟨2419944648084700552128978048384000000, 1197216, [13, 8, 6, 5, 4, 4, 3, 3, 3]⟩
theorem row185_valid : row185.Valid := by
  change Admissible [13, 8, 6, 5, 4, 4, 3, 3, 3] ∧ value [13, 8, 6, 5, 4, 4, 3, 3, 3] = 2419944648084700552128978048384000000 ∧ score [13, 8, 6, 5, 4, 4, 3, 3, 3] = 1197216
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 8, 6, 5, 4, 4, 3, 3, 3] = 2419944648084700552128978048384000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row186 : Row := ⟨4472908679207105855693341843276800000, 1269408, [13, 8, 5, 4, 4, 3, 3, 3, 3, 2]⟩
theorem row186_valid : row186.Valid := by
  change Admissible [13, 8, 5, 4, 4, 3, 3, 3, 3, 2] ∧ value [13, 8, 5, 4, 4, 3, 3, 3, 3, 2] = 4472908679207105855693341843276800000 ∧ score [13, 8, 5, 4, 4, 3, 3, 3, 3, 2] = 1269408
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 8, 5, 4, 4, 3, 3, 3, 3, 2] = 4472908679207105855693341843276800000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row187 : Row := ⟨4839889296169401104257956096768000000, 1286592, [14, 8, 6, 5, 4, 4, 3, 3, 3]⟩
theorem row187_valid : row187.Valid := by
  change Admissible [14, 8, 6, 5, 4, 4, 3, 3, 3] ∧ value [14, 8, 6, 5, 4, 4, 3, 3, 3] = 4839889296169401104257956096768000000 ∧ score [14, 8, 6, 5, 4, 4, 3, 3, 3] = 1286592
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [14, 8, 6, 5, 4, 4, 3, 3, 3] = 4839889296169401104257956096768000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row188 : Row := ⟨7259833944254101656386934145152000000, 1348416, [13, 9, 6, 5, 4, 4, 3, 3, 3]⟩
theorem row188_valid : row188.Valid := by
  change Admissible [13, 9, 6, 5, 4, 4, 3, 3, 3] ∧ value [13, 9, 6, 5, 4, 4, 3, 3, 3] = 7259833944254101656386934145152000000 ∧ score [13, 9, 6, 5, 4, 4, 3, 3, 3] = 1348416
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 9, 6, 5, 4, 4, 3, 3, 3] = 7259833944254101656386934145152000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row189 : Row := ⟨12099723240423502760644890241920000000, 1397664, [13, 8, 7, 5, 4, 4, 3, 3, 3]⟩
theorem row189_valid : row189.Valid := by
  change Admissible [13, 8, 7, 5, 4, 4, 3, 3, 3] ∧ value [13, 8, 7, 5, 4, 4, 3, 3, 3] = 12099723240423502760644890241920000000 ∧ score [13, 8, 7, 5, 4, 4, 3, 3, 3] = 1397664
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 8, 7, 5, 4, 4, 3, 3, 3] = 12099723240423502760644890241920000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row190 : Row := ⟨14519667888508203312773868290304000000, 1449312, [14, 9, 6, 5, 4, 4, 3, 3, 3]⟩
theorem row190_valid : row190.Valid := by
  change Admissible [14, 9, 6, 5, 4, 4, 3, 3, 3] ∧ value [14, 9, 6, 5, 4, 4, 3, 3, 3] = 14519667888508203312773868290304000000 ∧ score [14, 9, 6, 5, 4, 4, 3, 3, 3] = 1449312
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [14, 9, 6, 5, 4, 4, 3, 3, 3] = 14519667888508203312773868290304000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row191 : Row := ⟨26619391128931706073418758532224000000, 1493856, [13, 8, 6, 5, 5, 4, 3, 3, 3]⟩
theorem row191_valid : row191.Valid := by
  change Admissible [13, 8, 6, 5, 5, 4, 3, 3, 3] ∧ value [13, 8, 6, 5, 5, 4, 3, 3, 3] = 26619391128931706073418758532224000000 ∧ score [13, 8, 6, 5, 5, 4, 3, 3, 3] = 1493856
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 8, 6, 5, 5, 4, 3, 3, 3] = 26619391128931706073418758532224000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

end A379773.FiniteBank
