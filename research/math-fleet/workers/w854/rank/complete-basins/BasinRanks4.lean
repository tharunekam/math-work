import W854Original19

/-! W854 uses the original accepted sieve boundaries from stock run 47722870712.
The segmented sieve and popcount are due to @tushargupta-hy. -/

namespace W854.BasinRanks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_130 : List (ℕ × ℕ) := [(150523,4030898),(150531,4030900)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_130 : PLift (W854.SingleRank18.Checked 34078720 4014242 offsets0_130) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q68458486 : Nat.primeCounting' 68458486 = 4032699 :=
  W854.SingleRank18.point 150523 4030898 W854.SingleRank18.boundary130 checked0_130.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q68458503 : Nat.primeCounting' 68458503 = 4032701 :=
  W854.SingleRank18.point 150531 4030900 W854.SingleRank18.boundary130 checked0_130.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_133 : List (ℕ × ℕ) := [(216964,4125320),(216972,4125322)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_133 : PLift (W854.SingleRank18.Checked 34865152 4101401 offsets0_133) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q70164232 : Nat.primeCounting' 70164232 = 4127121 :=
  W854.SingleRank18.point 216964 4125320 W854.SingleRank18.boundary133 checked0_133.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q70164249 : Nat.primeCounting' 70164249 = 4127123 :=
  W854.SingleRank18.point 216972 4125322 W854.SingleRank18.boundary133 checked0_133.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_135 : List (ℕ × ℕ) := [(158286,4176847),(158295,4176849)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_135 : PLift (W854.SingleRank18.Checked 35389440 4159347 offsets0_135) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q71095453 : Nat.primeCounting' 71095453 = 4178648 :=
  W854.SingleRank18.point 158286 4176847 W854.SingleRank18.boundary135 checked0_135.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q71095471 : Nat.primeCounting' 71095471 = 4178650 :=
  W854.SingleRank18.point 158295 4176849 W854.SingleRank18.boundary135 checked0_135.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_136 : List (ℕ × ℕ) := [(233119,4214154),(233127,4214155)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_136 : PLift (W854.SingleRank18.Checked 35651584 4188350 offsets0_136) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q71769406 : Nat.primeCounting' 71769406 = 4215955 :=
  W854.SingleRank18.point 233119 4214154 W854.SingleRank18.boundary136 checked0_136.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q71769423 : Nat.primeCounting' 71769423 = 4215956 :=
  W854.SingleRank18.point 233127 4214155 W854.SingleRank18.boundary136 checked0_136.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_139 : List (ℕ × ℕ) := [(201767,4297649),(201776,4297650)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_139 : PLift (W854.SingleRank18.Checked 36438016 4275385 offsets0_139) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q73279567 : Nat.primeCounting' 73279567 = 4299450 :=
  W854.SingleRank18.point 201767 4297649 W854.SingleRank18.boundary139 checked0_139.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q73279584 : Nat.primeCounting' 73279584 = 4299451 :=
  W854.SingleRank18.point 201776 4297650 W854.SingleRank18.boundary139 checked0_139.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_142 : List (ℕ × ℕ) := [(125043,4375877),(125051,4375878)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_142 : PLift (W854.SingleRank18.Checked 37224448 4362143 offsets0_142) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q74698982 : Nat.primeCounting' 74698982 = 4377678 :=
  W854.SingleRank18.point 125043 4375877 W854.SingleRank18.boundary142 checked0_142.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q74698999 : Nat.primeCounting' 74698999 = 4377679 :=
  W854.SingleRank18.point 125051 4375878 W854.SingleRank18.boundary142 checked0_142.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_145 : List (ℕ × ℕ) := [(3549,4449399),(3557,4449400)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_145 : PLift (W854.SingleRank18.Checked 38010880 4449021 offsets0_145) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q76028858 : Nat.primeCounting' 76028858 = 4451200 :=
  W854.SingleRank18.point 3549 4449399 W854.SingleRank18.boundary145 checked0_145.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q76028875 : Nat.primeCounting' 76028875 = 4451201 :=
  W854.SingleRank18.point 3557 4449400 W854.SingleRank18.boundary145 checked0_145.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_147 : List (ℕ × ℕ) := [(104198,4518105),(104206,4518106)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_147 : PLift (W854.SingleRank18.Checked 38535168 4506604 offsets0_147) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q77278732 : Nat.primeCounting' 77278732 = 4519906 :=
  W854.SingleRank18.point 104198 4518105 W854.SingleRank18.boundary147 checked0_147.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q77278749 : Nat.primeCounting' 77278749 = 4519907 :=
  W854.SingleRank18.point 104206 4518106 W854.SingleRank18.boundary147 checked0_147.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_149 : List (ℕ × ℕ) := [(13624,4565817),(13633,4565818),(163911,4582232),(163919,4582234)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_149 : PLift (W854.SingleRank18.Checked 39059456 4564306 offsets0_149) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q78146161 : Nat.primeCounting' 78146161 = 4567618 :=
  W854.SingleRank18.point 13624 4565817 W854.SingleRank18.boundary149 checked0_149.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q78146179 : Nat.primeCounting' 78146179 = 4567619 :=
  W854.SingleRank18.point 13633 4565818 W854.SingleRank18.boundary149 checked0_149.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q78446734 : Nat.primeCounting' 78446734 = 4584033 :=
  W854.SingleRank18.point 163911 4582232 W854.SingleRank18.boundary149 checked0_149.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q78446751 : Nat.primeCounting' 78446751 = 4584035 :=
  W854.SingleRank18.point 163919 4582234 W854.SingleRank18.boundary149 checked0_149.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_151 : List (ℕ × ℕ) := [(184711,4642172),(184719,4642173),(236079,4647846),(236088,4647848)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_151 : PLift (W854.SingleRank18.Checked 39583744 4621884 offsets0_151) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q79536910 : Nat.primeCounting' 79536910 = 4643973 :=
  W854.SingleRank18.point 184711 4642172 W854.SingleRank18.boundary151 checked0_151.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q79536927 : Nat.primeCounting' 79536927 = 4643974 :=
  W854.SingleRank18.point 184719 4642173 W854.SingleRank18.boundary151 checked0_151.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q79639646 : Nat.primeCounting' 79639646 = 4649647 :=
  W854.SingleRank18.point 236079 4647846 W854.SingleRank18.boundary151 checked0_151.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q79639665 : Nat.primeCounting' 79639665 = 4649649 :=
  W854.SingleRank18.point 236088 4647848 W854.SingleRank18.boundary151 checked0_151.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_153 : List (ℕ × ℕ) := [(169904,4698147),(169913,4698148)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_153 : PLift (W854.SingleRank18.Checked 40108032 4679393 offsets0_153) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q80555873 : Nat.primeCounting' 80555873 = 4699948 :=
  W854.SingleRank18.point 169904 4698147 W854.SingleRank18.boundary153 checked0_153.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q80555890 : Nat.primeCounting' 80555890 = 4699949 :=
  W854.SingleRank18.point 169913 4698148 W854.SingleRank18.boundary153 checked0_153.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_155 : List (ℕ × ℕ) := [(121404,4750597),(121412,4750598)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_155 : PLift (W854.SingleRank18.Checked 40632320 4737277 offsets0_155) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q81507448 : Nat.primeCounting' 81507448 = 4752398 :=
  W854.SingleRank18.point 121404 4750597 W854.SingleRank18.boundary155 checked0_155.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q81507465 : Nat.primeCounting' 81507465 = 4752399 :=
  W854.SingleRank18.point 121412 4750598 W854.SingleRank18.boundary155 checked0_155.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_157 : List (ℕ × ℕ) := [(42941,4799456),(42949,4799458)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_157 : PLift (W854.SingleRank18.Checked 41156608 4794724 offsets0_157) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q82399098 : Nat.primeCounting' 82399098 = 4801257 :=
  W854.SingleRank18.point 42941 4799456 W854.SingleRank18.boundary157 checked0_157.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q82399115 : Nat.primeCounting' 82399115 = 4801259 :=
  W854.SingleRank18.point 42949 4799458 W854.SingleRank18.boundary157 checked0_157.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_158 : List (ℕ × ℕ) := [(196107,4844989),(196115,4844991)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_158 : PLift (W854.SingleRank18.Checked 41418752 4823577 offsets0_158) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83229718 : Nat.primeCounting' 83229718 = 4846790 :=
  W854.SingleRank18.point 196107 4844989 W854.SingleRank18.boundary158 checked0_158.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83229735 : Nat.primeCounting' 83229735 = 4846792 :=
  W854.SingleRank18.point 196115 4844991 W854.SingleRank18.boundary158 checked0_158.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_160 : List (ℕ × ℕ) := [(58849,4887543),(58858,4887544)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_160 : PLift (W854.SingleRank18.Checked 41943040 4881005 offsets0_160) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q84003779 : Nat.primeCounting' 84003779 = 4889344 :=
  W854.SingleRank18.point 58849 4887543 W854.SingleRank18.boundary160 checked0_160.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q84003796 : Nat.primeCounting' 84003796 = 4889345 :=
  W854.SingleRank18.point 58858 4887544 W854.SingleRank18.boundary160 checked0_160.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_161 : List (ℕ × ℕ) := [(158406,4927008),(158414,4927009)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_161 : PLift (W854.SingleRank18.Checked 42205184 4909668 offsets0_161) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q84727180 : Nat.primeCounting' 84727180 = 4928809 :=
  W854.SingleRank18.point 158406 4927008 W854.SingleRank18.boundary161 checked0_161.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q84727197 : Nat.primeCounting' 84727197 = 4928810 :=
  W854.SingleRank18.point 158414 4927009 W854.SingleRank18.boundary161 checked0_161.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_162 : List (ℕ × ℕ) := [(106482,4949985),(106491,4949987),(231714,4963686),(231723,4963687)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_162 : PLift (W854.SingleRank18.Checked 42467328 4938314 offsets0_162) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q85147621 : Nat.primeCounting' 85147621 = 4951786 :=
  W854.SingleRank18.point 106482 4949985 W854.SingleRank18.boundary162 checked0_162.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q85147639 : Nat.primeCounting' 85147639 = 4951788 :=
  W854.SingleRank18.point 106491 4949987 W854.SingleRank18.boundary162 checked0_162.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q85398085 : Nat.primeCounting' 85398085 = 4965487 :=
  W854.SingleRank18.point 231714 4963686 W854.SingleRank18.boundary162 checked0_162.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q85398102 : Nat.primeCounting' 85398102 = 4965488 :=
  W854.SingleRank18.point 231723 4963687 W854.SingleRank18.boundary162 checked0_162.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_164 : List (ℕ × ℕ) := [(19189,4997832),(19198,4997833)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_164 : PLift (W854.SingleRank18.Checked 42991616 4995763 offsets0_164) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q86021611 : Nat.primeCounting' 86021611 = 4999633 :=
  W854.SingleRank18.point 19189 4997832 W854.SingleRank18.boundary164 checked0_164.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q86021628 : Nat.primeCounting' 86021628 = 4999634 :=
  W854.SingleRank18.point 19198 4997833 W854.SingleRank18.boundary164 checked0_164.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_165 : List (ℕ × ℕ) := [(47286,5029631),(47295,5029632)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_165 : PLift (W854.SingleRank18.Checked 43253760 5024442 offsets0_165) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q86602093 : Nat.primeCounting' 86602093 = 5031432 :=
  W854.SingleRank18.point 47286 5029631 W854.SingleRank18.boundary165 checked0_165.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q86602110 : Nat.primeCounting' 86602110 = 5031433 :=
  W854.SingleRank18.point 47295 5029632 W854.SingleRank18.boundary165 checked0_165.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_166 : List (ℕ × ℕ) := [(55434,5059169),(55442,5059170)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_166 : PLift (W854.SingleRank18.Checked 43515904 5053159 offsets0_166) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q87142676 : Nat.primeCounting' 87142676 = 5060970 :=
  W854.SingleRank18.point 55434 5059169 W854.SingleRank18.boundary166 checked0_166.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q87142693 : Nat.primeCounting' 87142693 = 5060971 :=
  W854.SingleRank18.point 55442 5059170 W854.SingleRank18.boundary166 checked0_166.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_167 : List (ℕ × ℕ) := [(44363,5086610),(44371,5086611)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_167 : PLift (W854.SingleRank18.Checked 43778048 5081768 offsets0_167) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q87644822 : Nat.primeCounting' 87644822 = 5088411 :=
  W854.SingleRank18.point 44363 5086610 W854.SingleRank18.boundary167 checked0_167.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q87644839 : Nat.primeCounting' 87644839 = 5088412 :=
  W854.SingleRank18.point 44371 5086611 W854.SingleRank18.boundary167 checked0_167.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_168 : List (ℕ × ℕ) := [(15467,5112181),(15476,5112182),(232821,5135886),(232829,5135888)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_168 : PLift (W854.SingleRank18.Checked 44040192 5110477 offsets0_168) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q88111319 : Nat.primeCounting' 88111319 = 5113982 :=
  W854.SingleRank18.point 15467 5112181 W854.SingleRank18.boundary168 checked0_168.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q88111336 : Nat.primeCounting' 88111336 = 5113983 :=
  W854.SingleRank18.point 15476 5112182 W854.SingleRank18.boundary168 checked0_168.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q88546026 : Nat.primeCounting' 88546026 = 5137687 :=
  W854.SingleRank18.point 232821 5135886 W854.SingleRank18.boundary168 checked0_168.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q88546043 : Nat.primeCounting' 88546043 = 5137689 :=
  W854.SingleRank18.point 232829 5135888 W854.SingleRank18.boundary168 checked0_168.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_169 : List (ℕ × ℕ) := [(172178,5157996),(172186,5157998)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_169 : PLift (W854.SingleRank18.Checked 44302336 5139057 offsets0_169) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q88949028 : Nat.primeCounting' 88949028 = 5159797 :=
  W854.SingleRank18.point 172178 5157996 W854.SingleRank18.boundary169 checked0_169.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q88949045 : Nat.primeCounting' 88949045 = 5159799 :=
  W854.SingleRank18.point 172186 5157998 W854.SingleRank18.boundary169 checked0_169.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_170 : List (ℕ × ℕ) := [(97969,5178529),(97977,5178530)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_170 : PLift (W854.SingleRank18.Checked 44564480 5167784 offsets0_170) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q89324898 : Nat.primeCounting' 89324898 = 5180330 :=
  W854.SingleRank18.point 97969 5178529 W854.SingleRank18.boundary170 checked0_170.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q89324915 : Nat.primeCounting' 89324915 = 5180331 :=
  W854.SingleRank18.point 97977 5178530 W854.SingleRank18.boundary170 checked0_170.down

end W854.BasinRanks

#print axioms W854.BasinRanks.q89324915
