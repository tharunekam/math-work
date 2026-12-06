import GainBases139
import GainBases181

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order172 : 172 ≤ capacity ((172-3)^2) :=
  capacity_of_certificate 172 (marks base173 29928 11 40 172) (by decide +kernel)

private theorem order173 : 173 ≤ capacity ((173-3)^2) :=
  capacity_of_certificate 173 (marks base173 29928 7 64 173) (by decide +kernel)

private theorem order174 : 174 ≤ capacity ((174-3)^2) :=
  capacity_of_certificate 174 (marks base179 32040 79 149 174) (by decide +kernel)

private theorem order175 : 175 ≤ capacity ((175-3)^2) :=
  capacity_of_certificate 175 (marks base179 32040 11 19 175) (by decide +kernel)

private theorem order176 : 176 ≤ capacity ((176-3)^2) :=
  capacity_of_certificate 176 (marks base179 32040 1 29 176) (by decide +kernel)

private theorem order177 : 177 ≤ capacity ((177-3)^2) :=
  capacity_of_certificate 177 (marks base179 32040 11 19 177) (by decide +kernel)

private theorem order178 : 178 ≤ capacity ((178-3)^2) :=
  capacity_of_certificate 178 (marks base181 32760 11 108 178) (by decide +kernel)

private theorem order179 : 179 ≤ capacity ((179-3)^2) :=
  capacity_of_certificate 179 (marks base181 32760 1 2 179) (by decide +kernel)

private theorem order180 : 180 ≤ capacity ((180-3)^2) :=
  capacity_of_certificate 180 (marks base181 32760 11 108 180) (by decide +kernel)

private theorem order181 : 181 ≤ capacity ((181-3)^2) :=
  capacity_of_certificate 181 (marks base181 32760 1 2 181) (by decide +kernel)

private theorem order182 : 182 ≤ capacity ((182-3)^2) :=
  capacity_of_certificate 182 (marks base191 36480 151 8 182) (by decide +kernel)

private theorem order183 : 183 ≤ capacity ((183-3)^2) :=
  capacity_of_certificate 183 (marks base191 36480 23 136 183) (by decide +kernel)

theorem range172 (m : ℕ) (hl : 172 ≤ m) (hh : m ≤ 183) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e172 : m = 172
  · subst m; exact order172
  by_cases e173 : m = 173
  · subst m; exact order173
  by_cases e174 : m = 174
  · subst m; exact order174
  by_cases e175 : m = 175
  · subst m; exact order175
  by_cases e176 : m = 176
  · subst m; exact order176
  by_cases e177 : m = 177
  · subst m; exact order177
  by_cases e178 : m = 178
  · subst m; exact order178
  by_cases e179 : m = 179
  · subst m; exact order179
  by_cases e180 : m = 180
  · subst m; exact order180
  by_cases e181 : m = 181
  · subst m; exact order181
  by_cases e182 : m = 182
  · subst m; exact order182
  have e : m = 183 := by omega
  subst m
  exact order183

end W866.GainThree
