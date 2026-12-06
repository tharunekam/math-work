import GainBases139

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order148 : 148 ≤ capacity ((148-3)^2) :=
  capacity_of_certificate 148 (marks base149 22200 7 96 148) (by decide +kernel)

private theorem order149 : 149 ≤ capacity ((149-3)^2) :=
  capacity_of_certificate 149 (marks base151 22800 7 94 149) (by decide +kernel)

private theorem order150 : 150 ≤ capacity ((150-3)^2) :=
  capacity_of_certificate 150 (marks base151 22800 7 94 150) (by decide +kernel)

private theorem order151 : 151 ≤ capacity ((151-3)^2) :=
  capacity_of_certificate 151 (marks base151 22800 1 48 151) (by decide +kernel)

private theorem order152 : 152 ≤ capacity ((152-3)^2) :=
  capacity_of_certificate 152 (marks base157 24648 19 108 152) (by decide +kernel)

private theorem order153 : 153 ≤ capacity ((153-3)^2) :=
  capacity_of_certificate 153 (marks base157 24648 19 111 153) (by decide +kernel)

private theorem order154 : 154 ≤ capacity ((154-3)^2) :=
  capacity_of_certificate 154 (marks base157 24648 19 108 154) (by decide +kernel)

private theorem order155 : 155 ≤ capacity ((155-3)^2) :=
  capacity_of_certificate 155 (marks base157 24648 11 112 155) (by decide +kernel)

private theorem order156 : 156 ≤ capacity ((156-3)^2) :=
  capacity_of_certificate 156 (marks base157 24648 19 108 156) (by decide +kernel)

private theorem order157 : 157 ≤ capacity ((157-3)^2) :=
  capacity_of_certificate 157 (marks base157 24648 11 110 157) (by decide +kernel)

private theorem order158 : 158 ≤ capacity ((158-3)^2) :=
  capacity_of_certificate 158 (marks base163 26568 43 96 158) (by decide +kernel)

private theorem order159 : 159 ≤ capacity ((159-3)^2) :=
  capacity_of_certificate 159 (marks base163 26568 43 100 159) (by decide +kernel)

theorem range148 (m : ℕ) (hl : 148 ≤ m) (hh : m ≤ 159) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e148 : m = 148
  · subst m; exact order148
  by_cases e149 : m = 149
  · subst m; exact order149
  by_cases e150 : m = 150
  · subst m; exact order150
  by_cases e151 : m = 151
  · subst m; exact order151
  by_cases e152 : m = 152
  · subst m; exact order152
  by_cases e153 : m = 153
  · subst m; exact order153
  by_cases e154 : m = 154
  · subst m; exact order154
  by_cases e155 : m = 155
  · subst m; exact order155
  by_cases e156 : m = 156
  · subst m; exact order156
  by_cases e157 : m = 157
  · subst m; exact order157
  by_cases e158 : m = 158
  · subst m; exact order158
  have e : m = 159 := by omega
  subst m
  exact order159

end W866.GainThree
