import EnvelopeBases8

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order148 : 148 ≤ capacity ((148 - gainAt 148) ^ 2) :=
  order_of_certificate (m := 148) (gain := gainAt 148) (xs := marks baseBose149 22200 137 91 148) (by decide +kernel)

private theorem order149 : 149 ≤ capacity ((149 - gainAt 149) ^ 2) :=
  order_of_certificate (m := 149) (gain := gainAt 149) (xs := marks baseBose149 22200 643 32 149) (by decide +kernel)

private theorem order150 : 150 ≤ capacity ((150 - gainAt 150) ^ 2) :=
  order_of_certificate (m := 150) (gain := gainAt 150) (xs := marks baseBose151 22800 827 95 150) (by decide +kernel)

private theorem order151 : 151 ≤ capacity ((151 - gainAt 151) ^ 2) :=
  order_of_certificate (m := 151) (gain := gainAt 151) (xs := marks baseBose151 22800 1739 86 151) (by decide +kernel)

private theorem order152 : 152 ≤ capacity ((152 - gainAt 152) ^ 2) :=
  order_of_certificate (m := 152) (gain := gainAt 152) (xs := marks baseBose157 24648 1793 6 152) (by decide +kernel)

private theorem order153 : 153 ≤ capacity ((153 - gainAt 153) ^ 2) :=
  order_of_certificate (m := 153) (gain := gainAt 153) (xs := marks baseBose157 24648 2633 14 153) (by decide +kernel)

private theorem order154 : 154 ≤ capacity ((154 - gainAt 154) ^ 2) :=
  order_of_certificate (m := 154) (gain := gainAt 154) (xs := marks baseBose157 24648 397 149 154) (by decide +kernel)

private theorem order155 : 155 ≤ capacity ((155 - gainAt 155) ^ 2) :=
  order_of_certificate (m := 155) (gain := gainAt 155) (xs := marks baseBose157 24648 397 149 155) (by decide +kernel)

private theorem order156 : 156 ≤ capacity ((156 - gainAt 156) ^ 2) :=
  order_of_certificate (m := 156) (gain := gainAt 156) (xs := marks baseBose157 24648 397 149 156) (by decide +kernel)

private theorem order157 : 157 ≤ capacity ((157 - gainAt 157) ^ 2) :=
  order_of_certificate (m := 157) (gain := gainAt 157) (xs := marks baseBose157 24648 2399 0 157) (by decide +kernel)

private theorem order158 : 158 ≤ capacity ((158 - gainAt 158) ^ 2) :=
  order_of_certificate (m := 158) (gain := gainAt 158) (xs := marks baseBose163 26568 3305 151 158) (by decide +kernel)

private theorem order159 : 159 ≤ capacity ((159 - gainAt 159) ^ 2) :=
  order_of_certificate (m := 159) (gain := gainAt 159) (xs := marks baseBose163 26568 785 50 159) (by decide +kernel)

theorem range148 (m : ℕ) (hl : 148 ≤ m) (hh : m ≤ 159) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq148 : m = 148
  · subst m; exact order148
  by_cases eq149 : m = 149
  · subst m; exact order149
  by_cases eq150 : m = 150
  · subst m; exact order150
  by_cases eq151 : m = 151
  · subst m; exact order151
  by_cases eq152 : m = 152
  · subst m; exact order152
  by_cases eq153 : m = 153
  · subst m; exact order153
  by_cases eq154 : m = 154
  · subst m; exact order154
  by_cases eq155 : m = 155
  · subst m; exact order155
  by_cases eq156 : m = 156
  · subst m; exact order156
  by_cases eq157 : m = 157
  · subst m; exact order157
  by_cases eq158 : m = 158
  · subst m; exact order158
  have eq : m = 159 := by omega
  subst m
  exact order159

end W866.RulerEnvelope
