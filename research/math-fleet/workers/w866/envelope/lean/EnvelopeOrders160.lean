import EnvelopeBases8

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order160 : 160 ≤ capacity ((160 - gainAt 160) ^ 2) :=
  order_of_certificate (m := 160) (gain := gainAt 160) (xs := marks baseBose167 27888 661 166 160) (by decide +kernel)

private theorem order161 : 161 ≤ capacity ((161 - gainAt 161) ^ 2) :=
  order_of_certificate (m := 161) (gain := gainAt 161) (xs := marks baseBose163 26568 785 48 161) (by decide +kernel)

private theorem order162 : 162 ≤ capacity ((162 - gainAt 162) ^ 2) :=
  order_of_certificate (m := 162) (gain := gainAt 162) (xs := marks baseBose167 27888 359 3 162) (by decide +kernel)

private theorem order163 : 163 ≤ capacity ((163 - gainAt 163) ^ 2) :=
  order_of_certificate (m := 163) (gain := gainAt 163) (xs := marks baseBose167 27888 101 72 163) (by decide +kernel)

private theorem order164 : 164 ≤ capacity ((164 - gainAt 164) ^ 2) :=
  order_of_certificate (m := 164) (gain := gainAt 164) (xs := marks baseBose167 27888 283 99 164) (by decide +kernel)

private theorem order165 : 165 ≤ capacity ((165 - gainAt 165) ^ 2) :=
  order_of_certificate (m := 165) (gain := gainAt 165) (xs := marks baseBose167 27888 241 46 165) (by decide +kernel)

private theorem order166 : 166 ≤ capacity ((166 - gainAt 166) ^ 2) :=
  order_of_certificate (m := 166) (gain := gainAt 166) (xs := marks baseBose167 27888 283 97 166) (by decide +kernel)

private theorem order167 : 167 ≤ capacity ((167 - gainAt 167) ^ 2) :=
  order_of_certificate (m := 167) (gain := gainAt 167) (xs := marks baseBose167 27888 283 96 167) (by decide +kernel)

private theorem order168 : 168 ≤ capacity ((168 - gainAt 168) ^ 2) :=
  order_of_certificate (m := 168) (gain := gainAt 168) (xs := marks baseBose173 29928 803 68 168) (by decide +kernel)

private theorem order169 : 169 ≤ capacity ((169 - gainAt 169) ^ 2) :=
  order_of_certificate (m := 169) (gain := gainAt 169) (xs := marks baseBose173 29928 803 69 169) (by decide +kernel)

private theorem order170 : 170 ≤ capacity ((170 - gainAt 170) ^ 2) :=
  order_of_certificate (m := 170) (gain := gainAt 170) (xs := marks baseBose173 29928 803 68 170) (by decide +kernel)

private theorem order171 : 171 ≤ capacity ((171 - gainAt 171) ^ 2) :=
  order_of_certificate (m := 171) (gain := gainAt 171) (xs := marks baseBose173 29928 803 68 171) (by decide +kernel)

theorem range160 (m : ℕ) (hl : 160 ≤ m) (hh : m ≤ 171) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq160 : m = 160
  · subst m; exact order160
  by_cases eq161 : m = 161
  · subst m; exact order161
  by_cases eq162 : m = 162
  · subst m; exact order162
  by_cases eq163 : m = 163
  · subst m; exact order163
  by_cases eq164 : m = 164
  · subst m; exact order164
  by_cases eq165 : m = 165
  · subst m; exact order165
  by_cases eq166 : m = 166
  · subst m; exact order166
  by_cases eq167 : m = 167
  · subst m; exact order167
  by_cases eq168 : m = 168
  · subst m; exact order168
  by_cases eq169 : m = 169
  · subst m; exact order169
  by_cases eq170 : m = 170
  · subst m; exact order170
  have eq : m = 171 := by omega
  subst m
  exact order171

end W866.RulerEnvelope
