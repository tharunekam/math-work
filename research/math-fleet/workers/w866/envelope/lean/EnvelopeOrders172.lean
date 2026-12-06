import EnvelopeBases152
import EnvelopeBases16
import EnvelopeBases8

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order172 : 172 ≤ capacity ((172 - gainAt 172) ^ 2) :=
  order_of_certificate (m := 172) (gain := gainAt 172) (xs := marks baseBose179 32040 883 118 172) (by decide +kernel)

private theorem order173 : 173 ≤ capacity ((173 - gainAt 173) ^ 2) :=
  order_of_certificate (m := 173) (gain := gainAt 173) (xs := marks baseBose173 29928 803 68 173) (by decide +kernel)

private theorem order174 : 174 ≤ capacity ((174 - gainAt 174) ^ 2) :=
  order_of_certificate (m := 174) (gain := gainAt 174) (xs := marks baseBose179 32040 1763 72 174) (by decide +kernel)

private theorem order175 : 175 ≤ capacity ((175 - gainAt 175) ^ 2) :=
  order_of_certificate (m := 175) (gain := gainAt 175) (xs := marks baseBose179 32040 1763 72 175) (by decide +kernel)

private theorem order176 : 176 ≤ capacity ((176 - gainAt 176) ^ 2) :=
  order_of_certificate (m := 176) (gain := gainAt 176) (xs := marks baseBose181 32760 589 26 176) (by decide +kernel)

private theorem order177 : 177 ≤ capacity ((177 - gainAt 177) ^ 2) :=
  order_of_certificate (m := 177) (gain := gainAt 177) (xs := marks baseBose179 32040 71 10 177) (by decide +kernel)

private theorem order178 : 178 ≤ capacity ((178 - gainAt 178) ^ 2) :=
  order_of_certificate (m := 178) (gain := gainAt 178) (xs := marks baseBose181 32760 731 53 178) (by decide +kernel)

private theorem order179 : 179 ≤ capacity ((179 - gainAt 179) ^ 2) :=
  order_of_certificate (m := 179) (gain := gainAt 179) (xs := marks baseBose179 32040 119 44 179) (by decide +kernel)

private theorem order180 : 180 ≤ capacity ((180 - gainAt 180) ^ 2) :=
  order_of_certificate (m := 180) (gain := gainAt 180) (xs := marks baseBose181 32760 631 139 180) (by decide +kernel)

private theorem order181 : 181 ≤ capacity ((181 - gainAt 181) ^ 2) :=
  order_of_certificate (m := 181) (gain := gainAt 181) (xs := marks baseBose181 32760 731 53 181) (by decide +kernel)

private theorem order182 : 182 ≤ capacity ((182 - gainAt 182) ^ 2) :=
  order_of_certificate (m := 182) (gain := gainAt 182) (xs := marks baseSinger181 32943 131 35 182) (by decide +kernel)

private theorem order183 : 183 ≤ capacity ((183 - gainAt 183) ^ 2) :=
  order_of_certificate (m := 183) (gain := gainAt 183) (xs := marks baseBose191 36480 8521 182 183) (by decide +kernel)

theorem range172 (m : ℕ) (hl : 172 ≤ m) (hh : m ≤ 183) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq172 : m = 172
  · subst m; exact order172
  by_cases eq173 : m = 173
  · subst m; exact order173
  by_cases eq174 : m = 174
  · subst m; exact order174
  by_cases eq175 : m = 175
  · subst m; exact order175
  by_cases eq176 : m = 176
  · subst m; exact order176
  by_cases eq177 : m = 177
  · subst m; exact order177
  by_cases eq178 : m = 178
  · subst m; exact order178
  by_cases eq179 : m = 179
  · subst m; exact order179
  by_cases eq180 : m = 180
  · subst m; exact order180
  by_cases eq181 : m = 181
  · subst m; exact order181
  by_cases eq182 : m = 182
  · subst m; exact order182
  have eq : m = 183 := by omega
  subst m
  exact order183

end W866.RulerEnvelope
