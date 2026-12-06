import EnvelopeBases16

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order184 : 184 ≤ capacity ((184 - gainAt 184) ^ 2) :=
  order_of_certificate (m := 184) (gain := gainAt 184) (xs := marks baseBose191 36480 8521 182 184) (by decide +kernel)

private theorem order185 : 185 ≤ capacity ((185 - gainAt 185) ^ 2) :=
  order_of_certificate (m := 185) (gain := gainAt 185) (xs := marks baseBose191 36480 1651 26 185) (by decide +kernel)

private theorem order186 : 186 ≤ capacity ((186 - gainAt 186) ^ 2) :=
  order_of_certificate (m := 186) (gain := gainAt 186) (xs := marks baseBose191 36480 1259 28 186) (by decide +kernel)

private theorem order187 : 187 ≤ capacity ((187 - gainAt 187) ^ 2) :=
  order_of_certificate (m := 187) (gain := gainAt 187) (xs := marks baseBose191 36480 899 63 187) (by decide +kernel)

private theorem order188 : 188 ≤ capacity ((188 - gainAt 188) ^ 2) :=
  order_of_certificate (m := 188) (gain := gainAt 188) (xs := marks baseBose193 37248 425 3 188) (by decide +kernel)

private theorem order189 : 189 ≤ capacity ((189 - gainAt 189) ^ 2) :=
  order_of_certificate (m := 189) (gain := gainAt 189) (xs := marks baseBose193 37248 425 3 189) (by decide +kernel)

private theorem order190 : 190 ≤ capacity ((190 - gainAt 190) ^ 2) :=
  order_of_certificate (m := 190) (gain := gainAt 190) (xs := marks baseBose193 37248 257 54 190) (by decide +kernel)

private theorem order191 : 191 ≤ capacity ((191 - gainAt 191) ^ 2) :=
  order_of_certificate (m := 191) (gain := gainAt 191) (xs := marks baseBose193 37248 257 56 191) (by decide +kernel)

private theorem order192 : 192 ≤ capacity ((192 - gainAt 192) ^ 2) :=
  order_of_certificate (m := 192) (gain := gainAt 192) (xs := marks baseBose193 37248 167 67 192) (by decide +kernel)

private theorem order193 : 193 ≤ capacity ((193 - gainAt 193) ^ 2) :=
  order_of_certificate (m := 193) (gain := gainAt 193) (xs := marks baseBose193 37248 257 54 193) (by decide +kernel)

private theorem order194 : 194 ≤ capacity ((194 - gainAt 194) ^ 2) :=
  order_of_certificate (m := 194) (gain := gainAt 194) (xs := marks baseBose199 39600 269 5 194) (by decide +kernel)

private theorem order195 : 195 ≤ capacity ((195 - gainAt 195) ^ 2) :=
  order_of_certificate (m := 195) (gain := gainAt 195) (xs := marks baseBose199 39600 133 44 195) (by decide +kernel)

theorem range184 (m : ℕ) (hl : 184 ≤ m) (hh : m ≤ 195) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq184 : m = 184
  · subst m; exact order184
  by_cases eq185 : m = 185
  · subst m; exact order185
  by_cases eq186 : m = 186
  · subst m; exact order186
  by_cases eq187 : m = 187
  · subst m; exact order187
  by_cases eq188 : m = 188
  · subst m; exact order188
  by_cases eq189 : m = 189
  · subst m; exact order189
  by_cases eq190 : m = 190
  · subst m; exact order190
  by_cases eq191 : m = 191
  · subst m; exact order191
  by_cases eq192 : m = 192
  · subst m; exact order192
  by_cases eq193 : m = 193
  · subst m; exact order193
  by_cases eq194 : m = 194
  · subst m; exact order194
  have eq : m = 195 := by omega
  subst m
  exact order195

end W866.RulerEnvelope
