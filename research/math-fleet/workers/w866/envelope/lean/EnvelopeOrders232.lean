import EnvelopeBases24

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order232 : 232 ≤ capacity ((232 - gainAt 232) ^ 2) :=
  order_of_certificate (m := 232) (gain := gainAt 232) (xs := marks baseBose233 54288 577 227 232) (by decide +kernel)

private theorem order233 : 233 ≤ capacity ((233 - gainAt 233) ^ 2) :=
  order_of_certificate (m := 233) (gain := gainAt 233) (xs := marks baseBose233 54288 785 42 233) (by decide +kernel)

private theorem order234 : 234 ≤ capacity ((234 - gainAt 234) ^ 2) :=
  order_of_certificate (m := 234) (gain := gainAt 234) (xs := marks baseBose239 57120 2141 160 234) (by decide +kernel)

private theorem order235 : 235 ≤ capacity ((235 - gainAt 235) ^ 2) :=
  order_of_certificate (m := 235) (gain := gainAt 235) (xs := marks baseBose241 58080 47 191 235) (by decide +kernel)

private theorem order236 : 236 ≤ capacity ((236 - gainAt 236) ^ 2) :=
  order_of_certificate (m := 236) (gain := gainAt 236) (xs := marks baseBose241 58080 47 193 236) (by decide +kernel)

private theorem order237 : 237 ≤ capacity ((237 - gainAt 237) ^ 2) :=
  order_of_certificate (m := 237) (gain := gainAt 237) (xs := marks baseBose241 58080 47 189 237) (by decide +kernel)

private theorem order238 : 238 ≤ capacity ((238 - gainAt 238) ^ 2) :=
  order_of_certificate (m := 238) (gain := gainAt 238) (xs := marks baseBose241 58080 47 188 238) (by decide +kernel)

private theorem order239 : 239 ≤ capacity ((239 - gainAt 239) ^ 2) :=
  order_of_certificate (m := 239) (gain := gainAt 239) (xs := marks baseBose241 58080 47 189 239) (by decide +kernel)

private theorem order240 : 240 ≤ capacity ((240 - gainAt 240) ^ 2) :=
  order_of_certificate (m := 240) (gain := gainAt 240) (xs := marks baseBose241 58080 47 189 240) (by decide +kernel)

private theorem order241 : 241 ≤ capacity ((241 - gainAt 241) ^ 2) :=
  order_of_certificate (m := 241) (gain := gainAt 241) (xs := marks baseBose241 58080 47 188 241) (by decide +kernel)

private theorem order242 : 242 ≤ capacity ((242 - gainAt 242) ^ 2) :=
  order_of_certificate (m := 242) (gain := gainAt 242) (xs := marks baseBose251 63000 913 122 242) (by decide +kernel)

private theorem order243 : 243 ≤ capacity ((243 - gainAt 243) ^ 2) :=
  order_of_certificate (m := 243) (gain := gainAt 243) (xs := marks baseBose251 63000 913 122 243) (by decide +kernel)

theorem range232 (m : ℕ) (hl : 232 ≤ m) (hh : m ≤ 243) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq232 : m = 232
  · subst m; exact order232
  by_cases eq233 : m = 233
  · subst m; exact order233
  by_cases eq234 : m = 234
  · subst m; exact order234
  by_cases eq235 : m = 235
  · subst m; exact order235
  by_cases eq236 : m = 236
  · subst m; exact order236
  by_cases eq237 : m = 237
  · subst m; exact order237
  by_cases eq238 : m = 238
  · subst m; exact order238
  by_cases eq239 : m = 239
  · subst m; exact order239
  by_cases eq240 : m = 240
  · subst m; exact order240
  by_cases eq241 : m = 241
  · subst m; exact order241
  by_cases eq242 : m = 242
  · subst m; exact order242
  have eq : m = 243 := by omega
  subst m
  exact order243

end W866.RulerEnvelope
