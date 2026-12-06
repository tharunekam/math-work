import EnvelopeBases24

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order244 : 244 ≤ capacity ((244 - gainAt 244) ^ 2) :=
  order_of_certificate (m := 244) (gain := gainAt 244) (xs := marks baseBose251 63000 3611 120 244) (by decide +kernel)

private theorem order245 : 245 ≤ capacity ((245 - gainAt 245) ^ 2) :=
  order_of_certificate (m := 245) (gain := gainAt 245) (xs := marks baseBose251 63000 913 117 245) (by decide +kernel)

private theorem order246 : 246 ≤ capacity ((246 - gainAt 246) ^ 2) :=
  order_of_certificate (m := 246) (gain := gainAt 246) (xs := marks baseBose251 63000 913 117 246) (by decide +kernel)

private theorem order247 : 247 ≤ capacity ((247 - gainAt 247) ^ 2) :=
  order_of_certificate (m := 247) (gain := gainAt 247) (xs := marks baseBose251 63000 799 69 247) (by decide +kernel)

private theorem order248 : 248 ≤ capacity ((248 - gainAt 248) ^ 2) :=
  order_of_certificate (m := 248) (gain := gainAt 248) (xs := marks baseBose251 63000 913 116 248) (by decide +kernel)

private theorem order249 : 249 ≤ capacity ((249 - gainAt 249) ^ 2) :=
  order_of_certificate (m := 249) (gain := gainAt 249) (xs := marks baseBose251 63000 407 121 249) (by decide +kernel)

private theorem order250 : 250 ≤ capacity ((250 - gainAt 250) ^ 2) :=
  order_of_certificate (m := 250) (gain := gainAt 250) (xs := marks baseBose257 66048 461 212 250) (by decide +kernel)

private theorem order251 : 251 ≤ capacity ((251 - gainAt 251) ^ 2) :=
  order_of_certificate (m := 251) (gain := gainAt 251) (xs := marks baseBose257 66048 461 212 251) (by decide +kernel)

private theorem order252 : 252 ≤ capacity ((252 - gainAt 252) ^ 2) :=
  order_of_certificate (m := 252) (gain := gainAt 252) (xs := marks baseBose257 66048 461 210 252) (by decide +kernel)

private theorem order253 : 253 ≤ capacity ((253 - gainAt 253) ^ 2) :=
  order_of_certificate (m := 253) (gain := gainAt 253) (xs := marks baseBose257 66048 461 210 253) (by decide +kernel)

private theorem order254 : 254 ≤ capacity ((254 - gainAt 254) ^ 2) :=
  order_of_certificate (m := 254) (gain := gainAt 254) (xs := marks baseBose257 66048 151 83 254) (by decide +kernel)

private theorem order255 : 255 ≤ capacity ((255 - gainAt 255) ^ 2) :=
  order_of_certificate (m := 255) (gain := gainAt 255) (xs := marks baseBose257 66048 151 82 255) (by decide +kernel)

theorem range244 (m : ℕ) (hl : 244 ≤ m) (hh : m ≤ 255) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq244 : m = 244
  · subst m; exact order244
  by_cases eq245 : m = 245
  · subst m; exact order245
  by_cases eq246 : m = 246
  · subst m; exact order246
  by_cases eq247 : m = 247
  · subst m; exact order247
  by_cases eq248 : m = 248
  · subst m; exact order248
  by_cases eq249 : m = 249
  · subst m; exact order249
  by_cases eq250 : m = 250
  · subst m; exact order250
  by_cases eq251 : m = 251
  · subst m; exact order251
  by_cases eq252 : m = 252
  · subst m; exact order252
  by_cases eq253 : m = 253
  · subst m; exact order253
  by_cases eq254 : m = 254
  · subst m; exact order254
  have eq : m = 255 := by omega
  subst m
  exact order255

end W866.RulerEnvelope
