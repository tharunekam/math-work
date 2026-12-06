import EnvelopeBases32

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order280 : 280 ≤ capacity ((280 - gainAt 280) ^ 2) :=
  order_of_certificate (m := 280) (gain := gainAt 280) (xs := marks baseBose283 80088 25 200 280) (by decide +kernel)

private theorem order281 : 281 ≤ capacity ((281 - gainAt 281) ^ 2) :=
  order_of_certificate (m := 281) (gain := gainAt 281) (xs := marks baseBose283 80088 25 199 281) (by decide +kernel)

private theorem order282 : 282 ≤ capacity ((282 - gainAt 282) ^ 2) :=
  order_of_certificate (m := 282) (gain := gainAt 282) (xs := marks baseBose283 80088 25 198 282) (by decide +kernel)

private theorem order283 : 283 ≤ capacity ((283 - gainAt 283) ^ 2) :=
  order_of_certificate (m := 283) (gain := gainAt 283) (xs := marks baseBose283 80088 305 168 283) (by decide +kernel)

private theorem order284 : 284 ≤ capacity ((284 - gainAt 284) ^ 2) :=
  order_of_certificate (m := 284) (gain := gainAt 284) (xs := marks baseBose293 85848 65 0 284) (by decide +kernel)

private theorem order285 : 285 ≤ capacity ((285 - gainAt 285) ^ 2) :=
  order_of_certificate (m := 285) (gain := gainAt 285) (xs := marks baseBose293 85848 65 0 285) (by decide +kernel)

private theorem order286 : 286 ≤ capacity ((286 - gainAt 286) ^ 2) :=
  order_of_certificate (m := 286) (gain := gainAt 286) (xs := marks baseBose293 85848 67 84 286) (by decide +kernel)

private theorem order287 : 287 ≤ capacity ((287 - gainAt 287) ^ 2) :=
  order_of_certificate (m := 287) (gain := gainAt 287) (xs := marks baseBose293 85848 5119 69 287) (by decide +kernel)

private theorem order288 : 288 ≤ capacity ((288 - gainAt 288) ^ 2) :=
  order_of_certificate (m := 288) (gain := gainAt 288) (xs := marks baseBose293 85848 605 145 288) (by decide +kernel)

private theorem order289 : 289 ≤ capacity ((289 - gainAt 289) ^ 2) :=
  order_of_certificate (m := 289) (gain := gainAt 289) (xs := marks baseBose293 85848 65 3 289) (by decide +kernel)

private theorem order290 : 290 ≤ capacity ((290 - gainAt 290) ^ 2) :=
  order_of_certificate (m := 290) (gain := gainAt 290) (xs := marks baseBose293 85848 65 2 290) (by decide +kernel)

private theorem order291 : 291 ≤ capacity ((291 - gainAt 291) ^ 2) :=
  order_of_certificate (m := 291) (gain := gainAt 291) (xs := marks baseBose293 85848 65 1 291) (by decide +kernel)

theorem range280 (m : ℕ) (hl : 280 ≤ m) (hh : m ≤ 291) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq280 : m = 280
  · subst m; exact order280
  by_cases eq281 : m = 281
  · subst m; exact order281
  by_cases eq282 : m = 282
  · subst m; exact order282
  by_cases eq283 : m = 283
  · subst m; exact order283
  by_cases eq284 : m = 284
  · subst m; exact order284
  by_cases eq285 : m = 285
  · subst m; exact order285
  by_cases eq286 : m = 286
  · subst m; exact order286
  by_cases eq287 : m = 287
  · subst m; exact order287
  by_cases eq288 : m = 288
  · subst m; exact order288
  by_cases eq289 : m = 289
  · subst m; exact order289
  by_cases eq290 : m = 290
  · subst m; exact order290
  have eq : m = 291 := by omega
  subst m
  exact order291

end W866.RulerEnvelope
