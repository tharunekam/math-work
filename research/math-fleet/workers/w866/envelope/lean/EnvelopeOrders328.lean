import EnvelopeBases40

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order328 : 328 ≤ capacity ((328 - gainAt 328) ^ 2) :=
  order_of_certificate (m := 328) (gain := gainAt 328) (xs := marks baseBose331 109560 943 47 328) (by decide +kernel)

private theorem order329 : 329 ≤ capacity ((329 - gainAt 329) ^ 2) :=
  order_of_certificate (m := 329) (gain := gainAt 329) (xs := marks baseBose331 109560 173 273 329) (by decide +kernel)

private theorem order330 : 330 ≤ capacity ((330 - gainAt 330) ^ 2) :=
  order_of_certificate (m := 330) (gain := gainAt 330) (xs := marks baseBose337 113568 355 238 330) (by decide +kernel)

private theorem order331 : 331 ≤ capacity ((331 - gainAt 331) ^ 2) :=
  order_of_certificate (m := 331) (gain := gainAt 331) (xs := marks baseBose337 113568 355 237 331) (by decide +kernel)

private theorem order332 : 332 ≤ capacity ((332 - gainAt 332) ^ 2) :=
  order_of_certificate (m := 332) (gain := gainAt 332) (xs := marks baseBose337 113568 1397 281 332) (by decide +kernel)

private theorem order333 : 333 ≤ capacity ((333 - gainAt 333) ^ 2) :=
  order_of_certificate (m := 333) (gain := gainAt 333) (xs := marks baseBose337 113568 1397 280 333) (by decide +kernel)

private theorem order334 : 334 ≤ capacity ((334 - gainAt 334) ^ 2) :=
  order_of_certificate (m := 334) (gain := gainAt 334) (xs := marks baseBose337 113568 1675 39 334) (by decide +kernel)

private theorem order335 : 335 ≤ capacity ((335 - gainAt 335) ^ 2) :=
  order_of_certificate (m := 335) (gain := gainAt 335) (xs := marks baseBose337 113568 583 227 335) (by decide +kernel)

private theorem order336 : 336 ≤ capacity ((336 - gainAt 336) ^ 2) :=
  order_of_certificate (m := 336) (gain := gainAt 336) (xs := marks baseBose337 113568 67 15 336) (by decide +kernel)

private theorem order337 : 337 ≤ capacity ((337 - gainAt 337) ^ 2) :=
  order_of_certificate (m := 337) (gain := gainAt 337) (xs := marks baseBose337 113568 229 140 337) (by decide +kernel)

private theorem order338 : 338 ≤ capacity ((338 - gainAt 338) ^ 2) :=
  order_of_certificate (m := 338) (gain := gainAt 338) (xs := marks baseBose347 120408 1163 179 338) (by decide +kernel)

private theorem order339 : 339 ≤ capacity ((339 - gainAt 339) ^ 2) :=
  order_of_certificate (m := 339) (gain := gainAt 339) (xs := marks baseBose347 120408 1163 179 339) (by decide +kernel)

theorem range328 (m : ℕ) (hl : 328 ≤ m) (hh : m ≤ 339) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq328 : m = 328
  · subst m; exact order328
  by_cases eq329 : m = 329
  · subst m; exact order329
  by_cases eq330 : m = 330
  · subst m; exact order330
  by_cases eq331 : m = 331
  · subst m; exact order331
  by_cases eq332 : m = 332
  · subst m; exact order332
  by_cases eq333 : m = 333
  · subst m; exact order333
  by_cases eq334 : m = 334
  · subst m; exact order334
  by_cases eq335 : m = 335
  · subst m; exact order335
  by_cases eq336 : m = 336
  · subst m; exact order336
  by_cases eq337 : m = 337
  · subst m; exact order337
  by_cases eq338 : m = 338
  · subst m; exact order338
  have eq : m = 339 := by omega
  subst m
  exact order339

end W866.RulerEnvelope
