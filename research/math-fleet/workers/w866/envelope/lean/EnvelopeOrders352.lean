import EnvelopeBases40

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order352 : 352 ≤ capacity ((352 - gainAt 352) ^ 2) :=
  order_of_certificate (m := 352) (gain := gainAt 352) (xs := marks baseBose353 124608 103 219 352) (by decide +kernel)

private theorem order353 : 353 ≤ capacity ((353 - gainAt 353) ^ 2) :=
  order_of_certificate (m := 353) (gain := gainAt 353) (xs := marks baseBose353 124608 103 219 353) (by decide +kernel)

private theorem order354 : 354 ≤ capacity ((354 - gainAt 354) ^ 2) :=
  order_of_certificate (m := 354) (gain := gainAt 354) (xs := marks baseBose359 128880 197 102 354) (by decide +kernel)

private theorem order355 : 355 ≤ capacity ((355 - gainAt 355) ^ 2) :=
  order_of_certificate (m := 355) (gain := gainAt 355) (xs := marks baseBose359 128880 227 140 355) (by decide +kernel)

private theorem order356 : 356 ≤ capacity ((356 - gainAt 356) ^ 2) :=
  order_of_certificate (m := 356) (gain := gainAt 356) (xs := marks baseBose359 128880 227 139 356) (by decide +kernel)

private theorem order357 : 357 ≤ capacity ((357 - gainAt 357) ^ 2) :=
  order_of_certificate (m := 357) (gain := gainAt 357) (xs := marks baseBose359 128880 227 137 357) (by decide +kernel)

private theorem order358 : 358 ≤ capacity ((358 - gainAt 358) ^ 2) :=
  order_of_certificate (m := 358) (gain := gainAt 358) (xs := marks baseBose359 128880 91 287 358) (by decide +kernel)

private theorem order359 : 359 ≤ capacity ((359 - gainAt 359) ^ 2) :=
  order_of_certificate (m := 359) (gain := gainAt 359) (xs := marks baseBose359 128880 91 287 359) (by decide +kernel)

private theorem order360 : 360 ≤ capacity ((360 - gainAt 360) ^ 2) :=
  order_of_certificate (m := 360) (gain := gainAt 360) (xs := marks baseBose367 134688 1043 177 360) (by decide +kernel)

private theorem order361 : 361 ≤ capacity ((361 - gainAt 361) ^ 2) :=
  order_of_certificate (m := 361) (gain := gainAt 361) (xs := marks baseBose367 134688 445 354 361) (by decide +kernel)

private theorem order362 : 362 ≤ capacity ((362 - gainAt 362) ^ 2) :=
  order_of_certificate (m := 362) (gain := gainAt 362) (xs := marks baseBose367 134688 445 354 362) (by decide +kernel)

private theorem order363 : 363 ≤ capacity ((363 - gainAt 363) ^ 2) :=
  order_of_certificate (m := 363) (gain := gainAt 363) (xs := marks baseBose373 139128 409 227 363) (by decide +kernel)

theorem range352 (m : ℕ) (hl : 352 ≤ m) (hh : m ≤ 363) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq352 : m = 352
  · subst m; exact order352
  by_cases eq353 : m = 353
  · subst m; exact order353
  by_cases eq354 : m = 354
  · subst m; exact order354
  by_cases eq355 : m = 355
  · subst m; exact order355
  by_cases eq356 : m = 356
  · subst m; exact order356
  by_cases eq357 : m = 357
  · subst m; exact order357
  by_cases eq358 : m = 358
  · subst m; exact order358
  by_cases eq359 : m = 359
  · subst m; exact order359
  by_cases eq360 : m = 360
  · subst m; exact order360
  by_cases eq361 : m = 361
  · subst m; exact order361
  by_cases eq362 : m = 362
  · subst m; exact order362
  have eq : m = 363 := by omega
  subst m
  exact order363

end W866.RulerEnvelope
