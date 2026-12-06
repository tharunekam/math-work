import EnvelopeBases40

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order364 : 364 ≤ capacity ((364 - gainAt 364) ^ 2) :=
  order_of_certificate (m := 364) (gain := gainAt 364) (xs := marks baseBose367 134688 139 279 364) (by decide +kernel)

private theorem order365 : 365 ≤ capacity ((365 - gainAt 365) ^ 2) :=
  order_of_certificate (m := 365) (gain := gainAt 365) (xs := marks baseBose367 134688 289 116 365) (by decide +kernel)

private theorem order366 : 366 ≤ capacity ((366 - gainAt 366) ^ 2) :=
  order_of_certificate (m := 366) (gain := gainAt 366) (xs := marks baseBose367 134688 289 115 366) (by decide +kernel)

private theorem order367 : 367 ≤ capacity ((367 - gainAt 367) ^ 2) :=
  order_of_certificate (m := 367) (gain := gainAt 367) (xs := marks baseBose367 134688 139 279 367) (by decide +kernel)

private theorem order368 : 368 ≤ capacity ((368 - gainAt 368) ^ 2) :=
  order_of_certificate (m := 368) (gain := gainAt 368) (xs := marks baseBose373 139128 881 292 368) (by decide +kernel)

private theorem order369 : 369 ≤ capacity ((369 - gainAt 369) ^ 2) :=
  order_of_certificate (m := 369) (gain := gainAt 369) (xs := marks baseBose373 139128 277 56 369) (by decide +kernel)

private theorem order370 : 370 ≤ capacity ((370 - gainAt 370) ^ 2) :=
  order_of_certificate (m := 370) (gain := gainAt 370) (xs := marks baseBose373 139128 511 199 370) (by decide +kernel)

private theorem order371 : 371 ≤ capacity ((371 - gainAt 371) ^ 2) :=
  order_of_certificate (m := 371) (gain := gainAt 371) (xs := marks baseBose373 139128 389 332 371) (by decide +kernel)

private theorem order372 : 372 ≤ capacity ((372 - gainAt 372) ^ 2) :=
  order_of_certificate (m := 372) (gain := gainAt 372) (xs := marks baseBose373 139128 133 333 372) (by decide +kernel)

private theorem order373 : 373 ≤ capacity ((373 - gainAt 373) ^ 2) :=
  order_of_certificate (m := 373) (gain := gainAt 373) (xs := marks baseBose373 139128 37 93 373) (by decide +kernel)

private theorem order374 : 374 ≤ capacity ((374 - gainAt 374) ^ 2) :=
  order_of_certificate (m := 374) (gain := gainAt 374) (xs := marks baseBose379 143640 1033 182 374) (by decide +kernel)

private theorem order375 : 375 ≤ capacity ((375 - gainAt 375) ^ 2) :=
  order_of_certificate (m := 375) (gain := gainAt 375) (xs := marks baseBose379 143640 1033 181 375) (by decide +kernel)

theorem range364 (m : ℕ) (hl : 364 ≤ m) (hh : m ≤ 375) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq364 : m = 364
  · subst m; exact order364
  by_cases eq365 : m = 365
  · subst m; exact order365
  by_cases eq366 : m = 366
  · subst m; exact order366
  by_cases eq367 : m = 367
  · subst m; exact order367
  by_cases eq368 : m = 368
  · subst m; exact order368
  by_cases eq369 : m = 369
  · subst m; exact order369
  by_cases eq370 : m = 370
  · subst m; exact order370
  by_cases eq371 : m = 371
  · subst m; exact order371
  by_cases eq372 : m = 372
  · subst m; exact order372
  by_cases eq373 : m = 373
  · subst m; exact order373
  by_cases eq374 : m = 374
  · subst m; exact order374
  have eq : m = 375 := by omega
  subst m
  exact order375

end W866.RulerEnvelope
