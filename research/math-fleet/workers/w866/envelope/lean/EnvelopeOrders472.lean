import EnvelopeBases56
import EnvelopeBases64

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order472 : 472 ≤ capacity ((472 - gainAt 472) ^ 2) :=
  order_of_certificate (m := 472) (gain := gainAt 472) (xs := marks baseBose479 229440 41 461 472) (by decide +kernel)

private theorem order473 : 473 ≤ capacity ((473 - gainAt 473) ^ 2) :=
  order_of_certificate (m := 473) (gain := gainAt 473) (xs := marks baseBose479 229440 41 459 473) (by decide +kernel)

private theorem order474 : 474 ≤ capacity ((474 - gainAt 474) ^ 2) :=
  order_of_certificate (m := 474) (gain := gainAt 474) (xs := marks baseBose479 229440 41 459 474) (by decide +kernel)

private theorem order475 : 475 ≤ capacity ((475 - gainAt 475) ^ 2) :=
  order_of_certificate (m := 475) (gain := gainAt 475) (xs := marks baseBose479 229440 41 459 475) (by decide +kernel)

private theorem order476 : 476 ≤ capacity ((476 - gainAt 476) ^ 2) :=
  order_of_certificate (m := 476) (gain := gainAt 476) (xs := marks baseBose479 229440 41 457 476) (by decide +kernel)

private theorem order477 : 477 ≤ capacity ((477 - gainAt 477) ^ 2) :=
  order_of_certificate (m := 477) (gain := gainAt 477) (xs := marks baseBose479 229440 41 457 477) (by decide +kernel)

private theorem order478 : 478 ≤ capacity ((478 - gainAt 478) ^ 2) :=
  order_of_certificate (m := 478) (gain := gainAt 478) (xs := marks baseBose479 229440 17 121 478) (by decide +kernel)

private theorem order479 : 479 ≤ capacity ((479 - gainAt 479) ^ 2) :=
  order_of_certificate (m := 479) (gain := gainAt 479) (xs := marks baseBose479 229440 23 383 479) (by decide +kernel)

private theorem order480 : 480 ≤ capacity ((480 - gainAt 480) ^ 2) :=
  order_of_certificate (m := 480) (gain := gainAt 480) (xs := marks baseBose487 237168 121 471 480) (by decide +kernel)

private theorem order481 : 481 ≤ capacity ((481 - gainAt 481) ^ 2) :=
  order_of_certificate (m := 481) (gain := gainAt 481) (xs := marks baseBose491 241080 143 113 481) (by decide +kernel)

private theorem order482 : 482 ≤ capacity ((482 - gainAt 482) ^ 2) :=
  order_of_certificate (m := 482) (gain := gainAt 482) (xs := marks baseBose487 237168 121 471 482) (by decide +kernel)

private theorem order483 : 483 ≤ capacity ((483 - gainAt 483) ^ 2) :=
  order_of_certificate (m := 483) (gain := gainAt 483) (xs := marks baseBose491 241080 143 111 483) (by decide +kernel)

theorem range472 (m : ℕ) (hl : 472 ≤ m) (hh : m ≤ 483) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq472 : m = 472
  · subst m; exact order472
  by_cases eq473 : m = 473
  · subst m; exact order473
  by_cases eq474 : m = 474
  · subst m; exact order474
  by_cases eq475 : m = 475
  · subst m; exact order475
  by_cases eq476 : m = 476
  · subst m; exact order476
  by_cases eq477 : m = 477
  · subst m; exact order477
  by_cases eq478 : m = 478
  · subst m; exact order478
  by_cases eq479 : m = 479
  · subst m; exact order479
  by_cases eq480 : m = 480
  · subst m; exact order480
  by_cases eq481 : m = 481
  · subst m; exact order481
  by_cases eq482 : m = 482
  · subst m; exact order482
  have eq : m = 483 := by omega
  subst m
  exact order483

end W866.RulerEnvelope
