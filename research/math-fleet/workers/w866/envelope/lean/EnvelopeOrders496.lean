import EnvelopeBases64

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order496 : 496 ≤ capacity ((496 - gainAt 496) ^ 2) :=
  order_of_certificate (m := 496) (gain := gainAt 496) (xs := marks baseBose499 249000 91 263 496) (by decide +kernel)

private theorem order497 : 497 ≤ capacity ((497 - gainAt 497) ^ 2) :=
  order_of_certificate (m := 497) (gain := gainAt 497) (xs := marks baseBose499 249000 49 492 497) (by decide +kernel)

private theorem order498 : 498 ≤ capacity ((498 - gainAt 498) ^ 2) :=
  order_of_certificate (m := 498) (gain := gainAt 498) (xs := marks baseBose499 249000 91 263 498) (by decide +kernel)

private theorem order499 : 499 ≤ capacity ((499 - gainAt 499) ^ 2) :=
  order_of_certificate (m := 499) (gain := gainAt 499) (xs := marks baseBose499 249000 19 46 499) (by decide +kernel)

private theorem order500 : 500 ≤ capacity ((500 - gainAt 500) ^ 2) :=
  order_of_certificate (m := 500) (gain := gainAt 500) (xs := marks baseBose503 253008 5 173 500) (by decide +kernel)

private theorem order501 : 501 ≤ capacity ((501 - gainAt 501) ^ 2) :=
  order_of_certificate (m := 501) (gain := gainAt 501) (xs := marks baseBose503 253008 5 173 501) (by decide +kernel)

private theorem order502 : 502 ≤ capacity ((502 - gainAt 502) ^ 2) :=
  order_of_certificate (m := 502) (gain := gainAt 502) (xs := marks baseBose503 253008 5 173 502) (by decide +kernel)

private theorem order503 : 503 ≤ capacity ((503 - gainAt 503) ^ 2) :=
  order_of_certificate (m := 503) (gain := gainAt 503) (xs := marks baseBose503 253008 67 287 503) (by decide +kernel)

private theorem order504 : 504 ≤ capacity ((504 - gainAt 504) ^ 2) :=
  order_of_certificate (m := 504) (gain := gainAt 504) (xs := marks baseBose509 259080 239 86 504) (by decide +kernel)

private theorem order505 : 505 ≤ capacity ((505 - gainAt 505) ^ 2) :=
  order_of_certificate (m := 505) (gain := gainAt 505) (xs := marks baseBose509 259080 239 85 505) (by decide +kernel)

private theorem order506 : 506 ≤ capacity ((506 - gainAt 506) ^ 2) :=
  order_of_certificate (m := 506) (gain := gainAt 506) (xs := marks baseBose509 259080 13 16 506) (by decide +kernel)

private theorem order507 : 507 ≤ capacity ((507 - gainAt 507) ^ 2) :=
  order_of_certificate (m := 507) (gain := gainAt 507) (xs := marks baseBose509 259080 13 16 507) (by decide +kernel)

theorem range496 (m : ℕ) (hl : 496 ≤ m) (hh : m ≤ 507) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq496 : m = 496
  · subst m; exact order496
  by_cases eq497 : m = 497
  · subst m; exact order497
  by_cases eq498 : m = 498
  · subst m; exact order498
  by_cases eq499 : m = 499
  · subst m; exact order499
  by_cases eq500 : m = 500
  · subst m; exact order500
  by_cases eq501 : m = 501
  · subst m; exact order501
  by_cases eq502 : m = 502
  · subst m; exact order502
  by_cases eq503 : m = 503
  · subst m; exact order503
  by_cases eq504 : m = 504
  · subst m; exact order504
  by_cases eq505 : m = 505
  · subst m; exact order505
  by_cases eq506 : m = 506
  · subst m; exact order506
  have eq : m = 507 := by omega
  subst m
  exact order507

end W866.RulerEnvelope
