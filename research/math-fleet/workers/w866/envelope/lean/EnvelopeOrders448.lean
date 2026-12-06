import EnvelopeBases56

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order448 : 448 ≤ capacity ((448 - gainAt 448) ^ 2) :=
  order_of_certificate (m := 448) (gain := gainAt 448) (xs := marks baseBose449 201600 13 242 448) (by decide +kernel)

private theorem order449 : 449 ≤ capacity ((449 - gainAt 449) ^ 2) :=
  order_of_certificate (m := 449) (gain := gainAt 449) (xs := marks baseBose457 208848 43 208 449) (by decide +kernel)

private theorem order450 : 450 ≤ capacity ((450 - gainAt 450) ^ 2) :=
  order_of_certificate (m := 450) (gain := gainAt 450) (xs := marks baseBose457 208848 43 207 450) (by decide +kernel)

private theorem order451 : 451 ≤ capacity ((451 - gainAt 451) ^ 2) :=
  order_of_certificate (m := 451) (gain := gainAt 451) (xs := marks baseBose457 208848 43 206 451) (by decide +kernel)

private theorem order452 : 452 ≤ capacity ((452 - gainAt 452) ^ 2) :=
  order_of_certificate (m := 452) (gain := gainAt 452) (xs := marks baseBose457 208848 5 252 452) (by decide +kernel)

private theorem order453 : 453 ≤ capacity ((453 - gainAt 453) ^ 2) :=
  order_of_certificate (m := 453) (gain := gainAt 453) (xs := marks baseBose457 208848 1 92 453) (by decide +kernel)

private theorem order454 : 454 ≤ capacity ((454 - gainAt 454) ^ 2) :=
  order_of_certificate (m := 454) (gain := gainAt 454) (xs := marks baseBose457 208848 5 251 454) (by decide +kernel)

private theorem order455 : 455 ≤ capacity ((455 - gainAt 455) ^ 2) :=
  order_of_certificate (m := 455) (gain := gainAt 455) (xs := marks baseBose457 208848 43 202 455) (by decide +kernel)

private theorem order456 : 456 ≤ capacity ((456 - gainAt 456) ^ 2) :=
  order_of_certificate (m := 456) (gain := gainAt 456) (xs := marks baseBose457 208848 43 201 456) (by decide +kernel)

private theorem order457 : 457 ≤ capacity ((457 - gainAt 457) ^ 2) :=
  order_of_certificate (m := 457) (gain := gainAt 457) (xs := marks baseBose457 208848 43 201 457) (by decide +kernel)

private theorem order458 : 458 ≤ capacity ((458 - gainAt 458) ^ 2) :=
  order_of_certificate (m := 458) (gain := gainAt 458) (xs := marks baseBose463 214368 241 378 458) (by decide +kernel)

private theorem order459 : 459 ≤ capacity ((459 - gainAt 459) ^ 2) :=
  order_of_certificate (m := 459) (gain := gainAt 459) (xs := marks baseBose463 214368 241 377 459) (by decide +kernel)

theorem range448 (m : ℕ) (hl : 448 ≤ m) (hh : m ≤ 459) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq448 : m = 448
  · subst m; exact order448
  by_cases eq449 : m = 449
  · subst m; exact order449
  by_cases eq450 : m = 450
  · subst m; exact order450
  by_cases eq451 : m = 451
  · subst m; exact order451
  by_cases eq452 : m = 452
  · subst m; exact order452
  by_cases eq453 : m = 453
  · subst m; exact order453
  by_cases eq454 : m = 454
  · subst m; exact order454
  by_cases eq455 : m = 455
  · subst m; exact order455
  by_cases eq456 : m = 456
  · subst m; exact order456
  by_cases eq457 : m = 457
  · subst m; exact order457
  by_cases eq458 : m = 458
  · subst m; exact order458
  have eq : m = 459 := by omega
  subst m
  exact order459

end W866.RulerEnvelope
