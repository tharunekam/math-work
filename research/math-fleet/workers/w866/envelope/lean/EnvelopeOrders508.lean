import EnvelopeBases64

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order508 : 508 ≤ capacity ((508 - gainAt 508) ^ 2) :=
  order_of_certificate (m := 508) (gain := gainAt 508) (xs := marks baseBose509 259080 13 15 508) (by decide +kernel)

private theorem order509 : 509 ≤ capacity ((509 - gainAt 509) ^ 2) :=
  order_of_certificate (m := 509) (gain := gainAt 509) (xs := marks baseBose509 259080 239 81 509) (by decide +kernel)

private theorem order510 : 510 ≤ capacity ((510 - gainAt 510) ^ 2) :=
  order_of_certificate (m := 510) (gain := gainAt 510) (xs := marks baseBose521 271440 713 485 510) (by decide +kernel)

private theorem order511 : 511 ≤ capacity ((511 - gainAt 511) ^ 2) :=
  order_of_certificate (m := 511) (gain := gainAt 511) (xs := marks baseBose521 271440 629 342 511) (by decide +kernel)

private theorem order512 : 512 ≤ capacity ((512 - gainAt 512) ^ 2) :=
  order_of_certificate (m := 512) (gain := gainAt 512) (xs := marks baseBose521 271440 181 223 512) (by decide +kernel)

private theorem order513 : 513 ≤ capacity ((513 - gainAt 513) ^ 2) :=
  order_of_certificate (m := 513) (gain := gainAt 513) (xs := marks baseBose521 271440 181 223 513) (by decide +kernel)

private theorem order514 : 514 ≤ capacity ((514 - gainAt 514) ^ 2) :=
  order_of_certificate (m := 514) (gain := gainAt 514) (xs := marks baseBose521 271440 181 223 514) (by decide +kernel)

private theorem order515 : 515 ≤ capacity ((515 - gainAt 515) ^ 2) :=
  order_of_certificate (m := 515) (gain := gainAt 515) (xs := marks baseBose521 271440 313 155 515) (by decide +kernel)

private theorem order516 : 516 ≤ capacity ((516 - gainAt 516) ^ 2) :=
  order_of_certificate (m := 516) (gain := gainAt 516) (xs := marks baseBose523 273528 613 278 516) (by decide +kernel)

private theorem order517 : 517 ≤ capacity ((517 - gainAt 517) ^ 2) :=
  order_of_certificate (m := 517) (gain := gainAt 517) (xs := marks baseBose521 271440 181 219 517) (by decide +kernel)

private theorem order518 : 518 ≤ capacity ((518 - gainAt 518) ^ 2) :=
  order_of_certificate (m := 518) (gain := gainAt 518) (xs := marks baseBose523 273528 109 374 518) (by decide +kernel)

private theorem order519 : 519 ≤ capacity ((519 - gainAt 519) ^ 2) :=
  order_of_certificate (m := 519) (gain := gainAt 519) (xs := marks baseBose521 271440 37 105 519) (by decide +kernel)

theorem range508 (m : ℕ) (hl : 508 ≤ m) (hh : m ≤ 519) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq508 : m = 508
  · subst m; exact order508
  by_cases eq509 : m = 509
  · subst m; exact order509
  by_cases eq510 : m = 510
  · subst m; exact order510
  by_cases eq511 : m = 511
  · subst m; exact order511
  by_cases eq512 : m = 512
  · subst m; exact order512
  by_cases eq513 : m = 513
  · subst m; exact order513
  by_cases eq514 : m = 514
  · subst m; exact order514
  by_cases eq515 : m = 515
  · subst m; exact order515
  by_cases eq516 : m = 516
  · subst m; exact order516
  by_cases eq517 : m = 517
  · subst m; exact order517
  by_cases eq518 : m = 518
  · subst m; exact order518
  have eq : m = 519 := by omega
  subst m
  exact order519

end W866.RulerEnvelope
