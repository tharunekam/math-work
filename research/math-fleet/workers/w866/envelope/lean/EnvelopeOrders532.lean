import EnvelopeBases64
import EnvelopeBases72

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order532 : 532 ≤ capacity ((532 - gainAt 532) ^ 2) :=
  order_of_certificate (m := 532) (gain := gainAt 532) (xs := marks baseBose541 292680 491 478 532) (by decide +kernel)

private theorem order533 : 533 ≤ capacity ((533 - gainAt 533) ^ 2) :=
  order_of_certificate (m := 533) (gain := gainAt 533) (xs := marks baseBose541 292680 491 477 533) (by decide +kernel)

private theorem order534 : 534 ≤ capacity ((534 - gainAt 534) ^ 2) :=
  order_of_certificate (m := 534) (gain := gainAt 534) (xs := marks baseBose541 292680 1151 339 534) (by decide +kernel)

private theorem order535 : 535 ≤ capacity ((535 - gainAt 535) ^ 2) :=
  order_of_certificate (m := 535) (gain := gainAt 535) (xs := marks baseBose541 292680 377 337 535) (by decide +kernel)

private theorem order536 : 536 ≤ capacity ((536 - gainAt 536) ^ 2) :=
  order_of_certificate (m := 536) (gain := gainAt 536) (xs := marks baseBose541 292680 377 337 536) (by decide +kernel)

private theorem order537 : 537 ≤ capacity ((537 - gainAt 537) ^ 2) :=
  order_of_certificate (m := 537) (gain := gainAt 537) (xs := marks baseBose541 292680 377 338 537) (by decide +kernel)

private theorem order538 : 538 ≤ capacity ((538 - gainAt 538) ^ 2) :=
  order_of_certificate (m := 538) (gain := gainAt 538) (xs := marks baseBose541 292680 77 51 538) (by decide +kernel)

private theorem order539 : 539 ≤ capacity ((539 - gainAt 539) ^ 2) :=
  order_of_certificate (m := 539) (gain := gainAt 539) (xs := marks baseBose541 292680 263 480 539) (by decide +kernel)

private theorem order540 : 540 ≤ capacity ((540 - gainAt 540) ^ 2) :=
  order_of_certificate (m := 540) (gain := gainAt 540) (xs := marks baseBose541 292680 77 49 540) (by decide +kernel)

private theorem order541 : 541 ≤ capacity ((541 - gainAt 541) ^ 2) :=
  order_of_certificate (m := 541) (gain := gainAt 541) (xs := marks baseBose547 299208 1 53 541) (by decide +kernel)

private theorem order542 : 542 ≤ capacity ((542 - gainAt 542) ^ 2) :=
  order_of_certificate (m := 542) (gain := gainAt 542) (xs := marks baseBose547 299208 1 53 542) (by decide +kernel)

private theorem order543 : 543 ≤ capacity ((543 - gainAt 543) ^ 2) :=
  order_of_certificate (m := 543) (gain := gainAt 543) (xs := marks baseBose547 299208 1 51 543) (by decide +kernel)

theorem range532 (m : ℕ) (hl : 532 ≤ m) (hh : m ≤ 543) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq532 : m = 532
  · subst m; exact order532
  by_cases eq533 : m = 533
  · subst m; exact order533
  by_cases eq534 : m = 534
  · subst m; exact order534
  by_cases eq535 : m = 535
  · subst m; exact order535
  by_cases eq536 : m = 536
  · subst m; exact order536
  by_cases eq537 : m = 537
  · subst m; exact order537
  by_cases eq538 : m = 538
  · subst m; exact order538
  by_cases eq539 : m = 539
  · subst m; exact order539
  by_cases eq540 : m = 540
  · subst m; exact order540
  by_cases eq541 : m = 541
  · subst m; exact order541
  by_cases eq542 : m = 542
  · subst m; exact order542
  have eq : m = 543 := by omega
  subst m
  exact order543

end W866.RulerEnvelope
