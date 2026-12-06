import EnvelopeBases72

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order580 : 580 ≤ capacity ((580 - gainAt 580) ^ 2) :=
  order_of_certificate (m := 580) (gain := gainAt 580) (xs := marks baseBose587 344568 65 265 580) (by decide +kernel)

private theorem order581 : 581 ≤ capacity ((581 - gainAt 581) ^ 2) :=
  order_of_certificate (m := 581) (gain := gainAt 581) (xs := marks baseBose587 344568 65 265 581) (by decide +kernel)

private theorem order582 : 582 ≤ capacity ((582 - gainAt 582) ^ 2) :=
  order_of_certificate (m := 582) (gain := gainAt 582) (xs := marks baseBose587 344568 65 265 582) (by decide +kernel)

private theorem order583 : 583 ≤ capacity ((583 - gainAt 583) ^ 2) :=
  order_of_certificate (m := 583) (gain := gainAt 583) (xs := marks baseBose587 344568 65 265 583) (by decide +kernel)

private theorem order584 : 584 ≤ capacity ((584 - gainAt 584) ^ 2) :=
  order_of_certificate (m := 584) (gain := gainAt 584) (xs := marks baseBose587 344568 65 266 584) (by decide +kernel)

private theorem order585 : 585 ≤ capacity ((585 - gainAt 585) ^ 2) :=
  order_of_certificate (m := 585) (gain := gainAt 585) (xs := marks baseBose587 344568 65 265 585) (by decide +kernel)

private theorem order586 : 586 ≤ capacity ((586 - gainAt 586) ^ 2) :=
  order_of_certificate (m := 586) (gain := gainAt 586) (xs := marks baseBose587 344568 65 265 586) (by decide +kernel)

private theorem order587 : 587 ≤ capacity ((587 - gainAt 587) ^ 2) :=
  order_of_certificate (m := 587) (gain := gainAt 587) (xs := marks baseBose587 344568 5 295 587) (by decide +kernel)

private theorem order588 : 588 ≤ capacity ((588 - gainAt 588) ^ 2) :=
  order_of_certificate (m := 588) (gain := gainAt 588) (xs := marks baseBose593 351648 191 443 588) (by decide +kernel)

private theorem order589 : 589 ≤ capacity ((589 - gainAt 589) ^ 2) :=
  order_of_certificate (m := 589) (gain := gainAt 589) (xs := marks baseBose593 351648 191 442 589) (by decide +kernel)

private theorem order590 : 590 ≤ capacity ((590 - gainAt 590) ^ 2) :=
  order_of_certificate (m := 590) (gain := gainAt 590) (xs := marks baseBose593 351648 1 400 590) (by decide +kernel)

private theorem order591 : 591 ≤ capacity ((591 - gainAt 591) ^ 2) :=
  order_of_certificate (m := 591) (gain := gainAt 591) (xs := marks baseBose593 351648 1 399 591) (by decide +kernel)

theorem range580 (m : ℕ) (hl : 580 ≤ m) (hh : m ≤ 591) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq580 : m = 580
  · subst m; exact order580
  by_cases eq581 : m = 581
  · subst m; exact order581
  by_cases eq582 : m = 582
  · subst m; exact order582
  by_cases eq583 : m = 583
  · subst m; exact order583
  by_cases eq584 : m = 584
  · subst m; exact order584
  by_cases eq585 : m = 585
  · subst m; exact order585
  by_cases eq586 : m = 586
  · subst m; exact order586
  by_cases eq587 : m = 587
  · subst m; exact order587
  by_cases eq588 : m = 588
  · subst m; exact order588
  by_cases eq589 : m = 589
  · subst m; exact order589
  by_cases eq590 : m = 590
  · subst m; exact order590
  have eq : m = 591 := by omega
  subst m
  exact order591

end W866.RulerEnvelope
