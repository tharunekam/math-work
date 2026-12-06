import GainBases577

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order580 : 580 ≤ capacity ((580-3)^2) :=
  capacity_of_certificate 580 (marks base587 344568 5 295 580) (by decide +kernel)

private theorem order581 : 581 ≤ capacity ((581-3)^2) :=
  capacity_of_certificate 581 (marks base587 344568 1 227 581) (by decide +kernel)

private theorem order582 : 582 ≤ capacity ((582-3)^2) :=
  capacity_of_certificate 582 (marks base587 344568 1 226 582) (by decide +kernel)

private theorem order583 : 583 ≤ capacity ((583-3)^2) :=
  capacity_of_certificate 583 (marks base587 344568 5 295 583) (by decide +kernel)

private theorem order584 : 584 ≤ capacity ((584-3)^2) :=
  capacity_of_certificate 584 (marks base587 344568 1 224 584) (by decide +kernel)

private theorem order585 : 585 ≤ capacity ((585-3)^2) :=
  capacity_of_certificate 585 (marks base587 344568 1 223 585) (by decide +kernel)

private theorem order586 : 586 ≤ capacity ((586-3)^2) :=
  capacity_of_certificate 586 (marks base587 344568 1 222 586) (by decide +kernel)

private theorem order587 : 587 ≤ capacity ((587-3)^2) :=
  capacity_of_certificate 587 (marks base593 351648 1 400 587) (by decide +kernel)

private theorem order588 : 588 ≤ capacity ((588-3)^2) :=
  capacity_of_certificate 588 (marks base593 351648 1 399 588) (by decide +kernel)

private theorem order589 : 589 ≤ capacity ((589-3)^2) :=
  capacity_of_certificate 589 (marks base593 351648 1 400 589) (by decide +kernel)

private theorem order590 : 590 ≤ capacity ((590-3)^2) :=
  capacity_of_certificate 590 (marks base593 351648 1 400 590) (by decide +kernel)

private theorem order591 : 591 ≤ capacity ((591-3)^2) :=
  capacity_of_certificate 591 (marks base593 351648 1 399 591) (by decide +kernel)

theorem range580 (m : ℕ) (hl : 580 ≤ m) (hh : m ≤ 591) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e580 : m = 580
  · subst m; exact order580
  by_cases e581 : m = 581
  · subst m; exact order581
  by_cases e582 : m = 582
  · subst m; exact order582
  by_cases e583 : m = 583
  · subst m; exact order583
  by_cases e584 : m = 584
  · subst m; exact order584
  by_cases e585 : m = 585
  · subst m; exact order585
  by_cases e586 : m = 586
  · subst m; exact order586
  by_cases e587 : m = 587
  · subst m; exact order587
  by_cases e588 : m = 588
  · subst m; exact order588
  by_cases e589 : m = 589
  · subst m; exact order589
  by_cases e590 : m = 590
  · subst m; exact order590
  have e : m = 591 := by omega
  subst m
  exact order591

end W866.GainThree
