import GainBases521

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order556 : 556 ≤ capacity ((556-3)^2) :=
  capacity_of_certificate 556 (marks base557 310248 5 149 556) (by decide +kernel)

private theorem order557 : 557 ≤ capacity ((557-3)^2) :=
  capacity_of_certificate 557 (marks base557 310248 1 0 557) (by decide +kernel)

private theorem order558 : 558 ≤ capacity ((558-3)^2) :=
  capacity_of_certificate 558 (marks base563 316968 7 6 558) (by decide +kernel)

private theorem order559 : 559 ≤ capacity ((559-3)^2) :=
  capacity_of_certificate 559 (marks base563 316968 1 228 559) (by decide +kernel)

private theorem order560 : 560 ≤ capacity ((560-3)^2) :=
  capacity_of_certificate 560 (marks base563 316968 1 228 560) (by decide +kernel)

private theorem order561 : 561 ≤ capacity ((561-3)^2) :=
  capacity_of_certificate 561 (marks base563 316968 1 13 561) (by decide +kernel)

private theorem order562 : 562 ≤ capacity ((562-3)^2) :=
  capacity_of_certificate 562 (marks base563 316968 1 12 562) (by decide +kernel)

private theorem order563 : 563 ≤ capacity ((563-3)^2) :=
  capacity_of_certificate 563 (marks base563 316968 1 11 563) (by decide +kernel)

private theorem order564 : 564 ≤ capacity ((564-3)^2) :=
  capacity_of_certificate 564 (marks base569 323760 7 347 564) (by decide +kernel)

private theorem order565 : 565 ≤ capacity ((565-3)^2) :=
  capacity_of_certificate 565 (marks base569 323760 1 107 565) (by decide +kernel)

private theorem order566 : 566 ≤ capacity ((566-3)^2) :=
  capacity_of_certificate 566 (marks base569 323760 1 106 566) (by decide +kernel)

private theorem order567 : 567 ≤ capacity ((567-3)^2) :=
  capacity_of_certificate 567 (marks base569 323760 1 125 567) (by decide +kernel)

theorem range556 (m : ℕ) (hl : 556 ≤ m) (hh : m ≤ 567) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e556 : m = 556
  · subst m; exact order556
  by_cases e557 : m = 557
  · subst m; exact order557
  by_cases e558 : m = 558
  · subst m; exact order558
  by_cases e559 : m = 559
  · subst m; exact order559
  by_cases e560 : m = 560
  · subst m; exact order560
  by_cases e561 : m = 561
  · subst m; exact order561
  by_cases e562 : m = 562
  · subst m; exact order562
  by_cases e563 : m = 563
  · subst m; exact order563
  by_cases e564 : m = 564
  · subst m; exact order564
  by_cases e565 : m = 565
  · subst m; exact order565
  by_cases e566 : m = 566
  · subst m; exact order566
  have e : m = 567 := by omega
  subst m
  exact order567

end W866.GainThree
