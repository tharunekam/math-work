import EnvelopeBases72

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order556 : 556 ≤ capacity ((556 - gainAt 556) ^ 2) :=
  order_of_certificate (m := 556) (gain := gainAt 556) (xs := marks baseBose557 310248 59 175 556) (by decide +kernel)

private theorem order557 : 557 ≤ capacity ((557 - gainAt 557) ^ 2) :=
  order_of_certificate (m := 557) (gain := gainAt 557) (xs := marks baseBose557 310248 323 476 557) (by decide +kernel)

private theorem order558 : 558 ≤ capacity ((558 - gainAt 558) ^ 2) :=
  order_of_certificate (m := 558) (gain := gainAt 558) (xs := marks baseBose563 316968 343 426 558) (by decide +kernel)

private theorem order559 : 559 ≤ capacity ((559 - gainAt 559) ^ 2) :=
  order_of_certificate (m := 559) (gain := gainAt 559) (xs := marks baseBose563 316968 343 425 559) (by decide +kernel)

private theorem order560 : 560 ≤ capacity ((560 - gainAt 560) ^ 2) :=
  order_of_certificate (m := 560) (gain := gainAt 560) (xs := marks baseBose571 326040 59 332 560) (by decide +kernel)

private theorem order561 : 561 ≤ capacity ((561 - gainAt 561) ^ 2) :=
  order_of_certificate (m := 561) (gain := gainAt 561) (xs := marks baseBose571 326040 23 10 561) (by decide +kernel)

private theorem order562 : 562 ≤ capacity ((562 - gainAt 562) ^ 2) :=
  order_of_certificate (m := 562) (gain := gainAt 562) (xs := marks baseBose563 316968 31 33 562) (by decide +kernel)

private theorem order563 : 563 ≤ capacity ((563 - gainAt 563) ^ 2) :=
  order_of_certificate (m := 563) (gain := gainAt 563) (xs := marks baseBose571 326040 59 332 563) (by decide +kernel)

private theorem order564 : 564 ≤ capacity ((564 - gainAt 564) ^ 2) :=
  order_of_certificate (m := 564) (gain := gainAt 564) (xs := marks baseBose569 323760 59 4 564) (by decide +kernel)

private theorem order565 : 565 ≤ capacity ((565 - gainAt 565) ^ 2) :=
  order_of_certificate (m := 565) (gain := gainAt 565) (xs := marks baseBose569 323760 59 3 565) (by decide +kernel)

private theorem order566 : 566 ≤ capacity ((566 - gainAt 566) ^ 2) :=
  order_of_certificate (m := 566) (gain := gainAt 566) (xs := marks baseBose569 323760 59 2 566) (by decide +kernel)

private theorem order567 : 567 ≤ capacity ((567 - gainAt 567) ^ 2) :=
  order_of_certificate (m := 567) (gain := gainAt 567) (xs := marks baseBose571 326040 59 332 567) (by decide +kernel)

theorem range556 (m : ℕ) (hl : 556 ≤ m) (hh : m ≤ 567) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq556 : m = 556
  · subst m; exact order556
  by_cases eq557 : m = 557
  · subst m; exact order557
  by_cases eq558 : m = 558
  · subst m; exact order558
  by_cases eq559 : m = 559
  · subst m; exact order559
  by_cases eq560 : m = 560
  · subst m; exact order560
  by_cases eq561 : m = 561
  · subst m; exact order561
  by_cases eq562 : m = 562
  · subst m; exact order562
  by_cases eq563 : m = 563
  · subst m; exact order563
  by_cases eq564 : m = 564
  · subst m; exact order564
  by_cases eq565 : m = 565
  · subst m; exact order565
  by_cases eq566 : m = 566
  · subst m; exact order566
  have eq : m = 567 := by omega
  subst m
  exact order567

end W866.RulerEnvelope
