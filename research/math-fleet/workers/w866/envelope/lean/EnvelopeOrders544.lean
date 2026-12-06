import EnvelopeBases72

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order544 : 544 ≤ capacity ((544 - gainAt 544) ^ 2) :=
  order_of_certificate (m := 544) (gain := gainAt 544) (xs := marks baseBose547 299208 1 51 544) (by decide +kernel)

private theorem order545 : 545 ≤ capacity ((545 - gainAt 545) ^ 2) :=
  order_of_certificate (m := 545) (gain := gainAt 545) (xs := marks baseBose547 299208 1 51 545) (by decide +kernel)

private theorem order546 : 546 ≤ capacity ((546 - gainAt 546) ^ 2) :=
  order_of_certificate (m := 546) (gain := gainAt 546) (xs := marks baseBose547 299208 187 25 546) (by decide +kernel)

private theorem order547 : 547 ≤ capacity ((547 - gainAt 547) ^ 2) :=
  order_of_certificate (m := 547) (gain := gainAt 547) (xs := marks baseBose547 299208 121 518 547) (by decide +kernel)

private theorem order548 : 548 ≤ capacity ((548 - gainAt 548) ^ 2) :=
  order_of_certificate (m := 548) (gain := gainAt 548) (xs := marks baseBose557 310248 103 357 548) (by decide +kernel)

private theorem order549 : 549 ≤ capacity ((549 - gainAt 549) ^ 2) :=
  order_of_certificate (m := 549) (gain := gainAt 549) (xs := marks baseBose557 310248 1663 38 549) (by decide +kernel)

private theorem order550 : 550 ≤ capacity ((550 - gainAt 550) ^ 2) :=
  order_of_certificate (m := 550) (gain := gainAt 550) (xs := marks baseBose557 310248 103 355 550) (by decide +kernel)

private theorem order551 : 551 ≤ capacity ((551 - gainAt 551) ^ 2) :=
  order_of_certificate (m := 551) (gain := gainAt 551) (xs := marks baseBose557 310248 103 354 551) (by decide +kernel)

private theorem order552 : 552 ≤ capacity ((552 - gainAt 552) ^ 2) :=
  order_of_certificate (m := 552) (gain := gainAt 552) (xs := marks baseBose557 310248 103 353 552) (by decide +kernel)

private theorem order553 : 553 ≤ capacity ((553 - gainAt 553) ^ 2) :=
  order_of_certificate (m := 553) (gain := gainAt 553) (xs := marks baseBose557 310248 61 284 553) (by decide +kernel)

private theorem order554 : 554 ≤ capacity ((554 - gainAt 554) ^ 2) :=
  order_of_certificate (m := 554) (gain := gainAt 554) (xs := marks baseBose557 310248 103 351 554) (by decide +kernel)

private theorem order555 : 555 ≤ capacity ((555 - gainAt 555) ^ 2) :=
  order_of_certificate (m := 555) (gain := gainAt 555) (xs := marks baseBose557 310248 59 176 555) (by decide +kernel)

theorem range544 (m : ℕ) (hl : 544 ≤ m) (hh : m ≤ 555) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq544 : m = 544
  · subst m; exact order544
  by_cases eq545 : m = 545
  · subst m; exact order545
  by_cases eq546 : m = 546
  · subst m; exact order546
  by_cases eq547 : m = 547
  · subst m; exact order547
  by_cases eq548 : m = 548
  · subst m; exact order548
  by_cases eq549 : m = 549
  · subst m; exact order549
  by_cases eq550 : m = 550
  · subst m; exact order550
  by_cases eq551 : m = 551
  · subst m; exact order551
  by_cases eq552 : m = 552
  · subst m; exact order552
  by_cases eq553 : m = 553
  · subst m; exact order553
  by_cases eq554 : m = 554
  · subst m; exact order554
  have eq : m = 555 := by omega
  subst m
  exact order555

end W866.RulerEnvelope
