import EnvelopeBases72

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order568 : 568 ≤ capacity ((568 - gainAt 568) ^ 2) :=
  order_of_certificate (m := 568) (gain := gainAt 568) (xs := marks baseBose569 323760 59 0 568) (by decide +kernel)

private theorem order569 : 569 ≤ capacity ((569 - gainAt 569) ^ 2) :=
  order_of_certificate (m := 569) (gain := gainAt 569) (xs := marks baseBose571 326040 89 192 569) (by decide +kernel)

private theorem order570 : 570 ≤ capacity ((570 - gainAt 570) ^ 2) :=
  order_of_certificate (m := 570) (gain := gainAt 570) (xs := marks baseBose571 326040 89 192 570) (by decide +kernel)

private theorem order571 : 571 ≤ capacity ((571 - gainAt 571) ^ 2) :=
  order_of_certificate (m := 571) (gain := gainAt 571) (xs := marks baseBose571 326040 59 328 571) (by decide +kernel)

private theorem order572 : 572 ≤ capacity ((572 - gainAt 572) ^ 2) :=
  order_of_certificate (m := 572) (gain := gainAt 572) (xs := marks baseBose577 332928 377 188 572) (by decide +kernel)

private theorem order573 : 573 ≤ capacity ((573 - gainAt 573) ^ 2) :=
  order_of_certificate (m := 573) (gain := gainAt 573) (xs := marks baseBose577 332928 233 412 573) (by decide +kernel)

private theorem order574 : 574 ≤ capacity ((574 - gainAt 574) ^ 2) :=
  order_of_certificate (m := 574) (gain := gainAt 574) (xs := marks baseBose577 332928 127 196 574) (by decide +kernel)

private theorem order575 : 575 ≤ capacity ((575 - gainAt 575) ^ 2) :=
  order_of_certificate (m := 575) (gain := gainAt 575) (xs := marks baseBose577 332928 43 34 575) (by decide +kernel)

private theorem order576 : 576 ≤ capacity ((576 - gainAt 576) ^ 2) :=
  order_of_certificate (m := 576) (gain := gainAt 576) (xs := marks baseBose577 332928 107 162 576) (by decide +kernel)

private theorem order577 : 577 ≤ capacity ((577 - gainAt 577) ^ 2) :=
  order_of_certificate (m := 577) (gain := gainAt 577) (xs := marks baseBose577 332928 169 480 577) (by decide +kernel)

private theorem order578 : 578 ≤ capacity ((578 - gainAt 578) ^ 2) :=
  order_of_certificate (m := 578) (gain := gainAt 578) (xs := marks baseBose587 344568 187 117 578) (by decide +kernel)

private theorem order579 : 579 ≤ capacity ((579 - gainAt 579) ^ 2) :=
  order_of_certificate (m := 579) (gain := gainAt 579) (xs := marks baseBose587 344568 187 116 579) (by decide +kernel)

theorem range568 (m : ℕ) (hl : 568 ≤ m) (hh : m ≤ 579) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq568 : m = 568
  · subst m; exact order568
  by_cases eq569 : m = 569
  · subst m; exact order569
  by_cases eq570 : m = 570
  · subst m; exact order570
  by_cases eq571 : m = 571
  · subst m; exact order571
  by_cases eq572 : m = 572
  · subst m; exact order572
  by_cases eq573 : m = 573
  · subst m; exact order573
  by_cases eq574 : m = 574
  · subst m; exact order574
  by_cases eq575 : m = 575
  · subst m; exact order575
  by_cases eq576 : m = 576
  · subst m; exact order576
  by_cases eq577 : m = 577
  · subst m; exact order577
  by_cases eq578 : m = 578
  · subst m; exact order578
  have eq : m = 579 := by omega
  subst m
  exact order579

end W866.RulerEnvelope
