import EnvelopeBases80

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order604 : 604 ≤ capacity ((604 - gainAt 604) ^ 2) :=
  order_of_certificate (m := 604) (gain := gainAt 604) (xs := marks baseBose607 368448 97 296 604) (by decide +kernel)

private theorem order605 : 605 ≤ capacity ((605 - gainAt 605) ^ 2) :=
  order_of_certificate (m := 605) (gain := gainAt 605) (xs := marks baseBose607 368448 97 296 605) (by decide +kernel)

private theorem order606 : 606 ≤ capacity ((606 - gainAt 606) ^ 2) :=
  order_of_certificate (m := 606) (gain := gainAt 606) (xs := marks baseBose607 368448 37 183 606) (by decide +kernel)

private theorem order607 : 607 ≤ capacity ((607 - gainAt 607) ^ 2) :=
  order_of_certificate (m := 607) (gain := gainAt 607) (xs := marks baseBose613 375768 29 16 607) (by decide +kernel)

private theorem order608 : 608 ≤ capacity ((608 - gainAt 608) ^ 2) :=
  order_of_certificate (m := 608) (gain := gainAt 608) (xs := marks baseBose613 375768 29 15 608) (by decide +kernel)

private theorem order609 : 609 ≤ capacity ((609 - gainAt 609) ^ 2) :=
  order_of_certificate (m := 609) (gain := gainAt 609) (xs := marks baseBose613 375768 29 14 609) (by decide +kernel)

private theorem order610 : 610 ≤ capacity ((610 - gainAt 610) ^ 2) :=
  order_of_certificate (m := 610) (gain := gainAt 610) (xs := marks baseBose613 375768 29 14 610) (by decide +kernel)

private theorem order611 : 611 ≤ capacity ((611 - gainAt 611) ^ 2) :=
  order_of_certificate (m := 611) (gain := gainAt 611) (xs := marks baseBose613 375768 29 14 611) (by decide +kernel)

private theorem order612 : 612 ≤ capacity ((612 - gainAt 612) ^ 2) :=
  order_of_certificate (m := 612) (gain := gainAt 612) (xs := marks baseBose617 380688 17 295 612) (by decide +kernel)

private theorem order613 : 613 ≤ capacity ((613 - gainAt 613) ^ 2) :=
  order_of_certificate (m := 613) (gain := gainAt 613) (xs := marks baseBose613 375768 29 12 613) (by decide +kernel)

private theorem order614 : 614 ≤ capacity ((614 - gainAt 614) ^ 2) :=
  order_of_certificate (m := 614) (gain := gainAt 614) (xs := marks baseBose619 383160 77 521 614) (by decide +kernel)

private theorem order615 : 615 ≤ capacity ((615 - gainAt 615) ^ 2) :=
  order_of_certificate (m := 615) (gain := gainAt 615) (xs := marks baseBose619 383160 77 520 615) (by decide +kernel)

theorem range604 (m : ℕ) (hl : 604 ≤ m) (hh : m ≤ 615) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq604 : m = 604
  · subst m; exact order604
  by_cases eq605 : m = 605
  · subst m; exact order605
  by_cases eq606 : m = 606
  · subst m; exact order606
  by_cases eq607 : m = 607
  · subst m; exact order607
  by_cases eq608 : m = 608
  · subst m; exact order608
  by_cases eq609 : m = 609
  · subst m; exact order609
  by_cases eq610 : m = 610
  · subst m; exact order610
  by_cases eq611 : m = 611
  · subst m; exact order611
  by_cases eq612 : m = 612
  · subst m; exact order612
  by_cases eq613 : m = 613
  · subst m; exact order613
  by_cases eq614 : m = 614
  · subst m; exact order614
  have eq : m = 615 := by omega
  subst m
  exact order615

end W866.RulerEnvelope
