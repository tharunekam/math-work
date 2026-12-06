import EnvelopeBases88

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order652 : 652 ≤ capacity ((652 - gainAt 652) ^ 2) :=
  order_of_certificate (m := 652) (gain := gainAt 652) (xs := marks baseBose653 426408 113 605 652) (by decide +kernel)

private theorem order653 : 653 ≤ capacity ((653 - gainAt 653) ^ 2) :=
  order_of_certificate (m := 653) (gain := gainAt 653) (xs := marks baseBose653 426408 11 558 653) (by decide +kernel)

private theorem order654 : 654 ≤ capacity ((654 - gainAt 654) ^ 2) :=
  order_of_certificate (m := 654) (gain := gainAt 654) (xs := marks baseBose661 436920 379 351 654) (by decide +kernel)

private theorem order655 : 655 ≤ capacity ((655 - gainAt 655) ^ 2) :=
  order_of_certificate (m := 655) (gain := gainAt 655) (xs := marks baseBose661 436920 131 286 655) (by decide +kernel)

private theorem order656 : 656 ≤ capacity ((656 - gainAt 656) ^ 2) :=
  order_of_certificate (m := 656) (gain := gainAt 656) (xs := marks baseBose661 436920 131 285 656) (by decide +kernel)

private theorem order657 : 657 ≤ capacity ((657 - gainAt 657) ^ 2) :=
  order_of_certificate (m := 657) (gain := gainAt 657) (xs := marks baseBose661 436920 41 211 657) (by decide +kernel)

private theorem order658 : 658 ≤ capacity ((658 - gainAt 658) ^ 2) :=
  order_of_certificate (m := 658) (gain := gainAt 658) (xs := marks baseBose659 434280 37 480 658) (by decide +kernel)

private theorem order659 : 659 ≤ capacity ((659 - gainAt 659) ^ 2) :=
  order_of_certificate (m := 659) (gain := gainAt 659) (xs := marks baseBose659 434280 37 480 659) (by decide +kernel)

private theorem order660 : 660 ≤ capacity ((660 - gainAt 660) ^ 2) :=
  order_of_certificate (m := 660) (gain := gainAt 660) (xs := marks baseBose661 436920 259 559 660) (by decide +kernel)

private theorem order661 : 661 ≤ capacity ((661 - gainAt 661) ^ 2) :=
  order_of_certificate (m := 661) (gain := gainAt 661) (xs := marks baseBose661 436920 131 280 661) (by decide +kernel)

private theorem order662 : 662 ≤ capacity ((662 - gainAt 662) ^ 2) :=
  order_of_certificate (m := 662) (gain := gainAt 662) (xs := marks baseBose673 452928 1555 537 662) (by decide +kernel)

private theorem order663 : 663 ≤ capacity ((663 - gainAt 663) ^ 2) :=
  order_of_certificate (m := 663) (gain := gainAt 663) (xs := marks baseBose673 452928 1025 583 663) (by decide +kernel)

theorem range652 (m : ℕ) (hl : 652 ≤ m) (hh : m ≤ 663) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq652 : m = 652
  · subst m; exact order652
  by_cases eq653 : m = 653
  · subst m; exact order653
  by_cases eq654 : m = 654
  · subst m; exact order654
  by_cases eq655 : m = 655
  · subst m; exact order655
  by_cases eq656 : m = 656
  · subst m; exact order656
  by_cases eq657 : m = 657
  · subst m; exact order657
  by_cases eq658 : m = 658
  · subst m; exact order658
  by_cases eq659 : m = 659
  · subst m; exact order659
  by_cases eq660 : m = 660
  · subst m; exact order660
  by_cases eq661 : m = 661
  · subst m; exact order661
  by_cases eq662 : m = 662
  · subst m; exact order662
  have eq : m = 663 := by omega
  subst m
  exact order663

end W866.RulerEnvelope
