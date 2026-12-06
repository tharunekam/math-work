import EnvelopeBases88

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order664 : 664 ≤ capacity ((664 - gainAt 664) ^ 2) :=
  order_of_certificate (m := 664) (gain := gainAt 664) (xs := marks baseBose677 458328 589 437 664) (by decide +kernel)

private theorem order665 : 665 ≤ capacity ((665 - gainAt 665) ^ 2) :=
  order_of_certificate (m := 665) (gain := gainAt 665) (xs := marks baseBose677 458328 589 436 665) (by decide +kernel)

private theorem order666 : 666 ≤ capacity ((666 - gainAt 666) ^ 2) :=
  order_of_certificate (m := 666) (gain := gainAt 666) (xs := marks baseBose677 458328 1 489 666) (by decide +kernel)

private theorem order667 : 667 ≤ capacity ((667 - gainAt 667) ^ 2) :=
  order_of_certificate (m := 667) (gain := gainAt 667) (xs := marks baseBose677 458328 1 487 667) (by decide +kernel)

private theorem order668 : 668 ≤ capacity ((668 - gainAt 668) ^ 2) :=
  order_of_certificate (m := 668) (gain := gainAt 668) (xs := marks baseBose677 458328 1 487 668) (by decide +kernel)

private theorem order669 : 669 ≤ capacity ((669 - gainAt 669) ^ 2) :=
  order_of_certificate (m := 669) (gain := gainAt 669) (xs := marks baseBose677 458328 1 486 669) (by decide +kernel)

private theorem order670 : 670 ≤ capacity ((670 - gainAt 670) ^ 2) :=
  order_of_certificate (m := 670) (gain := gainAt 670) (xs := marks baseBose677 458328 1 484 670) (by decide +kernel)

private theorem order671 : 671 ≤ capacity ((671 - gainAt 671) ^ 2) :=
  order_of_certificate (m := 671) (gain := gainAt 671) (xs := marks baseBose677 458328 1 484 671) (by decide +kernel)

private theorem order672 : 672 ≤ capacity ((672 - gainAt 672) ^ 2) :=
  order_of_certificate (m := 672) (gain := gainAt 672) (xs := marks baseBose677 458328 1 484 672) (by decide +kernel)

private theorem order673 : 673 ≤ capacity ((673 - gainAt 673) ^ 2) :=
  order_of_certificate (m := 673) (gain := gainAt 673) (xs := marks baseBose677 458328 1 482 673) (by decide +kernel)

private theorem order674 : 674 ≤ capacity ((674 - gainAt 674) ^ 2) :=
  order_of_certificate (m := 674) (gain := gainAt 674) (xs := marks baseBose677 458328 1 481 674) (by decide +kernel)

private theorem order675 : 675 ≤ capacity ((675 - gainAt 675) ^ 2) :=
  order_of_certificate (m := 675) (gain := gainAt 675) (xs := marks baseBose677 458328 1 480 675) (by decide +kernel)

theorem range664 (m : ℕ) (hl : 664 ≤ m) (hh : m ≤ 675) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq664 : m = 664
  · subst m; exact order664
  by_cases eq665 : m = 665
  · subst m; exact order665
  by_cases eq666 : m = 666
  · subst m; exact order666
  by_cases eq667 : m = 667
  · subst m; exact order667
  by_cases eq668 : m = 668
  · subst m; exact order668
  by_cases eq669 : m = 669
  · subst m; exact order669
  by_cases eq670 : m = 670
  · subst m; exact order670
  by_cases eq671 : m = 671
  · subst m; exact order671
  by_cases eq672 : m = 672
  · subst m; exact order672
  by_cases eq673 : m = 673
  · subst m; exact order673
  by_cases eq674 : m = 674
  · subst m; exact order674
  have eq : m = 675 := by omega
  subst m
  exact order675

end W866.RulerEnvelope
