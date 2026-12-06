import EnvelopeBases80
import EnvelopeBases88

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order640 : 640 ≤ capacity ((640 - gainAt 640) ^ 2) :=
  order_of_certificate (m := 640) (gain := gainAt 640) (xs := marks baseBose641 410880 59 478 640) (by decide +kernel)

private theorem order641 : 641 ≤ capacity ((641 - gainAt 641) ^ 2) :=
  order_of_certificate (m := 641) (gain := gainAt 641) (xs := marks baseBose643 413448 13 20 641) (by decide +kernel)

private theorem order642 : 642 ≤ capacity ((642 - gainAt 642) ^ 2) :=
  order_of_certificate (m := 642) (gain := gainAt 642) (xs := marks baseBose643 413448 11 220 642) (by decide +kernel)

private theorem order643 : 643 ≤ capacity ((643 - gainAt 643) ^ 2) :=
  order_of_certificate (m := 643) (gain := gainAt 643) (xs := marks baseBose643 413448 65 393 643) (by decide +kernel)

private theorem order644 : 644 ≤ capacity ((644 - gainAt 644) ^ 2) :=
  order_of_certificate (m := 644) (gain := gainAt 644) (xs := marks baseBose647 418608 139 255 644) (by decide +kernel)

private theorem order645 : 645 ≤ capacity ((645 - gainAt 645) ^ 2) :=
  order_of_certificate (m := 645) (gain := gainAt 645) (xs := marks baseBose653 426408 119 43 645) (by decide +kernel)

private theorem order646 : 646 ≤ capacity ((646 - gainAt 646) ^ 2) :=
  order_of_certificate (m := 646) (gain := gainAt 646) (xs := marks baseBose647 418608 55 199 646) (by decide +kernel)

private theorem order647 : 647 ≤ capacity ((647 - gainAt 647) ^ 2) :=
  order_of_certificate (m := 647) (gain := gainAt 647) (xs := marks baseBose647 418608 55 198 647) (by decide +kernel)

private theorem order648 : 648 ≤ capacity ((648 - gainAt 648) ^ 2) :=
  order_of_certificate (m := 648) (gain := gainAt 648) (xs := marks baseBose653 426408 257 9 648) (by decide +kernel)

private theorem order649 : 649 ≤ capacity ((649 - gainAt 649) ^ 2) :=
  order_of_certificate (m := 649) (gain := gainAt 649) (xs := marks baseBose653 426408 95 74 649) (by decide +kernel)

private theorem order650 : 650 ≤ capacity ((650 - gainAt 650) ^ 2) :=
  order_of_certificate (m := 650) (gain := gainAt 650) (xs := marks baseBose653 426408 11 558 650) (by decide +kernel)

private theorem order651 : 651 ≤ capacity ((651 - gainAt 651) ^ 2) :=
  order_of_certificate (m := 651) (gain := gainAt 651) (xs := marks baseBose653 426408 95 72 651) (by decide +kernel)

theorem range640 (m : ℕ) (hl : 640 ≤ m) (hh : m ≤ 651) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq640 : m = 640
  · subst m; exact order640
  by_cases eq641 : m = 641
  · subst m; exact order641
  by_cases eq642 : m = 642
  · subst m; exact order642
  by_cases eq643 : m = 643
  · subst m; exact order643
  by_cases eq644 : m = 644
  · subst m; exact order644
  by_cases eq645 : m = 645
  · subst m; exact order645
  by_cases eq646 : m = 646
  · subst m; exact order646
  by_cases eq647 : m = 647
  · subst m; exact order647
  by_cases eq648 : m = 648
  · subst m; exact order648
  by_cases eq649 : m = 649
  · subst m; exact order649
  by_cases eq650 : m = 650
  · subst m; exact order650
  have eq : m = 651 := by omega
  subst m
  exact order651

end W866.RulerEnvelope
