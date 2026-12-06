import EnvelopeBases80
import EnvelopeBases88

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order628 : 628 ≤ capacity ((628 - gainAt 628) ^ 2) :=
  order_of_certificate (m := 628) (gain := gainAt 628) (xs := marks baseBose631 398160 157 245 628) (by decide +kernel)

private theorem order629 : 629 ≤ capacity ((629 - gainAt 629) ^ 2) :=
  order_of_certificate (m := 629) (gain := gainAt 629) (xs := marks baseBose631 398160 157 244 629) (by decide +kernel)

private theorem order630 : 630 ≤ capacity ((630 - gainAt 630) ^ 2) :=
  order_of_certificate (m := 630) (gain := gainAt 630) (xs := marks baseBose631 398160 457 34 630) (by decide +kernel)

private theorem order631 : 631 ≤ capacity ((631 - gainAt 631) ^ 2) :=
  order_of_certificate (m := 631) (gain := gainAt 631) (xs := marks baseBose631 398160 197 0 631) (by decide +kernel)

private theorem order632 : 632 ≤ capacity ((632 - gainAt 632) ^ 2) :=
  order_of_certificate (m := 632) (gain := gainAt 632) (xs := marks baseBose643 413448 527 458 632) (by decide +kernel)

private theorem order633 : 633 ≤ capacity ((633 - gainAt 633) ^ 2) :=
  order_of_certificate (m := 633) (gain := gainAt 633) (xs := marks baseBose641 410880 401 184 633) (by decide +kernel)

private theorem order634 : 634 ≤ capacity ((634 - gainAt 634) ^ 2) :=
  order_of_certificate (m := 634) (gain := gainAt 634) (xs := marks baseBose641 410880 401 183 634) (by decide +kernel)

private theorem order635 : 635 ≤ capacity ((635 - gainAt 635) ^ 2) :=
  order_of_certificate (m := 635) (gain := gainAt 635) (xs := marks baseBose641 410880 401 182 635) (by decide +kernel)

private theorem order636 : 636 ≤ capacity ((636 - gainAt 636) ^ 2) :=
  order_of_certificate (m := 636) (gain := gainAt 636) (xs := marks baseBose641 410880 67 523 636) (by decide +kernel)

private theorem order637 : 637 ≤ capacity ((637 - gainAt 637) ^ 2) :=
  order_of_certificate (m := 637) (gain := gainAt 637) (xs := marks baseBose641 410880 67 522 637) (by decide +kernel)

private theorem order638 : 638 ≤ capacity ((638 - gainAt 638) ^ 2) :=
  order_of_certificate (m := 638) (gain := gainAt 638) (xs := marks baseBose641 410880 67 522 638) (by decide +kernel)

private theorem order639 : 639 ≤ capacity ((639 - gainAt 639) ^ 2) :=
  order_of_certificate (m := 639) (gain := gainAt 639) (xs := marks baseBose641 410880 121 507 639) (by decide +kernel)

theorem range628 (m : ℕ) (hl : 628 ≤ m) (hh : m ≤ 639) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq628 : m = 628
  · subst m; exact order628
  by_cases eq629 : m = 629
  · subst m; exact order629
  by_cases eq630 : m = 630
  · subst m; exact order630
  by_cases eq631 : m = 631
  · subst m; exact order631
  by_cases eq632 : m = 632
  · subst m; exact order632
  by_cases eq633 : m = 633
  · subst m; exact order633
  by_cases eq634 : m = 634
  · subst m; exact order634
  by_cases eq635 : m = 635
  · subst m; exact order635
  by_cases eq636 : m = 636
  · subst m; exact order636
  by_cases eq637 : m = 637
  · subst m; exact order637
  by_cases eq638 : m = 638
  · subst m; exact order638
  have eq : m = 639 := by omega
  subst m
  exact order639

end W866.RulerEnvelope
