import EnvelopeBases96

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order688 : 688 ≤ capacity ((688 - gainAt 688) ^ 2) :=
  order_of_certificate (m := 688) (gain := gainAt 688) (xs := marks baseBose691 477480 281 217 688) (by decide +kernel)

private theorem order689 : 689 ≤ capacity ((689 - gainAt 689) ^ 2) :=
  order_of_certificate (m := 689) (gain := gainAt 689) (xs := marks baseBose691 477480 281 217 689) (by decide +kernel)

private theorem order690 : 690 ≤ capacity ((690 - gainAt 690) ^ 2) :=
  order_of_certificate (m := 690) (gain := gainAt 690) (xs := marks baseBose691 477480 137 179 690) (by decide +kernel)

private theorem order691 : 691 ≤ capacity ((691 - gainAt 691) ^ 2) :=
  order_of_certificate (m := 691) (gain := gainAt 691) (xs := marks baseBose691 477480 79 487 691) (by decide +kernel)

private theorem order692 : 692 ≤ capacity ((692 - gainAt 692) ^ 2) :=
  order_of_certificate (m := 692) (gain := gainAt 692) (xs := marks baseBose701 491400 421 171 692) (by decide +kernel)

private theorem order693 : 693 ≤ capacity ((693 - gainAt 693) ^ 2) :=
  order_of_certificate (m := 693) (gain := gainAt 693) (xs := marks baseBose701 491400 421 171 693) (by decide +kernel)

private theorem order694 : 694 ≤ capacity ((694 - gainAt 694) ^ 2) :=
  order_of_certificate (m := 694) (gain := gainAt 694) (xs := marks baseBose701 491400 173 7 694) (by decide +kernel)

private theorem order695 : 695 ≤ capacity ((695 - gainAt 695) ^ 2) :=
  order_of_certificate (m := 695) (gain := gainAt 695) (xs := marks baseBose701 491400 331 555 695) (by decide +kernel)

private theorem order696 : 696 ≤ capacity ((696 - gainAt 696) ^ 2) :=
  order_of_certificate (m := 696) (gain := gainAt 696) (xs := marks baseBose701 491400 331 555 696) (by decide +kernel)

private theorem order697 : 697 ≤ capacity ((697 - gainAt 697) ^ 2) :=
  order_of_certificate (m := 697) (gain := gainAt 697) (xs := marks baseBose701 491400 151 58 697) (by decide +kernel)

private theorem order698 : 698 ≤ capacity ((698 - gainAt 698) ^ 2) :=
  order_of_certificate (m := 698) (gain := gainAt 698) (xs := marks baseBose701 491400 151 57 698) (by decide +kernel)

private theorem order699 : 699 ≤ capacity ((699 - gainAt 699) ^ 2) :=
  order_of_certificate (m := 699) (gain := gainAt 699) (xs := marks baseBose701 491400 151 58 699) (by decide +kernel)

theorem range688 (m : ℕ) (hl : 688 ≤ m) (hh : m ≤ 699) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq688 : m = 688
  · subst m; exact order688
  by_cases eq689 : m = 689
  · subst m; exact order689
  by_cases eq690 : m = 690
  · subst m; exact order690
  by_cases eq691 : m = 691
  · subst m; exact order691
  by_cases eq692 : m = 692
  · subst m; exact order692
  by_cases eq693 : m = 693
  · subst m; exact order693
  by_cases eq694 : m = 694
  · subst m; exact order694
  by_cases eq695 : m = 695
  · subst m; exact order695
  by_cases eq696 : m = 696
  · subst m; exact order696
  by_cases eq697 : m = 697
  · subst m; exact order697
  by_cases eq698 : m = 698
  · subst m; exact order698
  have eq : m = 699 := by omega
  subst m
  exact order699

end W866.RulerEnvelope
