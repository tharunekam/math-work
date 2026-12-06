import EnvelopeBases104

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order784 : 784 ≤ capacity ((784 - gainAt 784) ^ 2) :=
  order_of_certificate (m := 784) (gain := gainAt 784) (xs := marks baseBose787 619368 121 604 784) (by decide +kernel)

private theorem order785 : 785 ≤ capacity ((785 - gainAt 785) ^ 2) :=
  order_of_certificate (m := 785) (gain := gainAt 785) (xs := marks baseBose787 619368 7 100 785) (by decide +kernel)

private theorem order786 : 786 ≤ capacity ((786 - gainAt 786) ^ 2) :=
  order_of_certificate (m := 786) (gain := gainAt 786) (xs := marks baseBose787 619368 61 548 786) (by decide +kernel)

private theorem order787 : 787 ≤ capacity ((787 - gainAt 787) ^ 2) :=
  order_of_certificate (m := 787) (gain := gainAt 787) (xs := marks baseBose787 619368 11 533 787) (by decide +kernel)

private theorem order788 : 788 ≤ capacity ((788 - gainAt 788) ^ 2) :=
  order_of_certificate (m := 788) (gain := gainAt 788) (xs := marks baseBose797 635208 59 425 788) (by decide +kernel)

private theorem order789 : 789 ≤ capacity ((789 - gainAt 789) ^ 2) :=
  order_of_certificate (m := 789) (gain := gainAt 789) (xs := marks baseBose797 635208 389 596 789) (by decide +kernel)

private theorem order790 : 790 ≤ capacity ((790 - gainAt 790) ^ 2) :=
  order_of_certificate (m := 790) (gain := gainAt 790) (xs := marks baseBose797 635208 221 255 790) (by decide +kernel)

private theorem order791 : 791 ≤ capacity ((791 - gainAt 791) ^ 2) :=
  order_of_certificate (m := 791) (gain := gainAt 791) (xs := marks baseBose797 635208 221 255 791) (by decide +kernel)

private theorem order792 : 792 ≤ capacity ((792 - gainAt 792) ^ 2) :=
  order_of_certificate (m := 792) (gain := gainAt 792) (xs := marks baseBose797 635208 221 255 792) (by decide +kernel)

private theorem order793 : 793 ≤ capacity ((793 - gainAt 793) ^ 2) :=
  order_of_certificate (m := 793) (gain := gainAt 793) (xs := marks baseBose797 635208 221 255 793) (by decide +kernel)

private theorem order794 : 794 ≤ capacity ((794 - gainAt 794) ^ 2) :=
  order_of_certificate (m := 794) (gain := gainAt 794) (xs := marks baseBose797 635208 221 255 794) (by decide +kernel)

private theorem order795 : 795 ≤ capacity ((795 - gainAt 795) ^ 2) :=
  order_of_certificate (m := 795) (gain := gainAt 795) (xs := marks baseBose797 635208 101 152 795) (by decide +kernel)

theorem range784 (m : ℕ) (hl : 784 ≤ m) (hh : m ≤ 795) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq784 : m = 784
  · subst m; exact order784
  by_cases eq785 : m = 785
  · subst m; exact order785
  by_cases eq786 : m = 786
  · subst m; exact order786
  by_cases eq787 : m = 787
  · subst m; exact order787
  by_cases eq788 : m = 788
  · subst m; exact order788
  by_cases eq789 : m = 789
  · subst m; exact order789
  by_cases eq790 : m = 790
  · subst m; exact order790
  by_cases eq791 : m = 791
  · subst m; exact order791
  by_cases eq792 : m = 792
  · subst m; exact order792
  by_cases eq793 : m = 793
  · subst m; exact order793
  by_cases eq794 : m = 794
  · subst m; exact order794
  have eq : m = 795 := by omega
  subst m
  exact order795

end W866.RulerEnvelope
