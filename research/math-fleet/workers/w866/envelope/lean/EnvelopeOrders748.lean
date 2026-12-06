import EnvelopeBases104
import EnvelopeBases96

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order748 : 748 ≤ capacity ((748 - gainAt 748) ^ 2) :=
  order_of_certificate (m := 748) (gain := gainAt 748) (xs := marks baseBose751 564000 89 102 748) (by decide +kernel)

private theorem order749 : 749 ≤ capacity ((749 - gainAt 749) ^ 2) :=
  order_of_certificate (m := 749) (gain := gainAt 749) (xs := marks baseBose751 564000 41 132 749) (by decide +kernel)

private theorem order750 : 750 ≤ capacity ((750 - gainAt 750) ^ 2) :=
  order_of_certificate (m := 750) (gain := gainAt 750) (xs := marks baseBose751 564000 31 108 750) (by decide +kernel)

private theorem order751 : 751 ≤ capacity ((751 - gainAt 751) ^ 2) :=
  order_of_certificate (m := 751) (gain := gainAt 751) (xs := marks baseBose757 573048 41 89 751) (by decide +kernel)

private theorem order752 : 752 ≤ capacity ((752 - gainAt 752) ^ 2) :=
  order_of_certificate (m := 752) (gain := gainAt 752) (xs := marks baseBose757 573048 41 89 752) (by decide +kernel)

private theorem order753 : 753 ≤ capacity ((753 - gainAt 753) ^ 2) :=
  order_of_certificate (m := 753) (gain := gainAt 753) (xs := marks baseBose757 573048 41 89 753) (by decide +kernel)

private theorem order754 : 754 ≤ capacity ((754 - gainAt 754) ^ 2) :=
  order_of_certificate (m := 754) (gain := gainAt 754) (xs := marks baseBose757 573048 41 89 754) (by decide +kernel)

private theorem order755 : 755 ≤ capacity ((755 - gainAt 755) ^ 2) :=
  order_of_certificate (m := 755) (gain := gainAt 755) (xs := marks baseBose757 573048 13 390 755) (by decide +kernel)

private theorem order756 : 756 ≤ capacity ((756 - gainAt 756) ^ 2) :=
  order_of_certificate (m := 756) (gain := gainAt 756) (xs := marks baseBose757 573048 41 89 756) (by decide +kernel)

private theorem order757 : 757 ≤ capacity ((757 - gainAt 757) ^ 2) :=
  order_of_certificate (m := 757) (gain := gainAt 757) (xs := marks baseBose757 573048 89 259 757) (by decide +kernel)

private theorem order758 : 758 ≤ capacity ((758 - gainAt 758) ^ 2) :=
  order_of_certificate (m := 758) (gain := gainAt 758) (xs := marks baseBose769 591360 109 259 758) (by decide +kernel)

private theorem order759 : 759 ≤ capacity ((759 - gainAt 759) ^ 2) :=
  order_of_certificate (m := 759) (gain := gainAt 759) (xs := marks baseBose761 579120 31 292 759) (by decide +kernel)

theorem range748 (m : ℕ) (hl : 748 ≤ m) (hh : m ≤ 759) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq748 : m = 748
  · subst m; exact order748
  by_cases eq749 : m = 749
  · subst m; exact order749
  by_cases eq750 : m = 750
  · subst m; exact order750
  by_cases eq751 : m = 751
  · subst m; exact order751
  by_cases eq752 : m = 752
  · subst m; exact order752
  by_cases eq753 : m = 753
  · subst m; exact order753
  by_cases eq754 : m = 754
  · subst m; exact order754
  by_cases eq755 : m = 755
  · subst m; exact order755
  by_cases eq756 : m = 756
  · subst m; exact order756
  by_cases eq757 : m = 757
  · subst m; exact order757
  by_cases eq758 : m = 758
  · subst m; exact order758
  have eq : m = 759 := by omega
  subst m
  exact order759

end W866.RulerEnvelope
