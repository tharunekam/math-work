import EnvelopeBases96

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order736 : 736 ≤ capacity ((736 - gainAt 736) ^ 2) :=
  order_of_certificate (m := 736) (gain := gainAt 736) (xs := marks baseBose743 552048 25 418 736) (by decide +kernel)

private theorem order737 : 737 ≤ capacity ((737 - gainAt 737) ^ 2) :=
  order_of_certificate (m := 737) (gain := gainAt 737) (xs := marks baseBose743 552048 25 418 737) (by decide +kernel)

private theorem order738 : 738 ≤ capacity ((738 - gainAt 738) ^ 2) :=
  order_of_certificate (m := 738) (gain := gainAt 738) (xs := marks baseBose743 552048 25 417 738) (by decide +kernel)

private theorem order739 : 739 ≤ capacity ((739 - gainAt 739) ^ 2) :=
  order_of_certificate (m := 739) (gain := gainAt 739) (xs := marks baseBose743 552048 25 416 739) (by decide +kernel)

private theorem order740 : 740 ≤ capacity ((740 - gainAt 740) ^ 2) :=
  order_of_certificate (m := 740) (gain := gainAt 740) (xs := marks baseBose743 552048 25 415 740) (by decide +kernel)

private theorem order741 : 741 ≤ capacity ((741 - gainAt 741) ^ 2) :=
  order_of_certificate (m := 741) (gain := gainAt 741) (xs := marks baseBose743 552048 25 412 741) (by decide +kernel)

private theorem order742 : 742 ≤ capacity ((742 - gainAt 742) ^ 2) :=
  order_of_certificate (m := 742) (gain := gainAt 742) (xs := marks baseBose743 552048 25 412 742) (by decide +kernel)

private theorem order743 : 743 ≤ capacity ((743 - gainAt 743) ^ 2) :=
  order_of_certificate (m := 743) (gain := gainAt 743) (xs := marks baseBose743 552048 25 412 743) (by decide +kernel)

private theorem order744 : 744 ≤ capacity ((744 - gainAt 744) ^ 2) :=
  order_of_certificate (m := 744) (gain := gainAt 744) (xs := marks baseBose751 564000 151 524 744) (by decide +kernel)

private theorem order745 : 745 ≤ capacity ((745 - gainAt 745) ^ 2) :=
  order_of_certificate (m := 745) (gain := gainAt 745) (xs := marks baseBose751 564000 1 214 745) (by decide +kernel)

private theorem order746 : 746 ≤ capacity ((746 - gainAt 746) ^ 2) :=
  order_of_certificate (m := 746) (gain := gainAt 746) (xs := marks baseBose751 564000 1 213 746) (by decide +kernel)

private theorem order747 : 747 ≤ capacity ((747 - gainAt 747) ^ 2) :=
  order_of_certificate (m := 747) (gain := gainAt 747) (xs := marks baseBose751 564000 1 213 747) (by decide +kernel)

theorem range736 (m : ℕ) (hl : 736 ≤ m) (hh : m ≤ 747) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq736 : m = 736
  · subst m; exact order736
  by_cases eq737 : m = 737
  · subst m; exact order737
  by_cases eq738 : m = 738
  · subst m; exact order738
  by_cases eq739 : m = 739
  · subst m; exact order739
  by_cases eq740 : m = 740
  · subst m; exact order740
  by_cases eq741 : m = 741
  · subst m; exact order741
  by_cases eq742 : m = 742
  · subst m; exact order742
  by_cases eq743 : m = 743
  · subst m; exact order743
  by_cases eq744 : m = 744
  · subst m; exact order744
  by_cases eq745 : m = 745
  · subst m; exact order745
  by_cases eq746 : m = 746
  · subst m; exact order746
  have eq : m = 747 := by omega
  subst m
  exact order747

end W866.RulerEnvelope
