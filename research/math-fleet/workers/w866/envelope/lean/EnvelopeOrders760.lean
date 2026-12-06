import EnvelopeBases104

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order760 : 760 ≤ capacity ((760 - gainAt 760) ^ 2) :=
  order_of_certificate (m := 760) (gain := gainAt 760) (xs := marks baseBose761 579120 17 690 760) (by decide +kernel)

private theorem order761 : 761 ≤ capacity ((761 - gainAt 761) ^ 2) :=
  order_of_certificate (m := 761) (gain := gainAt 761) (xs := marks baseBose769 591360 109 256 761) (by decide +kernel)

private theorem order762 : 762 ≤ capacity ((762 - gainAt 762) ^ 2) :=
  order_of_certificate (m := 762) (gain := gainAt 762) (xs := marks baseBose769 591360 19 103 762) (by decide +kernel)

private theorem order763 : 763 ≤ capacity ((763 - gainAt 763) ^ 2) :=
  order_of_certificate (m := 763) (gain := gainAt 763) (xs := marks baseBose769 591360 19 103 763) (by decide +kernel)

private theorem order764 : 764 ≤ capacity ((764 - gainAt 764) ^ 2) :=
  order_of_certificate (m := 764) (gain := gainAt 764) (xs := marks baseBose769 591360 19 103 764) (by decide +kernel)

private theorem order765 : 765 ≤ capacity ((765 - gainAt 765) ^ 2) :=
  order_of_certificate (m := 765) (gain := gainAt 765) (xs := marks baseBose769 591360 19 103 765) (by decide +kernel)

private theorem order766 : 766 ≤ capacity ((766 - gainAt 766) ^ 2) :=
  order_of_certificate (m := 766) (gain := gainAt 766) (xs := marks baseBose769 591360 19 103 766) (by decide +kernel)

private theorem order767 : 767 ≤ capacity ((767 - gainAt 767) ^ 2) :=
  order_of_certificate (m := 767) (gain := gainAt 767) (xs := marks baseBose769 591360 19 103 767) (by decide +kernel)

private theorem order768 : 768 ≤ capacity ((768 - gainAt 768) ^ 2) :=
  order_of_certificate (m := 768) (gain := gainAt 768) (xs := marks baseBose769 591360 13 196 768) (by decide +kernel)

private theorem order769 : 769 ≤ capacity ((769 - gainAt 769) ^ 2) :=
  order_of_certificate (m := 769) (gain := gainAt 769) (xs := marks baseBose769 591360 13 104 769) (by decide +kernel)

private theorem order770 : 770 ≤ capacity ((770 - gainAt 770) ^ 2) :=
  order_of_certificate (m := 770) (gain := gainAt 770) (xs := marks baseBose773 597528 59 60 770) (by decide +kernel)

private theorem order771 : 771 ≤ capacity ((771 - gainAt 771) ^ 2) :=
  order_of_certificate (m := 771) (gain := gainAt 771) (xs := marks baseBose773 597528 59 59 771) (by decide +kernel)

theorem range760 (m : ℕ) (hl : 760 ≤ m) (hh : m ≤ 771) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq760 : m = 760
  · subst m; exact order760
  by_cases eq761 : m = 761
  · subst m; exact order761
  by_cases eq762 : m = 762
  · subst m; exact order762
  by_cases eq763 : m = 763
  · subst m; exact order763
  by_cases eq764 : m = 764
  · subst m; exact order764
  by_cases eq765 : m = 765
  · subst m; exact order765
  by_cases eq766 : m = 766
  · subst m; exact order766
  by_cases eq767 : m = 767
  · subst m; exact order767
  by_cases eq768 : m = 768
  · subst m; exact order768
  by_cases eq769 : m = 769
  · subst m; exact order769
  by_cases eq770 : m = 770
  · subst m; exact order770
  have eq : m = 771 := by omega
  subst m
  exact order771

end W866.RulerEnvelope
