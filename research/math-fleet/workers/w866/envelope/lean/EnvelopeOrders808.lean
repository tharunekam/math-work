import EnvelopeBases104
import EnvelopeBases112

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order808 : 808 ≤ capacity ((808 - gainAt 808) ^ 2) :=
  order_of_certificate (m := 808) (gain := gainAt 808) (xs := marks baseBose809 654480 107 100 808) (by decide +kernel)

private theorem order809 : 809 ≤ capacity ((809 - gainAt 809) ^ 2) :=
  order_of_certificate (m := 809) (gain := gainAt 809) (xs := marks baseBose809 654480 7 159 809) (by decide +kernel)

private theorem order810 : 810 ≤ capacity ((810 - gainAt 810) ^ 2) :=
  order_of_certificate (m := 810) (gain := gainAt 810) (xs := marks baseBose821 674040 113 200 810) (by decide +kernel)

private theorem order811 : 811 ≤ capacity ((811 - gainAt 811) ^ 2) :=
  order_of_certificate (m := 811) (gain := gainAt 811) (xs := marks baseBose811 657720 143 663 811) (by decide +kernel)

private theorem order812 : 812 ≤ capacity ((812 - gainAt 812) ^ 2) :=
  order_of_certificate (m := 812) (gain := gainAt 812) (xs := marks baseBose821 674040 601 297 812) (by decide +kernel)

private theorem order813 : 813 ≤ capacity ((813 - gainAt 813) ^ 2) :=
  order_of_certificate (m := 813) (gain := gainAt 813) (xs := marks baseBose821 674040 511 286 813) (by decide +kernel)

private theorem order814 : 814 ≤ capacity ((814 - gainAt 814) ^ 2) :=
  order_of_certificate (m := 814) (gain := gainAt 814) (xs := marks baseBose821 674040 91 94 814) (by decide +kernel)

private theorem order815 : 815 ≤ capacity ((815 - gainAt 815) ^ 2) :=
  order_of_certificate (m := 815) (gain := gainAt 815) (xs := marks baseBose821 674040 157 314 815) (by decide +kernel)

private theorem order816 : 816 ≤ capacity ((816 - gainAt 816) ^ 2) :=
  order_of_certificate (m := 816) (gain := gainAt 816) (xs := marks baseBose821 674040 91 94 816) (by decide +kernel)

private theorem order817 : 817 ≤ capacity ((817 - gainAt 817) ^ 2) :=
  order_of_certificate (m := 817) (gain := gainAt 817) (xs := marks baseBose821 674040 337 731 817) (by decide +kernel)

private theorem order818 : 818 ≤ capacity ((818 - gainAt 818) ^ 2) :=
  order_of_certificate (m := 818) (gain := gainAt 818) (xs := marks baseBose827 683928 55 496 818) (by decide +kernel)

private theorem order819 : 819 ≤ capacity ((819 - gainAt 819) ^ 2) :=
  order_of_certificate (m := 819) (gain := gainAt 819) (xs := marks baseBose827 683928 55 498 819) (by decide +kernel)

theorem range808 (m : ℕ) (hl : 808 ≤ m) (hh : m ≤ 819) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq808 : m = 808
  · subst m; exact order808
  by_cases eq809 : m = 809
  · subst m; exact order809
  by_cases eq810 : m = 810
  · subst m; exact order810
  by_cases eq811 : m = 811
  · subst m; exact order811
  by_cases eq812 : m = 812
  · subst m; exact order812
  by_cases eq813 : m = 813
  · subst m; exact order813
  by_cases eq814 : m = 814
  · subst m; exact order814
  by_cases eq815 : m = 815
  · subst m; exact order815
  by_cases eq816 : m = 816
  · subst m; exact order816
  by_cases eq817 : m = 817
  · subst m; exact order817
  by_cases eq818 : m = 818
  · subst m; exact order818
  have eq : m = 819 := by omega
  subst m
  exact order819

end W866.RulerEnvelope
