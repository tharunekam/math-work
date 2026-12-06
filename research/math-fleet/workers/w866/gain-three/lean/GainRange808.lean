import GainBases787

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order808 : 808 ≤ capacity ((808-3)^2) :=
  capacity_of_certificate 808 (marks base809 654480 1 453 808) (by decide +kernel)

private theorem order809 : 809 ≤ capacity ((809-3)^2) :=
  capacity_of_certificate 809 (marks base809 654480 1 797 809) (by decide +kernel)

private theorem order810 : 810 ≤ capacity ((810-3)^2) :=
  capacity_of_certificate 810 (marks base811 657720 1 321 810) (by decide +kernel)

private theorem order811 : 811 ≤ capacity ((811-3)^2) :=
  capacity_of_certificate 811 (marks base811 657720 1 280 811) (by decide +kernel)

private theorem order812 : 812 ≤ capacity ((812-3)^2) :=
  capacity_of_certificate 812 (marks base821 674040 49 436 812) (by decide +kernel)

private theorem order813 : 813 ≤ capacity ((813-3)^2) :=
  capacity_of_certificate 813 (marks base821 674040 23 24 813) (by decide +kernel)

private theorem order814 : 814 ≤ capacity ((814-3)^2) :=
  capacity_of_certificate 814 (marks base821 674040 23 24 814) (by decide +kernel)

private theorem order815 : 815 ≤ capacity ((815-3)^2) :=
  capacity_of_certificate 815 (marks base821 674040 7 180 815) (by decide +kernel)

private theorem order816 : 816 ≤ capacity ((816-3)^2) :=
  capacity_of_certificate 816 (marks base823 677328 5 634 816) (by decide +kernel)

private theorem order817 : 817 ≤ capacity ((817-3)^2) :=
  capacity_of_certificate 817 (marks base823 677328 5 631 817) (by decide +kernel)

private theorem order818 : 818 ≤ capacity ((818-3)^2) :=
  capacity_of_certificate 818 (marks base823 677328 1 120 818) (by decide +kernel)

private theorem order819 : 819 ≤ capacity ((819-3)^2) :=
  capacity_of_certificate 819 (marks base821 674040 1 381 819) (by decide +kernel)

theorem range808 (m : ℕ) (hl : 808 ≤ m) (hh : m ≤ 819) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e808 : m = 808
  · subst m; exact order808
  by_cases e809 : m = 809
  · subst m; exact order809
  by_cases e810 : m = 810
  · subst m; exact order810
  by_cases e811 : m = 811
  · subst m; exact order811
  by_cases e812 : m = 812
  · subst m; exact order812
  by_cases e813 : m = 813
  · subst m; exact order813
  by_cases e814 : m = 814
  · subst m; exact order814
  by_cases e815 : m = 815
  · subst m; exact order815
  by_cases e816 : m = 816
  · subst m; exact order816
  by_cases e817 : m = 817
  · subst m; exact order817
  by_cases e818 : m = 818
  · subst m; exact order818
  have e : m = 819 := by omega
  subst m
  exact order819

end W866.GainThree
