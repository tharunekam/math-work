import GainBases733

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order748 : 748 ≤ capacity ((748-3)^2) :=
  capacity_of_certificate 748 (marks base751 564000 1 213 748) (by decide +kernel)

private theorem order749 : 749 ≤ capacity ((749-3)^2) :=
  capacity_of_certificate 749 (marks base751 564000 1 210 749) (by decide +kernel)

private theorem order750 : 750 ≤ capacity ((750-3)^2) :=
  capacity_of_certificate 750 (marks base751 564000 1 210 750) (by decide +kernel)

private theorem order751 : 751 ≤ capacity ((751-3)^2) :=
  capacity_of_certificate 751 (marks base751 564000 1 101 751) (by decide +kernel)

private theorem order752 : 752 ≤ capacity ((752-3)^2) :=
  capacity_of_certificate 752 (marks base757 573048 1 432 752) (by decide +kernel)

private theorem order753 : 753 ≤ capacity ((753-3)^2) :=
  capacity_of_certificate 753 (marks base757 573048 1 431 753) (by decide +kernel)

private theorem order754 : 754 ≤ capacity ((754-3)^2) :=
  capacity_of_certificate 754 (marks base757 573048 1 432 754) (by decide +kernel)

private theorem order755 : 755 ≤ capacity ((755-3)^2) :=
  capacity_of_certificate 755 (marks base757 573048 1 431 755) (by decide +kernel)

private theorem order756 : 756 ≤ capacity ((756-3)^2) :=
  capacity_of_certificate 756 (marks base757 573048 1 432 756) (by decide +kernel)

private theorem order757 : 757 ≤ capacity ((757-3)^2) :=
  capacity_of_certificate 757 (marks base757 573048 1 431 757) (by decide +kernel)

private theorem order758 : 758 ≤ capacity ((758-3)^2) :=
  capacity_of_certificate 758 (marks base761 579120 7 660 758) (by decide +kernel)

private theorem order759 : 759 ≤ capacity ((759-3)^2) :=
  capacity_of_certificate 759 (marks base761 579120 1 251 759) (by decide +kernel)

theorem range748 (m : ℕ) (hl : 748 ≤ m) (hh : m ≤ 759) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e748 : m = 748
  · subst m; exact order748
  by_cases e749 : m = 749
  · subst m; exact order749
  by_cases e750 : m = 750
  · subst m; exact order750
  by_cases e751 : m = 751
  · subst m; exact order751
  by_cases e752 : m = 752
  · subst m; exact order752
  by_cases e753 : m = 753
  · subst m; exact order753
  by_cases e754 : m = 754
  · subst m; exact order754
  by_cases e755 : m = 755
  · subst m; exact order755
  by_cases e756 : m = 756
  · subst m; exact order756
  by_cases e757 : m = 757
  · subst m; exact order757
  by_cases e758 : m = 758
  · subst m; exact order758
  have e : m = 759 := by omega
  subst m
  exact order759

end W866.GainThree
