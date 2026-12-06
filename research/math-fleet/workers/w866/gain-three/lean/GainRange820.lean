import GainBases787
import GainBases839

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order820 : 820 ≤ capacity ((820-3)^2) :=
  capacity_of_certificate 820 (marks base821 674040 1 380 820) (by decide +kernel)

private theorem order821 : 821 ≤ capacity ((821-3)^2) :=
  capacity_of_certificate 821 (marks base821 674040 1 379 821) (by decide +kernel)

private theorem order822 : 822 ≤ capacity ((822-3)^2) :=
  capacity_of_certificate 822 (marks base823 677328 1 118 822) (by decide +kernel)

private theorem order823 : 823 ≤ capacity ((823-3)^2) :=
  capacity_of_certificate 823 (marks base823 677328 1 131 823) (by decide +kernel)

private theorem order824 : 824 ≤ capacity ((824-3)^2) :=
  capacity_of_certificate 824 (marks base827 683928 1 396 824) (by decide +kernel)

private theorem order825 : 825 ≤ capacity ((825-3)^2) :=
  capacity_of_certificate 825 (marks base827 683928 1 396 825) (by decide +kernel)

private theorem order826 : 826 ≤ capacity ((826-3)^2) :=
  capacity_of_certificate 826 (marks base827 683928 1 704 826) (by decide +kernel)

private theorem order827 : 827 ≤ capacity ((827-3)^2) :=
  capacity_of_certificate 827 (marks base827 683928 1 584 827) (by decide +kernel)

private theorem order828 : 828 ≤ capacity ((828-3)^2) :=
  capacity_of_certificate 828 (marks base829 687240 1 99 828) (by decide +kernel)

private theorem order829 : 829 ≤ capacity ((829-3)^2) :=
  capacity_of_certificate 829 (marks base829 687240 1 98 829) (by decide +kernel)

private theorem order830 : 830 ≤ capacity ((830-3)^2) :=
  capacity_of_certificate 830 (marks base839 703920 11 674 830) (by decide +kernel)

private theorem order831 : 831 ≤ capacity ((831-3)^2) :=
  capacity_of_certificate 831 (marks base839 703920 11 674 831) (by decide +kernel)

theorem range820 (m : ℕ) (hl : 820 ≤ m) (hh : m ≤ 831) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e820 : m = 820
  · subst m; exact order820
  by_cases e821 : m = 821
  · subst m; exact order821
  by_cases e822 : m = 822
  · subst m; exact order822
  by_cases e823 : m = 823
  · subst m; exact order823
  by_cases e824 : m = 824
  · subst m; exact order824
  by_cases e825 : m = 825
  · subst m; exact order825
  by_cases e826 : m = 826
  · subst m; exact order826
  by_cases e827 : m = 827
  · subst m; exact order827
  by_cases e828 : m = 828
  · subst m; exact order828
  by_cases e829 : m = 829
  · subst m; exact order829
  by_cases e830 : m = 830
  · subst m; exact order830
  have e : m = 831 := by omega
  subst m
  exact order831

end W866.GainThree
