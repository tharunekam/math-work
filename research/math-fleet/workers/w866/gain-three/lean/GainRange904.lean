import GainBases887

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order904 : 904 ≤ capacity ((904-3)^2) :=
  capacity_of_certificate 904 (marks base907 822648 1 704 904) (by decide +kernel)

private theorem order905 : 905 ≤ capacity ((905-3)^2) :=
  capacity_of_certificate 905 (marks base907 822648 1 703 905) (by decide +kernel)

private theorem order906 : 906 ≤ capacity ((906-3)^2) :=
  capacity_of_certificate 906 (marks base907 822648 1 89 906) (by decide +kernel)

private theorem order907 : 907 ≤ capacity ((907-3)^2) :=
  capacity_of_certificate 907 (marks base907 822648 1 88 907) (by decide +kernel)

private theorem order908 : 908 ≤ capacity ((908-3)^2) :=
  capacity_of_certificate 908 (marks base911 829920 1 468 908) (by decide +kernel)

private theorem order909 : 909 ≤ capacity ((909-3)^2) :=
  capacity_of_certificate 909 (marks base911 829920 1 633 909) (by decide +kernel)

private theorem order910 : 910 ≤ capacity ((910-3)^2) :=
  capacity_of_certificate 910 (marks base911 829920 1 90 910) (by decide +kernel)

private theorem order911 : 911 ≤ capacity ((911-3)^2) :=
  capacity_of_certificate 911 (marks base911 829920 1 468 911) (by decide +kernel)

private theorem order912 : 912 ≤ capacity ((912-3)^2) :=
  capacity_of_certificate 912 (marks base919 844560 1 426 912) (by decide +kernel)

private theorem order913 : 913 ≤ capacity ((913-3)^2) :=
  capacity_of_certificate 913 (marks base919 844560 1 425 913) (by decide +kernel)

private theorem order914 : 914 ≤ capacity ((914-3)^2) :=
  capacity_of_certificate 914 (marks base919 844560 1 424 914) (by decide +kernel)

private theorem order915 : 915 ≤ capacity ((915-3)^2) :=
  capacity_of_certificate 915 (marks base919 844560 1 423 915) (by decide +kernel)

theorem range904 (m : ℕ) (hl : 904 ≤ m) (hh : m ≤ 915) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e904 : m = 904
  · subst m; exact order904
  by_cases e905 : m = 905
  · subst m; exact order905
  by_cases e906 : m = 906
  · subst m; exact order906
  by_cases e907 : m = 907
  · subst m; exact order907
  by_cases e908 : m = 908
  · subst m; exact order908
  by_cases e909 : m = 909
  · subst m; exact order909
  by_cases e910 : m = 910
  · subst m; exact order910
  by_cases e911 : m = 911
  · subst m; exact order911
  by_cases e912 : m = 912
  · subst m; exact order912
  by_cases e913 : m = 913
  · subst m; exact order913
  by_cases e914 : m = 914
  · subst m; exact order914
  have e : m = 915 := by omega
  subst m
  exact order915

end W866.GainThree
