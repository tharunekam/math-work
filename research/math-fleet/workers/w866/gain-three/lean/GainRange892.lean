import GainBases887

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order892 : 892 ≤ capacity ((892-3)^2) :=
  capacity_of_certificate 892 (marks base907 822648 455 92 892) (by decide +kernel)

private theorem order893 : 893 ≤ capacity ((893-3)^2) :=
  capacity_of_certificate 893 (marks base907 822648 187 152 893) (by decide +kernel)

private theorem order894 : 894 ≤ capacity ((894-3)^2) :=
  capacity_of_certificate 894 (marks base907 822648 31 203 894) (by decide +kernel)

private theorem order895 : 895 ≤ capacity ((895-3)^2) :=
  capacity_of_certificate 895 (marks base907 822648 31 202 895) (by decide +kernel)

private theorem order896 : 896 ≤ capacity ((896-3)^2) :=
  capacity_of_certificate 896 (marks base907 822648 31 201 896) (by decide +kernel)

private theorem order897 : 897 ≤ capacity ((897-3)^2) :=
  capacity_of_certificate 897 (marks base907 822648 31 201 897) (by decide +kernel)

private theorem order898 : 898 ≤ capacity ((898-3)^2) :=
  capacity_of_certificate 898 (marks base907 822648 1 707 898) (by decide +kernel)

private theorem order899 : 899 ≤ capacity ((899-3)^2) :=
  capacity_of_certificate 899 (marks base907 822648 1 703 899) (by decide +kernel)

private theorem order900 : 900 ≤ capacity ((900-3)^2) :=
  capacity_of_certificate 900 (marks base907 822648 1 703 900) (by decide +kernel)

private theorem order901 : 901 ≤ capacity ((901-3)^2) :=
  capacity_of_certificate 901 (marks base907 822648 1 704 901) (by decide +kernel)

private theorem order902 : 902 ≤ capacity ((902-3)^2) :=
  capacity_of_certificate 902 (marks base907 822648 1 703 902) (by decide +kernel)

private theorem order903 : 903 ≤ capacity ((903-3)^2) :=
  capacity_of_certificate 903 (marks base907 822648 1 703 903) (by decide +kernel)

theorem range892 (m : ℕ) (hl : 892 ≤ m) (hh : m ≤ 903) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e892 : m = 892
  · subst m; exact order892
  by_cases e893 : m = 893
  · subst m; exact order893
  by_cases e894 : m = 894
  · subst m; exact order894
  by_cases e895 : m = 895
  · subst m; exact order895
  by_cases e896 : m = 896
  · subst m; exact order896
  by_cases e897 : m = 897
  · subst m; exact order897
  by_cases e898 : m = 898
  · subst m; exact order898
  by_cases e899 : m = 899
  · subst m; exact order899
  by_cases e900 : m = 900
  · subst m; exact order900
  by_cases e901 : m = 901
  · subst m; exact order901
  by_cases e902 : m = 902
  · subst m; exact order902
  have e : m = 903 := by omega
  subst m
  exact order903

end W866.GainThree
