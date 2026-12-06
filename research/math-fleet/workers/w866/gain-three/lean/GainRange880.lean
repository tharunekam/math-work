import GainBases839
import GainBases887

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order880 : 880 ≤ capacity ((880-3)^2) :=
  capacity_of_certificate 880 (marks base881 776160 1 159 880) (by decide +kernel)

private theorem order881 : 881 ≤ capacity ((881-3)^2) :=
  capacity_of_certificate 881 (marks base881 776160 1 159 881) (by decide +kernel)

private theorem order882 : 882 ≤ capacity ((882-3)^2) :=
  capacity_of_certificate 882 (marks base883 779688 1 0 882) (by decide +kernel)

private theorem order883 : 883 ≤ capacity ((883-3)^2) :=
  capacity_of_certificate 883 (marks base883 779688 1 0 883) (by decide +kernel)

private theorem order884 : 884 ≤ capacity ((884-3)^2) :=
  capacity_of_certificate 884 (marks base887 786768 1 667 884) (by decide +kernel)

private theorem order885 : 885 ≤ capacity ((885-3)^2) :=
  capacity_of_certificate 885 (marks base887 786768 1 668 885) (by decide +kernel)

private theorem order886 : 886 ≤ capacity ((886-3)^2) :=
  capacity_of_certificate 886 (marks base887 786768 1 667 886) (by decide +kernel)

private theorem order887 : 887 ≤ capacity ((887-3)^2) :=
  capacity_of_certificate 887 (marks base887 786768 1 666 887) (by decide +kernel)

private theorem order888 : 888 ≤ capacity ((888-3)^2) :=
  capacity_of_certificate 888 (marks base907 822648 1081 643 888) (by decide +kernel)

private theorem order889 : 889 ≤ capacity ((889-3)^2) :=
  capacity_of_certificate 889 (marks base907 822648 829 115 889) (by decide +kernel)

private theorem order890 : 890 ≤ capacity ((890-3)^2) :=
  capacity_of_certificate 890 (marks base907 822648 187 154 890) (by decide +kernel)

private theorem order891 : 891 ≤ capacity ((891-3)^2) :=
  capacity_of_certificate 891 (marks base907 822648 187 154 891) (by decide +kernel)

theorem range880 (m : ℕ) (hl : 880 ≤ m) (hh : m ≤ 891) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e880 : m = 880
  · subst m; exact order880
  by_cases e881 : m = 881
  · subst m; exact order881
  by_cases e882 : m = 882
  · subst m; exact order882
  by_cases e883 : m = 883
  · subst m; exact order883
  by_cases e884 : m = 884
  · subst m; exact order884
  by_cases e885 : m = 885
  · subst m; exact order885
  by_cases e886 : m = 886
  · subst m; exact order886
  by_cases e887 : m = 887
  · subst m; exact order887
  by_cases e888 : m = 888
  · subst m; exact order888
  by_cases e889 : m = 889
  · subst m; exact order889
  by_cases e890 : m = 890
  · subst m; exact order890
  have e : m = 891 := by omega
  subst m
  exact order891

end W866.GainThree
