import GainBases887
import GainBases953

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order940 : 940 ≤ capacity ((940-3)^2) :=
  capacity_of_certificate 940 (marks base941 885480 1 891 940) (by decide +kernel)

private theorem order941 : 941 ≤ capacity ((941-3)^2) :=
  capacity_of_certificate 941 (marks base941 885480 1 238 941) (by decide +kernel)

private theorem order942 : 942 ≤ capacity ((942-3)^2) :=
  capacity_of_certificate 942 (marks base947 896808 1 485 942) (by decide +kernel)

private theorem order943 : 943 ≤ capacity ((943-3)^2) :=
  capacity_of_certificate 943 (marks base947 896808 1 263 943) (by decide +kernel)

private theorem order944 : 944 ≤ capacity ((944-3)^2) :=
  capacity_of_certificate 944 (marks base947 896808 1 262 944) (by decide +kernel)

private theorem order945 : 945 ≤ capacity ((945-3)^2) :=
  capacity_of_certificate 945 (marks base947 896808 1 822 945) (by decide +kernel)

private theorem order946 : 946 ≤ capacity ((946-3)^2) :=
  capacity_of_certificate 946 (marks base947 896808 1 821 946) (by decide +kernel)

private theorem order947 : 947 ≤ capacity ((947-3)^2) :=
  capacity_of_certificate 947 (marks base947 896808 1 259 947) (by decide +kernel)

private theorem order948 : 948 ≤ capacity ((948-3)^2) :=
  capacity_of_certificate 948 (marks base953 908208 1 819 948) (by decide +kernel)

private theorem order949 : 949 ≤ capacity ((949-3)^2) :=
  capacity_of_certificate 949 (marks base953 908208 1 818 949) (by decide +kernel)

private theorem order950 : 950 ≤ capacity ((950-3)^2) :=
  capacity_of_certificate 950 (marks base953 908208 1 817 950) (by decide +kernel)

private theorem order951 : 951 ≤ capacity ((951-3)^2) :=
  capacity_of_certificate 951 (marks base953 908208 1 940 951) (by decide +kernel)

theorem range940 (m : ℕ) (hl : 940 ≤ m) (hh : m ≤ 951) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e940 : m = 940
  · subst m; exact order940
  by_cases e941 : m = 941
  · subst m; exact order941
  by_cases e942 : m = 942
  · subst m; exact order942
  by_cases e943 : m = 943
  · subst m; exact order943
  by_cases e944 : m = 944
  · subst m; exact order944
  by_cases e945 : m = 945
  · subst m; exact order945
  by_cases e946 : m = 946
  · subst m; exact order946
  by_cases e947 : m = 947
  · subst m; exact order947
  by_cases e948 : m = 948
  · subst m; exact order948
  by_cases e949 : m = 949
  · subst m; exact order949
  by_cases e950 : m = 950
  · subst m; exact order950
  have e : m = 951 := by omega
  subst m
  exact order951

end W866.GainThree
