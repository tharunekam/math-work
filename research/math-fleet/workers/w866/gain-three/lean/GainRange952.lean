import GainBases953

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order952 : 952 ≤ capacity ((952-3)^2) :=
  capacity_of_certificate 952 (marks base953 908208 1 907 952) (by decide +kernel)

private theorem order953 : 953 ≤ capacity ((953-3)^2) :=
  capacity_of_certificate 953 (marks base953 908208 1 940 953) (by decide +kernel)

private theorem order954 : 954 ≤ capacity ((954-3)^2) :=
  capacity_of_certificate 954 (marks base967 935088 5 360 954) (by decide +kernel)

private theorem order955 : 955 ≤ capacity ((955-3)^2) :=
  capacity_of_certificate 955 (marks base967 935088 5 360 955) (by decide +kernel)

private theorem order956 : 956 ≤ capacity ((956-3)^2) :=
  capacity_of_certificate 956 (marks base967 935088 5 358 956) (by decide +kernel)

private theorem order957 : 957 ≤ capacity ((957-3)^2) :=
  capacity_of_certificate 957 (marks base967 935088 1 936 957) (by decide +kernel)

private theorem order958 : 958 ≤ capacity ((958-3)^2) :=
  capacity_of_certificate 958 (marks base967 935088 5 357 958) (by decide +kernel)

private theorem order959 : 959 ≤ capacity ((959-3)^2) :=
  capacity_of_certificate 959 (marks base967 935088 5 357 959) (by decide +kernel)

private theorem order960 : 960 ≤ capacity ((960-3)^2) :=
  capacity_of_certificate 960 (marks base967 935088 1 933 960) (by decide +kernel)

private theorem order961 : 961 ≤ capacity ((961-3)^2) :=
  capacity_of_certificate 961 (marks base967 935088 5 354 961) (by decide +kernel)

private theorem order962 : 962 ≤ capacity ((962-3)^2) :=
  capacity_of_certificate 962 (marks base967 935088 5 353 962) (by decide +kernel)

private theorem order963 : 963 ≤ capacity ((963-3)^2) :=
  capacity_of_certificate 963 (marks base967 935088 1 266 963) (by decide +kernel)

theorem range952 (m : ℕ) (hl : 952 ≤ m) (hh : m ≤ 963) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e952 : m = 952
  · subst m; exact order952
  by_cases e953 : m = 953
  · subst m; exact order953
  by_cases e954 : m = 954
  · subst m; exact order954
  by_cases e955 : m = 955
  · subst m; exact order955
  by_cases e956 : m = 956
  · subst m; exact order956
  by_cases e957 : m = 957
  · subst m; exact order957
  by_cases e958 : m = 958
  · subst m; exact order958
  by_cases e959 : m = 959
  · subst m; exact order959
  by_cases e960 : m = 960
  · subst m; exact order960
  by_cases e961 : m = 961
  · subst m; exact order961
  by_cases e962 : m = 962
  · subst m; exact order962
  have e : m = 963 := by omega
  subst m
  exact order963

end W866.GainThree
