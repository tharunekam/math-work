import GainBases1013

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order1012 : 1012 ≤ capacity ((1012-3)^2) :=
  capacity_of_certificate 1012 (marks base1013 1026168 1 362 1012) (by decide +kernel)

private theorem order1013 : 1013 ≤ capacity ((1013-3)^2) :=
  capacity_of_certificate 1013 (marks base1013 1026168 1 664 1013) (by decide +kernel)

private theorem order1014 : 1014 ≤ capacity ((1014-3)^2) :=
  capacity_of_certificate 1014 (marks base1021 1042440 1 785 1014) (by decide +kernel)

private theorem order1015 : 1015 ≤ capacity ((1015-3)^2) :=
  capacity_of_certificate 1015 (marks base1019 1038360 1 121 1015) (by decide +kernel)

private theorem order1016 : 1016 ≤ capacity ((1016-3)^2) :=
  capacity_of_certificate 1016 (marks base1019 1038360 1 119 1016) (by decide +kernel)

private theorem order1017 : 1017 ≤ capacity ((1017-3)^2) :=
  capacity_of_certificate 1017 (marks base1019 1038360 1 119 1017) (by decide +kernel)

private theorem order1018 : 1018 ≤ capacity ((1018-3)^2) :=
  capacity_of_certificate 1018 (marks base1019 1038360 1 119 1018) (by decide +kernel)

private theorem order1019 : 1019 ≤ capacity ((1019-3)^2) :=
  capacity_of_certificate 1019 (marks base1019 1038360 1 119 1019) (by decide +kernel)

private theorem order1020 : 1020 ≤ capacity ((1020-3)^2) :=
  capacity_of_certificate 1020 (marks base1021 1042440 1 783 1020) (by decide +kernel)

private theorem order1021 : 1021 ≤ capacity ((1021-3)^2) :=
  capacity_of_certificate 1021 (marks base1021 1042440 1 782 1021) (by decide +kernel)

private theorem order1022 : 1022 ≤ capacity ((1022-3)^2) :=
  capacity_of_certificate 1022 (marks base1033 1067088 5 558 1022) (by decide +kernel)

private theorem order1023 : 1023 ≤ capacity ((1023-3)^2) :=
  capacity_of_certificate 1023 (marks base1033 1067088 5 558 1023) (by decide +kernel)

theorem range1012 (m : ℕ) (hl : 1012 ≤ m) (hh : m ≤ 1023) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e1012 : m = 1012
  · subst m; exact order1012
  by_cases e1013 : m = 1013
  · subst m; exact order1013
  by_cases e1014 : m = 1014
  · subst m; exact order1014
  by_cases e1015 : m = 1015
  · subst m; exact order1015
  by_cases e1016 : m = 1016
  · subst m; exact order1016
  by_cases e1017 : m = 1017
  · subst m; exact order1017
  by_cases e1018 : m = 1018
  · subst m; exact order1018
  by_cases e1019 : m = 1019
  · subst m; exact order1019
  by_cases e1020 : m = 1020
  · subst m; exact order1020
  by_cases e1021 : m = 1021
  · subst m; exact order1021
  by_cases e1022 : m = 1022
  · subst m; exact order1022
  have e : m = 1023 := by omega
  subst m
  exact order1023

end W866.GainThree
