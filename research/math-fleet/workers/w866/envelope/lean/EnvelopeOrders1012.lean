import EnvelopeBases136

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order1012 : 1012 ≤ capacity ((1012 - gainAt 1012) ^ 2) :=
  order_of_certificate (m := 1012) (gain := gainAt 1012) (xs := marks baseBose1013 1026168 109 922 1012) (by decide +kernel)

private theorem order1013 : 1013 ≤ capacity ((1013 - gainAt 1013) ^ 2) :=
  order_of_certificate (m := 1013) (gain := gainAt 1013) (xs := marks baseBose1013 1026168 59 545 1013) (by decide +kernel)

private theorem order1014 : 1014 ≤ capacity ((1014 - gainAt 1014) ^ 2) :=
  order_of_certificate (m := 1014) (gain := gainAt 1014) (xs := marks baseBose1021 1042440 1 785 1014) (by decide +kernel)

private theorem order1015 : 1015 ≤ capacity ((1015 - gainAt 1015) ^ 2) :=
  order_of_certificate (m := 1015) (gain := gainAt 1015) (xs := marks baseBose1021 1042440 1 783 1015) (by decide +kernel)

private theorem order1016 : 1016 ≤ capacity ((1016 - gainAt 1016) ^ 2) :=
  order_of_certificate (m := 1016) (gain := gainAt 1016) (xs := marks baseBose1021 1042440 1 783 1016) (by decide +kernel)

private theorem order1017 : 1017 ≤ capacity ((1017 - gainAt 1017) ^ 2) :=
  order_of_certificate (m := 1017) (gain := gainAt 1017) (xs := marks baseBose1021 1042440 1 783 1017) (by decide +kernel)

private theorem order1018 : 1018 ≤ capacity ((1018 - gainAt 1018) ^ 2) :=
  order_of_certificate (m := 1018) (gain := gainAt 1018) (xs := marks baseBose1019 1038360 59 361 1018) (by decide +kernel)

private theorem order1019 : 1019 ≤ capacity ((1019 - gainAt 1019) ^ 2) :=
  order_of_certificate (m := 1019) (gain := gainAt 1019) (xs := marks baseBose1021 1042440 1 783 1019) (by decide +kernel)

private theorem order1020 : 1020 ≤ capacity ((1020 - gainAt 1020) ^ 2) :=
  order_of_certificate (m := 1020) (gain := gainAt 1020) (xs := marks baseBose1021 1042440 1 783 1020) (by decide +kernel)

private theorem order1021 : 1021 ≤ capacity ((1021 - gainAt 1021) ^ 2) :=
  order_of_certificate (m := 1021) (gain := gainAt 1021) (xs := marks baseBose1021 1042440 37 583 1021) (by decide +kernel)

private theorem order1022 : 1022 ≤ capacity ((1022 - gainAt 1022) ^ 2) :=
  order_of_certificate (m := 1022) (gain := gainAt 1022) (xs := marks baseBose1031 1062960 107 465 1022) (by decide +kernel)

private theorem order1023 : 1023 ≤ capacity ((1023 - gainAt 1023) ^ 2) :=
  order_of_certificate (m := 1023) (gain := gainAt 1023) (xs := marks baseBose1031 1062960 107 465 1023) (by decide +kernel)

theorem range1012 (m : ℕ) (hl : 1012 ≤ m) (hh : m ≤ 1023) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq1012 : m = 1012
  · subst m; exact order1012
  by_cases eq1013 : m = 1013
  · subst m; exact order1013
  by_cases eq1014 : m = 1014
  · subst m; exact order1014
  by_cases eq1015 : m = 1015
  · subst m; exact order1015
  by_cases eq1016 : m = 1016
  · subst m; exact order1016
  by_cases eq1017 : m = 1017
  · subst m; exact order1017
  by_cases eq1018 : m = 1018
  · subst m; exact order1018
  by_cases eq1019 : m = 1019
  · subst m; exact order1019
  by_cases eq1020 : m = 1020
  · subst m; exact order1020
  by_cases eq1021 : m = 1021
  · subst m; exact order1021
  by_cases eq1022 : m = 1022
  · subst m; exact order1022
  have eq : m = 1023 := by omega
  subst m
  exact order1023

end W866.RulerEnvelope
