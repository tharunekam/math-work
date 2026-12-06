import EnvelopeBases136

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order1024 : 1024 ≤ capacity ((1024 - gainAt 1024) ^ 2) :=
  order_of_certificate (m := 1024) (gain := gainAt 1024) (xs := marks baseBose1033 1067088 5 556 1024) (by decide +kernel)

private theorem order1025 : 1025 ≤ capacity ((1025 - gainAt 1025) ^ 2) :=
  order_of_certificate (m := 1025) (gain := gainAt 1025) (xs := marks baseBose1033 1067088 5 556 1025) (by decide +kernel)

private theorem order1026 : 1026 ≤ capacity ((1026 - gainAt 1026) ^ 2) :=
  order_of_certificate (m := 1026) (gain := gainAt 1026) (xs := marks baseBose1033 1067088 5 555 1026) (by decide +kernel)

private theorem order1027 : 1027 ≤ capacity ((1027 - gainAt 1027) ^ 2) :=
  order_of_certificate (m := 1027) (gain := gainAt 1027) (xs := marks baseBose1033 1067088 5 555 1027) (by decide +kernel)

private theorem order1028 : 1028 ≤ capacity ((1028 - gainAt 1028) ^ 2) :=
  order_of_certificate (m := 1028) (gain := gainAt 1028) (xs := marks baseBose1031 1062960 7 234 1028) (by decide +kernel)

private theorem order1029 : 1029 ≤ capacity ((1029 - gainAt 1029) ^ 2) :=
  order_of_certificate (m := 1029) (gain := gainAt 1029) (xs := marks baseBose1033 1067088 85 640 1029) (by decide +kernel)

theorem range1024 (m : ℕ) (hl : 1024 ≤ m) (hh : m ≤ 1029) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq1024 : m = 1024
  · subst m; exact order1024
  by_cases eq1025 : m = 1025
  · subst m; exact order1025
  by_cases eq1026 : m = 1026
  · subst m; exact order1026
  by_cases eq1027 : m = 1027
  · subst m; exact order1027
  by_cases eq1028 : m = 1028
  · subst m; exact order1028
  have eq : m = 1029 := by omega
  subst m
  exact order1029

end W866.RulerEnvelope
