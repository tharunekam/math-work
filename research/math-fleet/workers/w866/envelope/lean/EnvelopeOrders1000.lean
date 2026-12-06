import EnvelopeBases136

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order1000 : 1000 ≤ capacity ((1000 - gainAt 1000) ^ 2) :=
  order_of_certificate (m := 1000) (gain := gainAt 1000) (xs := marks baseBose1009 1018080 209 924 1000) (by decide +kernel)

private theorem order1001 : 1001 ≤ capacity ((1001 - gainAt 1001) ^ 2) :=
  order_of_certificate (m := 1001) (gain := gainAt 1001) (xs := marks baseBose1013 1026168 191 512 1001) (by decide +kernel)

private theorem order1002 : 1002 ≤ capacity ((1002 - gainAt 1002) ^ 2) :=
  order_of_certificate (m := 1002) (gain := gainAt 1002) (xs := marks baseBose1013 1026168 191 512 1002) (by decide +kernel)

private theorem order1003 : 1003 ≤ capacity ((1003 - gainAt 1003) ^ 2) :=
  order_of_certificate (m := 1003) (gain := gainAt 1003) (xs := marks baseBose1013 1026168 191 512 1003) (by decide +kernel)

private theorem order1004 : 1004 ≤ capacity ((1004 - gainAt 1004) ^ 2) :=
  order_of_certificate (m := 1004) (gain := gainAt 1004) (xs := marks baseBose1009 1018080 409 356 1004) (by decide +kernel)

private theorem order1005 : 1005 ≤ capacity ((1005 - gainAt 1005) ^ 2) :=
  order_of_certificate (m := 1005) (gain := gainAt 1005) (xs := marks baseBose1009 1018080 311 126 1005) (by decide +kernel)

private theorem order1006 : 1006 ≤ capacity ((1006 - gainAt 1006) ^ 2) :=
  order_of_certificate (m := 1006) (gain := gainAt 1006) (xs := marks baseBose1013 1026168 109 927 1006) (by decide +kernel)

private theorem order1007 : 1007 ≤ capacity ((1007 - gainAt 1007) ^ 2) :=
  order_of_certificate (m := 1007) (gain := gainAt 1007) (xs := marks baseBose1013 1026168 109 926 1007) (by decide +kernel)

private theorem order1008 : 1008 ≤ capacity ((1008 - gainAt 1008) ^ 2) :=
  order_of_certificate (m := 1008) (gain := gainAt 1008) (xs := marks baseBose1013 1026168 109 926 1008) (by decide +kernel)

private theorem order1009 : 1009 ≤ capacity ((1009 - gainAt 1009) ^ 2) :=
  order_of_certificate (m := 1009) (gain := gainAt 1009) (xs := marks baseBose1013 1026168 7 262 1009) (by decide +kernel)

private theorem order1010 : 1010 ≤ capacity ((1010 - gainAt 1010) ^ 2) :=
  order_of_certificate (m := 1010) (gain := gainAt 1010) (xs := marks baseBose1013 1026168 109 923 1010) (by decide +kernel)

private theorem order1011 : 1011 ≤ capacity ((1011 - gainAt 1011) ^ 2) :=
  order_of_certificate (m := 1011) (gain := gainAt 1011) (xs := marks baseBose1019 1038360 107 37 1011) (by decide +kernel)

theorem range1000 (m : ℕ) (hl : 1000 ≤ m) (hh : m ≤ 1011) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq1000 : m = 1000
  · subst m; exact order1000
  by_cases eq1001 : m = 1001
  · subst m; exact order1001
  by_cases eq1002 : m = 1002
  · subst m; exact order1002
  by_cases eq1003 : m = 1003
  · subst m; exact order1003
  by_cases eq1004 : m = 1004
  · subst m; exact order1004
  by_cases eq1005 : m = 1005
  · subst m; exact order1005
  by_cases eq1006 : m = 1006
  · subst m; exact order1006
  by_cases eq1007 : m = 1007
  · subst m; exact order1007
  by_cases eq1008 : m = 1008
  · subst m; exact order1008
  by_cases eq1009 : m = 1009
  · subst m; exact order1009
  by_cases eq1010 : m = 1010
  · subst m; exact order1010
  have eq : m = 1011 := by omega
  subst m
  exact order1011

end W866.RulerEnvelope
