import EnvelopeBases136

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order988 : 988 ≤ capacity ((988 - gainAt 988) ^ 2) :=
  order_of_certificate (m := 988) (gain := gainAt 988) (xs := marks baseBose997 994008 37 13 988) (by decide +kernel)

private theorem order989 : 989 ≤ capacity ((989 - gainAt 989) ^ 2) :=
  order_of_certificate (m := 989) (gain := gainAt 989) (xs := marks baseBose997 994008 37 13 989) (by decide +kernel)

private theorem order990 : 990 ≤ capacity ((990 - gainAt 990) ^ 2) :=
  order_of_certificate (m := 990) (gain := gainAt 990) (xs := marks baseBose991 982080 89 39 990) (by decide +kernel)

private theorem order991 : 991 ≤ capacity ((991 - gainAt 991) ^ 2) :=
  order_of_certificate (m := 991) (gain := gainAt 991) (xs := marks baseBose991 982080 19 218 991) (by decide +kernel)

private theorem order992 : 992 ≤ capacity ((992 - gainAt 992) ^ 2) :=
  order_of_certificate (m := 992) (gain := gainAt 992) (xs := marks baseBose997 994008 37 9 992) (by decide +kernel)

private theorem order993 : 993 ≤ capacity ((993 - gainAt 993) ^ 2) :=
  order_of_certificate (m := 993) (gain := gainAt 993) (xs := marks baseBose997 994008 37 9 993) (by decide +kernel)

private theorem order994 : 994 ≤ capacity ((994 - gainAt 994) ^ 2) :=
  order_of_certificate (m := 994) (gain := gainAt 994) (xs := marks baseBose997 994008 115 913 994) (by decide +kernel)

private theorem order995 : 995 ≤ capacity ((995 - gainAt 995) ^ 2) :=
  order_of_certificate (m := 995) (gain := gainAt 995) (xs := marks baseBose997 994008 115 912 995) (by decide +kernel)

private theorem order996 : 996 ≤ capacity ((996 - gainAt 996) ^ 2) :=
  order_of_certificate (m := 996) (gain := gainAt 996) (xs := marks baseBose997 994008 37 5 996) (by decide +kernel)

private theorem order997 : 997 ≤ capacity ((997 - gainAt 997) ^ 2) :=
  order_of_certificate (m := 997) (gain := gainAt 997) (xs := marks baseBose997 994008 37 5 997) (by decide +kernel)

private theorem order998 : 998 ≤ capacity ((998 - gainAt 998) ^ 2) :=
  order_of_certificate (m := 998) (gain := gainAt 998) (xs := marks baseBose1009 1018080 613 905 998) (by decide +kernel)

private theorem order999 : 999 ≤ capacity ((999 - gainAt 999) ^ 2) :=
  order_of_certificate (m := 999) (gain := gainAt 999) (xs := marks baseBose1009 1018080 461 358 999) (by decide +kernel)

theorem range988 (m : ℕ) (hl : 988 ≤ m) (hh : m ≤ 999) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq988 : m = 988
  · subst m; exact order988
  by_cases eq989 : m = 989
  · subst m; exact order989
  by_cases eq990 : m = 990
  · subst m; exact order990
  by_cases eq991 : m = 991
  · subst m; exact order991
  by_cases eq992 : m = 992
  · subst m; exact order992
  by_cases eq993 : m = 993
  · subst m; exact order993
  by_cases eq994 : m = 994
  · subst m; exact order994
  by_cases eq995 : m = 995
  · subst m; exact order995
  by_cases eq996 : m = 996
  · subst m; exact order996
  by_cases eq997 : m = 997
  · subst m; exact order997
  by_cases eq998 : m = 998
  · subst m; exact order998
  have eq : m = 999 := by omega
  subst m
  exact order999

end W866.RulerEnvelope
