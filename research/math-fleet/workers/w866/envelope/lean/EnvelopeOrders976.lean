import EnvelopeBases128
import EnvelopeBases136

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order976 : 976 ≤ capacity ((976 - gainAt 976) ^ 2) :=
  order_of_certificate (m := 976) (gain := gainAt 976) (xs := marks baseBose983 966288 11 179 976) (by decide +kernel)

private theorem order977 : 977 ≤ capacity ((977 - gainAt 977) ^ 2) :=
  order_of_certificate (m := 977) (gain := gainAt 977) (xs := marks baseBose977 954528 35 260 977) (by decide +kernel)

private theorem order978 : 978 ≤ capacity ((978 - gainAt 978) ^ 2) :=
  order_of_certificate (m := 978) (gain := gainAt 978) (xs := marks baseBose983 966288 137 64 978) (by decide +kernel)

private theorem order979 : 979 ≤ capacity ((979 - gainAt 979) ^ 2) :=
  order_of_certificate (m := 979) (gain := gainAt 979) (xs := marks baseBose983 966288 151 370 979) (by decide +kernel)

private theorem order980 : 980 ≤ capacity ((980 - gainAt 980) ^ 2) :=
  order_of_certificate (m := 980) (gain := gainAt 980) (xs := marks baseBose983 966288 175 847 980) (by decide +kernel)

private theorem order981 : 981 ≤ capacity ((981 - gainAt 981) ^ 2) :=
  order_of_certificate (m := 981) (gain := gainAt 981) (xs := marks baseBose983 966288 17 580 981) (by decide +kernel)

private theorem order982 : 982 ≤ capacity ((982 - gainAt 982) ^ 2) :=
  order_of_certificate (m := 982) (gain := gainAt 982) (xs := marks baseBose983 966288 139 940 982) (by decide +kernel)

private theorem order983 : 983 ≤ capacity ((983 - gainAt 983) ^ 2) :=
  order_of_certificate (m := 983) (gain := gainAt 983) (xs := marks baseBose983 966288 77 258 983) (by decide +kernel)

private theorem order984 : 984 ≤ capacity ((984 - gainAt 984) ^ 2) :=
  order_of_certificate (m := 984) (gain := gainAt 984) (xs := marks baseBose991 982080 269 473 984) (by decide +kernel)

private theorem order985 : 985 ≤ capacity ((985 - gainAt 985) ^ 2) :=
  order_of_certificate (m := 985) (gain := gainAt 985) (xs := marks baseBose991 982080 89 41 985) (by decide +kernel)

private theorem order986 : 986 ≤ capacity ((986 - gainAt 986) ^ 2) :=
  order_of_certificate (m := 986) (gain := gainAt 986) (xs := marks baseBose991 982080 89 40 986) (by decide +kernel)

private theorem order987 : 987 ≤ capacity ((987 - gainAt 987) ^ 2) :=
  order_of_certificate (m := 987) (gain := gainAt 987) (xs := marks baseBose991 982080 89 40 987) (by decide +kernel)

theorem range976 (m : ℕ) (hl : 976 ≤ m) (hh : m ≤ 987) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq976 : m = 976
  · subst m; exact order976
  by_cases eq977 : m = 977
  · subst m; exact order977
  by_cases eq978 : m = 978
  · subst m; exact order978
  by_cases eq979 : m = 979
  · subst m; exact order979
  by_cases eq980 : m = 980
  · subst m; exact order980
  by_cases eq981 : m = 981
  · subst m; exact order981
  by_cases eq982 : m = 982
  · subst m; exact order982
  by_cases eq983 : m = 983
  · subst m; exact order983
  by_cases eq984 : m = 984
  · subst m; exact order984
  by_cases eq985 : m = 985
  · subst m; exact order985
  by_cases eq986 : m = 986
  · subst m; exact order986
  have eq : m = 987 := by omega
  subst m
  exact order987

end W866.RulerEnvelope
