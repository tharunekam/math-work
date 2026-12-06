import EnvelopeBases128

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order964 : 964 ≤ capacity ((964 - gainAt 964) ^ 2) :=
  order_of_certificate (m := 964) (gain := gainAt 964) (xs := marks baseBose967 935088 5 350 964) (by decide +kernel)

private theorem order965 : 965 ≤ capacity ((965 - gainAt 965) ^ 2) :=
  order_of_certificate (m := 965) (gain := gainAt 965) (xs := marks baseBose967 935088 5 350 965) (by decide +kernel)

private theorem order966 : 966 ≤ capacity ((966 - gainAt 966) ^ 2) :=
  order_of_certificate (m := 966) (gain := gainAt 966) (xs := marks baseBose971 942840 19 117 966) (by decide +kernel)

private theorem order967 : 967 ≤ capacity ((967 - gainAt 967) ^ 2) :=
  order_of_certificate (m := 967) (gain := gainAt 967) (xs := marks baseBose971 942840 71 116 967) (by decide +kernel)

private theorem order968 : 968 ≤ capacity ((968 - gainAt 968) ^ 2) :=
  order_of_certificate (m := 968) (gain := gainAt 968) (xs := marks baseBose971 942840 19 115 968) (by decide +kernel)

private theorem order969 : 969 ≤ capacity ((969 - gainAt 969) ^ 2) :=
  order_of_certificate (m := 969) (gain := gainAt 969) (xs := marks baseBose971 942840 71 117 969) (by decide +kernel)

private theorem order970 : 970 ≤ capacity ((970 - gainAt 970) ^ 2) :=
  order_of_certificate (m := 970) (gain := gainAt 970) (xs := marks baseBose971 942840 71 116 970) (by decide +kernel)

private theorem order971 : 971 ≤ capacity ((971 - gainAt 971) ^ 2) :=
  order_of_certificate (m := 971) (gain := gainAt 971) (xs := marks baseBose971 942840 11 692 971) (by decide +kernel)

private theorem order972 : 972 ≤ capacity ((972 - gainAt 972) ^ 2) :=
  order_of_certificate (m := 972) (gain := gainAt 972) (xs := marks baseBose983 966288 11 183 972) (by decide +kernel)

private theorem order973 : 973 ≤ capacity ((973 - gainAt 973) ^ 2) :=
  order_of_certificate (m := 973) (gain := gainAt 973) (xs := marks baseBose977 954528 85 464 973) (by decide +kernel)

private theorem order974 : 974 ≤ capacity ((974 - gainAt 974) ^ 2) :=
  order_of_certificate (m := 974) (gain := gainAt 974) (xs := marks baseBose983 966288 11 180 974) (by decide +kernel)

private theorem order975 : 975 ≤ capacity ((975 - gainAt 975) ^ 2) :=
  order_of_certificate (m := 975) (gain := gainAt 975) (xs := marks baseBose983 966288 11 179 975) (by decide +kernel)

theorem range964 (m : ℕ) (hl : 964 ≤ m) (hh : m ≤ 975) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq964 : m = 964
  · subst m; exact order964
  by_cases eq965 : m = 965
  · subst m; exact order965
  by_cases eq966 : m = 966
  · subst m; exact order966
  by_cases eq967 : m = 967
  · subst m; exact order967
  by_cases eq968 : m = 968
  · subst m; exact order968
  by_cases eq969 : m = 969
  · subst m; exact order969
  by_cases eq970 : m = 970
  · subst m; exact order970
  by_cases eq971 : m = 971
  · subst m; exact order971
  by_cases eq972 : m = 972
  · subst m; exact order972
  by_cases eq973 : m = 973
  · subst m; exact order973
  by_cases eq974 : m = 974
  · subst m; exact order974
  have eq : m = 975 := by omega
  subst m
  exact order975

end W866.RulerEnvelope
