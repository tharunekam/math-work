import EnvelopeBases128

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order952 : 952 ≤ capacity ((952 - gainAt 952) ^ 2) :=
  order_of_certificate (m := 952) (gain := gainAt 952) (xs := marks baseBose953 908208 19 616 952) (by decide +kernel)

private theorem order953 : 953 ≤ capacity ((953 - gainAt 953) ^ 2) :=
  order_of_certificate (m := 953) (gain := gainAt 953) (xs := marks baseBose953 908208 25 737 953) (by decide +kernel)

private theorem order954 : 954 ≤ capacity ((954 - gainAt 954) ^ 2) :=
  order_of_certificate (m := 954) (gain := gainAt 954) (xs := marks baseBose971 942840 737 681 954) (by decide +kernel)

private theorem order955 : 955 ≤ capacity ((955 - gainAt 955) ^ 2) :=
  order_of_certificate (m := 955) (gain := gainAt 955) (xs := marks baseBose967 935088 1297 352 955) (by decide +kernel)

private theorem order956 : 956 ≤ capacity ((956 - gainAt 956) ^ 2) :=
  order_of_certificate (m := 956) (gain := gainAt 956) (xs := marks baseBose971 942840 737 681 956) (by decide +kernel)

private theorem order957 : 957 ≤ capacity ((957 - gainAt 957) ^ 2) :=
  order_of_certificate (m := 957) (gain := gainAt 957) (xs := marks baseBose967 935088 5 358 957) (by decide +kernel)

private theorem order958 : 958 ≤ capacity ((958 - gainAt 958) ^ 2) :=
  order_of_certificate (m := 958) (gain := gainAt 958) (xs := marks baseBose967 935088 5 357 958) (by decide +kernel)

private theorem order959 : 959 ≤ capacity ((959 - gainAt 959) ^ 2) :=
  order_of_certificate (m := 959) (gain := gainAt 959) (xs := marks baseBose971 942840 47 496 959) (by decide +kernel)

private theorem order960 : 960 ≤ capacity ((960 - gainAt 960) ^ 2) :=
  order_of_certificate (m := 960) (gain := gainAt 960) (xs := marks baseBose971 942840 47 496 960) (by decide +kernel)

private theorem order961 : 961 ≤ capacity ((961 - gainAt 961) ^ 2) :=
  order_of_certificate (m := 961) (gain := gainAt 961) (xs := marks baseBose967 935088 13 396 961) (by decide +kernel)

private theorem order962 : 962 ≤ capacity ((962 - gainAt 962) ^ 2) :=
  order_of_certificate (m := 962) (gain := gainAt 962) (xs := marks baseBose971 942840 47 495 962) (by decide +kernel)

private theorem order963 : 963 ≤ capacity ((963 - gainAt 963) ^ 2) :=
  order_of_certificate (m := 963) (gain := gainAt 963) (xs := marks baseBose967 935088 61 94 963) (by decide +kernel)

theorem range952 (m : ℕ) (hl : 952 ≤ m) (hh : m ≤ 963) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq952 : m = 952
  · subst m; exact order952
  by_cases eq953 : m = 953
  · subst m; exact order953
  by_cases eq954 : m = 954
  · subst m; exact order954
  by_cases eq955 : m = 955
  · subst m; exact order955
  by_cases eq956 : m = 956
  · subst m; exact order956
  by_cases eq957 : m = 957
  · subst m; exact order957
  by_cases eq958 : m = 958
  · subst m; exact order958
  by_cases eq959 : m = 959
  · subst m; exact order959
  by_cases eq960 : m = 960
  · subst m; exact order960
  by_cases eq961 : m = 961
  · subst m; exact order961
  by_cases eq962 : m = 962
  · subst m; exact order962
  have eq : m = 963 := by omega
  subst m
  exact order963

end W866.RulerEnvelope
