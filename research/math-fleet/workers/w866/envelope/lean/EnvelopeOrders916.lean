import EnvelopeBases120

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order916 : 916 ≤ capacity ((916 - gainAt 916) ^ 2) :=
  order_of_certificate (m := 916) (gain := gainAt 916) (xs := marks baseBose919 844560 7 201 916) (by decide +kernel)

private theorem order917 : 917 ≤ capacity ((917 - gainAt 917) ^ 2) :=
  order_of_certificate (m := 917) (gain := gainAt 917) (xs := marks baseBose919 844560 43 782 917) (by decide +kernel)

private theorem order918 : 918 ≤ capacity ((918 - gainAt 918) ^ 2) :=
  order_of_certificate (m := 918) (gain := gainAt 918) (xs := marks baseBose919 844560 43 782 918) (by decide +kernel)

private theorem order919 : 919 ≤ capacity ((919 - gainAt 919) ^ 2) :=
  order_of_certificate (m := 919) (gain := gainAt 919) (xs := marks baseBose919 844560 29 416 919) (by decide +kernel)

private theorem order920 : 920 ≤ capacity ((920 - gainAt 920) ^ 2) :=
  order_of_certificate (m := 920) (gain := gainAt 920) (xs := marks baseBose929 863040 491 203 920) (by decide +kernel)

private theorem order921 : 921 ≤ capacity ((921 - gainAt 921) ^ 2) :=
  order_of_certificate (m := 921) (gain := gainAt 921) (xs := marks baseBose929 863040 491 202 921) (by decide +kernel)

private theorem order922 : 922 ≤ capacity ((922 - gainAt 922) ^ 2) :=
  order_of_certificate (m := 922) (gain := gainAt 922) (xs := marks baseBose929 863040 247 545 922) (by decide +kernel)

private theorem order923 : 923 ≤ capacity ((923 - gainAt 923) ^ 2) :=
  order_of_certificate (m := 923) (gain := gainAt 923) (xs := marks baseBose929 863040 247 545 923) (by decide +kernel)

private theorem order924 : 924 ≤ capacity ((924 - gainAt 924) ^ 2) :=
  order_of_certificate (m := 924) (gain := gainAt 924) (xs := marks baseBose929 863040 247 546 924) (by decide +kernel)

private theorem order925 : 925 ≤ capacity ((925 - gainAt 925) ^ 2) :=
  order_of_certificate (m := 925) (gain := gainAt 925) (xs := marks baseBose929 863040 43 530 925) (by decide +kernel)

private theorem order926 : 926 ≤ capacity ((926 - gainAt 926) ^ 2) :=
  order_of_certificate (m := 926) (gain := gainAt 926) (xs := marks baseBose929 863040 43 531 926) (by decide +kernel)

private theorem order927 : 927 ≤ capacity ((927 - gainAt 927) ^ 2) :=
  order_of_certificate (m := 927) (gain := gainAt 927) (xs := marks baseBose929 863040 43 530 927) (by decide +kernel)

theorem range916 (m : ℕ) (hl : 916 ≤ m) (hh : m ≤ 927) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq916 : m = 916
  · subst m; exact order916
  by_cases eq917 : m = 917
  · subst m; exact order917
  by_cases eq918 : m = 918
  · subst m; exact order918
  by_cases eq919 : m = 919
  · subst m; exact order919
  by_cases eq920 : m = 920
  · subst m; exact order920
  by_cases eq921 : m = 921
  · subst m; exact order921
  by_cases eq922 : m = 922
  · subst m; exact order922
  by_cases eq923 : m = 923
  · subst m; exact order923
  by_cases eq924 : m = 924
  · subst m; exact order924
  by_cases eq925 : m = 925
  · subst m; exact order925
  by_cases eq926 : m = 926
  · subst m; exact order926
  have eq : m = 927 := by omega
  subst m
  exact order927

end W866.RulerEnvelope
