import EnvelopeBases120

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order904 : 904 ≤ capacity ((904 - gainAt 904) ^ 2) :=
  order_of_certificate (m := 904) (gain := gainAt 904) (xs := marks baseBose911 829920 227 621 904) (by decide +kernel)

private theorem order905 : 905 ≤ capacity ((905 - gainAt 905) ^ 2) :=
  order_of_certificate (m := 905) (gain := gainAt 905) (xs := marks baseBose907 822648 53 578 905) (by decide +kernel)

private theorem order906 : 906 ≤ capacity ((906 - gainAt 906) ^ 2) :=
  order_of_certificate (m := 906) (gain := gainAt 906) (xs := marks baseBose907 822648 31 732 906) (by decide +kernel)

private theorem order907 : 907 ≤ capacity ((907 - gainAt 907) ^ 2) :=
  order_of_certificate (m := 907) (gain := gainAt 907) (xs := marks baseBose911 829920 73 682 907) (by decide +kernel)

private theorem order908 : 908 ≤ capacity ((908 - gainAt 908) ^ 2) :=
  order_of_certificate (m := 908) (gain := gainAt 908) (xs := marks baseBose911 829920 73 682 908) (by decide +kernel)

private theorem order909 : 909 ≤ capacity ((909 - gainAt 909) ^ 2) :=
  order_of_certificate (m := 909) (gain := gainAt 909) (xs := marks baseBose911 829920 73 682 909) (by decide +kernel)

private theorem order910 : 910 ≤ capacity ((910 - gainAt 910) ^ 2) :=
  order_of_certificate (m := 910) (gain := gainAt 910) (xs := marks baseBose911 829920 29 201 910) (by decide +kernel)

private theorem order911 : 911 ≤ capacity ((911 - gainAt 911) ^ 2) :=
  order_of_certificate (m := 911) (gain := gainAt 911) (xs := marks baseBose919 844560 29 375 911) (by decide +kernel)

private theorem order912 : 912 ≤ capacity ((912 - gainAt 912) ^ 2) :=
  order_of_certificate (m := 912) (gain := gainAt 912) (xs := marks baseBose919 844560 7 203 912) (by decide +kernel)

private theorem order913 : 913 ≤ capacity ((913 - gainAt 913) ^ 2) :=
  order_of_certificate (m := 913) (gain := gainAt 913) (xs := marks baseBose919 844560 7 203 913) (by decide +kernel)

private theorem order914 : 914 ≤ capacity ((914 - gainAt 914) ^ 2) :=
  order_of_certificate (m := 914) (gain := gainAt 914) (xs := marks baseBose919 844560 7 203 914) (by decide +kernel)

private theorem order915 : 915 ≤ capacity ((915 - gainAt 915) ^ 2) :=
  order_of_certificate (m := 915) (gain := gainAt 915) (xs := marks baseBose919 844560 7 202 915) (by decide +kernel)

theorem range904 (m : ℕ) (hl : 904 ≤ m) (hh : m ≤ 915) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq904 : m = 904
  · subst m; exact order904
  by_cases eq905 : m = 905
  · subst m; exact order905
  by_cases eq906 : m = 906
  · subst m; exact order906
  by_cases eq907 : m = 907
  · subst m; exact order907
  by_cases eq908 : m = 908
  · subst m; exact order908
  by_cases eq909 : m = 909
  · subst m; exact order909
  by_cases eq910 : m = 910
  · subst m; exact order910
  by_cases eq911 : m = 911
  · subst m; exact order911
  by_cases eq912 : m = 912
  · subst m; exact order912
  by_cases eq913 : m = 913
  · subst m; exact order913
  by_cases eq914 : m = 914
  · subst m; exact order914
  have eq : m = 915 := by omega
  subst m
  exact order915

end W866.RulerEnvelope
