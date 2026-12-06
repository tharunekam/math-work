import EnvelopeBases120

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order880 : 880 ≤ capacity ((880 - gainAt 880) ^ 2) :=
  order_of_certificate (m := 880) (gain := gainAt 880) (xs := marks baseBose883 779688 1 2 880) (by decide +kernel)

private theorem order881 : 881 ≤ capacity ((881 - gainAt 881) ^ 2) :=
  order_of_certificate (m := 881) (gain := gainAt 881) (xs := marks baseBose881 776160 1 159 881) (by decide +kernel)

private theorem order882 : 882 ≤ capacity ((882 - gainAt 882) ^ 2) :=
  order_of_certificate (m := 882) (gain := gainAt 882) (xs := marks baseBose883 779688 1 0 882) (by decide +kernel)

private theorem order883 : 883 ≤ capacity ((883 - gainAt 883) ^ 2) :=
  order_of_certificate (m := 883) (gain := gainAt 883) (xs := marks baseBose883 779688 1 0 883) (by decide +kernel)

private theorem order884 : 884 ≤ capacity ((884 - gainAt 884) ^ 2) :=
  order_of_certificate (m := 884) (gain := gainAt 884) (xs := marks baseBose887 786768 1 667 884) (by decide +kernel)

private theorem order885 : 885 ≤ capacity ((885 - gainAt 885) ^ 2) :=
  order_of_certificate (m := 885) (gain := gainAt 885) (xs := marks baseBose887 786768 1 668 885) (by decide +kernel)

private theorem order886 : 886 ≤ capacity ((886 - gainAt 886) ^ 2) :=
  order_of_certificate (m := 886) (gain := gainAt 886) (xs := marks baseBose887 786768 1 667 886) (by decide +kernel)

private theorem order887 : 887 ≤ capacity ((887 - gainAt 887) ^ 2) :=
  order_of_certificate (m := 887) (gain := gainAt 887) (xs := marks baseBose887 786768 107 87 887) (by decide +kernel)

private theorem order888 : 888 ≤ capacity ((888 - gainAt 888) ^ 2) :=
  order_of_certificate (m := 888) (gain := gainAt 888) (xs := marks baseBose907 822648 1081 643 888) (by decide +kernel)

private theorem order889 : 889 ≤ capacity ((889 - gainAt 889) ^ 2) :=
  order_of_certificate (m := 889) (gain := gainAt 889) (xs := marks baseBose911 829920 2131 127 889) (by decide +kernel)

private theorem order890 : 890 ≤ capacity ((890 - gainAt 890) ^ 2) :=
  order_of_certificate (m := 890) (gain := gainAt 890) (xs := marks baseBose911 829920 2131 127 890) (by decide +kernel)

private theorem order891 : 891 ≤ capacity ((891 - gainAt 891) ^ 2) :=
  order_of_certificate (m := 891) (gain := gainAt 891) (xs := marks baseBose911 829920 2131 127 891) (by decide +kernel)

theorem range880 (m : ℕ) (hl : 880 ≤ m) (hh : m ≤ 891) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq880 : m = 880
  · subst m; exact order880
  by_cases eq881 : m = 881
  · subst m; exact order881
  by_cases eq882 : m = 882
  · subst m; exact order882
  by_cases eq883 : m = 883
  · subst m; exact order883
  by_cases eq884 : m = 884
  · subst m; exact order884
  by_cases eq885 : m = 885
  · subst m; exact order885
  by_cases eq886 : m = 886
  · subst m; exact order886
  by_cases eq887 : m = 887
  · subst m; exact order887
  by_cases eq888 : m = 888
  · subst m; exact order888
  by_cases eq889 : m = 889
  · subst m; exact order889
  by_cases eq890 : m = 890
  · subst m; exact order890
  have eq : m = 891 := by omega
  subst m
  exact order891

end W866.RulerEnvelope
