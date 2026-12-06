import EnvelopeBases120

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order892 : 892 ≤ capacity ((892 - gainAt 892) ^ 2) :=
  order_of_certificate (m := 892) (gain := gainAt 892) (xs := marks baseBose911 829920 2131 127 892) (by decide +kernel)

private theorem order893 : 893 ≤ capacity ((893 - gainAt 893) ^ 2) :=
  order_of_certificate (m := 893) (gain := gainAt 893) (xs := marks baseBose911 829920 2131 127 893) (by decide +kernel)

private theorem order894 : 894 ≤ capacity ((894 - gainAt 894) ^ 2) :=
  order_of_certificate (m := 894) (gain := gainAt 894) (xs := marks baseBose911 829920 2131 126 894) (by decide +kernel)

private theorem order895 : 895 ≤ capacity ((895 - gainAt 895) ^ 2) :=
  order_of_certificate (m := 895) (gain := gainAt 895) (xs := marks baseBose907 822648 455 89 895) (by decide +kernel)

private theorem order896 : 896 ≤ capacity ((896 - gainAt 896) ^ 2) :=
  order_of_certificate (m := 896) (gain := gainAt 896) (xs := marks baseBose907 822648 1321 306 896) (by decide +kernel)

private theorem order897 : 897 ≤ capacity ((897 - gainAt 897) ^ 2) :=
  order_of_certificate (m := 897) (gain := gainAt 897) (xs := marks baseBose907 822648 569 10 897) (by decide +kernel)

private theorem order898 : 898 ≤ capacity ((898 - gainAt 898) ^ 2) :=
  order_of_certificate (m := 898) (gain := gainAt 898) (xs := marks baseBose907 822648 763 270 898) (by decide +kernel)

private theorem order899 : 899 ≤ capacity ((899 - gainAt 899) ^ 2) :=
  order_of_certificate (m := 899) (gain := gainAt 899) (xs := marks baseBose907 822648 455 85 899) (by decide +kernel)

private theorem order900 : 900 ≤ capacity ((900 - gainAt 900) ^ 2) :=
  order_of_certificate (m := 900) (gain := gainAt 900) (xs := marks baseBose907 822648 383 836 900) (by decide +kernel)

private theorem order901 : 901 ≤ capacity ((901 - gainAt 901) ^ 2) :=
  order_of_certificate (m := 901) (gain := gainAt 901) (xs := marks baseBose907 822648 383 836 901) (by decide +kernel)

private theorem order902 : 902 ≤ capacity ((902 - gainAt 902) ^ 2) :=
  order_of_certificate (m := 902) (gain := gainAt 902) (xs := marks baseBose907 822648 1 703 902) (by decide +kernel)

private theorem order903 : 903 ≤ capacity ((903 - gainAt 903) ^ 2) :=
  order_of_certificate (m := 903) (gain := gainAt 903) (xs := marks baseBose907 822648 13 888 903) (by decide +kernel)

theorem range892 (m : ℕ) (hl : 892 ≤ m) (hh : m ≤ 903) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq892 : m = 892
  · subst m; exact order892
  by_cases eq893 : m = 893
  · subst m; exact order893
  by_cases eq894 : m = 894
  · subst m; exact order894
  by_cases eq895 : m = 895
  · subst m; exact order895
  by_cases eq896 : m = 896
  · subst m; exact order896
  by_cases eq897 : m = 897
  · subst m; exact order897
  by_cases eq898 : m = 898
  · subst m; exact order898
  by_cases eq899 : m = 899
  · subst m; exact order899
  by_cases eq900 : m = 900
  · subst m; exact order900
  by_cases eq901 : m = 901
  · subst m; exact order901
  by_cases eq902 : m = 902
  · subst m; exact order902
  have eq : m = 903 := by omega
  subst m
  exact order903

end W866.RulerEnvelope
