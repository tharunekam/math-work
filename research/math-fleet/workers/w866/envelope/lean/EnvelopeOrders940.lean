import EnvelopeBases128

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order940 : 940 ≤ capacity ((940 - gainAt 940) ^ 2) :=
  order_of_certificate (m := 940) (gain := gainAt 940) (xs := marks baseBose947 896808 23 861 940) (by decide +kernel)

private theorem order941 : 941 ≤ capacity ((941 - gainAt 941) ^ 2) :=
  order_of_certificate (m := 941) (gain := gainAt 941) (xs := marks baseBose947 896808 23 861 941) (by decide +kernel)

private theorem order942 : 942 ≤ capacity ((942 - gainAt 942) ^ 2) :=
  order_of_certificate (m := 942) (gain := gainAt 942) (xs := marks baseBose947 896808 7 738 942) (by decide +kernel)

private theorem order943 : 943 ≤ capacity ((943 - gainAt 943) ^ 2) :=
  order_of_certificate (m := 943) (gain := gainAt 943) (xs := marks baseBose947 896808 7 738 943) (by decide +kernel)

private theorem order944 : 944 ≤ capacity ((944 - gainAt 944) ^ 2) :=
  order_of_certificate (m := 944) (gain := gainAt 944) (xs := marks baseBose947 896808 7 738 944) (by decide +kernel)

private theorem order945 : 945 ≤ capacity ((945 - gainAt 945) ^ 2) :=
  order_of_certificate (m := 945) (gain := gainAt 945) (xs := marks baseBose947 896808 35 850 945) (by decide +kernel)

private theorem order946 : 946 ≤ capacity ((946 - gainAt 946) ^ 2) :=
  order_of_certificate (m := 946) (gain := gainAt 946) (xs := marks baseBose947 896808 23 856 946) (by decide +kernel)

private theorem order947 : 947 ≤ capacity ((947 - gainAt 947) ^ 2) :=
  order_of_certificate (m := 947) (gain := gainAt 947) (xs := marks baseBose953 908208 37 897 947) (by decide +kernel)

private theorem order948 : 948 ≤ capacity ((948 - gainAt 948) ^ 2) :=
  order_of_certificate (m := 948) (gain := gainAt 948) (xs := marks baseBose953 908208 37 896 948) (by decide +kernel)

private theorem order949 : 949 ≤ capacity ((949 - gainAt 949) ^ 2) :=
  order_of_certificate (m := 949) (gain := gainAt 949) (xs := marks baseBose953 908208 37 895 949) (by decide +kernel)

private theorem order950 : 950 ≤ capacity ((950 - gainAt 950) ^ 2) :=
  order_of_certificate (m := 950) (gain := gainAt 950) (xs := marks baseBose953 908208 535 799 950) (by decide +kernel)

private theorem order951 : 951 ≤ capacity ((951 - gainAt 951) ^ 2) :=
  order_of_certificate (m := 951) (gain := gainAt 951) (xs := marks baseBose953 908208 19 616 951) (by decide +kernel)

theorem range940 (m : ℕ) (hl : 940 ≤ m) (hh : m ≤ 951) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq940 : m = 940
  · subst m; exact order940
  by_cases eq941 : m = 941
  · subst m; exact order941
  by_cases eq942 : m = 942
  · subst m; exact order942
  by_cases eq943 : m = 943
  · subst m; exact order943
  by_cases eq944 : m = 944
  · subst m; exact order944
  by_cases eq945 : m = 945
  · subst m; exact order945
  by_cases eq946 : m = 946
  · subst m; exact order946
  by_cases eq947 : m = 947
  · subst m; exact order947
  by_cases eq948 : m = 948
  · subst m; exact order948
  by_cases eq949 : m = 949
  · subst m; exact order949
  by_cases eq950 : m = 950
  · subst m; exact order950
  have eq : m = 951 := by omega
  subst m
  exact order951

end W866.RulerEnvelope
