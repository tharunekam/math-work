import EnvelopeBases120
import EnvelopeBases128

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order928 : 928 ≤ capacity ((928 - gainAt 928) ^ 2) :=
  order_of_certificate (m := 928) (gain := gainAt 928) (xs := marks baseBose929 863040 7 612 928) (by decide +kernel)

private theorem order929 : 929 ≤ capacity ((929 - gainAt 929) ^ 2) :=
  order_of_certificate (m := 929) (gain := gainAt 929) (xs := marks baseBose941 885480 13 577 929) (by decide +kernel)

private theorem order930 : 930 ≤ capacity ((930 - gainAt 930) ^ 2) :=
  order_of_certificate (m := 930) (gain := gainAt 930) (xs := marks baseBose941 885480 13 577 930) (by decide +kernel)

private theorem order931 : 931 ≤ capacity ((931 - gainAt 931) ^ 2) :=
  order_of_certificate (m := 931) (gain := gainAt 931) (xs := marks baseBose941 885480 13 576 931) (by decide +kernel)

private theorem order932 : 932 ≤ capacity ((932 - gainAt 932) ^ 2) :=
  order_of_certificate (m := 932) (gain := gainAt 932) (xs := marks baseBose937 877968 103 38 932) (by decide +kernel)

private theorem order933 : 933 ≤ capacity ((933 - gainAt 933) ^ 2) :=
  order_of_certificate (m := 933) (gain := gainAt 933) (xs := marks baseBose937 877968 103 37 933) (by decide +kernel)

private theorem order934 : 934 ≤ capacity ((934 - gainAt 934) ^ 2) :=
  order_of_certificate (m := 934) (gain := gainAt 934) (xs := marks baseBose937 877968 19 646 934) (by decide +kernel)

private theorem order935 : 935 ≤ capacity ((935 - gainAt 935) ^ 2) :=
  order_of_certificate (m := 935) (gain := gainAt 935) (xs := marks baseBose937 877968 19 646 935) (by decide +kernel)

private theorem order936 : 936 ≤ capacity ((936 - gainAt 936) ^ 2) :=
  order_of_certificate (m := 936) (gain := gainAt 936) (xs := marks baseBose937 877968 19 646 936) (by decide +kernel)

private theorem order937 : 937 ≤ capacity ((937 - gainAt 937) ^ 2) :=
  order_of_certificate (m := 937) (gain := gainAt 937) (xs := marks baseBose937 877968 19 646 937) (by decide +kernel)

private theorem order938 : 938 ≤ capacity ((938 - gainAt 938) ^ 2) :=
  order_of_certificate (m := 938) (gain := gainAt 938) (xs := marks baseBose947 896808 23 861 938) (by decide +kernel)

private theorem order939 : 939 ≤ capacity ((939 - gainAt 939) ^ 2) :=
  order_of_certificate (m := 939) (gain := gainAt 939) (xs := marks baseBose941 885480 13 568 939) (by decide +kernel)

theorem range928 (m : ℕ) (hl : 928 ≤ m) (hh : m ≤ 939) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq928 : m = 928
  · subst m; exact order928
  by_cases eq929 : m = 929
  · subst m; exact order929
  by_cases eq930 : m = 930
  · subst m; exact order930
  by_cases eq931 : m = 931
  · subst m; exact order931
  by_cases eq932 : m = 932
  · subst m; exact order932
  by_cases eq933 : m = 933
  · subst m; exact order933
  by_cases eq934 : m = 934
  · subst m; exact order934
  by_cases eq935 : m = 935
  · subst m; exact order935
  by_cases eq936 : m = 936
  · subst m; exact order936
  by_cases eq937 : m = 937
  · subst m; exact order937
  by_cases eq938 : m = 938
  · subst m; exact order938
  have eq : m = 939 := by omega
  subst m
  exact order939

end W866.RulerEnvelope
