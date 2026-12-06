import EnvelopeBases112

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order820 : 820 ≤ capacity ((820 - gainAt 820) ^ 2) :=
  order_of_certificate (m := 820) (gain := gainAt 820) (xs := marks baseBose827 683928 55 497 820) (by decide +kernel)

private theorem order821 : 821 ≤ capacity ((821 - gainAt 821) ^ 2) :=
  order_of_certificate (m := 821) (gain := gainAt 821) (xs := marks baseBose823 677328 5 629 821) (by decide +kernel)

private theorem order822 : 822 ≤ capacity ((822 - gainAt 822) ^ 2) :=
  order_of_certificate (m := 822) (gain := gainAt 822) (xs := marks baseBose823 677328 5 629 822) (by decide +kernel)

private theorem order823 : 823 ≤ capacity ((823 - gainAt 823) ^ 2) :=
  order_of_certificate (m := 823) (gain := gainAt 823) (xs := marks baseBose827 683928 29 564 823) (by decide +kernel)

private theorem order824 : 824 ≤ capacity ((824 - gainAt 824) ^ 2) :=
  order_of_certificate (m := 824) (gain := gainAt 824) (xs := marks baseBose827 683928 29 563 824) (by decide +kernel)

private theorem order825 : 825 ≤ capacity ((825 - gainAt 825) ^ 2) :=
  order_of_certificate (m := 825) (gain := gainAt 825) (xs := marks baseBose827 683928 13 208 825) (by decide +kernel)

private theorem order826 : 826 ≤ capacity ((826 - gainAt 826) ^ 2) :=
  order_of_certificate (m := 826) (gain := gainAt 826) (xs := marks baseBose827 683928 13 207 826) (by decide +kernel)

private theorem order827 : 827 ≤ capacity ((827 - gainAt 827) ^ 2) :=
  order_of_certificate (m := 827) (gain := gainAt 827) (xs := marks baseBose827 683928 73 770 827) (by decide +kernel)

private theorem order828 : 828 ≤ capacity ((828 - gainAt 828) ^ 2) :=
  order_of_certificate (m := 828) (gain := gainAt 828) (xs := marks baseBose829 687240 89 697 828) (by decide +kernel)

private theorem order829 : 829 ≤ capacity ((829 - gainAt 829) ^ 2) :=
  order_of_certificate (m := 829) (gain := gainAt 829) (xs := marks baseBose839 703920 193 196 829) (by decide +kernel)

private theorem order830 : 830 ≤ capacity ((830 - gainAt 830) ^ 2) :=
  order_of_certificate (m := 830) (gain := gainAt 830) (xs := marks baseBose839 703920 193 196 830) (by decide +kernel)

private theorem order831 : 831 ≤ capacity ((831 - gainAt 831) ^ 2) :=
  order_of_certificate (m := 831) (gain := gainAt 831) (xs := marks baseBose839 703920 193 194 831) (by decide +kernel)

theorem range820 (m : ℕ) (hl : 820 ≤ m) (hh : m ≤ 831) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq820 : m = 820
  · subst m; exact order820
  by_cases eq821 : m = 821
  · subst m; exact order821
  by_cases eq822 : m = 822
  · subst m; exact order822
  by_cases eq823 : m = 823
  · subst m; exact order823
  by_cases eq824 : m = 824
  · subst m; exact order824
  by_cases eq825 : m = 825
  · subst m; exact order825
  by_cases eq826 : m = 826
  · subst m; exact order826
  by_cases eq827 : m = 827
  · subst m; exact order827
  by_cases eq828 : m = 828
  · subst m; exact order828
  by_cases eq829 : m = 829
  · subst m; exact order829
  by_cases eq830 : m = 830
  · subst m; exact order830
  have eq : m = 831 := by omega
  subst m
  exact order831

end W866.RulerEnvelope
