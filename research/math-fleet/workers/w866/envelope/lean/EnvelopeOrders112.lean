import EnvelopeBases0
import EnvelopeBases144

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order112 : 112 ≤ capacity ((112 - gainAt 112) ^ 2) :=
  order_of_certificate (m := 112) (gain := gainAt 112) (xs := marks baseBose113 12768 659 37 112) (by decide +kernel)

private theorem order113 : 113 ≤ capacity ((113 - gainAt 113) ^ 2) :=
  order_of_certificate (m := 113) (gain := gainAt 113) (xs := marks baseBose113 12768 2077 51 113) (by decide +kernel)

private theorem order114 : 114 ≤ capacity ((114 - gainAt 114) ^ 2) :=
  order_of_certificate (m := 114) (gain := gainAt 114) (xs := marks baseSinger113 12883 161 36 114) (by decide +kernel)

private theorem order115 : 115 ≤ capacity ((115 - gainAt 115) ^ 2) :=
  order_of_certificate (m := 115) (gain := gainAt 115) (xs := marks baseSinger121 14763 73 45 115) (by decide +kernel)

private theorem order116 : 116 ≤ capacity ((116 - gainAt 116) ^ 2) :=
  order_of_certificate (m := 116) (gain := gainAt 116) (xs := marks baseSinger121 14763 73 44 116) (by decide +kernel)

private theorem order117 : 117 ≤ capacity ((117 - gainAt 117) ^ 2) :=
  order_of_certificate (m := 117) (gain := gainAt 117) (xs := marks baseSinger121 14763 229 19 117) (by decide +kernel)

private theorem order118 : 118 ≤ capacity ((118 - gainAt 118) ^ 2) :=
  order_of_certificate (m := 118) (gain := gainAt 118) (xs := marks baseSinger121 14763 229 19 118) (by decide +kernel)

private theorem order119 : 119 ≤ capacity ((119 - gainAt 119) ^ 2) :=
  order_of_certificate (m := 119) (gain := gainAt 119) (xs := marks baseSinger121 14763 229 17 119) (by decide +kernel)

private theorem order120 : 120 ≤ capacity ((120 - gainAt 120) ^ 2) :=
  order_of_certificate (m := 120) (gain := gainAt 120) (xs := marks baseSinger121 14763 127 63 120) (by decide +kernel)

private theorem order121 : 121 ≤ capacity ((121 - gainAt 121) ^ 2) :=
  order_of_certificate (m := 121) (gain := gainAt 121) (xs := marks baseSinger121 14763 127 63 121) (by decide +kernel)

private theorem order122 : 122 ≤ capacity ((122 - gainAt 122) ^ 2) :=
  order_of_certificate (m := 122) (gain := gainAt 122) (xs := marks baseSinger125 15751 3 121 122) (by decide +kernel)

private theorem order123 : 123 ≤ capacity ((123 - gainAt 123) ^ 2) :=
  order_of_certificate (m := 123) (gain := gainAt 123) (xs := marks baseBose127 16128 3271 45 123) (by decide +kernel)

theorem range112 (m : ℕ) (hl : 112 ≤ m) (hh : m ≤ 123) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq112 : m = 112
  · subst m; exact order112
  by_cases eq113 : m = 113
  · subst m; exact order113
  by_cases eq114 : m = 114
  · subst m; exact order114
  by_cases eq115 : m = 115
  · subst m; exact order115
  by_cases eq116 : m = 116
  · subst m; exact order116
  by_cases eq117 : m = 117
  · subst m; exact order117
  by_cases eq118 : m = 118
  · subst m; exact order118
  by_cases eq119 : m = 119
  · subst m; exact order119
  by_cases eq120 : m = 120
  · subst m; exact order120
  by_cases eq121 : m = 121
  · subst m; exact order121
  by_cases eq122 : m = 122
  · subst m; exact order122
  have eq : m = 123 := by omega
  subst m
  exact order123

end W866.RulerEnvelope
