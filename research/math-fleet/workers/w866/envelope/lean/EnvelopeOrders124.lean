import EnvelopeBases0
import EnvelopeBases144
import EnvelopeBases8

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order124 : 124 ≤ capacity ((124 - gainAt 124) ^ 2) :=
  order_of_certificate (m := 124) (gain := gainAt 124) (xs := marks baseBose127 16128 2081 72 124) (by decide +kernel)

private theorem order125 : 125 ≤ capacity ((125 - gainAt 125) ^ 2) :=
  order_of_certificate (m := 125) (gain := gainAt 125) (xs := marks baseBose127 16128 173 37 125) (by decide +kernel)

private theorem order126 : 126 ≤ capacity ((126 - gainAt 126) ^ 2) :=
  order_of_certificate (m := 126) (gain := gainAt 126) (xs := marks baseBose127 16128 4111 82 126) (by decide +kernel)

private theorem order127 : 127 ≤ capacity ((127 - gainAt 127) ^ 2) :=
  order_of_certificate (m := 127) (gain := gainAt 127) (xs := marks baseBose127 16128 463 61 127) (by decide +kernel)

private theorem order128 : 128 ≤ capacity ((128 - gainAt 128) ^ 2) :=
  order_of_certificate (m := 128) (gain := gainAt 128) (xs := marks baseBose131 17160 739 113 128) (by decide +kernel)

private theorem order129 : 129 ≤ capacity ((129 - gainAt 129) ^ 2) :=
  order_of_certificate (m := 129) (gain := gainAt 129) (xs := marks baseBose131 17160 739 112 129) (by decide +kernel)

private theorem order130 : 130 ≤ capacity ((130 - gainAt 130) ^ 2) :=
  order_of_certificate (m := 130) (gain := gainAt 130) (xs := marks baseBose131 17160 607 120 130) (by decide +kernel)

private theorem order131 : 131 ≤ capacity ((131 - gainAt 131) ^ 2) :=
  order_of_certificate (m := 131) (gain := gainAt 131) (xs := marks baseBose137 18768 1391 44 131) (by decide +kernel)

private theorem order132 : 132 ≤ capacity ((132 - gainAt 132) ^ 2) :=
  order_of_certificate (m := 132) (gain := gainAt 132) (xs := marks baseSinger131 17293 9 67 132) (by decide +kernel)

private theorem order133 : 133 ≤ capacity ((133 - gainAt 133) ^ 2) :=
  order_of_certificate (m := 133) (gain := gainAt 133) (xs := marks baseBose137 18768 1249 88 133) (by decide +kernel)

private theorem order134 : 134 ≤ capacity ((134 - gainAt 134) ^ 2) :=
  order_of_certificate (m := 134) (gain := gainAt 134) (xs := marks baseBose139 19320 179 35 134) (by decide +kernel)

private theorem order135 : 135 ≤ capacity ((135 - gainAt 135) ^ 2) :=
  order_of_certificate (m := 135) (gain := gainAt 135) (xs := marks baseBose139 19320 73 108 135) (by decide +kernel)

theorem range124 (m : ℕ) (hl : 124 ≤ m) (hh : m ≤ 135) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq124 : m = 124
  · subst m; exact order124
  by_cases eq125 : m = 125
  · subst m; exact order125
  by_cases eq126 : m = 126
  · subst m; exact order126
  by_cases eq127 : m = 127
  · subst m; exact order127
  by_cases eq128 : m = 128
  · subst m; exact order128
  by_cases eq129 : m = 129
  · subst m; exact order129
  by_cases eq130 : m = 130
  · subst m; exact order130
  by_cases eq131 : m = 131
  · subst m; exact order131
  by_cases eq132 : m = 132
  · subst m; exact order132
  by_cases eq133 : m = 133
  · subst m; exact order133
  by_cases eq134 : m = 134
  · subst m; exact order134
  have eq : m = 135 := by omega
  subst m
  exact order135

end W866.RulerEnvelope
