import EnvelopeBases0
import EnvelopeBases144
import EnvelopeBases8

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order136 : 136 ≤ capacity ((136 - gainAt 136) ^ 2) :=
  order_of_certificate (m := 136) (gain := gainAt 136) (xs := marks baseBose137 18768 329 120 136) (by decide +kernel)

private theorem order137 : 137 ≤ capacity ((137 - gainAt 137) ^ 2) :=
  order_of_certificate (m := 137) (gain := gainAt 137) (xs := marks baseBose139 19320 1069 93 137) (by decide +kernel)

private theorem order138 : 138 ≤ capacity ((138 - gainAt 138) ^ 2) :=
  order_of_certificate (m := 138) (gain := gainAt 138) (xs := marks baseBose139 19320 353 6 138) (by decide +kernel)

private theorem order139 : 139 ≤ capacity ((139 - gainAt 139) ^ 2) :=
  order_of_certificate (m := 139) (gain := gainAt 139) (xs := marks baseBose139 19320 1693 133 139) (by decide +kernel)

private theorem order140 : 140 ≤ capacity ((140 - gainAt 140) ^ 2) :=
  order_of_certificate (m := 140) (gain := gainAt 140) (xs := marks baseSinger139 19461 83 84 140) (by decide +kernel)

private theorem order141 : 141 ≤ capacity ((141 - gainAt 141) ^ 2) :=
  order_of_certificate (m := 141) (gain := gainAt 141) (xs := marks baseSinger149 22351 2040 131 141) (by decide +kernel)

private theorem order142 : 142 ≤ capacity ((142 - gainAt 142) ^ 2) :=
  order_of_certificate (m := 142) (gain := gainAt 142) (xs := marks baseSinger149 22351 2040 131 142) (by decide +kernel)

private theorem order143 : 143 ≤ capacity ((143 - gainAt 143) ^ 2) :=
  order_of_certificate (m := 143) (gain := gainAt 143) (xs := marks baseBose149 22200 3473 58 143) (by decide +kernel)

private theorem order144 : 144 ≤ capacity ((144 - gainAt 144) ^ 2) :=
  order_of_certificate (m := 144) (gain := gainAt 144) (xs := marks baseBose149 22200 3473 57 144) (by decide +kernel)

private theorem order145 : 145 ≤ capacity ((145 - gainAt 145) ^ 2) :=
  order_of_certificate (m := 145) (gain := gainAt 145) (xs := marks baseBose149 22200 3049 42 145) (by decide +kernel)

private theorem order146 : 146 ≤ capacity ((146 - gainAt 146) ^ 2) :=
  order_of_certificate (m := 146) (gain := gainAt 146) (xs := marks baseBose149 22200 97 103 146) (by decide +kernel)

private theorem order147 : 147 ≤ capacity ((147 - gainAt 147) ^ 2) :=
  order_of_certificate (m := 147) (gain := gainAt 147) (xs := marks baseBose149 22200 1021 76 147) (by decide +kernel)

theorem range136 (m : ℕ) (hl : 136 ≤ m) (hh : m ≤ 147) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq136 : m = 136
  · subst m; exact order136
  by_cases eq137 : m = 137
  · subst m; exact order137
  by_cases eq138 : m = 138
  · subst m; exact order138
  by_cases eq139 : m = 139
  · subst m; exact order139
  by_cases eq140 : m = 140
  · subst m; exact order140
  by_cases eq141 : m = 141
  · subst m; exact order141
  by_cases eq142 : m = 142
  · subst m; exact order142
  by_cases eq143 : m = 143
  · subst m; exact order143
  by_cases eq144 : m = 144
  · subst m; exact order144
  by_cases eq145 : m = 145
  · subst m; exact order145
  by_cases eq146 : m = 146
  · subst m; exact order146
  have eq : m = 147 := by omega
  subst m
  exact order147

end W866.RulerEnvelope
