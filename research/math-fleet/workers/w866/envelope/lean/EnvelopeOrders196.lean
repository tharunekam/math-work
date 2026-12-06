import EnvelopeBases152
import EnvelopeBases16

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order196 : 196 ≤ capacity ((196 - gainAt 196) ^ 2) :=
  order_of_certificate (m := 196) (gain := gainAt 196) (xs := marks baseBose197 38808 565 169 196) (by decide +kernel)

private theorem order197 : 197 ≤ capacity ((197 - gainAt 197) ^ 2) :=
  order_of_certificate (m := 197) (gain := gainAt 197) (xs := marks baseBose197 38808 485 170 197) (by decide +kernel)

private theorem order198 : 198 ≤ capacity ((198 - gainAt 198) ^ 2) :=
  order_of_certificate (m := 198) (gain := gainAt 198) (xs := marks baseBose199 39600 557 84 198) (by decide +kernel)

private theorem order199 : 199 ≤ capacity ((199 - gainAt 199) ^ 2) :=
  order_of_certificate (m := 199) (gain := gainAt 199) (xs := marks baseBose199 39600 1139 20 199) (by decide +kernel)

private theorem order200 : 200 ≤ capacity ((200 - gainAt 200) ^ 2) :=
  order_of_certificate (m := 200) (gain := gainAt 200) (xs := marks baseSinger199 39801 128 5 200) (by decide +kernel)

private theorem order201 : 201 ≤ capacity ((201 - gainAt 201) ^ 2) :=
  order_of_certificate (m := 201) (gain := gainAt 201) (xs := marks baseBose211 44520 4901 60 201) (by decide +kernel)

private theorem order202 : 202 ≤ capacity ((202 - gainAt 202) ^ 2) :=
  order_of_certificate (m := 202) (gain := gainAt 202) (xs := marks baseSinger211 44733 3334 6 202) (by decide +kernel)

private theorem order203 : 203 ≤ capacity ((203 - gainAt 203) ^ 2) :=
  order_of_certificate (m := 203) (gain := gainAt 203) (xs := marks baseSinger211 44733 3334 5 203) (by decide +kernel)

private theorem order204 : 204 ≤ capacity ((204 - gainAt 204) ^ 2) :=
  order_of_certificate (m := 204) (gain := gainAt 204) (xs := marks baseBose211 44520 14047 35 204) (by decide +kernel)

private theorem order205 : 205 ≤ capacity ((205 - gainAt 205) ^ 2) :=
  order_of_certificate (m := 205) (gain := gainAt 205) (xs := marks baseBose211 44520 1061 105 205) (by decide +kernel)

private theorem order206 : 206 ≤ capacity ((206 - gainAt 206) ^ 2) :=
  order_of_certificate (m := 206) (gain := gainAt 206) (xs := marks baseBose211 44520 1153 165 206) (by decide +kernel)

private theorem order207 : 207 ≤ capacity ((207 - gainAt 207) ^ 2) :=
  order_of_certificate (m := 207) (gain := gainAt 207) (xs := marks baseBose211 44520 2131 52 207) (by decide +kernel)

theorem range196 (m : ℕ) (hl : 196 ≤ m) (hh : m ≤ 207) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq196 : m = 196
  · subst m; exact order196
  by_cases eq197 : m = 197
  · subst m; exact order197
  by_cases eq198 : m = 198
  · subst m; exact order198
  by_cases eq199 : m = 199
  · subst m; exact order199
  by_cases eq200 : m = 200
  · subst m; exact order200
  by_cases eq201 : m = 201
  · subst m; exact order201
  by_cases eq202 : m = 202
  · subst m; exact order202
  by_cases eq203 : m = 203
  · subst m; exact order203
  by_cases eq204 : m = 204
  · subst m; exact order204
  by_cases eq205 : m = 205
  · subst m; exact order205
  by_cases eq206 : m = 206
  · subst m; exact order206
  have eq : m = 207 := by omega
  subst m
  exact order207

end W866.RulerEnvelope
