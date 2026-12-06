import EnvelopeBases152
import EnvelopeBases16

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order208 : 208 ≤ capacity ((208 - gainAt 208) ^ 2) :=
  order_of_certificate (m := 208) (gain := gainAt 208) (xs := marks baseBose211 44520 1517 2 208) (by decide +kernel)

private theorem order209 : 209 ≤ capacity ((209 - gainAt 209) ^ 2) :=
  order_of_certificate (m := 209) (gain := gainAt 209) (xs := marks baseBose211 44520 1517 2 209) (by decide +kernel)

private theorem order210 : 210 ≤ capacity ((210 - gainAt 210) ^ 2) :=
  order_of_certificate (m := 210) (gain := gainAt 210) (xs := marks baseBose211 44520 509 149 210) (by decide +kernel)

private theorem order211 : 211 ≤ capacity ((211 - gainAt 211) ^ 2) :=
  order_of_certificate (m := 211) (gain := gainAt 211) (xs := marks baseBose211 44520 253 59 211) (by decide +kernel)

private theorem order212 : 212 ≤ capacity ((212 - gainAt 212) ^ 2) :=
  order_of_certificate (m := 212) (gain := gainAt 212) (xs := marks baseSinger211 44733 107 59 212) (by decide +kernel)

private theorem order213 : 213 ≤ capacity ((213 - gainAt 213) ^ 2) :=
  order_of_certificate (m := 213) (gain := gainAt 213) (xs := marks baseBose223 49728 3049 9 213) (by decide +kernel)

private theorem order214 : 214 ≤ capacity ((214 - gainAt 214) ^ 2) :=
  order_of_certificate (m := 214) (gain := gainAt 214) (xs := marks baseBose223 49728 5261 89 214) (by decide +kernel)

private theorem order215 : 215 ≤ capacity ((215 - gainAt 215) ^ 2) :=
  order_of_certificate (m := 215) (gain := gainAt 215) (xs := marks baseBose223 49728 3049 8 215) (by decide +kernel)

private theorem order216 : 216 ≤ capacity ((216 - gainAt 216) ^ 2) :=
  order_of_certificate (m := 216) (gain := gainAt 216) (xs := marks baseBose223 49728 3049 7 216) (by decide +kernel)

private theorem order217 : 217 ≤ capacity ((217 - gainAt 217) ^ 2) :=
  order_of_certificate (m := 217) (gain := gainAt 217) (xs := marks baseBose223 49728 1633 25 217) (by decide +kernel)

private theorem order218 : 218 ≤ capacity ((218 - gainAt 218) ^ 2) :=
  order_of_certificate (m := 218) (gain := gainAt 218) (xs := marks baseBose223 49728 583 107 218) (by decide +kernel)

private theorem order219 : 219 ≤ capacity ((219 - gainAt 219) ^ 2) :=
  order_of_certificate (m := 219) (gain := gainAt 219) (xs := marks baseBose223 49728 583 106 219) (by decide +kernel)

theorem range208 (m : ℕ) (hl : 208 ≤ m) (hh : m ≤ 219) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq208 : m = 208
  · subst m; exact order208
  by_cases eq209 : m = 209
  · subst m; exact order209
  by_cases eq210 : m = 210
  · subst m; exact order210
  by_cases eq211 : m = 211
  · subst m; exact order211
  by_cases eq212 : m = 212
  · subst m; exact order212
  by_cases eq213 : m = 213
  · subst m; exact order213
  by_cases eq214 : m = 214
  · subst m; exact order214
  by_cases eq215 : m = 215
  · subst m; exact order215
  by_cases eq216 : m = 216
  · subst m; exact order216
  by_cases eq217 : m = 217
  · subst m; exact order217
  by_cases eq218 : m = 218
  · subst m; exact order218
  have eq : m = 219 := by omega
  subst m
  exact order219

end W866.RulerEnvelope
