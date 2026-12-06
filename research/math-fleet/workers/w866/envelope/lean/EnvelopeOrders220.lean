import EnvelopeBases16
import EnvelopeBases24

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order220 : 220 ≤ capacity ((220 - gainAt 220) ^ 2) :=
  order_of_certificate (m := 220) (gain := gainAt 220) (xs := marks baseBose227 51528 695 115 220) (by decide +kernel)

private theorem order221 : 221 ≤ capacity ((221 - gainAt 221) ^ 2) :=
  order_of_certificate (m := 221) (gain := gainAt 221) (xs := marks baseBose223 49728 281 190 221) (by decide +kernel)

private theorem order222 : 222 ≤ capacity ((222 - gainAt 222) ^ 2) :=
  order_of_certificate (m := 222) (gain := gainAt 222) (xs := marks baseBose223 49728 289 195 222) (by decide +kernel)

private theorem order223 : 223 ≤ capacity ((223 - gainAt 223) ^ 2) :=
  order_of_certificate (m := 223) (gain := gainAt 223) (xs := marks baseBose227 51528 1157 144 223) (by decide +kernel)

private theorem order224 : 224 ≤ capacity ((224 - gainAt 224) ^ 2) :=
  order_of_certificate (m := 224) (gain := gainAt 224) (xs := marks baseBose229 52440 1 5 224) (by decide +kernel)

private theorem order225 : 225 ≤ capacity ((225 - gainAt 225) ^ 2) :=
  order_of_certificate (m := 225) (gain := gainAt 225) (xs := marks baseBose229 52440 319 88 225) (by decide +kernel)

private theorem order226 : 226 ≤ capacity ((226 - gainAt 226) ^ 2) :=
  order_of_certificate (m := 226) (gain := gainAt 226) (xs := marks baseBose229 52440 1 0 226) (by decide +kernel)

private theorem order227 : 227 ≤ capacity ((227 - gainAt 227) ^ 2) :=
  order_of_certificate (m := 227) (gain := gainAt 227) (xs := marks baseBose229 52440 1 0 227) (by decide +kernel)

private theorem order228 : 228 ≤ capacity ((228 - gainAt 228) ^ 2) :=
  order_of_certificate (m := 228) (gain := gainAt 228) (xs := marks baseBose229 52440 1 0 228) (by decide +kernel)

private theorem order229 : 229 ≤ capacity ((229 - gainAt 229) ^ 2) :=
  order_of_certificate (m := 229) (gain := gainAt 229) (xs := marks baseBose229 52440 1 0 229) (by decide +kernel)

private theorem order230 : 230 ≤ capacity ((230 - gainAt 230) ^ 2) :=
  order_of_certificate (m := 230) (gain := gainAt 230) (xs := marks baseBose233 54288 1357 110 230) (by decide +kernel)

private theorem order231 : 231 ≤ capacity ((231 - gainAt 231) ^ 2) :=
  order_of_certificate (m := 231) (gain := gainAt 231) (xs := marks baseBose233 54288 1451 0 231) (by decide +kernel)

theorem range220 (m : ℕ) (hl : 220 ≤ m) (hh : m ≤ 231) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq220 : m = 220
  · subst m; exact order220
  by_cases eq221 : m = 221
  · subst m; exact order221
  by_cases eq222 : m = 222
  · subst m; exact order222
  by_cases eq223 : m = 223
  · subst m; exact order223
  by_cases eq224 : m = 224
  · subst m; exact order224
  by_cases eq225 : m = 225
  · subst m; exact order225
  by_cases eq226 : m = 226
  · subst m; exact order226
  by_cases eq227 : m = 227
  · subst m; exact order227
  by_cases eq228 : m = 228
  · subst m; exact order228
  by_cases eq229 : m = 229
  · subst m; exact order229
  by_cases eq230 : m = 230
  · subst m; exact order230
  have eq : m = 231 := by omega
  subst m
  exact order231

end W866.RulerEnvelope
