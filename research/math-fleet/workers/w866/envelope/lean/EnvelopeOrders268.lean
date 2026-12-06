import EnvelopeBases24
import EnvelopeBases32

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order268 : 268 ≤ capacity ((268 - gainAt 268) ^ 2) :=
  order_of_certificate (m := 268) (gain := gainAt 268) (xs := marks baseBose269 72360 169 122 268) (by decide +kernel)

private theorem order269 : 269 ≤ capacity ((269 - gainAt 269) ^ 2) :=
  order_of_certificate (m := 269) (gain := gainAt 269) (xs := marks baseBose271 73440 253 123 269) (by decide +kernel)

private theorem order270 : 270 ≤ capacity ((270 - gainAt 270) ^ 2) :=
  order_of_certificate (m := 270) (gain := gainAt 270) (xs := marks baseBose271 73440 31 45 270) (by decide +kernel)

private theorem order271 : 271 ≤ capacity ((271 - gainAt 271) ^ 2) :=
  order_of_certificate (m := 271) (gain := gainAt 271) (xs := marks baseBose271 73440 31 45 271) (by decide +kernel)

private theorem order272 : 272 ≤ capacity ((272 - gainAt 272) ^ 2) :=
  order_of_certificate (m := 272) (gain := gainAt 272) (xs := marks baseBose281 78960 187 89 272) (by decide +kernel)

private theorem order273 : 273 ≤ capacity ((273 - gainAt 273) ^ 2) :=
  order_of_certificate (m := 273) (gain := gainAt 273) (xs := marks baseBose281 78960 187 89 273) (by decide +kernel)

private theorem order274 : 274 ≤ capacity ((274 - gainAt 274) ^ 2) :=
  order_of_certificate (m := 274) (gain := gainAt 274) (xs := marks baseBose281 78960 187 88 274) (by decide +kernel)

private theorem order275 : 275 ≤ capacity ((275 - gainAt 275) ^ 2) :=
  order_of_certificate (m := 275) (gain := gainAt 275) (xs := marks baseBose281 78960 187 87 275) (by decide +kernel)

private theorem order276 : 276 ≤ capacity ((276 - gainAt 276) ^ 2) :=
  order_of_certificate (m := 276) (gain := gainAt 276) (xs := marks baseBose281 78960 71 44 276) (by decide +kernel)

private theorem order277 : 277 ≤ capacity ((277 - gainAt 277) ^ 2) :=
  order_of_certificate (m := 277) (gain := gainAt 277) (xs := marks baseBose281 78960 71 42 277) (by decide +kernel)

private theorem order278 : 278 ≤ capacity ((278 - gainAt 278) ^ 2) :=
  order_of_certificate (m := 278) (gain := gainAt 278) (xs := marks baseBose281 78960 71 42 278) (by decide +kernel)

private theorem order279 : 279 ≤ capacity ((279 - gainAt 279) ^ 2) :=
  order_of_certificate (m := 279) (gain := gainAt 279) (xs := marks baseBose281 78960 17 86 279) (by decide +kernel)

theorem range268 (m : ℕ) (hl : 268 ≤ m) (hh : m ≤ 279) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq268 : m = 268
  · subst m; exact order268
  by_cases eq269 : m = 269
  · subst m; exact order269
  by_cases eq270 : m = 270
  · subst m; exact order270
  by_cases eq271 : m = 271
  · subst m; exact order271
  by_cases eq272 : m = 272
  · subst m; exact order272
  by_cases eq273 : m = 273
  · subst m; exact order273
  by_cases eq274 : m = 274
  · subst m; exact order274
  by_cases eq275 : m = 275
  · subst m; exact order275
  by_cases eq276 : m = 276
  · subst m; exact order276
  by_cases eq277 : m = 277
  · subst m; exact order277
  by_cases eq278 : m = 278
  · subst m; exact order278
  have eq : m = 279 := by omega
  subst m
  exact order279

end W866.RulerEnvelope
