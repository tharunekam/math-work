import EnvelopeBases32

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order292 : 292 ≤ capacity ((292 - gainAt 292) ^ 2) :=
  order_of_certificate (m := 292) (gain := gainAt 292) (xs := marks baseBose293 85848 65 0 292) (by decide +kernel)

private theorem order293 : 293 ≤ capacity ((293 - gainAt 293) ^ 2) :=
  order_of_certificate (m := 293) (gain := gainAt 293) (xs := marks baseBose293 85848 65 0 293) (by decide +kernel)

private theorem order294 : 294 ≤ capacity ((294 - gainAt 294) ^ 2) :=
  order_of_certificate (m := 294) (gain := gainAt 294) (xs := marks baseBose307 94248 3295 93 294) (by decide +kernel)

private theorem order295 : 295 ≤ capacity ((295 - gainAt 295) ^ 2) :=
  order_of_certificate (m := 295) (gain := gainAt 295) (xs := marks baseBose307 94248 3295 93 295) (by decide +kernel)

private theorem order296 : 296 ≤ capacity ((296 - gainAt 296) ^ 2) :=
  order_of_certificate (m := 296) (gain := gainAt 296) (xs := marks baseBose307 94248 1915 115 296) (by decide +kernel)

private theorem order297 : 297 ≤ capacity ((297 - gainAt 297) ^ 2) :=
  order_of_certificate (m := 297) (gain := gainAt 297) (xs := marks baseBose307 94248 1121 5 297) (by decide +kernel)

private theorem order298 : 298 ≤ capacity ((298 - gainAt 298) ^ 2) :=
  order_of_certificate (m := 298) (gain := gainAt 298) (xs := marks baseBose307 94248 1121 5 298) (by decide +kernel)

private theorem order299 : 299 ≤ capacity ((299 - gainAt 299) ^ 2) :=
  order_of_certificate (m := 299) (gain := gainAt 299) (xs := marks baseBose307 94248 881 86 299) (by decide +kernel)

private theorem order300 : 300 ≤ capacity ((300 - gainAt 300) ^ 2) :=
  order_of_certificate (m := 300) (gain := gainAt 300) (xs := marks baseBose307 94248 881 85 300) (by decide +kernel)

private theorem order301 : 301 ≤ capacity ((301 - gainAt 301) ^ 2) :=
  order_of_certificate (m := 301) (gain := gainAt 301) (xs := marks baseBose311 96720 671 263 301) (by decide +kernel)

private theorem order302 : 302 ≤ capacity ((302 - gainAt 302) ^ 2) :=
  order_of_certificate (m := 302) (gain := gainAt 302) (xs := marks baseBose311 96720 671 263 302) (by decide +kernel)

private theorem order303 : 303 ≤ capacity ((303 - gainAt 303) ^ 2) :=
  order_of_certificate (m := 303) (gain := gainAt 303) (xs := marks baseBose307 94248 59 8 303) (by decide +kernel)

theorem range292 (m : ℕ) (hl : 292 ≤ m) (hh : m ≤ 303) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq292 : m = 292
  · subst m; exact order292
  by_cases eq293 : m = 293
  · subst m; exact order293
  by_cases eq294 : m = 294
  · subst m; exact order294
  by_cases eq295 : m = 295
  · subst m; exact order295
  by_cases eq296 : m = 296
  · subst m; exact order296
  by_cases eq297 : m = 297
  · subst m; exact order297
  by_cases eq298 : m = 298
  · subst m; exact order298
  by_cases eq299 : m = 299
  · subst m; exact order299
  by_cases eq300 : m = 300
  · subst m; exact order300
  by_cases eq301 : m = 301
  · subst m; exact order301
  by_cases eq302 : m = 302
  · subst m; exact order302
  have eq : m = 303 := by omega
  subst m
  exact order303

end W866.RulerEnvelope
