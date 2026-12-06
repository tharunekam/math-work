import EnvelopeBases48

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order400 : 400 ≤ capacity ((400 - gainAt 400) ^ 2) :=
  order_of_certificate (m := 400) (gain := gainAt 400) (xs := marks baseBose401 160800 149 320 400) (by decide +kernel)

private theorem order401 : 401 ≤ capacity ((401 - gainAt 401) ^ 2) :=
  order_of_certificate (m := 401) (gain := gainAt 401) (xs := marks baseBose401 160800 149 319 401) (by decide +kernel)

private theorem order402 : 402 ≤ capacity ((402 - gainAt 402) ^ 2) :=
  order_of_certificate (m := 402) (gain := gainAt 402) (xs := marks baseBose409 167280 601 69 402) (by decide +kernel)

private theorem order403 : 403 ≤ capacity ((403 - gainAt 403) ^ 2) :=
  order_of_certificate (m := 403) (gain := gainAt 403) (xs := marks baseBose409 167280 1379 212 403) (by decide +kernel)

private theorem order404 : 404 ≤ capacity ((404 - gainAt 404) ^ 2) :=
  order_of_certificate (m := 404) (gain := gainAt 404) (xs := marks baseBose409 167280 19 305 404) (by decide +kernel)

private theorem order405 : 405 ≤ capacity ((405 - gainAt 405) ^ 2) :=
  order_of_certificate (m := 405) (gain := gainAt 405) (xs := marks baseBose409 167280 131 228 405) (by decide +kernel)

private theorem order406 : 406 ≤ capacity ((406 - gainAt 406) ^ 2) :=
  order_of_certificate (m := 406) (gain := gainAt 406) (xs := marks baseBose409 167280 131 228 406) (by decide +kernel)

private theorem order407 : 407 ≤ capacity ((407 - gainAt 407) ^ 2) :=
  order_of_certificate (m := 407) (gain := gainAt 407) (xs := marks baseBose409 167280 131 228 407) (by decide +kernel)

private theorem order408 : 408 ≤ capacity ((408 - gainAt 408) ^ 2) :=
  order_of_certificate (m := 408) (gain := gainAt 408) (xs := marks baseBose409 167280 11 0 408) (by decide +kernel)

private theorem order409 : 409 ≤ capacity ((409 - gainAt 409) ^ 2) :=
  order_of_certificate (m := 409) (gain := gainAt 409) (xs := marks baseBose409 167280 223 65 409) (by decide +kernel)

private theorem order410 : 410 ≤ capacity ((410 - gainAt 410) ^ 2) :=
  order_of_certificate (m := 410) (gain := gainAt 410) (xs := marks baseBose419 175560 1129 192 410) (by decide +kernel)

private theorem order411 : 411 ≤ capacity ((411 - gainAt 411) ^ 2) :=
  order_of_certificate (m := 411) (gain := gainAt 411) (xs := marks baseBose419 175560 1129 190 411) (by decide +kernel)

theorem range400 (m : ℕ) (hl : 400 ≤ m) (hh : m ≤ 411) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq400 : m = 400
  · subst m; exact order400
  by_cases eq401 : m = 401
  · subst m; exact order401
  by_cases eq402 : m = 402
  · subst m; exact order402
  by_cases eq403 : m = 403
  · subst m; exact order403
  by_cases eq404 : m = 404
  · subst m; exact order404
  by_cases eq405 : m = 405
  · subst m; exact order405
  by_cases eq406 : m = 406
  · subst m; exact order406
  by_cases eq407 : m = 407
  · subst m; exact order407
  by_cases eq408 : m = 408
  · subst m; exact order408
  by_cases eq409 : m = 409
  · subst m; exact order409
  by_cases eq410 : m = 410
  · subst m; exact order410
  have eq : m = 411 := by omega
  subst m
  exact order411

end W866.RulerEnvelope
