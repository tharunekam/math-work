import EnvelopeBases32

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order304 : 304 ≤ capacity ((304 - gainAt 304) ^ 2) :=
  order_of_certificate (m := 304) (gain := gainAt 304) (xs := marks baseBose313 97968 271 68 304) (by decide +kernel)

private theorem order305 : 305 ≤ capacity ((305 - gainAt 305) ^ 2) :=
  order_of_certificate (m := 305) (gain := gainAt 305) (xs := marks baseBose311 96720 187 289 305) (by decide +kernel)

private theorem order306 : 306 ≤ capacity ((306 - gainAt 306) ^ 2) :=
  order_of_certificate (m := 306) (gain := gainAt 306) (xs := marks baseBose311 96720 109 129 306) (by decide +kernel)

private theorem order307 : 307 ≤ capacity ((307 - gainAt 307) ^ 2) :=
  order_of_certificate (m := 307) (gain := gainAt 307) (xs := marks baseBose311 96720 73 35 307) (by decide +kernel)

private theorem order308 : 308 ≤ capacity ((308 - gainAt 308) ^ 2) :=
  order_of_certificate (m := 308) (gain := gainAt 308) (xs := marks baseBose313 97968 557 178 308) (by decide +kernel)

private theorem order309 : 309 ≤ capacity ((309 - gainAt 309) ^ 2) :=
  order_of_certificate (m := 309) (gain := gainAt 309) (xs := marks baseBose311 96720 197 2 309) (by decide +kernel)

private theorem order310 : 310 ≤ capacity ((310 - gainAt 310) ^ 2) :=
  order_of_certificate (m := 310) (gain := gainAt 310) (xs := marks baseBose311 96720 197 1 310) (by decide +kernel)

private theorem order311 : 311 ≤ capacity ((311 - gainAt 311) ^ 2) :=
  order_of_certificate (m := 311) (gain := gainAt 311) (xs := marks baseBose317 100488 43 0 311) (by decide +kernel)

private theorem order312 : 312 ≤ capacity ((312 - gainAt 312) ^ 2) :=
  order_of_certificate (m := 312) (gain := gainAt 312) (xs := marks baseBose313 97968 233 255 312) (by decide +kernel)

private theorem order313 : 313 ≤ capacity ((313 - gainAt 313) ^ 2) :=
  order_of_certificate (m := 313) (gain := gainAt 313) (xs := marks baseBose317 100488 43 0 313) (by decide +kernel)

private theorem order314 : 314 ≤ capacity ((314 - gainAt 314) ^ 2) :=
  order_of_certificate (m := 314) (gain := gainAt 314) (xs := marks baseBose317 100488 599 19 314) (by decide +kernel)

private theorem order315 : 315 ≤ capacity ((315 - gainAt 315) ^ 2) :=
  order_of_certificate (m := 315) (gain := gainAt 315) (xs := marks baseBose317 100488 43 0 315) (by decide +kernel)

theorem range304 (m : ℕ) (hl : 304 ≤ m) (hh : m ≤ 315) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq304 : m = 304
  · subst m; exact order304
  by_cases eq305 : m = 305
  · subst m; exact order305
  by_cases eq306 : m = 306
  · subst m; exact order306
  by_cases eq307 : m = 307
  · subst m; exact order307
  by_cases eq308 : m = 308
  · subst m; exact order308
  by_cases eq309 : m = 309
  · subst m; exact order309
  by_cases eq310 : m = 310
  · subst m; exact order310
  by_cases eq311 : m = 311
  · subst m; exact order311
  by_cases eq312 : m = 312
  · subst m; exact order312
  by_cases eq313 : m = 313
  · subst m; exact order313
  by_cases eq314 : m = 314
  · subst m; exact order314
  have eq : m = 315 := by omega
  subst m
  exact order315

end W866.RulerEnvelope
