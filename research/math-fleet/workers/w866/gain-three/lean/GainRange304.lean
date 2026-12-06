import GainBases271
import GainBases317

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order304 : 304 ≤ capacity ((304-3)^2) :=
  capacity_of_certificate 304 (marks base307 94248 5 196 304) (by decide +kernel)

private theorem order305 : 305 ≤ capacity ((305-3)^2) :=
  capacity_of_certificate 305 (marks base307 94248 5 196 305) (by decide +kernel)

private theorem order306 : 306 ≤ capacity ((306-3)^2) :=
  capacity_of_certificate 306 (marks base307 94248 5 20 306) (by decide +kernel)

private theorem order307 : 307 ≤ capacity ((307-3)^2) :=
  capacity_of_certificate 307 (marks base307 94248 1 259 307) (by decide +kernel)

private theorem order308 : 308 ≤ capacity ((308-3)^2) :=
  capacity_of_certificate 308 (marks base317 100488 1 115 308) (by decide +kernel)

private theorem order309 : 309 ≤ capacity ((309-3)^2) :=
  capacity_of_certificate 309 (marks base311 96720 11 230 309) (by decide +kernel)

private theorem order310 : 310 ≤ capacity ((310-3)^2) :=
  capacity_of_certificate 310 (marks base311 96720 1 209 310) (by decide +kernel)

private theorem order311 : 311 ≤ capacity ((311-3)^2) :=
  capacity_of_certificate 311 (marks base317 100488 1 115 311) (by decide +kernel)

private theorem order312 : 312 ≤ capacity ((312-3)^2) :=
  capacity_of_certificate 312 (marks base313 97968 1 166 312) (by decide +kernel)

private theorem order313 : 313 ≤ capacity ((313-3)^2) :=
  capacity_of_certificate 313 (marks base317 100488 1 251 313) (by decide +kernel)

private theorem order314 : 314 ≤ capacity ((314-3)^2) :=
  capacity_of_certificate 314 (marks base317 100488 1 251 314) (by decide +kernel)

private theorem order315 : 315 ≤ capacity ((315-3)^2) :=
  capacity_of_certificate 315 (marks base317 100488 1 250 315) (by decide +kernel)

theorem range304 (m : ℕ) (hl : 304 ≤ m) (hh : m ≤ 315) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e304 : m = 304
  · subst m; exact order304
  by_cases e305 : m = 305
  · subst m; exact order305
  by_cases e306 : m = 306
  · subst m; exact order306
  by_cases e307 : m = 307
  · subst m; exact order307
  by_cases e308 : m = 308
  · subst m; exact order308
  by_cases e309 : m = 309
  · subst m; exact order309
  by_cases e310 : m = 310
  · subst m; exact order310
  by_cases e311 : m = 311
  · subst m; exact order311
  by_cases e312 : m = 312
  · subst m; exact order312
  by_cases e313 : m = 313
  · subst m; exact order313
  by_cases e314 : m = 314
  · subst m; exact order314
  have e : m = 315 := by omega
  subst m
  exact order315

end W866.GainThree
