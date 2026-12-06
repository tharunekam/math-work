import GainBases373

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order400 : 400 ≤ capacity ((400-3)^2) :=
  capacity_of_certificate 400 (marks base401 160800 7 275 400) (by decide +kernel)

private theorem order401 : 401 ≤ capacity ((401-3)^2) :=
  capacity_of_certificate 401 (marks base401 160800 1 80 401) (by decide +kernel)

private theorem order402 : 402 ≤ capacity ((402-3)^2) :=
  capacity_of_certificate 402 (marks base409 167280 19 305 402) (by decide +kernel)

private theorem order403 : 403 ≤ capacity ((403-3)^2) :=
  capacity_of_certificate 403 (marks base409 167280 11 4 403) (by decide +kernel)

private theorem order404 : 404 ≤ capacity ((404-3)^2) :=
  capacity_of_certificate 404 (marks base409 167280 11 4 404) (by decide +kernel)

private theorem order405 : 405 ≤ capacity ((405-3)^2) :=
  capacity_of_certificate 405 (marks base409 167280 11 3 405) (by decide +kernel)

private theorem order406 : 406 ≤ capacity ((406-3)^2) :=
  capacity_of_certificate 406 (marks base409 167280 1 309 406) (by decide +kernel)

private theorem order407 : 407 ≤ capacity ((407-3)^2) :=
  capacity_of_certificate 407 (marks base409 167280 7 340 407) (by decide +kernel)

private theorem order408 : 408 ≤ capacity ((408-3)^2) :=
  capacity_of_certificate 408 (marks base409 167280 7 287 408) (by decide +kernel)

private theorem order409 : 409 ≤ capacity ((409-3)^2) :=
  capacity_of_certificate 409 (marks base409 167280 7 287 409) (by decide +kernel)

private theorem order410 : 410 ≤ capacity ((410-3)^2) :=
  capacity_of_certificate 410 (marks base419 175560 41 352 410) (by decide +kernel)

private theorem order411 : 411 ≤ capacity ((411-3)^2) :=
  capacity_of_certificate 411 (marks base419 175560 41 352 411) (by decide +kernel)

theorem range400 (m : ℕ) (hl : 400 ≤ m) (hh : m ≤ 411) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e400 : m = 400
  · subst m; exact order400
  by_cases e401 : m = 401
  · subst m; exact order401
  by_cases e402 : m = 402
  · subst m; exact order402
  by_cases e403 : m = 403
  · subst m; exact order403
  by_cases e404 : m = 404
  · subst m; exact order404
  by_cases e405 : m = 405
  · subst m; exact order405
  by_cases e406 : m = 406
  · subst m; exact order406
  by_cases e407 : m = 407
  · subst m; exact order407
  by_cases e408 : m = 408
  · subst m; exact order408
  by_cases e409 : m = 409
  · subst m; exact order409
  by_cases e410 : m = 410
  · subst m; exact order410
  have e : m = 411 := by omega
  subst m
  exact order411

end W866.GainThree
