import GainBases317

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order328 : 328 ≤ capacity ((328-3)^2) :=
  capacity_of_certificate 328 (marks base331 109560 7 4 328) (by decide +kernel)

private theorem order329 : 329 ≤ capacity ((329-3)^2) :=
  capacity_of_certificate 329 (marks base331 109560 7 3 329) (by decide +kernel)

private theorem order330 : 330 ≤ capacity ((330-3)^2) :=
  capacity_of_certificate 330 (marks base331 109560 1 314 330) (by decide +kernel)

private theorem order331 : 331 ≤ capacity ((331-3)^2) :=
  capacity_of_certificate 331 (marks base331 109560 7 1 331) (by decide +kernel)

private theorem order332 : 332 ≤ capacity ((332-3)^2) :=
  capacity_of_certificate 332 (marks base337 113568 1 228 332) (by decide +kernel)

private theorem order333 : 333 ≤ capacity ((333-3)^2) :=
  capacity_of_certificate 333 (marks base337 113568 1 227 333) (by decide +kernel)

private theorem order334 : 334 ≤ capacity ((334-3)^2) :=
  capacity_of_certificate 334 (marks base337 113568 1 227 334) (by decide +kernel)

private theorem order335 : 335 ≤ capacity ((335-3)^2) :=
  capacity_of_certificate 335 (marks base337 113568 1 226 335) (by decide +kernel)

private theorem order336 : 336 ≤ capacity ((336-3)^2) :=
  capacity_of_certificate 336 (marks base337 113568 1 225 336) (by decide +kernel)

private theorem order337 : 337 ≤ capacity ((337-3)^2) :=
  capacity_of_certificate 337 (marks base337 113568 1 225 337) (by decide +kernel)

private theorem order338 : 338 ≤ capacity ((338-3)^2) :=
  capacity_of_certificate 338 (marks base347 120408 7 58 338) (by decide +kernel)

private theorem order339 : 339 ≤ capacity ((339-3)^2) :=
  capacity_of_certificate 339 (marks base347 120408 7 57 339) (by decide +kernel)

theorem range328 (m : ℕ) (hl : 328 ≤ m) (hh : m ≤ 339) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e328 : m = 328
  · subst m; exact order328
  by_cases e329 : m = 329
  · subst m; exact order329
  by_cases e330 : m = 330
  · subst m; exact order330
  by_cases e331 : m = 331
  · subst m; exact order331
  by_cases e332 : m = 332
  · subst m; exact order332
  by_cases e333 : m = 333
  · subst m; exact order333
  by_cases e334 : m = 334
  · subst m; exact order334
  by_cases e335 : m = 335
  · subst m; exact order335
  by_cases e336 : m = 336
  · subst m; exact order336
  by_cases e337 : m = 337
  · subst m; exact order337
  by_cases e338 : m = 338
  · subst m; exact order338
  have e : m = 339 := by omega
  subst m
  exact order339

end W866.GainThree
