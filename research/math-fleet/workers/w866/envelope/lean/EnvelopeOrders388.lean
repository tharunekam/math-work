import EnvelopeBases48

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order388 : 388 ≤ capacity ((388 - gainAt 388) ^ 2) :=
  order_of_certificate (m := 388) (gain := gainAt 388) (xs := marks baseBose389 151320 31 338 388) (by decide +kernel)

private theorem order389 : 389 ≤ capacity ((389 - gainAt 389) ^ 2) :=
  order_of_certificate (m := 389) (gain := gainAt 389) (xs := marks baseBose389 151320 31 338 389) (by decide +kernel)

private theorem order390 : 390 ≤ capacity ((390 - gainAt 390) ^ 2) :=
  order_of_certificate (m := 390) (gain := gainAt 390) (xs := marks baseBose397 157608 179 178 390) (by decide +kernel)

private theorem order391 : 391 ≤ capacity ((391 - gainAt 391) ^ 2) :=
  order_of_certificate (m := 391) (gain := gainAt 391) (xs := marks baseBose401 160800 149 327 391) (by decide +kernel)

private theorem order392 : 392 ≤ capacity ((392 - gainAt 392) ^ 2) :=
  order_of_certificate (m := 392) (gain := gainAt 392) (xs := marks baseBose401 160800 149 324 392) (by decide +kernel)

private theorem order393 : 393 ≤ capacity ((393 - gainAt 393) ^ 2) :=
  order_of_certificate (m := 393) (gain := gainAt 393) (xs := marks baseBose397 157608 103 163 393) (by decide +kernel)

private theorem order394 : 394 ≤ capacity ((394 - gainAt 394) ^ 2) :=
  order_of_certificate (m := 394) (gain := gainAt 394) (xs := marks baseBose397 157608 1 1 394) (by decide +kernel)

private theorem order395 : 395 ≤ capacity ((395 - gainAt 395) ^ 2) :=
  order_of_certificate (m := 395) (gain := gainAt 395) (xs := marks baseBose397 157608 23 96 395) (by decide +kernel)

private theorem order396 : 396 ≤ capacity ((396 - gainAt 396) ^ 2) :=
  order_of_certificate (m := 396) (gain := gainAt 396) (xs := marks baseBose397 157608 23 96 396) (by decide +kernel)

private theorem order397 : 397 ≤ capacity ((397 - gainAt 397) ^ 2) :=
  order_of_certificate (m := 397) (gain := gainAt 397) (xs := marks baseBose397 157608 23 95 397) (by decide +kernel)

private theorem order398 : 398 ≤ capacity ((398 - gainAt 398) ^ 2) :=
  order_of_certificate (m := 398) (gain := gainAt 398) (xs := marks baseBose401 160800 149 320 398) (by decide +kernel)

private theorem order399 : 399 ≤ capacity ((399 - gainAt 399) ^ 2) :=
  order_of_certificate (m := 399) (gain := gainAt 399) (xs := marks baseBose401 160800 149 319 399) (by decide +kernel)

theorem range388 (m : ℕ) (hl : 388 ≤ m) (hh : m ≤ 399) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq388 : m = 388
  · subst m; exact order388
  by_cases eq389 : m = 389
  · subst m; exact order389
  by_cases eq390 : m = 390
  · subst m; exact order390
  by_cases eq391 : m = 391
  · subst m; exact order391
  by_cases eq392 : m = 392
  · subst m; exact order392
  by_cases eq393 : m = 393
  · subst m; exact order393
  by_cases eq394 : m = 394
  · subst m; exact order394
  by_cases eq395 : m = 395
  · subst m; exact order395
  by_cases eq396 : m = 396
  · subst m; exact order396
  by_cases eq397 : m = 397
  · subst m; exact order397
  by_cases eq398 : m = 398
  · subst m; exact order398
  have eq : m = 399 := by omega
  subst m
  exact order399

end W866.RulerEnvelope
