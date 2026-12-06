import GainBases373

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order388 : 388 ≤ capacity ((388-3)^2) :=
  capacity_of_certificate 388 (marks base389 151320 17 266 388) (by decide +kernel)

private theorem order389 : 389 ≤ capacity ((389-3)^2) :=
  capacity_of_certificate 389 (marks base389 151320 1 13 389) (by decide +kernel)

private theorem order390 : 390 ≤ capacity ((390-3)^2) :=
  capacity_of_certificate 390 (marks base397 157608 23 102 390) (by decide +kernel)

private theorem order391 : 391 ≤ capacity ((391-3)^2) :=
  capacity_of_certificate 391 (marks base397 157608 23 101 391) (by decide +kernel)

private theorem order392 : 392 ≤ capacity ((392-3)^2) :=
  capacity_of_certificate 392 (marks base397 157608 1 3 392) (by decide +kernel)

private theorem order393 : 393 ≤ capacity ((393-3)^2) :=
  capacity_of_certificate 393 (marks base397 157608 1 2 393) (by decide +kernel)

private theorem order394 : 394 ≤ capacity ((394-3)^2) :=
  capacity_of_certificate 394 (marks base397 157608 1 1 394) (by decide +kernel)

private theorem order395 : 395 ≤ capacity ((395-3)^2) :=
  capacity_of_certificate 395 (marks base397 157608 1 0 395) (by decide +kernel)

private theorem order396 : 396 ≤ capacity ((396-3)^2) :=
  capacity_of_certificate 396 (marks base397 157608 1 0 396) (by decide +kernel)

private theorem order397 : 397 ≤ capacity ((397-3)^2) :=
  capacity_of_certificate 397 (marks base397 157608 1 0 397) (by decide +kernel)

private theorem order398 : 398 ≤ capacity ((398-3)^2) :=
  capacity_of_certificate 398 (marks base401 160800 11 149 398) (by decide +kernel)

private theorem order399 : 399 ≤ capacity ((399-3)^2) :=
  capacity_of_certificate 399 (marks base401 160800 7 206 399) (by decide +kernel)

theorem range388 (m : ℕ) (hl : 388 ≤ m) (hh : m ≤ 399) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e388 : m = 388
  · subst m; exact order388
  by_cases e389 : m = 389
  · subst m; exact order389
  by_cases e390 : m = 390
  · subst m; exact order390
  by_cases e391 : m = 391
  · subst m; exact order391
  by_cases e392 : m = 392
  · subst m; exact order392
  by_cases e393 : m = 393
  · subst m; exact order393
  by_cases e394 : m = 394
  · subst m; exact order394
  by_cases e395 : m = 395
  · subst m; exact order395
  by_cases e396 : m = 396
  · subst m; exact order396
  by_cases e397 : m = 397
  · subst m; exact order397
  by_cases e398 : m = 398
  · subst m; exact order398
  have e : m = 399 := by omega
  subst m
  exact order399

end W866.GainThree
