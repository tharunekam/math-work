import GainBases463

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order472 : 472 ≤ capacity ((472-3)^2) :=
  capacity_of_certificate 472 (marks base479 229440 23 389 472) (by decide +kernel)

private theorem order473 : 473 ≤ capacity ((473-3)^2) :=
  capacity_of_certificate 473 (marks base479 229440 23 389 473) (by decide +kernel)

private theorem order474 : 474 ≤ capacity ((474-3)^2) :=
  capacity_of_certificate 474 (marks base479 229440 13 464 474) (by decide +kernel)

private theorem order475 : 475 ≤ capacity ((475-3)^2) :=
  capacity_of_certificate 475 (marks base479 229440 7 13 475) (by decide +kernel)

private theorem order476 : 476 ≤ capacity ((476-3)^2) :=
  capacity_of_certificate 476 (marks base479 229440 7 13 476) (by decide +kernel)

private theorem order477 : 477 ≤ capacity ((477-3)^2) :=
  capacity_of_certificate 477 (marks base479 229440 7 12 477) (by decide +kernel)

private theorem order478 : 478 ≤ capacity ((478-3)^2) :=
  capacity_of_certificate 478 (marks base479 229440 1 395 478) (by decide +kernel)

private theorem order479 : 479 ≤ capacity ((479-3)^2) :=
  capacity_of_certificate 479 (marks base479 229440 7 291 479) (by decide +kernel)

private theorem order480 : 480 ≤ capacity ((480-3)^2) :=
  capacity_of_certificate 480 (marks base487 237168 7 17 480) (by decide +kernel)

private theorem order481 : 481 ≤ capacity ((481-3)^2) :=
  capacity_of_certificate 481 (marks base487 237168 1 213 481) (by decide +kernel)

private theorem order482 : 482 ≤ capacity ((482-3)^2) :=
  capacity_of_certificate 482 (marks base487 237168 1 211 482) (by decide +kernel)

private theorem order483 : 483 ≤ capacity ((483-3)^2) :=
  capacity_of_certificate 483 (marks base487 237168 1 210 483) (by decide +kernel)

theorem range472 (m : ℕ) (hl : 472 ≤ m) (hh : m ≤ 483) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e472 : m = 472
  · subst m; exact order472
  by_cases e473 : m = 473
  · subst m; exact order473
  by_cases e474 : m = 474
  · subst m; exact order474
  by_cases e475 : m = 475
  · subst m; exact order475
  by_cases e476 : m = 476
  · subst m; exact order476
  by_cases e477 : m = 477
  · subst m; exact order477
  by_cases e478 : m = 478
  · subst m; exact order478
  by_cases e479 : m = 479
  · subst m; exact order479
  by_cases e480 : m = 480
  · subst m; exact order480
  by_cases e481 : m = 481
  · subst m; exact order481
  by_cases e482 : m = 482
  · subst m; exact order482
  have e : m = 483 := by omega
  subst m
  exact order483

end W866.GainThree
