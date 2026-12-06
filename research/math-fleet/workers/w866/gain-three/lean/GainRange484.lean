import GainBases463

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order484 : 484 ≤ capacity ((484-3)^2) :=
  capacity_of_certificate 484 (marks base487 237168 1 210 484) (by decide +kernel)

private theorem order485 : 485 ≤ capacity ((485-3)^2) :=
  capacity_of_certificate 485 (marks base487 237168 1 208 485) (by decide +kernel)

private theorem order486 : 486 ≤ capacity ((486-3)^2) :=
  capacity_of_certificate 486 (marks base487 237168 1 208 486) (by decide +kernel)

private theorem order487 : 487 ≤ capacity ((487-3)^2) :=
  capacity_of_certificate 487 (marks base487 237168 1 441 487) (by decide +kernel)

private theorem order488 : 488 ≤ capacity ((488-3)^2) :=
  capacity_of_certificate 488 (marks base491 241080 1 419 488) (by decide +kernel)

private theorem order489 : 489 ≤ capacity ((489-3)^2) :=
  capacity_of_certificate 489 (marks base491 241080 1 203 489) (by decide +kernel)

private theorem order490 : 490 ≤ capacity ((490-3)^2) :=
  capacity_of_certificate 490 (marks base491 241080 11 40 490) (by decide +kernel)

private theorem order491 : 491 ≤ capacity ((491-3)^2) :=
  capacity_of_certificate 491 (marks base491 241080 1 487 491) (by decide +kernel)

private theorem order492 : 492 ≤ capacity ((492-3)^2) :=
  capacity_of_certificate 492 (marks base499 249000 17 8 492) (by decide +kernel)

private theorem order493 : 493 ≤ capacity ((493-3)^2) :=
  capacity_of_certificate 493 (marks base499 249000 17 8 493) (by decide +kernel)

private theorem order494 : 494 ≤ capacity ((494-3)^2) :=
  capacity_of_certificate 494 (marks base499 249000 1 231 494) (by decide +kernel)

private theorem order495 : 495 ≤ capacity ((495-3)^2) :=
  capacity_of_certificate 495 (marks base499 249000 7 234 495) (by decide +kernel)

theorem range484 (m : ℕ) (hl : 484 ≤ m) (hh : m ≤ 495) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e484 : m = 484
  · subst m; exact order484
  by_cases e485 : m = 485
  · subst m; exact order485
  by_cases e486 : m = 486
  · subst m; exact order486
  by_cases e487 : m = 487
  · subst m; exact order487
  by_cases e488 : m = 488
  · subst m; exact order488
  by_cases e489 : m = 489
  · subst m; exact order489
  by_cases e490 : m = 490
  · subst m; exact order490
  by_cases e491 : m = 491
  · subst m; exact order491
  by_cases e492 : m = 492
  · subst m; exact order492
  by_cases e493 : m = 493
  · subst m; exact order493
  by_cases e494 : m = 494
  · subst m; exact order494
  have e : m = 495 := by omega
  subst m
  exact order495

end W866.GainThree
