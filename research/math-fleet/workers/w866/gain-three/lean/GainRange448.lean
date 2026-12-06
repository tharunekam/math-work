import GainBases421
import GainBases463

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order448 : 448 ≤ capacity ((448-3)^2) :=
  capacity_of_certificate 448 (marks base449 201600 1 378 448) (by decide +kernel)

private theorem order449 : 449 ≤ capacity ((449-3)^2) :=
  capacity_of_certificate 449 (marks base449 201600 1 378 449) (by decide +kernel)

private theorem order450 : 450 ≤ capacity ((450-3)^2) :=
  capacity_of_certificate 450 (marks base457 208848 1 94 450) (by decide +kernel)

private theorem order451 : 451 ≤ capacity ((451-3)^2) :=
  capacity_of_certificate 451 (marks base457 208848 1 93 451) (by decide +kernel)

private theorem order452 : 452 ≤ capacity ((452-3)^2) :=
  capacity_of_certificate 452 (marks base457 208848 1 93 452) (by decide +kernel)

private theorem order453 : 453 ≤ capacity ((453-3)^2) :=
  capacity_of_certificate 453 (marks base457 208848 1 92 453) (by decide +kernel)

private theorem order454 : 454 ≤ capacity ((454-3)^2) :=
  capacity_of_certificate 454 (marks base457 208848 1 91 454) (by decide +kernel)

private theorem order455 : 455 ≤ capacity ((455-3)^2) :=
  capacity_of_certificate 455 (marks base457 208848 1 90 455) (by decide +kernel)

private theorem order456 : 456 ≤ capacity ((456-3)^2) :=
  capacity_of_certificate 456 (marks base457 208848 1 231 456) (by decide +kernel)

private theorem order457 : 457 ≤ capacity ((457-3)^2) :=
  capacity_of_certificate 457 (marks base457 208848 1 88 457) (by decide +kernel)

private theorem order458 : 458 ≤ capacity ((458-3)^2) :=
  capacity_of_certificate 458 (marks base463 214368 13 265 458) (by decide +kernel)

private theorem order459 : 459 ≤ capacity ((459-3)^2) :=
  capacity_of_certificate 459 (marks base461 212520 13 126 459) (by decide +kernel)

theorem range448 (m : ℕ) (hl : 448 ≤ m) (hh : m ≤ 459) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e448 : m = 448
  · subst m; exact order448
  by_cases e449 : m = 449
  · subst m; exact order449
  by_cases e450 : m = 450
  · subst m; exact order450
  by_cases e451 : m = 451
  · subst m; exact order451
  by_cases e452 : m = 452
  · subst m; exact order452
  by_cases e453 : m = 453
  · subst m; exact order453
  by_cases e454 : m = 454
  · subst m; exact order454
  by_cases e455 : m = 455
  · subst m; exact order455
  by_cases e456 : m = 456
  · subst m; exact order456
  by_cases e457 : m = 457
  · subst m; exact order457
  by_cases e458 : m = 458
  · subst m; exact order458
  have e : m = 459 := by omega
  subst m
  exact order459

end W866.GainThree
