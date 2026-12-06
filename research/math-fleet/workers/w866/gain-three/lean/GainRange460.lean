import GainBases421
import GainBases463

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order460 : 460 ≤ capacity ((460-3)^2) :=
  capacity_of_certificate 460 (marks base461 212520 1 159 460) (by decide +kernel)

private theorem order461 : 461 ≤ capacity ((461-3)^2) :=
  capacity_of_certificate 461 (marks base461 212520 1 158 461) (by decide +kernel)

private theorem order462 : 462 ≤ capacity ((462-3)^2) :=
  capacity_of_certificate 462 (marks base463 214368 5 379 462) (by decide +kernel)

private theorem order463 : 463 ≤ capacity ((463-3)^2) :=
  capacity_of_certificate 463 (marks base463 214368 5 378 463) (by decide +kernel)

private theorem order464 : 464 ≤ capacity ((464-3)^2) :=
  capacity_of_certificate 464 (marks base467 218088 11 391 464) (by decide +kernel)

private theorem order465 : 465 ≤ capacity ((465-3)^2) :=
  capacity_of_certificate 465 (marks base467 218088 11 388 465) (by decide +kernel)

private theorem order466 : 466 ≤ capacity ((466-3)^2) :=
  capacity_of_certificate 466 (marks base467 218088 11 389 466) (by decide +kernel)

private theorem order467 : 467 ≤ capacity ((467-3)^2) :=
  capacity_of_certificate 467 (marks base467 218088 5 133 467) (by decide +kernel)

private theorem order468 : 468 ≤ capacity ((468-3)^2) :=
  capacity_of_certificate 468 (marks base479 229440 11 430 468) (by decide +kernel)

private theorem order469 : 469 ≤ capacity ((469-3)^2) :=
  capacity_of_certificate 469 (marks base479 229440 11 430 469) (by decide +kernel)

private theorem order470 : 470 ≤ capacity ((470-3)^2) :=
  capacity_of_certificate 470 (marks base479 229440 11 430 470) (by decide +kernel)

private theorem order471 : 471 ≤ capacity ((471-3)^2) :=
  capacity_of_certificate 471 (marks base479 229440 37 413 471) (by decide +kernel)

theorem range460 (m : ℕ) (hl : 460 ≤ m) (hh : m ≤ 471) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e460 : m = 460
  · subst m; exact order460
  by_cases e461 : m = 461
  · subst m; exact order461
  by_cases e462 : m = 462
  · subst m; exact order462
  by_cases e463 : m = 463
  · subst m; exact order463
  by_cases e464 : m = 464
  · subst m; exact order464
  by_cases e465 : m = 465
  · subst m; exact order465
  by_cases e466 : m = 466
  · subst m; exact order466
  by_cases e467 : m = 467
  · subst m; exact order467
  by_cases e468 : m = 468
  · subst m; exact order468
  by_cases e469 : m = 469
  · subst m; exact order469
  by_cases e470 : m = 470
  · subst m; exact order470
  have e : m = 471 := by omega
  subst m
  exact order471

end W866.GainThree
