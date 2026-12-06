import GainBases421

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order424 : 424 ≤ capacity ((424-3)^2) :=
  capacity_of_certificate 424 (marks base433 187488 17 287 424) (by decide +kernel)

private theorem order425 : 425 ≤ capacity ((425-3)^2) :=
  capacity_of_certificate 425 (marks base431 185760 7 374 425) (by decide +kernel)

private theorem order426 : 426 ≤ capacity ((426-3)^2) :=
  capacity_of_certificate 426 (marks base431 185760 7 373 426) (by decide +kernel)

private theorem order427 : 427 ≤ capacity ((427-3)^2) :=
  capacity_of_certificate 427 (marks base431 185760 7 372 427) (by decide +kernel)

private theorem order428 : 428 ≤ capacity ((428-3)^2) :=
  capacity_of_certificate 428 (marks base433 187488 5 245 428) (by decide +kernel)

private theorem order429 : 429 ≤ capacity ((429-3)^2) :=
  capacity_of_certificate 429 (marks base431 185760 7 370 429) (by decide +kernel)

private theorem order430 : 430 ≤ capacity ((430-3)^2) :=
  capacity_of_certificate 430 (marks base433 187488 5 247 430) (by decide +kernel)

private theorem order431 : 431 ≤ capacity ((431-3)^2) :=
  capacity_of_certificate 431 (marks base433 187488 5 165 431) (by decide +kernel)

private theorem order432 : 432 ≤ capacity ((432-3)^2) :=
  capacity_of_certificate 432 (marks base433 187488 1 384 432) (by decide +kernel)

private theorem order433 : 433 ≤ capacity ((433-3)^2) :=
  capacity_of_certificate 433 (marks base433 187488 5 164 433) (by decide +kernel)

private theorem order434 : 434 ≤ capacity ((434-3)^2) :=
  capacity_of_certificate 434 (marks base443 196248 7 8 434) (by decide +kernel)

private theorem order435 : 435 ≤ capacity ((435-3)^2) :=
  capacity_of_certificate 435 (marks base443 196248 5 320 435) (by decide +kernel)

theorem range424 (m : ℕ) (hl : 424 ≤ m) (hh : m ≤ 435) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e424 : m = 424
  · subst m; exact order424
  by_cases e425 : m = 425
  · subst m; exact order425
  by_cases e426 : m = 426
  · subst m; exact order426
  by_cases e427 : m = 427
  · subst m; exact order427
  by_cases e428 : m = 428
  · subst m; exact order428
  by_cases e429 : m = 429
  · subst m; exact order429
  by_cases e430 : m = 430
  · subst m; exact order430
  by_cases e431 : m = 431
  · subst m; exact order431
  by_cases e432 : m = 432
  · subst m; exact order432
  by_cases e433 : m = 433
  · subst m; exact order433
  by_cases e434 : m = 434
  · subst m; exact order434
  have e : m = 435 := by omega
  subst m
  exact order435

end W866.GainThree
