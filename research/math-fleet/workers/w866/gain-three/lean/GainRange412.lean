import GainBases373
import GainBases421

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order412 : 412 ≤ capacity ((412-3)^2) :=
  capacity_of_certificate 412 (marks base419 175560 23 347 412) (by decide +kernel)

private theorem order413 : 413 ≤ capacity ((413-3)^2) :=
  capacity_of_certificate 413 (marks base419 175560 23 348 413) (by decide +kernel)

private theorem order414 : 414 ≤ capacity ((414-3)^2) :=
  capacity_of_certificate 414 (marks base419 175560 23 350 414) (by decide +kernel)

private theorem order415 : 415 ≤ capacity ((415-3)^2) :=
  capacity_of_certificate 415 (marks base421 177240 11 113 415) (by decide +kernel)

private theorem order416 : 416 ≤ capacity ((416-3)^2) :=
  capacity_of_certificate 416 (marks base419 175560 1 15 416) (by decide +kernel)

private theorem order417 : 417 ≤ capacity ((417-3)^2) :=
  capacity_of_certificate 417 (marks base421 177240 17 8 417) (by decide +kernel)

private theorem order418 : 418 ≤ capacity ((418-3)^2) :=
  capacity_of_certificate 418 (marks base419 175560 1 245 418) (by decide +kernel)

private theorem order419 : 419 ≤ capacity ((419-3)^2) :=
  capacity_of_certificate 419 (marks base421 177240 1 43 419) (by decide +kernel)

private theorem order420 : 420 ≤ capacity ((420-3)^2) :=
  capacity_of_certificate 420 (marks base421 177240 1 43 420) (by decide +kernel)

private theorem order421 : 421 ≤ capacity ((421-3)^2) :=
  capacity_of_certificate 421 (marks base421 177240 1 42 421) (by decide +kernel)

private theorem order422 : 422 ≤ capacity ((422-3)^2) :=
  capacity_of_certificate 422 (marks base433 187488 17 289 422) (by decide +kernel)

private theorem order423 : 423 ≤ capacity ((423-3)^2) :=
  capacity_of_certificate 423 (marks base433 187488 17 288 423) (by decide +kernel)

theorem range412 (m : ℕ) (hl : 412 ≤ m) (hh : m ≤ 423) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e412 : m = 412
  · subst m; exact order412
  by_cases e413 : m = 413
  · subst m; exact order413
  by_cases e414 : m = 414
  · subst m; exact order414
  by_cases e415 : m = 415
  · subst m; exact order415
  by_cases e416 : m = 416
  · subst m; exact order416
  by_cases e417 : m = 417
  · subst m; exact order417
  by_cases e418 : m = 418
  · subst m; exact order418
  by_cases e419 : m = 419
  · subst m; exact order419
  by_cases e420 : m = 420
  · subst m; exact order420
  by_cases e421 : m = 421
  · subst m; exact order421
  by_cases e422 : m = 422
  · subst m; exact order422
  have e : m = 423 := by omega
  subst m
  exact order423

end W866.GainThree
