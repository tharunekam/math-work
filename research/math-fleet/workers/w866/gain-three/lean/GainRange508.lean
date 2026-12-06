import GainBases463
import GainBases521

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order508 : 508 ≤ capacity ((508-3)^2) :=
  capacity_of_certificate 508 (marks base509 259080 1 47 508) (by decide +kernel)

private theorem order509 : 509 ≤ capacity ((509-3)^2) :=
  capacity_of_certificate 509 (marks base509 259080 1 267 509) (by decide +kernel)

private theorem order510 : 510 ≤ capacity ((510-3)^2) :=
  capacity_of_certificate 510 (marks base521 271440 61 291 510) (by decide +kernel)

private theorem order511 : 511 ≤ capacity ((511-3)^2) :=
  capacity_of_certificate 511 (marks base521 271440 43 46 511) (by decide +kernel)

private theorem order512 : 512 ≤ capacity ((512-3)^2) :=
  capacity_of_certificate 512 (marks base521 271440 43 46 512) (by decide +kernel)

private theorem order513 : 513 ≤ capacity ((513-3)^2) :=
  capacity_of_certificate 513 (marks base521 271440 7 37 513) (by decide +kernel)

private theorem order514 : 514 ≤ capacity ((514-3)^2) :=
  capacity_of_certificate 514 (marks base521 271440 43 47 514) (by decide +kernel)

private theorem order515 : 515 ≤ capacity ((515-3)^2) :=
  capacity_of_certificate 515 (marks base523 273528 25 48 515) (by decide +kernel)

private theorem order516 : 516 ≤ capacity ((516-3)^2) :=
  capacity_of_certificate 516 (marks base521 271440 7 38 516) (by decide +kernel)

private theorem order517 : 517 ≤ capacity ((517-3)^2) :=
  capacity_of_certificate 517 (marks base521 271440 7 37 517) (by decide +kernel)

private theorem order518 : 518 ≤ capacity ((518-3)^2) :=
  capacity_of_certificate 518 (marks base521 271440 7 37 518) (by decide +kernel)

private theorem order519 : 519 ≤ capacity ((519-3)^2) :=
  capacity_of_certificate 519 (marks base523 273528 1 100 519) (by decide +kernel)

theorem range508 (m : ℕ) (hl : 508 ≤ m) (hh : m ≤ 519) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e508 : m = 508
  · subst m; exact order508
  by_cases e509 : m = 509
  · subst m; exact order509
  by_cases e510 : m = 510
  · subst m; exact order510
  by_cases e511 : m = 511
  · subst m; exact order511
  by_cases e512 : m = 512
  · subst m; exact order512
  by_cases e513 : m = 513
  · subst m; exact order513
  by_cases e514 : m = 514
  · subst m; exact order514
  by_cases e515 : m = 515
  · subst m; exact order515
  by_cases e516 : m = 516
  · subst m; exact order516
  by_cases e517 : m = 517
  · subst m; exact order517
  by_cases e518 : m = 518
  · subst m; exact order518
  have e : m = 519 := by omega
  subst m
  exact order519

end W866.GainThree
