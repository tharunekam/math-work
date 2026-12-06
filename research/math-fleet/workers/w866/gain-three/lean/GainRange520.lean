import GainBases521

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order520 : 520 ≤ capacity ((520-3)^2) :=
  capacity_of_certificate 520 (marks base521 271440 1 233 520) (by decide +kernel)

private theorem order521 : 521 ≤ capacity ((521-3)^2) :=
  capacity_of_certificate 521 (marks base523 273528 1 100 521) (by decide +kernel)

private theorem order522 : 522 ≤ capacity ((522-3)^2) :=
  capacity_of_certificate 522 (marks base523 273528 5 174 522) (by decide +kernel)

private theorem order523 : 523 ≤ capacity ((523-3)^2) :=
  capacity_of_certificate 523 (marks base523 273528 1 411 523) (by decide +kernel)

private theorem order524 : 524 ≤ capacity ((524-3)^2) :=
  capacity_of_certificate 524 (marks base541 292680 1903 452 524) (by decide +kernel)

private theorem order525 : 525 ≤ capacity ((525-3)^2) :=
  capacity_of_certificate 525 (marks base541 292680 3707 435 525) (by decide +kernel)

private theorem order526 : 526 ≤ capacity ((526-3)^2) :=
  capacity_of_certificate 526 (marks base541 292680 1207 62 526) (by decide +kernel)

private theorem order527 : 527 ≤ capacity ((527-3)^2) :=
  capacity_of_certificate 527 (marks base541 292680 257 446 527) (by decide +kernel)

private theorem order528 : 528 ≤ capacity ((528-3)^2) :=
  capacity_of_certificate 528 (marks base541 292680 257 445 528) (by decide +kernel)

private theorem order529 : 529 ≤ capacity ((529-3)^2) :=
  capacity_of_certificate 529 (marks base541 292680 97 8 529) (by decide +kernel)

private theorem order530 : 530 ≤ capacity ((530-3)^2) :=
  capacity_of_certificate 530 (marks base541 292680 137 244 530) (by decide +kernel)

private theorem order531 : 531 ≤ capacity ((531-3)^2) :=
  capacity_of_certificate 531 (marks base541 292680 137 244 531) (by decide +kernel)

theorem range520 (m : ℕ) (hl : 520 ≤ m) (hh : m ≤ 531) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e520 : m = 520
  · subst m; exact order520
  by_cases e521 : m = 521
  · subst m; exact order521
  by_cases e522 : m = 522
  · subst m; exact order522
  by_cases e523 : m = 523
  · subst m; exact order523
  by_cases e524 : m = 524
  · subst m; exact order524
  by_cases e525 : m = 525
  · subst m; exact order525
  by_cases e526 : m = 526
  · subst m; exact order526
  by_cases e527 : m = 527
  · subst m; exact order527
  by_cases e528 : m = 528
  · subst m; exact order528
  by_cases e529 : m = 529
  · subst m; exact order529
  by_cases e530 : m = 530
  · subst m; exact order530
  have e : m = 531 := by omega
  subst m
  exact order531

end W866.GainThree
