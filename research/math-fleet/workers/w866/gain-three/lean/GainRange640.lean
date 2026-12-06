import GainBases619

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order640 : 640 ≤ capacity ((640-3)^2) :=
  capacity_of_certificate 640 (marks base641 410880 1 300 640) (by decide +kernel)

private theorem order641 : 641 ≤ capacity ((641-3)^2) :=
  capacity_of_certificate 641 (marks base641 410880 1 300 641) (by decide +kernel)

private theorem order642 : 642 ≤ capacity ((642-3)^2) :=
  capacity_of_certificate 642 (marks base643 413448 1 436 642) (by decide +kernel)

private theorem order643 : 643 ≤ capacity ((643-3)^2) :=
  capacity_of_certificate 643 (marks base643 413448 1 436 643) (by decide +kernel)

private theorem order644 : 644 ≤ capacity ((644-3)^2) :=
  capacity_of_certificate 644 (marks base647 418608 5 491 644) (by decide +kernel)

private theorem order645 : 645 ≤ capacity ((645-3)^2) :=
  capacity_of_certificate 645 (marks base647 418608 1 451 645) (by decide +kernel)

private theorem order646 : 646 ≤ capacity ((646-3)^2) :=
  capacity_of_certificate 646 (marks base647 418608 1 451 646) (by decide +kernel)

private theorem order647 : 647 ≤ capacity ((647-3)^2) :=
  capacity_of_certificate 647 (marks base647 418608 1 451 647) (by decide +kernel)

private theorem order648 : 648 ≤ capacity ((648-3)^2) :=
  capacity_of_certificate 648 (marks base653 426408 1 253 648) (by decide +kernel)

private theorem order649 : 649 ≤ capacity ((649-3)^2) :=
  capacity_of_certificate 649 (marks base653 426408 1 252 649) (by decide +kernel)

private theorem order650 : 650 ≤ capacity ((650-3)^2) :=
  capacity_of_certificate 650 (marks base653 426408 1 252 650) (by decide +kernel)

private theorem order651 : 651 ≤ capacity ((651-3)^2) :=
  capacity_of_certificate 651 (marks base653 426408 1 131 651) (by decide +kernel)

theorem range640 (m : ℕ) (hl : 640 ≤ m) (hh : m ≤ 651) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e640 : m = 640
  · subst m; exact order640
  by_cases e641 : m = 641
  · subst m; exact order641
  by_cases e642 : m = 642
  · subst m; exact order642
  by_cases e643 : m = 643
  · subst m; exact order643
  by_cases e644 : m = 644
  · subst m; exact order644
  by_cases e645 : m = 645
  · subst m; exact order645
  by_cases e646 : m = 646
  · subst m; exact order646
  by_cases e647 : m = 647
  · subst m; exact order647
  by_cases e648 : m = 648
  · subst m; exact order648
  by_cases e649 : m = 649
  · subst m; exact order649
  by_cases e650 : m = 650
  · subst m; exact order650
  have e : m = 651 := by omega
  subst m
  exact order651

end W866.GainThree
