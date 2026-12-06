import GainBases619
import GainBases673

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order652 : 652 ≤ capacity ((652-3)^2) :=
  capacity_of_certificate 652 (marks base653 426408 1 130 652) (by decide +kernel)

private theorem order653 : 653 ≤ capacity ((653-3)^2) :=
  capacity_of_certificate 653 (marks base653 426408 1 130 653) (by decide +kernel)

private theorem order654 : 654 ≤ capacity ((654-3)^2) :=
  capacity_of_certificate 654 (marks base659 434280 29 88 654) (by decide +kernel)

private theorem order655 : 655 ≤ capacity ((655-3)^2) :=
  capacity_of_certificate 655 (marks base659 434280 29 87 655) (by decide +kernel)

private theorem order656 : 656 ≤ capacity ((656-3)^2) :=
  capacity_of_certificate 656 (marks base659 434280 1 596 656) (by decide +kernel)

private theorem order657 : 657 ≤ capacity ((657-3)^2) :=
  capacity_of_certificate 657 (marks base659 434280 1 594 657) (by decide +kernel)

private theorem order658 : 658 ≤ capacity ((658-3)^2) :=
  capacity_of_certificate 658 (marks base659 434280 1 594 658) (by decide +kernel)

private theorem order659 : 659 ≤ capacity ((659-3)^2) :=
  capacity_of_certificate 659 (marks base659 434280 1 578 659) (by decide +kernel)

private theorem order660 : 660 ≤ capacity ((660-3)^2) :=
  capacity_of_certificate 660 (marks base661 436920 7 272 660) (by decide +kernel)

private theorem order661 : 661 ≤ capacity ((661-3)^2) :=
  capacity_of_certificate 661 (marks base661 436920 1 152 661) (by decide +kernel)

private theorem order662 : 662 ≤ capacity ((662-3)^2) :=
  capacity_of_certificate 662 (marks base673 452928 5 192 662) (by decide +kernel)

private theorem order663 : 663 ≤ capacity ((663-3)^2) :=
  capacity_of_certificate 663 (marks base677 458328 1 491 663) (by decide +kernel)

theorem range652 (m : ℕ) (hl : 652 ≤ m) (hh : m ≤ 663) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e652 : m = 652
  · subst m; exact order652
  by_cases e653 : m = 653
  · subst m; exact order653
  by_cases e654 : m = 654
  · subst m; exact order654
  by_cases e655 : m = 655
  · subst m; exact order655
  by_cases e656 : m = 656
  · subst m; exact order656
  by_cases e657 : m = 657
  · subst m; exact order657
  by_cases e658 : m = 658
  · subst m; exact order658
  by_cases e659 : m = 659
  · subst m; exact order659
  by_cases e660 : m = 660
  · subst m; exact order660
  by_cases e661 : m = 661
  · subst m; exact order661
  by_cases e662 : m = 662
  · subst m; exact order662
  have e : m = 663 := by omega
  subst m
  exact order663

end W866.GainThree
