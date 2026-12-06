import GainBases577
import GainBases619

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order616 : 616 ≤ capacity ((616-3)^2) :=
  capacity_of_certificate 616 (marks base617 380688 1 329 616) (by decide +kernel)

private theorem order617 : 617 ≤ capacity ((617-3)^2) :=
  capacity_of_certificate 617 (marks base617 380688 1 45 617) (by decide +kernel)

private theorem order618 : 618 ≤ capacity ((618-3)^2) :=
  capacity_of_certificate 618 (marks base619 383160 1 101 618) (by decide +kernel)

private theorem order619 : 619 ≤ capacity ((619-3)^2) :=
  capacity_of_certificate 619 (marks base619 383160 7 125 619) (by decide +kernel)

private theorem order620 : 620 ≤ capacity ((620-3)^2) :=
  capacity_of_certificate 620 (marks base631 398160 157 252 620) (by decide +kernel)

private theorem order621 : 621 ≤ capacity ((621-3)^2) :=
  capacity_of_certificate 621 (marks base631 398160 157 252 621) (by decide +kernel)

private theorem order622 : 622 ≤ capacity ((622-3)^2) :=
  capacity_of_certificate 622 (marks base631 398160 11 368 622) (by decide +kernel)

private theorem order623 : 623 ≤ capacity ((623-3)^2) :=
  capacity_of_certificate 623 (marks base631 398160 113 156 623) (by decide +kernel)

private theorem order624 : 624 ≤ capacity ((624-3)^2) :=
  capacity_of_certificate 624 (marks base631 398160 11 366 624) (by decide +kernel)

private theorem order625 : 625 ≤ capacity ((625-3)^2) :=
  capacity_of_certificate 625 (marks base631 398160 11 365 625) (by decide +kernel)

private theorem order626 : 626 ≤ capacity ((626-3)^2) :=
  capacity_of_certificate 626 (marks base631 398160 11 364 626) (by decide +kernel)

private theorem order627 : 627 ≤ capacity ((627-3)^2) :=
  capacity_of_certificate 627 (marks base631 398160 1 381 627) (by decide +kernel)

theorem range616 (m : ℕ) (hl : 616 ≤ m) (hh : m ≤ 627) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e616 : m = 616
  · subst m; exact order616
  by_cases e617 : m = 617
  · subst m; exact order617
  by_cases e618 : m = 618
  · subst m; exact order618
  by_cases e619 : m = 619
  · subst m; exact order619
  by_cases e620 : m = 620
  · subst m; exact order620
  by_cases e621 : m = 621
  · subst m; exact order621
  by_cases e622 : m = 622
  · subst m; exact order622
  by_cases e623 : m = 623
  · subst m; exact order623
  by_cases e624 : m = 624
  · subst m; exact order624
  by_cases e625 : m = 625
  · subst m; exact order625
  by_cases e626 : m = 626
  · subst m; exact order626
  have e : m = 627 := by omega
  subst m
  exact order627

end W866.GainThree
