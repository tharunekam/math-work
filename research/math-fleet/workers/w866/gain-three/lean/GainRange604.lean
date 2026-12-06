import GainBases577
import GainBases619

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order604 : 604 ≤ capacity ((604-3)^2) :=
  capacity_of_certificate 604 (marks base607 368448 1 561 604) (by decide +kernel)

private theorem order605 : 605 ≤ capacity ((605-3)^2) :=
  capacity_of_certificate 605 (marks base607 368448 1 561 605) (by decide +kernel)

private theorem order606 : 606 ≤ capacity ((606-3)^2) :=
  capacity_of_certificate 606 (marks base607 368448 1 561 606) (by decide +kernel)

private theorem order607 : 607 ≤ capacity ((607-3)^2) :=
  capacity_of_certificate 607 (marks base607 368448 1 561 607) (by decide +kernel)

private theorem order608 : 608 ≤ capacity ((608-3)^2) :=
  capacity_of_certificate 608 (marks base619 383160 7 133 608) (by decide +kernel)

private theorem order609 : 609 ≤ capacity ((609-3)^2) :=
  capacity_of_certificate 609 (marks base613 375768 5 184 609) (by decide +kernel)

private theorem order610 : 610 ≤ capacity ((610-3)^2) :=
  capacity_of_certificate 610 (marks base613 375768 1 433 610) (by decide +kernel)

private theorem order611 : 611 ≤ capacity ((611-3)^2) :=
  capacity_of_certificate 611 (marks base613 375768 5 181 611) (by decide +kernel)

private theorem order612 : 612 ≤ capacity ((612-3)^2) :=
  capacity_of_certificate 612 (marks base613 375768 1 379 612) (by decide +kernel)

private theorem order613 : 613 ≤ capacity ((613-3)^2) :=
  capacity_of_certificate 613 (marks base613 375768 1 433 613) (by decide +kernel)

private theorem order614 : 614 ≤ capacity ((614-3)^2) :=
  capacity_of_certificate 614 (marks base617 380688 1 45 614) (by decide +kernel)

private theorem order615 : 615 ≤ capacity ((615-3)^2) :=
  capacity_of_certificate 615 (marks base617 380688 1 329 615) (by decide +kernel)

theorem range604 (m : ℕ) (hl : 604 ≤ m) (hh : m ≤ 615) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e604 : m = 604
  · subst m; exact order604
  by_cases e605 : m = 605
  · subst m; exact order605
  by_cases e606 : m = 606
  · subst m; exact order606
  by_cases e607 : m = 607
  · subst m; exact order607
  by_cases e608 : m = 608
  · subst m; exact order608
  by_cases e609 : m = 609
  · subst m; exact order609
  by_cases e610 : m = 610
  · subst m; exact order610
  by_cases e611 : m = 611
  · subst m; exact order611
  by_cases e612 : m = 612
  · subst m; exact order612
  by_cases e613 : m = 613
  · subst m; exact order613
  by_cases e614 : m = 614
  · subst m; exact order614
  have e : m = 615 := by omega
  subst m
  exact order615

end W866.GainThree
