import GainBases673

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order700 : 700 ≤ capacity ((700-3)^2) :=
  capacity_of_certificate 700 (marks base701 491400 1 135 700) (by decide +kernel)

private theorem order701 : 701 ≤ capacity ((701-3)^2) :=
  capacity_of_certificate 701 (marks base701 491400 1 134 701) (by decide +kernel)

private theorem order702 : 702 ≤ capacity ((702-3)^2) :=
  capacity_of_certificate 702 (marks base709 502680 7 83 702) (by decide +kernel)

private theorem order703 : 703 ≤ capacity ((703-3)^2) :=
  capacity_of_certificate 703 (marks base709 502680 7 83 703) (by decide +kernel)

private theorem order704 : 704 ≤ capacity ((704-3)^2) :=
  capacity_of_certificate 704 (marks base709 502680 7 83 704) (by decide +kernel)

private theorem order705 : 705 ≤ capacity ((705-3)^2) :=
  capacity_of_certificate 705 (marks base709 502680 7 84 705) (by decide +kernel)

private theorem order706 : 706 ≤ capacity ((706-3)^2) :=
  capacity_of_certificate 706 (marks base709 502680 7 83 706) (by decide +kernel)

private theorem order707 : 707 ≤ capacity ((707-3)^2) :=
  capacity_of_certificate 707 (marks base709 502680 7 84 707) (by decide +kernel)

private theorem order708 : 708 ≤ capacity ((708-3)^2) :=
  capacity_of_certificate 708 (marks base709 502680 7 83 708) (by decide +kernel)

private theorem order709 : 709 ≤ capacity ((709-3)^2) :=
  capacity_of_certificate 709 (marks base709 502680 1 177 709) (by decide +kernel)

private theorem order710 : 710 ≤ capacity ((710-3)^2) :=
  capacity_of_certificate 710 (marks base727 528528 23 344 710) (by decide +kernel)

private theorem order711 : 711 ≤ capacity ((711-3)^2) :=
  capacity_of_certificate 711 (marks base719 516960 23 31 711) (by decide +kernel)

theorem range700 (m : ℕ) (hl : 700 ≤ m) (hh : m ≤ 711) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e700 : m = 700
  · subst m; exact order700
  by_cases e701 : m = 701
  · subst m; exact order701
  by_cases e702 : m = 702
  · subst m; exact order702
  by_cases e703 : m = 703
  · subst m; exact order703
  by_cases e704 : m = 704
  · subst m; exact order704
  by_cases e705 : m = 705
  · subst m; exact order705
  by_cases e706 : m = 706
  · subst m; exact order706
  by_cases e707 : m = 707
  · subst m; exact order707
  by_cases e708 : m = 708
  · subst m; exact order708
  by_cases e709 : m = 709
  · subst m; exact order709
  by_cases e710 : m = 710
  · subst m; exact order710
  have e : m = 711 := by omega
  subst m
  exact order711

end W866.GainThree
