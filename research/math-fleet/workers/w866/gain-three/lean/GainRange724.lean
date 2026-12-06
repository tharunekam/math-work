import GainBases673
import GainBases733

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order724 : 724 ≤ capacity ((724-3)^2) :=
  capacity_of_certificate 724 (marks base727 528528 1 2 724) (by decide +kernel)

private theorem order725 : 725 ≤ capacity ((725-3)^2) :=
  capacity_of_certificate 725 (marks base727 528528 1 2 725) (by decide +kernel)

private theorem order726 : 726 ≤ capacity ((726-3)^2) :=
  capacity_of_certificate 726 (marks base727 528528 1 1 726) (by decide +kernel)

private theorem order727 : 727 ≤ capacity ((727-3)^2) :=
  capacity_of_certificate 727 (marks base727 528528 1 255 727) (by decide +kernel)

private theorem order728 : 728 ≤ capacity ((728-3)^2) :=
  capacity_of_certificate 728 (marks base733 537288 5 91 728) (by decide +kernel)

private theorem order729 : 729 ≤ capacity ((729-3)^2) :=
  capacity_of_certificate 729 (marks base733 537288 5 90 729) (by decide +kernel)

private theorem order730 : 730 ≤ capacity ((730-3)^2) :=
  capacity_of_certificate 730 (marks base733 537288 5 92 730) (by decide +kernel)

private theorem order731 : 731 ≤ capacity ((731-3)^2) :=
  capacity_of_certificate 731 (marks base733 537288 1 640 731) (by decide +kernel)

private theorem order732 : 732 ≤ capacity ((732-3)^2) :=
  capacity_of_certificate 732 (marks base733 537288 1 114 732) (by decide +kernel)

private theorem order733 : 733 ≤ capacity ((733-3)^2) :=
  capacity_of_certificate 733 (marks base733 537288 1 640 733) (by decide +kernel)

private theorem order734 : 734 ≤ capacity ((734-3)^2) :=
  capacity_of_certificate 734 (marks base739 546120 11 446 734) (by decide +kernel)

private theorem order735 : 735 ≤ capacity ((735-3)^2) :=
  capacity_of_certificate 735 (marks base739 546120 1 331 735) (by decide +kernel)

theorem range724 (m : ℕ) (hl : 724 ≤ m) (hh : m ≤ 735) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e724 : m = 724
  · subst m; exact order724
  by_cases e725 : m = 725
  · subst m; exact order725
  by_cases e726 : m = 726
  · subst m; exact order726
  by_cases e727 : m = 727
  · subst m; exact order727
  by_cases e728 : m = 728
  · subst m; exact order728
  by_cases e729 : m = 729
  · subst m; exact order729
  by_cases e730 : m = 730
  · subst m; exact order730
  by_cases e731 : m = 731
  · subst m; exact order731
  by_cases e732 : m = 732
  · subst m; exact order732
  by_cases e733 : m = 733
  · subst m; exact order733
  by_cases e734 : m = 734
  · subst m; exact order734
  have e : m = 735 := by omega
  subst m
  exact order735

end W866.GainThree
