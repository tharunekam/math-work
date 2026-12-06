import GainBases673

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order688 : 688 ≤ capacity ((688-3)^2) :=
  capacity_of_certificate 688 (marks base701 491400 1 246 688) (by decide +kernel)

private theorem order689 : 689 ≤ capacity ((689-3)^2) :=
  capacity_of_certificate 689 (marks base691 477480 1 250 689) (by decide +kernel)

private theorem order690 : 690 ≤ capacity ((690-3)^2) :=
  capacity_of_certificate 690 (marks base691 477480 1 334 690) (by decide +kernel)

private theorem order691 : 691 ≤ capacity ((691-3)^2) :=
  capacity_of_certificate 691 (marks base691 477480 1 250 691) (by decide +kernel)

private theorem order692 : 692 ≤ capacity ((692-3)^2) :=
  capacity_of_certificate 692 (marks base701 491400 1 246 692) (by decide +kernel)

private theorem order693 : 693 ≤ capacity ((693-3)^2) :=
  capacity_of_certificate 693 (marks base701 491400 41 1 693) (by decide +kernel)

private theorem order694 : 694 ≤ capacity ((694-3)^2) :=
  capacity_of_certificate 694 (marks base701 491400 1 246 694) (by decide +kernel)

private theorem order695 : 695 ≤ capacity ((695-3)^2) :=
  capacity_of_certificate 695 (marks base701 491400 1 246 695) (by decide +kernel)

private theorem order696 : 696 ≤ capacity ((696-3)^2) :=
  capacity_of_certificate 696 (marks base701 491400 1 246 696) (by decide +kernel)

private theorem order697 : 697 ≤ capacity ((697-3)^2) :=
  capacity_of_certificate 697 (marks base701 491400 1 247 697) (by decide +kernel)

private theorem order698 : 698 ≤ capacity ((698-3)^2) :=
  capacity_of_certificate 698 (marks base701 491400 1 246 698) (by decide +kernel)

private theorem order699 : 699 ≤ capacity ((699-3)^2) :=
  capacity_of_certificate 699 (marks base701 491400 1 246 699) (by decide +kernel)

theorem range688 (m : ℕ) (hl : 688 ≤ m) (hh : m ≤ 699) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e688 : m = 688
  · subst m; exact order688
  by_cases e689 : m = 689
  · subst m; exact order689
  by_cases e690 : m = 690
  · subst m; exact order690
  by_cases e691 : m = 691
  · subst m; exact order691
  by_cases e692 : m = 692
  · subst m; exact order692
  by_cases e693 : m = 693
  · subst m; exact order693
  by_cases e694 : m = 694
  · subst m; exact order694
  by_cases e695 : m = 695
  · subst m; exact order695
  by_cases e696 : m = 696
  · subst m; exact order696
  by_cases e697 : m = 697
  · subst m; exact order697
  by_cases e698 : m = 698
  · subst m; exact order698
  have e : m = 699 := by omega
  subst m
  exact order699

end W866.GainThree
