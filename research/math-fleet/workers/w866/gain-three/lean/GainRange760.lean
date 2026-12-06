import GainBases733

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order760 : 760 ≤ capacity ((760-3)^2) :=
  capacity_of_certificate 760 (marks base761 579120 1 251 760) (by decide +kernel)

private theorem order761 : 761 ≤ capacity ((761-3)^2) :=
  capacity_of_certificate 761 (marks base761 579120 1 251 761) (by decide +kernel)

private theorem order762 : 762 ≤ capacity ((762-3)^2) :=
  capacity_of_certificate 762 (marks base769 591360 19 103 762) (by decide +kernel)

private theorem order763 : 763 ≤ capacity ((763-3)^2) :=
  capacity_of_certificate 763 (marks base769 591360 19 103 763) (by decide +kernel)

private theorem order764 : 764 ≤ capacity ((764-3)^2) :=
  capacity_of_certificate 764 (marks base769 591360 1 321 764) (by decide +kernel)

private theorem order765 : 765 ≤ capacity ((765-3)^2) :=
  capacity_of_certificate 765 (marks base769 591360 1 321 765) (by decide +kernel)

private theorem order766 : 766 ≤ capacity ((766-3)^2) :=
  capacity_of_certificate 766 (marks base769 591360 1 403 766) (by decide +kernel)

private theorem order767 : 767 ≤ capacity ((767-3)^2) :=
  capacity_of_certificate 767 (marks base769 591360 13 105 767) (by decide +kernel)

private theorem order768 : 768 ≤ capacity ((768-3)^2) :=
  capacity_of_certificate 768 (marks base769 591360 1 449 768) (by decide +kernel)

private theorem order769 : 769 ≤ capacity ((769-3)^2) :=
  capacity_of_certificate 769 (marks base773 597528 1 529 769) (by decide +kernel)

private theorem order770 : 770 ≤ capacity ((770-3)^2) :=
  capacity_of_certificate 770 (marks base773 597528 1 528 770) (by decide +kernel)

private theorem order771 : 771 ≤ capacity ((771-3)^2) :=
  capacity_of_certificate 771 (marks base773 597528 1 528 771) (by decide +kernel)

theorem range760 (m : ℕ) (hl : 760 ≤ m) (hh : m ≤ 771) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e760 : m = 760
  · subst m; exact order760
  by_cases e761 : m = 761
  · subst m; exact order761
  by_cases e762 : m = 762
  · subst m; exact order762
  by_cases e763 : m = 763
  · subst m; exact order763
  by_cases e764 : m = 764
  · subst m; exact order764
  by_cases e765 : m = 765
  · subst m; exact order765
  by_cases e766 : m = 766
  · subst m; exact order766
  by_cases e767 : m = 767
  · subst m; exact order767
  by_cases e768 : m = 768
  · subst m; exact order768
  by_cases e769 : m = 769
  · subst m; exact order769
  by_cases e770 : m = 770
  · subst m; exact order770
  have e : m = 771 := by omega
  subst m
  exact order771

end W866.GainThree
