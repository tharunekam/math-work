import GainBases733

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order736 : 736 ≤ capacity ((736-3)^2) :=
  capacity_of_certificate 736 (marks base739 546120 1 330 736) (by decide +kernel)

private theorem order737 : 737 ≤ capacity ((737-3)^2) :=
  capacity_of_certificate 737 (marks base739 546120 1 329 737) (by decide +kernel)

private theorem order738 : 738 ≤ capacity ((738-3)^2) :=
  capacity_of_certificate 738 (marks base743 552048 5 431 738) (by decide +kernel)

private theorem order739 : 739 ≤ capacity ((739-3)^2) :=
  capacity_of_certificate 739 (marks base739 546120 7 53 739) (by decide +kernel)

private theorem order740 : 740 ≤ capacity ((740-3)^2) :=
  capacity_of_certificate 740 (marks base743 552048 1 529 740) (by decide +kernel)

private theorem order741 : 741 ≤ capacity ((741-3)^2) :=
  capacity_of_certificate 741 (marks base743 552048 1 528 741) (by decide +kernel)

private theorem order742 : 742 ≤ capacity ((742-3)^2) :=
  capacity_of_certificate 742 (marks base743 552048 1 249 742) (by decide +kernel)

private theorem order743 : 743 ≤ capacity ((743-3)^2) :=
  capacity_of_certificate 743 (marks base743 552048 1 248 743) (by decide +kernel)

private theorem order744 : 744 ≤ capacity ((744-3)^2) :=
  capacity_of_certificate 744 (marks base751 564000 1 214 744) (by decide +kernel)

private theorem order745 : 745 ≤ capacity ((745-3)^2) :=
  capacity_of_certificate 745 (marks base751 564000 1 214 745) (by decide +kernel)

private theorem order746 : 746 ≤ capacity ((746-3)^2) :=
  capacity_of_certificate 746 (marks base751 564000 1 213 746) (by decide +kernel)

private theorem order747 : 747 ≤ capacity ((747-3)^2) :=
  capacity_of_certificate 747 (marks base751 564000 1 213 747) (by decide +kernel)

theorem range736 (m : ℕ) (hl : 736 ≤ m) (hh : m ≤ 747) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e736 : m = 736
  · subst m; exact order736
  by_cases e737 : m = 737
  · subst m; exact order737
  by_cases e738 : m = 738
  · subst m; exact order738
  by_cases e739 : m = 739
  · subst m; exact order739
  by_cases e740 : m = 740
  · subst m; exact order740
  by_cases e741 : m = 741
  · subst m; exact order741
  by_cases e742 : m = 742
  · subst m; exact order742
  by_cases e743 : m = 743
  · subst m; exact order743
  by_cases e744 : m = 744
  · subst m; exact order744
  by_cases e745 : m = 745
  · subst m; exact order745
  by_cases e746 : m = 746
  · subst m; exact order746
  have e : m = 747 := by omega
  subst m
  exact order747

end W866.GainThree
