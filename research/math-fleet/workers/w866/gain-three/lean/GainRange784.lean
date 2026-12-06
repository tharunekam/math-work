import GainBases787

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order784 : 784 ≤ capacity ((784-3)^2) :=
  capacity_of_certificate 784 (marks base787 619368 1 347 784) (by decide +kernel)

private theorem order785 : 785 ≤ capacity ((785-3)^2) :=
  capacity_of_certificate 785 (marks base787 619368 1 347 785) (by decide +kernel)

private theorem order786 : 786 ≤ capacity ((786-3)^2) :=
  capacity_of_certificate 786 (marks base787 619368 1 617 786) (by decide +kernel)

private theorem order787 : 787 ≤ capacity ((787-3)^2) :=
  capacity_of_certificate 787 (marks base787 619368 1 617 787) (by decide +kernel)

private theorem order788 : 788 ≤ capacity ((788-3)^2) :=
  capacity_of_certificate 788 (marks base797 635208 55 660 788) (by decide +kernel)

private theorem order789 : 789 ≤ capacity ((789-3)^2) :=
  capacity_of_certificate 789 (marks base797 635208 47 692 789) (by decide +kernel)

private theorem order790 : 790 ≤ capacity ((790-3)^2) :=
  capacity_of_certificate 790 (marks base797 635208 11 581 790) (by decide +kernel)

private theorem order791 : 791 ≤ capacity ((791-3)^2) :=
  capacity_of_certificate 791 (marks base797 635208 11 580 791) (by decide +kernel)

private theorem order792 : 792 ≤ capacity ((792-3)^2) :=
  capacity_of_certificate 792 (marks base797 635208 11 579 792) (by decide +kernel)

private theorem order793 : 793 ≤ capacity ((793-3)^2) :=
  capacity_of_certificate 793 (marks base797 635208 11 578 793) (by decide +kernel)

private theorem order794 : 794 ≤ capacity ((794-3)^2) :=
  capacity_of_certificate 794 (marks base797 635208 11 577 794) (by decide +kernel)

private theorem order795 : 795 ≤ capacity ((795-3)^2) :=
  capacity_of_certificate 795 (marks base797 635208 11 579 795) (by decide +kernel)

theorem range784 (m : ℕ) (hl : 784 ≤ m) (hh : m ≤ 795) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e784 : m = 784
  · subst m; exact order784
  by_cases e785 : m = 785
  · subst m; exact order785
  by_cases e786 : m = 786
  · subst m; exact order786
  by_cases e787 : m = 787
  · subst m; exact order787
  by_cases e788 : m = 788
  · subst m; exact order788
  by_cases e789 : m = 789
  · subst m; exact order789
  by_cases e790 : m = 790
  · subst m; exact order790
  by_cases e791 : m = 791
  · subst m; exact order791
  by_cases e792 : m = 792
  · subst m; exact order792
  by_cases e793 : m = 793
  · subst m; exact order793
  by_cases e794 : m = 794
  · subst m; exact order794
  have e : m = 795 := by omega
  subst m
  exact order795

end W866.GainThree
