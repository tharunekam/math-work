import GainBases673

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order676 : 676 ≤ capacity ((676-3)^2) :=
  capacity_of_certificate 676 (marks base677 458328 1 480 676) (by decide +kernel)

private theorem order677 : 677 ≤ capacity ((677-3)^2) :=
  capacity_of_certificate 677 (marks base677 458328 1 479 677) (by decide +kernel)

private theorem order678 : 678 ≤ capacity ((678-3)^2) :=
  capacity_of_certificate 678 (marks base683 466488 5 187 678) (by decide +kernel)

private theorem order679 : 679 ≤ capacity ((679-3)^2) :=
  capacity_of_certificate 679 (marks base683 466488 5 187 679) (by decide +kernel)

private theorem order680 : 680 ≤ capacity ((680-3)^2) :=
  capacity_of_certificate 680 (marks base683 466488 7 669 680) (by decide +kernel)

private theorem order681 : 681 ≤ capacity ((681-3)^2) :=
  capacity_of_certificate 681 (marks base683 466488 7 666 681) (by decide +kernel)

private theorem order682 : 682 ≤ capacity ((682-3)^2) :=
  capacity_of_certificate 682 (marks base683 466488 1 533 682) (by decide +kernel)

private theorem order683 : 683 ≤ capacity ((683-3)^2) :=
  capacity_of_certificate 683 (marks base683 466488 1 532 683) (by decide +kernel)

private theorem order684 : 684 ≤ capacity ((684-3)^2) :=
  capacity_of_certificate 684 (marks base691 477480 19 150 684) (by decide +kernel)

private theorem order685 : 685 ≤ capacity ((685-3)^2) :=
  capacity_of_certificate 685 (marks base691 477480 49 458 685) (by decide +kernel)

private theorem order686 : 686 ≤ capacity ((686-3)^2) :=
  capacity_of_certificate 686 (marks base701 491400 1 247 686) (by decide +kernel)

private theorem order687 : 687 ≤ capacity ((687-3)^2) :=
  capacity_of_certificate 687 (marks base701 491400 1 246 687) (by decide +kernel)

theorem range676 (m : ℕ) (hl : 676 ≤ m) (hh : m ≤ 687) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e676 : m = 676
  · subst m; exact order676
  by_cases e677 : m = 677
  · subst m; exact order677
  by_cases e678 : m = 678
  · subst m; exact order678
  by_cases e679 : m = 679
  · subst m; exact order679
  by_cases e680 : m = 680
  · subst m; exact order680
  by_cases e681 : m = 681
  · subst m; exact order681
  by_cases e682 : m = 682
  · subst m; exact order682
  by_cases e683 : m = 683
  · subst m; exact order683
  by_cases e684 : m = 684
  · subst m; exact order684
  by_cases e685 : m = 685
  · subst m; exact order685
  by_cases e686 : m = 686
  · subst m; exact order686
  have e : m = 687 := by omega
  subst m
  exact order687

end W866.GainThree
