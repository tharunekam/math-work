import GainBases673

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order712 : 712 ≤ capacity ((712-3)^2) :=
  capacity_of_certificate 712 (marks base719 516960 19 123 712) (by decide +kernel)

private theorem order713 : 713 ≤ capacity ((713-3)^2) :=
  capacity_of_certificate 713 (marks base719 516960 1 572 713) (by decide +kernel)

private theorem order714 : 714 ≤ capacity ((714-3)^2) :=
  capacity_of_certificate 714 (marks base719 516960 1 572 714) (by decide +kernel)

private theorem order715 : 715 ≤ capacity ((715-3)^2) :=
  capacity_of_certificate 715 (marks base719 516960 1 572 715) (by decide +kernel)

private theorem order716 : 716 ≤ capacity ((716-3)^2) :=
  capacity_of_certificate 716 (marks base719 516960 1 572 716) (by decide +kernel)

private theorem order717 : 717 ≤ capacity ((717-3)^2) :=
  capacity_of_certificate 717 (marks base719 516960 1 92 717) (by decide +kernel)

private theorem order718 : 718 ≤ capacity ((718-3)^2) :=
  capacity_of_certificate 718 (marks base719 516960 1 572 718) (by decide +kernel)

private theorem order719 : 719 ≤ capacity ((719-3)^2) :=
  capacity_of_certificate 719 (marks base719 516960 1 92 719) (by decide +kernel)

private theorem order720 : 720 ≤ capacity ((720-3)^2) :=
  capacity_of_certificate 720 (marks base727 528528 1 4 720) (by decide +kernel)

private theorem order721 : 721 ≤ capacity ((721-3)^2) :=
  capacity_of_certificate 721 (marks base727 528528 1 4 721) (by decide +kernel)

private theorem order722 : 722 ≤ capacity ((722-3)^2) :=
  capacity_of_certificate 722 (marks base727 528528 1 4 722) (by decide +kernel)

private theorem order723 : 723 ≤ capacity ((723-3)^2) :=
  capacity_of_certificate 723 (marks base727 528528 1 4 723) (by decide +kernel)

theorem range712 (m : ℕ) (hl : 712 ≤ m) (hh : m ≤ 723) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e712 : m = 712
  · subst m; exact order712
  by_cases e713 : m = 713
  · subst m; exact order713
  by_cases e714 : m = 714
  · subst m; exact order714
  by_cases e715 : m = 715
  · subst m; exact order715
  by_cases e716 : m = 716
  · subst m; exact order716
  by_cases e717 : m = 717
  · subst m; exact order717
  by_cases e718 : m = 718
  · subst m; exact order718
  by_cases e719 : m = 719
  · subst m; exact order719
  by_cases e720 : m = 720
  · subst m; exact order720
  by_cases e721 : m = 721
  · subst m; exact order721
  by_cases e722 : m = 722
  · subst m; exact order722
  have e : m = 723 := by omega
  subst m
  exact order723

end W866.GainThree
