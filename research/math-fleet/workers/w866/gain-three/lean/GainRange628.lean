import GainBases619

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order628 : 628 ≤ capacity ((628-3)^2) :=
  capacity_of_certificate 628 (marks base631 398160 1 381 628) (by decide +kernel)

private theorem order629 : 629 ≤ capacity ((629-3)^2) :=
  capacity_of_certificate 629 (marks base631 398160 1 381 629) (by decide +kernel)

private theorem order630 : 630 ≤ capacity ((630-3)^2) :=
  capacity_of_certificate 630 (marks base631 398160 1 381 630) (by decide +kernel)

private theorem order631 : 631 ≤ capacity ((631-3)^2) :=
  capacity_of_certificate 631 (marks base631 398160 13 330 631) (by decide +kernel)

private theorem order632 : 632 ≤ capacity ((632-3)^2) :=
  capacity_of_certificate 632 (marks base641 410880 23 99 632) (by decide +kernel)

private theorem order633 : 633 ≤ capacity ((633-3)^2) :=
  capacity_of_certificate 633 (marks base641 410880 23 98 633) (by decide +kernel)

private theorem order634 : 634 ≤ capacity ((634-3)^2) :=
  capacity_of_certificate 634 (marks base643 413448 13 27 634) (by decide +kernel)

private theorem order635 : 635 ≤ capacity ((635-3)^2) :=
  capacity_of_certificate 635 (marks base641 410880 7 112 635) (by decide +kernel)

private theorem order636 : 636 ≤ capacity ((636-3)^2) :=
  capacity_of_certificate 636 (marks base643 413448 1 607 636) (by decide +kernel)

private theorem order637 : 637 ≤ capacity ((637-3)^2) :=
  capacity_of_certificate 637 (marks base643 413448 1 608 637) (by decide +kernel)

private theorem order638 : 638 ≤ capacity ((638-3)^2) :=
  capacity_of_certificate 638 (marks base643 413448 1 607 638) (by decide +kernel)

private theorem order639 : 639 ≤ capacity ((639-3)^2) :=
  capacity_of_certificate 639 (marks base643 413448 1 606 639) (by decide +kernel)

theorem range628 (m : ℕ) (hl : 628 ≤ m) (hh : m ≤ 639) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e628 : m = 628
  · subst m; exact order628
  by_cases e629 : m = 629
  · subst m; exact order629
  by_cases e630 : m = 630
  · subst m; exact order630
  by_cases e631 : m = 631
  · subst m; exact order631
  by_cases e632 : m = 632
  · subst m; exact order632
  by_cases e633 : m = 633
  · subst m; exact order633
  by_cases e634 : m = 634
  · subst m; exact order634
  by_cases e635 : m = 635
  · subst m; exact order635
  by_cases e636 : m = 636
  · subst m; exact order636
  by_cases e637 : m = 637
  · subst m; exact order637
  by_cases e638 : m = 638
  · subst m; exact order638
  have e : m = 639 := by omega
  subst m
  exact order639

end W866.GainThree
