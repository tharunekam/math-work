import GainBases673

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order664 : 664 ≤ capacity ((664-3)^2) :=
  capacity_of_certificate 664 (marks base677 458328 1 491 664) (by decide +kernel)

private theorem order665 : 665 ≤ capacity ((665-3)^2) :=
  capacity_of_certificate 665 (marks base677 458328 1 489 665) (by decide +kernel)

private theorem order666 : 666 ≤ capacity ((666-3)^2) :=
  capacity_of_certificate 666 (marks base677 458328 1 489 666) (by decide +kernel)

private theorem order667 : 667 ≤ capacity ((667-3)^2) :=
  capacity_of_certificate 667 (marks base677 458328 1 487 667) (by decide +kernel)

private theorem order668 : 668 ≤ capacity ((668-3)^2) :=
  capacity_of_certificate 668 (marks base677 458328 1 487 668) (by decide +kernel)

private theorem order669 : 669 ≤ capacity ((669-3)^2) :=
  capacity_of_certificate 669 (marks base673 452928 1 435 669) (by decide +kernel)

private theorem order670 : 670 ≤ capacity ((670-3)^2) :=
  capacity_of_certificate 670 (marks base677 458328 1 484 670) (by decide +kernel)

private theorem order671 : 671 ≤ capacity ((671-3)^2) :=
  capacity_of_certificate 671 (marks base673 452928 1 433 671) (by decide +kernel)

private theorem order672 : 672 ≤ capacity ((672-3)^2) :=
  capacity_of_certificate 672 (marks base673 452928 1 431 672) (by decide +kernel)

private theorem order673 : 673 ≤ capacity ((673-3)^2) :=
  capacity_of_certificate 673 (marks base673 452928 1 431 673) (by decide +kernel)

private theorem order674 : 674 ≤ capacity ((674-3)^2) :=
  capacity_of_certificate 674 (marks base677 458328 1 481 674) (by decide +kernel)

private theorem order675 : 675 ≤ capacity ((675-3)^2) :=
  capacity_of_certificate 675 (marks base677 458328 1 480 675) (by decide +kernel)

theorem range664 (m : ℕ) (hl : 664 ≤ m) (hh : m ≤ 675) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e664 : m = 664
  · subst m; exact order664
  by_cases e665 : m = 665
  · subst m; exact order665
  by_cases e666 : m = 666
  · subst m; exact order666
  by_cases e667 : m = 667
  · subst m; exact order667
  by_cases e668 : m = 668
  · subst m; exact order668
  by_cases e669 : m = 669
  · subst m; exact order669
  by_cases e670 : m = 670
  · subst m; exact order670
  by_cases e671 : m = 671
  · subst m; exact order671
  by_cases e672 : m = 672
  · subst m; exact order672
  by_cases e673 : m = 673
  · subst m; exact order673
  by_cases e674 : m = 674
  · subst m; exact order674
  have e : m = 675 := by omega
  subst m
  exact order675

end W866.GainThree
