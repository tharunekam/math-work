import GainBases733
import GainBases787

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order772 : 772 ≤ capacity ((772-3)^2) :=
  capacity_of_certificate 772 (marks base773 597528 1 296 772) (by decide +kernel)

private theorem order773 : 773 ≤ capacity ((773-3)^2) :=
  capacity_of_certificate 773 (marks base773 597528 1 528 773) (by decide +kernel)

private theorem order774 : 774 ≤ capacity ((774-3)^2) :=
  capacity_of_certificate 774 (marks base787 619368 211 304 774) (by decide +kernel)

private theorem order775 : 775 ≤ capacity ((775-3)^2) :=
  capacity_of_certificate 775 (marks base787 619368 211 303 775) (by decide +kernel)

private theorem order776 : 776 ≤ capacity ((776-3)^2) :=
  capacity_of_certificate 776 (marks base787 619368 49 1 776) (by decide +kernel)

private theorem order777 : 777 ≤ capacity ((777-3)^2) :=
  capacity_of_certificate 777 (marks base787 619368 61 356 777) (by decide +kernel)

private theorem order778 : 778 ≤ capacity ((778-3)^2) :=
  capacity_of_certificate 778 (marks base787 619368 49 1 778) (by decide +kernel)

private theorem order779 : 779 ≤ capacity ((779-3)^2) :=
  capacity_of_certificate 779 (marks base787 619368 19 53 779) (by decide +kernel)

private theorem order780 : 780 ≤ capacity ((780-3)^2) :=
  capacity_of_certificate 780 (marks base787 619368 7 102 780) (by decide +kernel)

private theorem order781 : 781 ≤ capacity ((781-3)^2) :=
  capacity_of_certificate 781 (marks base787 619368 1 617 781) (by decide +kernel)

private theorem order782 : 782 ≤ capacity ((782-3)^2) :=
  capacity_of_certificate 782 (marks base787 619368 7 102 782) (by decide +kernel)

private theorem order783 : 783 ≤ capacity ((783-3)^2) :=
  capacity_of_certificate 783 (marks base787 619368 1 348 783) (by decide +kernel)

theorem range772 (m : ℕ) (hl : 772 ≤ m) (hh : m ≤ 783) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e772 : m = 772
  · subst m; exact order772
  by_cases e773 : m = 773
  · subst m; exact order773
  by_cases e774 : m = 774
  · subst m; exact order774
  by_cases e775 : m = 775
  · subst m; exact order775
  by_cases e776 : m = 776
  · subst m; exact order776
  by_cases e777 : m = 777
  · subst m; exact order777
  by_cases e778 : m = 778
  · subst m; exact order778
  by_cases e779 : m = 779
  · subst m; exact order779
  by_cases e780 : m = 780
  · subst m; exact order780
  by_cases e781 : m = 781
  · subst m; exact order781
  by_cases e782 : m = 782
  · subst m; exact order782
  have e : m = 783 := by omega
  subst m
  exact order783

end W866.GainThree
