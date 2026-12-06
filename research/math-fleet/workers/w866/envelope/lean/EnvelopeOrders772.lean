import EnvelopeBases104

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order772 : 772 ≤ capacity ((772 - gainAt 772) ^ 2) :=
  order_of_certificate (m := 772) (gain := gainAt 772) (xs := marks baseBose773 597528 101 38 772) (by decide +kernel)

private theorem order773 : 773 ≤ capacity ((773 - gainAt 773) ^ 2) :=
  order_of_certificate (m := 773) (gain := gainAt 773) (xs := marks baseBose773 597528 101 38 773) (by decide +kernel)

private theorem order774 : 774 ≤ capacity ((774 - gainAt 774) ^ 2) :=
  order_of_certificate (m := 774) (gain := gainAt 774) (xs := marks baseBose787 619368 385 272 774) (by decide +kernel)

private theorem order775 : 775 ≤ capacity ((775 - gainAt 775) ^ 2) :=
  order_of_certificate (m := 775) (gain := gainAt 775) (xs := marks baseBose787 619368 385 271 775) (by decide +kernel)

private theorem order776 : 776 ≤ capacity ((776 - gainAt 776) ^ 2) :=
  order_of_certificate (m := 776) (gain := gainAt 776) (xs := marks baseBose787 619368 211 301 776) (by decide +kernel)

private theorem order777 : 777 ≤ capacity ((777 - gainAt 777) ^ 2) :=
  order_of_certificate (m := 777) (gain := gainAt 777) (xs := marks baseBose787 619368 211 301 777) (by decide +kernel)

private theorem order778 : 778 ≤ capacity ((778 - gainAt 778) ^ 2) :=
  order_of_certificate (m := 778) (gain := gainAt 778) (xs := marks baseBose787 619368 211 301 778) (by decide +kernel)

private theorem order779 : 779 ≤ capacity ((779 - gainAt 779) ^ 2) :=
  order_of_certificate (m := 779) (gain := gainAt 779) (xs := marks baseBose787 619368 305 64 779) (by decide +kernel)

private theorem order780 : 780 ≤ capacity ((780 - gainAt 780) ^ 2) :=
  order_of_certificate (m := 780) (gain := gainAt 780) (xs := marks baseBose787 619368 211 301 780) (by decide +kernel)

private theorem order781 : 781 ≤ capacity ((781 - gainAt 781) ^ 2) :=
  order_of_certificate (m := 781) (gain := gainAt 781) (xs := marks baseBose787 619368 155 89 781) (by decide +kernel)

private theorem order782 : 782 ≤ capacity ((782 - gainAt 782) ^ 2) :=
  order_of_certificate (m := 782) (gain := gainAt 782) (xs := marks baseBose787 619368 155 89 782) (by decide +kernel)

private theorem order783 : 783 ≤ capacity ((783 - gainAt 783) ^ 2) :=
  order_of_certificate (m := 783) (gain := gainAt 783) (xs := marks baseBose787 619368 155 88 783) (by decide +kernel)

theorem range772 (m : ℕ) (hl : 772 ≤ m) (hh : m ≤ 783) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq772 : m = 772
  · subst m; exact order772
  by_cases eq773 : m = 773
  · subst m; exact order773
  by_cases eq774 : m = 774
  · subst m; exact order774
  by_cases eq775 : m = 775
  · subst m; exact order775
  by_cases eq776 : m = 776
  · subst m; exact order776
  by_cases eq777 : m = 777
  · subst m; exact order777
  by_cases eq778 : m = 778
  · subst m; exact order778
  by_cases eq779 : m = 779
  · subst m; exact order779
  by_cases eq780 : m = 780
  · subst m; exact order780
  by_cases eq781 : m = 781
  · subst m; exact order781
  by_cases eq782 : m = 782
  · subst m; exact order782
  have eq : m = 783 := by omega
  subst m
  exact order783

end W866.RulerEnvelope
