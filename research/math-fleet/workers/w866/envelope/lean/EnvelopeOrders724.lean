import EnvelopeBases96

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order724 : 724 ≤ capacity ((724 - gainAt 724) ^ 2) :=
  order_of_certificate (m := 724) (gain := gainAt 724) (xs := marks baseBose727 528528 23 330 724) (by decide +kernel)

private theorem order725 : 725 ≤ capacity ((725 - gainAt 725) ^ 2) :=
  order_of_certificate (m := 725) (gain := gainAt 725) (xs := marks baseBose727 528528 67 4 725) (by decide +kernel)

private theorem order726 : 726 ≤ capacity ((726 - gainAt 726) ^ 2) :=
  order_of_certificate (m := 726) (gain := gainAt 726) (xs := marks baseBose733 537288 133 167 726) (by decide +kernel)

private theorem order727 : 727 ≤ capacity ((727 - gainAt 727) ^ 2) :=
  order_of_certificate (m := 727) (gain := gainAt 727) (xs := marks baseBose733 537288 73 505 727) (by decide +kernel)

private theorem order728 : 728 ≤ capacity ((728 - gainAt 728) ^ 2) :=
  order_of_certificate (m := 728) (gain := gainAt 728) (xs := marks baseBose733 537288 35 628 728) (by decide +kernel)

private theorem order729 : 729 ≤ capacity ((729 - gainAt 729) ^ 2) :=
  order_of_certificate (m := 729) (gain := gainAt 729) (xs := marks baseBose733 537288 35 627 729) (by decide +kernel)

private theorem order730 : 730 ≤ capacity ((730 - gainAt 730) ^ 2) :=
  order_of_certificate (m := 730) (gain := gainAt 730) (xs := marks baseBose743 552048 25 423 730) (by decide +kernel)

private theorem order731 : 731 ≤ capacity ((731 - gainAt 731) ^ 2) :=
  order_of_certificate (m := 731) (gain := gainAt 731) (xs := marks baseBose743 552048 25 421 731) (by decide +kernel)

private theorem order732 : 732 ≤ capacity ((732 - gainAt 732) ^ 2) :=
  order_of_certificate (m := 732) (gain := gainAt 732) (xs := marks baseBose733 537288 5 90 732) (by decide +kernel)

private theorem order733 : 733 ≤ capacity ((733 - gainAt 733) ^ 2) :=
  order_of_certificate (m := 733) (gain := gainAt 733) (xs := marks baseBose733 537288 25 330 733) (by decide +kernel)

private theorem order734 : 734 ≤ capacity ((734 - gainAt 734) ^ 2) :=
  order_of_certificate (m := 734) (gain := gainAt 734) (xs := marks baseBose743 552048 25 421 734) (by decide +kernel)

private theorem order735 : 735 ≤ capacity ((735 - gainAt 735) ^ 2) :=
  order_of_certificate (m := 735) (gain := gainAt 735) (xs := marks baseBose743 552048 25 418 735) (by decide +kernel)

theorem range724 (m : ℕ) (hl : 724 ≤ m) (hh : m ≤ 735) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq724 : m = 724
  · subst m; exact order724
  by_cases eq725 : m = 725
  · subst m; exact order725
  by_cases eq726 : m = 726
  · subst m; exact order726
  by_cases eq727 : m = 727
  · subst m; exact order727
  by_cases eq728 : m = 728
  · subst m; exact order728
  by_cases eq729 : m = 729
  · subst m; exact order729
  by_cases eq730 : m = 730
  · subst m; exact order730
  by_cases eq731 : m = 731
  · subst m; exact order731
  by_cases eq732 : m = 732
  · subst m; exact order732
  by_cases eq733 : m = 733
  · subst m; exact order733
  by_cases eq734 : m = 734
  · subst m; exact order734
  have eq : m = 735 := by omega
  subst m
  exact order735

end W866.RulerEnvelope
