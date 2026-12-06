import EnvelopeBases80

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order616 : 616 ≤ capacity ((616 - gainAt 616) ^ 2) :=
  order_of_certificate (m := 616) (gain := gainAt 616) (xs := marks baseBose619 383160 77 519 616) (by decide +kernel)

private theorem order617 : 617 ≤ capacity ((617 - gainAt 617) ^ 2) :=
  order_of_certificate (m := 617) (gain := gainAt 617) (xs := marks baseBose619 383160 77 519 617) (by decide +kernel)

private theorem order618 : 618 ≤ capacity ((618 - gainAt 618) ^ 2) :=
  order_of_certificate (m := 618) (gain := gainAt 618) (xs := marks baseBose619 383160 23 81 618) (by decide +kernel)

private theorem order619 : 619 ≤ capacity ((619 - gainAt 619) ^ 2) :=
  order_of_certificate (m := 619) (gain := gainAt 619) (xs := marks baseBose619 383160 151 255 619) (by decide +kernel)

private theorem order620 : 620 ≤ capacity ((620 - gainAt 620) ^ 2) :=
  order_of_certificate (m := 620) (gain := gainAt 620) (xs := marks baseBose631 398160 991 510 620) (by decide +kernel)

private theorem order621 : 621 ≤ capacity ((621 - gainAt 621) ^ 2) :=
  order_of_certificate (m := 621) (gain := gainAt 621) (xs := marks baseBose631 398160 163 10 621) (by decide +kernel)

private theorem order622 : 622 ≤ capacity ((622 - gainAt 622) ^ 2) :=
  order_of_certificate (m := 622) (gain := gainAt 622) (xs := marks baseBose631 398160 1369 165 622) (by decide +kernel)

private theorem order623 : 623 ≤ capacity ((623 - gainAt 623) ^ 2) :=
  order_of_certificate (m := 623) (gain := gainAt 623) (xs := marks baseBose631 398160 157 248 623) (by decide +kernel)

private theorem order624 : 624 ≤ capacity ((624 - gainAt 624) ^ 2) :=
  order_of_certificate (m := 624) (gain := gainAt 624) (xs := marks baseBose631 398160 179 298 624) (by decide +kernel)

private theorem order625 : 625 ≤ capacity ((625 - gainAt 625) ^ 2) :=
  order_of_certificate (m := 625) (gain := gainAt 625) (xs := marks baseBose631 398160 157 248 625) (by decide +kernel)

private theorem order626 : 626 ≤ capacity ((626 - gainAt 626) ^ 2) :=
  order_of_certificate (m := 626) (gain := gainAt 626) (xs := marks baseBose631 398160 179 297 626) (by decide +kernel)

private theorem order627 : 627 ≤ capacity ((627 - gainAt 627) ^ 2) :=
  order_of_certificate (m := 627) (gain := gainAt 627) (xs := marks baseBose631 398160 163 4 627) (by decide +kernel)

theorem range616 (m : ℕ) (hl : 616 ≤ m) (hh : m ≤ 627) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq616 : m = 616
  · subst m; exact order616
  by_cases eq617 : m = 617
  · subst m; exact order617
  by_cases eq618 : m = 618
  · subst m; exact order618
  by_cases eq619 : m = 619
  · subst m; exact order619
  by_cases eq620 : m = 620
  · subst m; exact order620
  by_cases eq621 : m = 621
  · subst m; exact order621
  by_cases eq622 : m = 622
  · subst m; exact order622
  by_cases eq623 : m = 623
  · subst m; exact order623
  by_cases eq624 : m = 624
  · subst m; exact order624
  by_cases eq625 : m = 625
  · subst m; exact order625
  by_cases eq626 : m = 626
  · subst m; exact order626
  have eq : m = 627 := by omega
  subst m
  exact order627

end W866.RulerEnvelope
