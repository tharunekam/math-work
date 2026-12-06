import EnvelopeBases88
import EnvelopeBases96

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order676 : 676 ≤ capacity ((676 - gainAt 676) ^ 2) :=
  order_of_certificate (m := 676) (gain := gainAt 676) (xs := marks baseBose677 458328 1 480 676) (by decide +kernel)

private theorem order677 : 677 ≤ capacity ((677 - gainAt 677) ^ 2) :=
  order_of_certificate (m := 677) (gain := gainAt 677) (xs := marks baseBose677 458328 1 479 677) (by decide +kernel)

private theorem order678 : 678 ≤ capacity ((678 - gainAt 678) ^ 2) :=
  order_of_certificate (m := 678) (gain := gainAt 678) (xs := marks baseBose683 466488 175 420 678) (by decide +kernel)

private theorem order679 : 679 ≤ capacity ((679 - gainAt 679) ^ 2) :=
  order_of_certificate (m := 679) (gain := gainAt 679) (xs := marks baseBose683 466488 685 483 679) (by decide +kernel)

private theorem order680 : 680 ≤ capacity ((680 - gainAt 680) ^ 2) :=
  order_of_certificate (m := 680) (gain := gainAt 680) (xs := marks baseBose683 466488 211 276 680) (by decide +kernel)

private theorem order681 : 681 ≤ capacity ((681 - gainAt 681) ^ 2) :=
  order_of_certificate (m := 681) (gain := gainAt 681) (xs := marks baseBose683 466488 179 528 681) (by decide +kernel)

private theorem order682 : 682 ≤ capacity ((682 - gainAt 682) ^ 2) :=
  order_of_certificate (m := 682) (gain := gainAt 682) (xs := marks baseBose683 466488 35 240 682) (by decide +kernel)

private theorem order683 : 683 ≤ capacity ((683 - gainAt 683) ^ 2) :=
  order_of_certificate (m := 683) (gain := gainAt 683) (xs := marks baseBose683 466488 353 600 683) (by decide +kernel)

private theorem order684 : 684 ≤ capacity ((684 - gainAt 684) ^ 2) :=
  order_of_certificate (m := 684) (gain := gainAt 684) (xs := marks baseBose691 477480 833 68 684) (by decide +kernel)

private theorem order685 : 685 ≤ capacity ((685 - gainAt 685) ^ 2) :=
  order_of_certificate (m := 685) (gain := gainAt 685) (xs := marks baseBose691 477480 281 217 685) (by decide +kernel)

private theorem order686 : 686 ≤ capacity ((686 - gainAt 686) ^ 2) :=
  order_of_certificate (m := 686) (gain := gainAt 686) (xs := marks baseBose691 477480 281 217 686) (by decide +kernel)

private theorem order687 : 687 ≤ capacity ((687 - gainAt 687) ^ 2) :=
  order_of_certificate (m := 687) (gain := gainAt 687) (xs := marks baseBose691 477480 281 217 687) (by decide +kernel)

theorem range676 (m : ℕ) (hl : 676 ≤ m) (hh : m ≤ 687) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq676 : m = 676
  · subst m; exact order676
  by_cases eq677 : m = 677
  · subst m; exact order677
  by_cases eq678 : m = 678
  · subst m; exact order678
  by_cases eq679 : m = 679
  · subst m; exact order679
  by_cases eq680 : m = 680
  · subst m; exact order680
  by_cases eq681 : m = 681
  · subst m; exact order681
  by_cases eq682 : m = 682
  · subst m; exact order682
  by_cases eq683 : m = 683
  · subst m; exact order683
  by_cases eq684 : m = 684
  · subst m; exact order684
  by_cases eq685 : m = 685
  · subst m; exact order685
  by_cases eq686 : m = 686
  · subst m; exact order686
  have eq : m = 687 := by omega
  subst m
  exact order687

end W866.RulerEnvelope
