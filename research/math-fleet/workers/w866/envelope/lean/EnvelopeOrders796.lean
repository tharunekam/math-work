import EnvelopeBases104
import EnvelopeBases112

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order796 : 796 ≤ capacity ((796 - gainAt 796) ^ 2) :=
  order_of_certificate (m := 796) (gain := gainAt 796) (xs := marks baseBose797 635208 11 578 796) (by decide +kernel)

private theorem order797 : 797 ≤ capacity ((797 - gainAt 797) ^ 2) :=
  order_of_certificate (m := 797) (gain := gainAt 797) (xs := marks baseBose797 635208 11 577 797) (by decide +kernel)

private theorem order798 : 798 ≤ capacity ((798 - gainAt 798) ^ 2) :=
  order_of_certificate (m := 798) (gain := gainAt 798) (xs := marks baseBose809 654480 1459 596 798) (by decide +kernel)

private theorem order799 : 799 ≤ capacity ((799 - gainAt 799) ^ 2) :=
  order_of_certificate (m := 799) (gain := gainAt 799) (xs := marks baseBose821 674040 1193 326 799) (by decide +kernel)

private theorem order800 : 800 ≤ capacity ((800 - gainAt 800) ^ 2) :=
  order_of_certificate (m := 800) (gain := gainAt 800) (xs := marks baseBose809 654480 841 160 800) (by decide +kernel)

private theorem order801 : 801 ≤ capacity ((801 - gainAt 801) ^ 2) :=
  order_of_certificate (m := 801) (gain := gainAt 801) (xs := marks baseBose809 654480 211 796 801) (by decide +kernel)

private theorem order802 : 802 ≤ capacity ((802 - gainAt 802) ^ 2) :=
  order_of_certificate (m := 802) (gain := gainAt 802) (xs := marks baseBose809 654480 71 726 802) (by decide +kernel)

private theorem order803 : 803 ≤ capacity ((803 - gainAt 803) ^ 2) :=
  order_of_certificate (m := 803) (gain := gainAt 803) (xs := marks baseBose809 654480 7 165 803) (by decide +kernel)

private theorem order804 : 804 ≤ capacity ((804 - gainAt 804) ^ 2) :=
  order_of_certificate (m := 804) (gain := gainAt 804) (xs := marks baseBose809 654480 211 795 804) (by decide +kernel)

private theorem order805 : 805 ≤ capacity ((805 - gainAt 805) ^ 2) :=
  order_of_certificate (m := 805) (gain := gainAt 805) (xs := marks baseBose809 654480 7 163 805) (by decide +kernel)

private theorem order806 : 806 ≤ capacity ((806 - gainAt 806) ^ 2) :=
  order_of_certificate (m := 806) (gain := gainAt 806) (xs := marks baseBose809 654480 7 162 806) (by decide +kernel)

private theorem order807 : 807 ≤ capacity ((807 - gainAt 807) ^ 2) :=
  order_of_certificate (m := 807) (gain := gainAt 807) (xs := marks baseBose809 654480 71 444 807) (by decide +kernel)

theorem range796 (m : ℕ) (hl : 796 ≤ m) (hh : m ≤ 807) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq796 : m = 796
  · subst m; exact order796
  by_cases eq797 : m = 797
  · subst m; exact order797
  by_cases eq798 : m = 798
  · subst m; exact order798
  by_cases eq799 : m = 799
  · subst m; exact order799
  by_cases eq800 : m = 800
  · subst m; exact order800
  by_cases eq801 : m = 801
  · subst m; exact order801
  by_cases eq802 : m = 802
  · subst m; exact order802
  by_cases eq803 : m = 803
  · subst m; exact order803
  by_cases eq804 : m = 804
  · subst m; exact order804
  by_cases eq805 : m = 805
  · subst m; exact order805
  by_cases eq806 : m = 806
  · subst m; exact order806
  have eq : m = 807 := by omega
  subst m
  exact order807

end W866.RulerEnvelope
