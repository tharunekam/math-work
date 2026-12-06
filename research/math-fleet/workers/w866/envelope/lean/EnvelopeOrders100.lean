import EnvelopeBases0
import EnvelopeBases144

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order100 : 100 ≤ capacity ((100 - gainAt 100) ^ 2) :=
  order_of_certificate (m := 100) (gain := gainAt 100) (xs := marks baseBose101 10200 2783 7 100) (by decide +kernel)

private theorem order101 : 101 ≤ capacity ((101 - gainAt 101) ^ 2) :=
  order_of_certificate (m := 101) (gain := gainAt 101) (xs := marks baseBose101 10200 4999 74 101) (by decide +kernel)

private theorem order102 : 102 ≤ capacity ((102 - gainAt 102) ^ 2) :=
  order_of_certificate (m := 102) (gain := gainAt 102) (xs := marks baseBose103 10608 461 93 102) (by decide +kernel)

private theorem order103 : 103 ≤ capacity ((103 - gainAt 103) ^ 2) :=
  order_of_certificate (m := 103) (gain := gainAt 103) (xs := marks baseSinger103 10713 67 72 103) (by decide +kernel)

private theorem order104 : 104 ≤ capacity ((104 - gainAt 104) ^ 2) :=
  order_of_certificate (m := 104) (gain := gainAt 104) (xs := marks baseBose107 11448 719 2 104) (by decide +kernel)

private theorem order105 : 105 ≤ capacity ((105 - gainAt 105) ^ 2) :=
  order_of_certificate (m := 105) (gain := gainAt 105) (xs := marks baseBose107 11448 1099 76 105) (by decide +kernel)

private theorem order106 : 106 ≤ capacity ((106 - gainAt 106) ^ 2) :=
  order_of_certificate (m := 106) (gain := gainAt 106) (xs := marks baseBose107 11448 161 25 106) (by decide +kernel)

private theorem order107 : 107 ≤ capacity ((107 - gainAt 107) ^ 2) :=
  order_of_certificate (m := 107) (gain := gainAt 107) (xs := marks baseSinger107 11557 122 94 107) (by decide +kernel)

private theorem order108 : 108 ≤ capacity ((108 - gainAt 108) ^ 2) :=
  order_of_certificate (m := 108) (gain := gainAt 108) (xs := marks baseBose109 11880 557 67 108) (by decide +kernel)

private theorem order109 : 109 ≤ capacity ((109 - gainAt 109) ^ 2) :=
  order_of_certificate (m := 109) (gain := gainAt 109) (xs := marks baseBose109 11880 557 66 109) (by decide +kernel)

private theorem order110 : 110 ≤ capacity ((110 - gainAt 110) ^ 2) :=
  order_of_certificate (m := 110) (gain := gainAt 110) (xs := marks baseSinger113 12883 77 91 110) (by decide +kernel)

private theorem order111 : 111 ≤ capacity ((111 - gainAt 111) ^ 2) :=
  order_of_certificate (m := 111) (gain := gainAt 111) (xs := marks baseBose113 12768 527 57 111) (by decide +kernel)

theorem range100 (m : ℕ) (hl : 100 ≤ m) (hh : m ≤ 111) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq100 : m = 100
  · subst m; exact order100
  by_cases eq101 : m = 101
  · subst m; exact order101
  by_cases eq102 : m = 102
  · subst m; exact order102
  by_cases eq103 : m = 103
  · subst m; exact order103
  by_cases eq104 : m = 104
  · subst m; exact order104
  by_cases eq105 : m = 105
  · subst m; exact order105
  by_cases eq106 : m = 106
  · subst m; exact order106
  by_cases eq107 : m = 107
  · subst m; exact order107
  by_cases eq108 : m = 108
  · subst m; exact order108
  by_cases eq109 : m = 109
  · subst m; exact order109
  by_cases eq110 : m = 110
  · subst m; exact order110
  have eq : m = 111 := by omega
  subst m
  exact order111

end W866.RulerEnvelope
