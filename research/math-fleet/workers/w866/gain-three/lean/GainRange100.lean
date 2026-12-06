import GainBases103

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order100 : 100 ≤ capacity ((100-3)^2) :=
  capacity_of_certificate 100 (marks base103 10608 25 101 100) (by decide +kernel)

private theorem order101 : 101 ≤ capacity ((101-3)^2) :=
  capacity_of_certificate 101 (marks base103 10608 23 24 101) (by decide +kernel)

private theorem order102 : 102 ≤ capacity ((102-3)^2) :=
  capacity_of_certificate 102 (marks base107 11448 19 5 102) (by decide +kernel)

private theorem order103 : 103 ≤ capacity ((103-3)^2) :=
  capacity_of_certificate 103 (marks base107 11448 19 4 103) (by decide +kernel)

private theorem order104 : 104 ≤ capacity ((104-3)^2) :=
  capacity_of_certificate 104 (marks base109 11880 17 14 104) (by decide +kernel)

private theorem order105 : 105 ≤ capacity ((105-3)^2) :=
  capacity_of_certificate 105 (marks base107 11448 17 64 105) (by decide +kernel)

private theorem order106 : 106 ≤ capacity ((106-3)^2) :=
  capacity_of_certificate 106 (marks base107 11448 7 69 106) (by decide +kernel)

private theorem order107 : 107 ≤ capacity ((107-3)^2) :=
  capacity_of_certificate 107 (marks base107 11448 13 76 107) (by decide +kernel)

private theorem order108 : 108 ≤ capacity ((108-3)^2) :=
  capacity_of_certificate 108 (marks base109 11880 17 14 108) (by decide +kernel)

private theorem order109 : 109 ≤ capacity ((109-3)^2) :=
  capacity_of_certificate 109 (marks base109 11880 7 25 109) (by decide +kernel)

private theorem order110 : 110 ≤ capacity ((110-3)^2) :=
  capacity_of_certificate 110 (marks base113 12768 61 46 110) (by decide +kernel)

private theorem order111 : 111 ≤ capacity ((111-3)^2) :=
  capacity_of_certificate 111 (marks base113 12768 1 22 111) (by decide +kernel)

theorem range100 (m : ℕ) (hl : 100 ≤ m) (hh : m ≤ 111) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e100 : m = 100
  · subst m; exact order100
  by_cases e101 : m = 101
  · subst m; exact order101
  by_cases e102 : m = 102
  · subst m; exact order102
  by_cases e103 : m = 103
  · subst m; exact order103
  by_cases e104 : m = 104
  · subst m; exact order104
  by_cases e105 : m = 105
  · subst m; exact order105
  by_cases e106 : m = 106
  · subst m; exact order106
  by_cases e107 : m = 107
  · subst m; exact order107
  by_cases e108 : m = 108
  · subst m; exact order108
  by_cases e109 : m = 109
  · subst m; exact order109
  by_cases e110 : m = 110
  · subst m; exact order110
  have e : m = 111 := by omega
  subst m
  exact order111

end W866.GainThree
