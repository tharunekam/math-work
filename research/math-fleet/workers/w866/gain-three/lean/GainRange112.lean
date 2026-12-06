import GainBases103

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order112 : 112 ≤ capacity ((112-3)^2) :=
  capacity_of_certificate 112 (marks base113 12768 13 69 112) (by decide +kernel)

private theorem order113 : 113 ≤ capacity ((113-3)^2) :=
  capacity_of_certificate 113 (marks base113 12768 13 68 113) (by decide +kernel)

private theorem order114 : 114 ≤ capacity ((114-3)^2) :=
  capacity_of_certificate 114 (marks base121 14640 263 111 114) (by decide +kernel)

private theorem order115 : 115 ≤ capacity ((115-3)^2) :=
  capacity_of_certificate 115 (marks base121 14640 263 110 115) (by decide +kernel)

private theorem order116 : 116 ≤ capacity ((116-3)^2) :=
  capacity_of_certificate 116 (marks base121 14640 97 20 116) (by decide +kernel)

private theorem order117 : 117 ≤ capacity ((117-3)^2) :=
  capacity_of_certificate 117 (marks base127 16128 313 123 117) (by decide +kernel)

private theorem order118 : 118 ≤ capacity ((118-3)^2) :=
  capacity_of_certificate 118 (marks base127 16128 313 122 118) (by decide +kernel)

private theorem order119 : 119 ≤ capacity ((119-3)^2) :=
  capacity_of_certificate 119 (marks base127 16128 2081 74 119) (by decide +kernel)

private theorem order120 : 120 ≤ capacity ((120-3)^2) :=
  capacity_of_certificate 120 (marks base127 16128 19 60 120) (by decide +kernel)

private theorem order121 : 121 ≤ capacity ((121-3)^2) :=
  capacity_of_certificate 121 (marks base127 16128 13 67 121) (by decide +kernel)

private theorem order122 : 122 ≤ capacity ((122-3)^2) :=
  capacity_of_certificate 122 (marks base127 16128 13 67 122) (by decide +kernel)

private theorem order123 : 123 ≤ capacity ((123-3)^2) :=
  capacity_of_certificate 123 (marks base127 16128 13 65 123) (by decide +kernel)

theorem range112 (m : ℕ) (hl : 112 ≤ m) (hh : m ≤ 123) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e112 : m = 112
  · subst m; exact order112
  by_cases e113 : m = 113
  · subst m; exact order113
  by_cases e114 : m = 114
  · subst m; exact order114
  by_cases e115 : m = 115
  · subst m; exact order115
  by_cases e116 : m = 116
  · subst m; exact order116
  by_cases e117 : m = 117
  · subst m; exact order117
  by_cases e118 : m = 118
  · subst m; exact order118
  by_cases e119 : m = 119
  · subst m; exact order119
  by_cases e120 : m = 120
  · subst m; exact order120
  by_cases e121 : m = 121
  · subst m; exact order121
  by_cases e122 : m = 122
  · subst m; exact order122
  have e : m = 123 := by omega
  subst m
  exact order123

end W866.GainThree
