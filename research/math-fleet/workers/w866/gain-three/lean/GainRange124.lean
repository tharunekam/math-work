import GainBases103
import GainBases139

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order124 : 124 ≤ capacity ((124-3)^2) :=
  capacity_of_certificate 124 (marks base127 16128 13 65 124) (by decide +kernel)

private theorem order125 : 125 ≤ capacity ((125-3)^2) :=
  capacity_of_certificate 125 (marks base127 16128 13 63 125) (by decide +kernel)

private theorem order126 : 126 ≤ capacity ((126-3)^2) :=
  capacity_of_certificate 126 (marks base127 16128 13 63 126) (by decide +kernel)

private theorem order127 : 127 ≤ capacity ((127-3)^2) :=
  capacity_of_certificate 127 (marks base127 16128 19 55 127) (by decide +kernel)

private theorem order128 : 128 ≤ capacity ((128-3)^2) :=
  capacity_of_certificate 128 (marks base131 17160 23 114 128) (by decide +kernel)

private theorem order129 : 129 ≤ capacity ((129-3)^2) :=
  capacity_of_certificate 129 (marks base131 17160 23 113 129) (by decide +kernel)

private theorem order130 : 130 ≤ capacity ((130-3)^2) :=
  capacity_of_certificate 130 (marks base131 17160 23 112 130) (by decide +kernel)

private theorem order131 : 131 ≤ capacity ((131-3)^2) :=
  capacity_of_certificate 131 (marks base131 17160 23 112 131) (by decide +kernel)

private theorem order132 : 132 ≤ capacity ((132-3)^2) :=
  capacity_of_certificate 132 (marks base137 18768 41 76 132) (by decide +kernel)

private theorem order133 : 133 ≤ capacity ((133-3)^2) :=
  capacity_of_certificate 133 (marks base137 18768 41 75 133) (by decide +kernel)

private theorem order134 : 134 ≤ capacity ((134-3)^2) :=
  capacity_of_certificate 134 (marks base137 18768 13 44 134) (by decide +kernel)

private theorem order135 : 135 ≤ capacity ((135-3)^2) :=
  capacity_of_certificate 135 (marks base139 19320 11 49 135) (by decide +kernel)

theorem range124 (m : ℕ) (hl : 124 ≤ m) (hh : m ≤ 135) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e124 : m = 124
  · subst m; exact order124
  by_cases e125 : m = 125
  · subst m; exact order125
  by_cases e126 : m = 126
  · subst m; exact order126
  by_cases e127 : m = 127
  · subst m; exact order127
  by_cases e128 : m = 128
  · subst m; exact order128
  by_cases e129 : m = 129
  · subst m; exact order129
  by_cases e130 : m = 130
  · subst m; exact order130
  by_cases e131 : m = 131
  · subst m; exact order131
  by_cases e132 : m = 132
  · subst m; exact order132
  by_cases e133 : m = 133
  · subst m; exact order133
  by_cases e134 : m = 134
  · subst m; exact order134
  have e : m = 135 := by omega
  subst m
  exact order135

end W866.GainThree
