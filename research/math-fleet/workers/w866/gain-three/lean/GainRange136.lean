import GainBases103
import GainBases139

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order136 : 136 ≤ capacity ((136-3)^2) :=
  capacity_of_certificate 136 (marks base137 18768 1 1 136) (by decide +kernel)

private theorem order137 : 137 ≤ capacity ((137-3)^2) :=
  capacity_of_certificate 137 (marks base139 19320 19 55 137) (by decide +kernel)

private theorem order138 : 138 ≤ capacity ((138-3)^2) :=
  capacity_of_certificate 138 (marks base139 19320 59 73 138) (by decide +kernel)

private theorem order139 : 139 ≤ capacity ((139-3)^2) :=
  capacity_of_certificate 139 (marks base139 19320 17 106 139) (by decide +kernel)

private theorem order140 : 140 ≤ capacity ((140-3)^2) :=
  capacity_of_certificate 140 (marks base149 22200 329 54 140) (by decide +kernel)

private theorem order141 : 141 ≤ capacity ((141-3)^2) :=
  capacity_of_certificate 141 (marks base149 22200 17 148 141) (by decide +kernel)

private theorem order142 : 142 ≤ capacity ((142-3)^2) :=
  capacity_of_certificate 142 (marks base149 22200 17 147 142) (by decide +kernel)

private theorem order143 : 143 ≤ capacity ((143-3)^2) :=
  capacity_of_certificate 143 (marks base149 22200 77 0 143) (by decide +kernel)

private theorem order144 : 144 ≤ capacity ((144-3)^2) :=
  capacity_of_certificate 144 (marks base149 22200 17 145 144) (by decide +kernel)

private theorem order145 : 145 ≤ capacity ((145-3)^2) :=
  capacity_of_certificate 145 (marks base149 22200 7 99 145) (by decide +kernel)

private theorem order146 : 146 ≤ capacity ((146-3)^2) :=
  capacity_of_certificate 146 (marks base151 22800 11 43 146) (by decide +kernel)

private theorem order147 : 147 ≤ capacity ((147-3)^2) :=
  capacity_of_certificate 147 (marks base149 22200 7 97 147) (by decide +kernel)

theorem range136 (m : ℕ) (hl : 136 ≤ m) (hh : m ≤ 147) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e136 : m = 136
  · subst m; exact order136
  by_cases e137 : m = 137
  · subst m; exact order137
  by_cases e138 : m = 138
  · subst m; exact order138
  by_cases e139 : m = 139
  · subst m; exact order139
  by_cases e140 : m = 140
  · subst m; exact order140
  by_cases e141 : m = 141
  · subst m; exact order141
  by_cases e142 : m = 142
  · subst m; exact order142
  by_cases e143 : m = 143
  · subst m; exact order143
  by_cases e144 : m = 144
  · subst m; exact order144
  by_cases e145 : m = 145
  · subst m; exact order145
  by_cases e146 : m = 146
  · subst m; exact order146
  have e : m = 147 := by omega
  subst m
  exact order147

end W866.GainThree
