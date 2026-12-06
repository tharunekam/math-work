import GainBases181

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order184 : 184 ≤ capacity ((184-3)^2) :=
  capacity_of_certificate 184 (marks base193 37248 19 43 184) (by decide +kernel)

private theorem order185 : 185 ≤ capacity ((185-3)^2) :=
  capacity_of_certificate 185 (marks base191 36480 23 134 185) (by decide +kernel)

private theorem order186 : 186 ≤ capacity ((186-3)^2) :=
  capacity_of_certificate 186 (marks base191 36480 23 133 186) (by decide +kernel)

private theorem order187 : 187 ≤ capacity ((187-3)^2) :=
  capacity_of_certificate 187 (marks base191 36480 23 132 187) (by decide +kernel)

private theorem order188 : 188 ≤ capacity ((188-3)^2) :=
  capacity_of_certificate 188 (marks base191 36480 1 122 188) (by decide +kernel)

private theorem order189 : 189 ≤ capacity ((189-3)^2) :=
  capacity_of_certificate 189 (marks base191 36480 1 122 189) (by decide +kernel)

private theorem order190 : 190 ≤ capacity ((190-3)^2) :=
  capacity_of_certificate 190 (marks base191 36480 1 123 190) (by decide +kernel)

private theorem order191 : 191 ≤ capacity ((191-3)^2) :=
  capacity_of_certificate 191 (marks base191 36480 1 122 191) (by decide +kernel)

private theorem order192 : 192 ≤ capacity ((192-3)^2) :=
  capacity_of_certificate 192 (marks base193 37248 5 0 192) (by decide +kernel)

private theorem order193 : 193 ≤ capacity ((193-3)^2) :=
  capacity_of_certificate 193 (marks base193 37248 1 191 193) (by decide +kernel)

private theorem order194 : 194 ≤ capacity ((194-3)^2) :=
  capacity_of_certificate 194 (marks base197 38808 5 116 194) (by decide +kernel)

private theorem order195 : 195 ≤ capacity ((195-3)^2) :=
  capacity_of_certificate 195 (marks base197 38808 5 116 195) (by decide +kernel)

theorem range184 (m : ℕ) (hl : 184 ≤ m) (hh : m ≤ 195) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e184 : m = 184
  · subst m; exact order184
  by_cases e185 : m = 185
  · subst m; exact order185
  by_cases e186 : m = 186
  · subst m; exact order186
  by_cases e187 : m = 187
  · subst m; exact order187
  by_cases e188 : m = 188
  · subst m; exact order188
  by_cases e189 : m = 189
  · subst m; exact order189
  by_cases e190 : m = 190
  · subst m; exact order190
  by_cases e191 : m = 191
  · subst m; exact order191
  by_cases e192 : m = 192
  · subst m; exact order192
  by_cases e193 : m = 193
  · subst m; exact order193
  by_cases e194 : m = 194
  · subst m; exact order194
  have e : m = 195 := by omega
  subst m
  exact order195

end W866.GainThree
