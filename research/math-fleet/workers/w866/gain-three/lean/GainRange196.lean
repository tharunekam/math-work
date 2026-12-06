import GainBases181

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order196 : 196 ≤ capacity ((196-3)^2) :=
  capacity_of_certificate 196 (marks base197 38808 5 116 196) (by decide +kernel)

private theorem order197 : 197 ≤ capacity ((197-3)^2) :=
  capacity_of_certificate 197 (marks base197 38808 1 182 197) (by decide +kernel)

private theorem order198 : 198 ≤ capacity ((198-3)^2) :=
  capacity_of_certificate 198 (marks base199 39600 1 0 198) (by decide +kernel)

private theorem order199 : 199 ≤ capacity ((199-3)^2) :=
  capacity_of_certificate 199 (marks base199 39600 13 123 199) (by decide +kernel)

private theorem order200 : 200 ≤ capacity ((200-3)^2) :=
  capacity_of_certificate 200 (marks base211 44520 403 84 200) (by decide +kernel)

private theorem order201 : 201 ≤ capacity ((201-3)^2) :=
  capacity_of_certificate 201 (marks base211 44520 403 84 201) (by decide +kernel)

private theorem order202 : 202 ≤ capacity ((202-3)^2) :=
  capacity_of_certificate 202 (marks base211 44520 509 149 202) (by decide +kernel)

private theorem order203 : 203 ≤ capacity ((203-3)^2) :=
  capacity_of_certificate 203 (marks base211 44520 71 33 203) (by decide +kernel)

private theorem order204 : 204 ≤ capacity ((204-3)^2) :=
  capacity_of_certificate 204 (marks base211 44520 11 15 204) (by decide +kernel)

private theorem order205 : 205 ≤ capacity ((205-3)^2) :=
  capacity_of_certificate 205 (marks base211 44520 11 15 205) (by decide +kernel)

private theorem order206 : 206 ≤ capacity ((206-3)^2) :=
  capacity_of_certificate 206 (marks base211 44520 11 13 206) (by decide +kernel)

private theorem order207 : 207 ≤ capacity ((207-3)^2) :=
  capacity_of_certificate 207 (marks base211 44520 11 13 207) (by decide +kernel)

theorem range196 (m : ℕ) (hl : 196 ≤ m) (hh : m ≤ 207) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e196 : m = 196
  · subst m; exact order196
  by_cases e197 : m = 197
  · subst m; exact order197
  by_cases e198 : m = 198
  · subst m; exact order198
  by_cases e199 : m = 199
  · subst m; exact order199
  by_cases e200 : m = 200
  · subst m; exact order200
  by_cases e201 : m = 201
  · subst m; exact order201
  by_cases e202 : m = 202
  · subst m; exact order202
  by_cases e203 : m = 203
  · subst m; exact order203
  by_cases e204 : m = 204
  · subst m; exact order204
  by_cases e205 : m = 205
  · subst m; exact order205
  by_cases e206 : m = 206
  · subst m; exact order206
  have e : m = 207 := by omega
  subst m
  exact order207

end W866.GainThree
