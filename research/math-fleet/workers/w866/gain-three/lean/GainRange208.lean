import GainBases181
import GainBases229

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order208 : 208 ≤ capacity ((208-3)^2) :=
  capacity_of_certificate 208 (marks base211 44520 19 2 208) (by decide +kernel)

private theorem order209 : 209 ≤ capacity ((209-3)^2) :=
  capacity_of_certificate 209 (marks base211 44520 19 122 209) (by decide +kernel)

private theorem order210 : 210 ≤ capacity ((210-3)^2) :=
  capacity_of_certificate 210 (marks base211 44520 19 122 210) (by decide +kernel)

private theorem order211 : 211 ≤ capacity ((211-3)^2) :=
  capacity_of_certificate 211 (marks base211 44520 19 2 211) (by decide +kernel)

private theorem order212 : 212 ≤ capacity ((212-3)^2) :=
  capacity_of_certificate 212 (marks base223 49728 1151 151 212) (by decide +kernel)

private theorem order213 : 213 ≤ capacity ((213-3)^2) :=
  capacity_of_certificate 213 (marks base223 49728 479 174 213) (by decide +kernel)

private theorem order214 : 214 ≤ capacity ((214-3)^2) :=
  capacity_of_certificate 214 (marks base223 49728 475 145 214) (by decide +kernel)

private theorem order215 : 215 ≤ capacity ((215-3)^2) :=
  capacity_of_certificate 215 (marks base223 49728 127 4 215) (by decide +kernel)

private theorem order216 : 216 ≤ capacity ((216-3)^2) :=
  capacity_of_certificate 216 (marks base227 51528 55 138 216) (by decide +kernel)

private theorem order217 : 217 ≤ capacity ((217-3)^2) :=
  capacity_of_certificate 217 (marks base223 49728 23 177 217) (by decide +kernel)

private theorem order218 : 218 ≤ capacity ((218-3)^2) :=
  capacity_of_certificate 218 (marks base223 49728 23 176 218) (by decide +kernel)

private theorem order219 : 219 ≤ capacity ((219-3)^2) :=
  capacity_of_certificate 219 (marks base229 52440 1 5 219) (by decide +kernel)

theorem range208 (m : ℕ) (hl : 208 ≤ m) (hh : m ≤ 219) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e208 : m = 208
  · subst m; exact order208
  by_cases e209 : m = 209
  · subst m; exact order209
  by_cases e210 : m = 210
  · subst m; exact order210
  by_cases e211 : m = 211
  · subst m; exact order211
  by_cases e212 : m = 212
  · subst m; exact order212
  by_cases e213 : m = 213
  · subst m; exact order213
  by_cases e214 : m = 214
  · subst m; exact order214
  by_cases e215 : m = 215
  · subst m; exact order215
  by_cases e216 : m = 216
  · subst m; exact order216
  by_cases e217 : m = 217
  · subst m; exact order217
  by_cases e218 : m = 218
  · subst m; exact order218
  have e : m = 219 := by omega
  subst m
  exact order219

end W866.GainThree
