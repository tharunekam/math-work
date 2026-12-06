import GainBases181
import GainBases229

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order220 : 220 ≤ capacity ((220-3)^2) :=
  capacity_of_certificate 220 (marks base227 51528 1 110 220) (by decide +kernel)

private theorem order221 : 221 ≤ capacity ((221-3)^2) :=
  capacity_of_certificate 221 (marks base229 52440 1 5 221) (by decide +kernel)

private theorem order222 : 222 ≤ capacity ((222-3)^2) :=
  capacity_of_certificate 222 (marks base223 49728 1 1 222) (by decide +kernel)

private theorem order223 : 223 ≤ capacity ((223-3)^2) :=
  capacity_of_certificate 223 (marks base223 49728 1 0 223) (by decide +kernel)

private theorem order224 : 224 ≤ capacity ((224-3)^2) :=
  capacity_of_certificate 224 (marks base227 51528 1 106 224) (by decide +kernel)

private theorem order225 : 225 ≤ capacity ((225-3)^2) :=
  capacity_of_certificate 225 (marks base229 52440 1 1 225) (by decide +kernel)

private theorem order226 : 226 ≤ capacity ((226-3)^2) :=
  capacity_of_certificate 226 (marks base227 51528 1 104 226) (by decide +kernel)

private theorem order227 : 227 ≤ capacity ((227-3)^2) :=
  capacity_of_certificate 227 (marks base227 51528 1 103 227) (by decide +kernel)

private theorem order228 : 228 ≤ capacity ((228-3)^2) :=
  capacity_of_certificate 228 (marks base229 52440 1 0 228) (by decide +kernel)

private theorem order229 : 229 ≤ capacity ((229-3)^2) :=
  capacity_of_certificate 229 (marks base229 52440 1 0 229) (by decide +kernel)

private theorem order230 : 230 ≤ capacity ((230-3)^2) :=
  capacity_of_certificate 230 (marks base233 54288 37 51 230) (by decide +kernel)

private theorem order231 : 231 ≤ capacity ((231-3)^2) :=
  capacity_of_certificate 231 (marks base233 54288 41 107 231) (by decide +kernel)

theorem range220 (m : ℕ) (hl : 220 ≤ m) (hh : m ≤ 231) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e220 : m = 220
  · subst m; exact order220
  by_cases e221 : m = 221
  · subst m; exact order221
  by_cases e222 : m = 222
  · subst m; exact order222
  by_cases e223 : m = 223
  · subst m; exact order223
  by_cases e224 : m = 224
  · subst m; exact order224
  by_cases e225 : m = 225
  · subst m; exact order225
  by_cases e226 : m = 226
  · subst m; exact order226
  by_cases e227 : m = 227
  · subst m; exact order227
  by_cases e228 : m = 228
  · subst m; exact order228
  by_cases e229 : m = 229
  · subst m; exact order229
  by_cases e230 : m = 230
  · subst m; exact order230
  have e : m = 231 := by omega
  subst m
  exact order231

end W866.GainThree
