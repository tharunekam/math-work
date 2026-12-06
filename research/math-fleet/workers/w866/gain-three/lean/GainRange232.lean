import GainBases229

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order232 : 232 ≤ capacity ((232-3)^2) :=
  capacity_of_certificate 232 (marks base233 54288 17 17 232) (by decide +kernel)

private theorem order233 : 233 ≤ capacity ((233-3)^2) :=
  capacity_of_certificate 233 (marks base233 54288 11 76 233) (by decide +kernel)

private theorem order234 : 234 ≤ capacity ((234-3)^2) :=
  capacity_of_certificate 234 (marks base241 58080 47 192 234) (by decide +kernel)

private theorem order235 : 235 ≤ capacity ((235-3)^2) :=
  capacity_of_certificate 235 (marks base239 57120 43 0 235) (by decide +kernel)

private theorem order236 : 236 ≤ capacity ((236-3)^2) :=
  capacity_of_certificate 236 (marks base239 57120 23 41 236) (by decide +kernel)

private theorem order237 : 237 ≤ capacity ((237-3)^2) :=
  capacity_of_certificate 237 (marks base239 57120 11 47 237) (by decide +kernel)

private theorem order238 : 238 ≤ capacity ((238-3)^2) :=
  capacity_of_certificate 238 (marks base239 57120 1 115 238) (by decide +kernel)

private theorem order239 : 239 ≤ capacity ((239-3)^2) :=
  capacity_of_certificate 239 (marks base239 57120 1 114 239) (by decide +kernel)

private theorem order240 : 240 ≤ capacity ((240-3)^2) :=
  capacity_of_certificate 240 (marks base241 58080 13 45 240) (by decide +kernel)

private theorem order241 : 241 ≤ capacity ((241-3)^2) :=
  capacity_of_certificate 241 (marks base241 58080 7 77 241) (by decide +kernel)

private theorem order242 : 242 ≤ capacity ((242-3)^2) :=
  capacity_of_certificate 242 (marks base251 63000 149 68 242) (by decide +kernel)

private theorem order243 : 243 ≤ capacity ((243-3)^2) :=
  capacity_of_certificate 243 (marks base251 63000 53 59 243) (by decide +kernel)

theorem range232 (m : ℕ) (hl : 232 ≤ m) (hh : m ≤ 243) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e232 : m = 232
  · subst m; exact order232
  by_cases e233 : m = 233
  · subst m; exact order233
  by_cases e234 : m = 234
  · subst m; exact order234
  by_cases e235 : m = 235
  · subst m; exact order235
  by_cases e236 : m = 236
  · subst m; exact order236
  by_cases e237 : m = 237
  · subst m; exact order237
  by_cases e238 : m = 238
  · subst m; exact order238
  by_cases e239 : m = 239
  · subst m; exact order239
  by_cases e240 : m = 240
  · subst m; exact order240
  by_cases e241 : m = 241
  · subst m; exact order241
  by_cases e242 : m = 242
  · subst m; exact order242
  have e : m = 243 := by omega
  subst m
  exact order243

end W866.GainThree
