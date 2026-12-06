import GainBases229

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order244 : 244 ≤ capacity ((244-3)^2) :=
  capacity_of_certificate 244 (marks base251 63000 53 58 244) (by decide +kernel)

private theorem order245 : 245 ≤ capacity ((245-3)^2) :=
  capacity_of_certificate 245 (marks base251 63000 23 35 245) (by decide +kernel)

private theorem order246 : 246 ≤ capacity ((246-3)^2) :=
  capacity_of_certificate 246 (marks base251 63000 23 34 246) (by decide +kernel)

private theorem order247 : 247 ≤ capacity ((247-3)^2) :=
  capacity_of_certificate 247 (marks base251 63000 1 4 247) (by decide +kernel)

private theorem order248 : 248 ≤ capacity ((248-3)^2) :=
  capacity_of_certificate 248 (marks base251 63000 23 33 248) (by decide +kernel)

private theorem order249 : 249 ≤ capacity ((249-3)^2) :=
  capacity_of_certificate 249 (marks base251 63000 1 2 249) (by decide +kernel)

private theorem order250 : 250 ≤ capacity ((250-3)^2) :=
  capacity_of_certificate 250 (marks base251 63000 13 30 250) (by decide +kernel)

private theorem order251 : 251 ≤ capacity ((251-3)^2) :=
  capacity_of_certificate 251 (marks base251 63000 1 0 251) (by decide +kernel)

private theorem order252 : 252 ≤ capacity ((252-3)^2) :=
  capacity_of_certificate 252 (marks base257 66048 41 66 252) (by decide +kernel)

private theorem order253 : 253 ≤ capacity ((253-3)^2) :=
  capacity_of_certificate 253 (marks base263 69168 43 113 253) (by decide +kernel)

private theorem order254 : 254 ≤ capacity ((254-3)^2) :=
  capacity_of_certificate 254 (marks base257 66048 1 116 254) (by decide +kernel)

private theorem order255 : 255 ≤ capacity ((255-3)^2) :=
  capacity_of_certificate 255 (marks base257 66048 11 231 255) (by decide +kernel)

theorem range244 (m : ℕ) (hl : 244 ≤ m) (hh : m ≤ 255) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e244 : m = 244
  · subst m; exact order244
  by_cases e245 : m = 245
  · subst m; exact order245
  by_cases e246 : m = 246
  · subst m; exact order246
  by_cases e247 : m = 247
  · subst m; exact order247
  by_cases e248 : m = 248
  · subst m; exact order248
  by_cases e249 : m = 249
  · subst m; exact order249
  by_cases e250 : m = 250
  · subst m; exact order250
  by_cases e251 : m = 251
  · subst m; exact order251
  by_cases e252 : m = 252
  · subst m; exact order252
  by_cases e253 : m = 253
  · subst m; exact order253
  by_cases e254 : m = 254
  · subst m; exact order254
  have e : m = 255 := by omega
  subst m
  exact order255

end W866.GainThree
