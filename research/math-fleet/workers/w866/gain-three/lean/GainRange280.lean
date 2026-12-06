import GainBases271

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order280 : 280 ≤ capacity ((280-3)^2) :=
  capacity_of_certificate 280 (marks base281 78960 1 197 280) (by decide +kernel)

private theorem order281 : 281 ≤ capacity ((281-3)^2) :=
  capacity_of_certificate 281 (marks base281 78960 1 256 281) (by decide +kernel)

private theorem order282 : 282 ≤ capacity ((282-3)^2) :=
  capacity_of_certificate 282 (marks base283 80088 5 68 282) (by decide +kernel)

private theorem order283 : 283 ≤ capacity ((283-3)^2) :=
  capacity_of_certificate 283 (marks base283 80088 5 68 283) (by decide +kernel)

private theorem order284 : 284 ≤ capacity ((284-3)^2) :=
  capacity_of_certificate 284 (marks base293 85848 65 0 284) (by decide +kernel)

private theorem order285 : 285 ≤ capacity ((285-3)^2) :=
  capacity_of_certificate 285 (marks base293 85848 13 252 285) (by decide +kernel)

private theorem order286 : 286 ≤ capacity ((286-3)^2) :=
  capacity_of_certificate 286 (marks base293 85848 13 251 286) (by decide +kernel)

private theorem order287 : 287 ≤ capacity ((287-3)^2) :=
  capacity_of_certificate 287 (marks base293 85848 1 167 287) (by decide +kernel)

private theorem order288 : 288 ≤ capacity ((288-3)^2) :=
  capacity_of_certificate 288 (marks base293 85848 25 175 288) (by decide +kernel)

private theorem order289 : 289 ≤ capacity ((289-3)^2) :=
  capacity_of_certificate 289 (marks base293 85848 13 250 289) (by decide +kernel)

private theorem order290 : 290 ≤ capacity ((290-3)^2) :=
  capacity_of_certificate 290 (marks base293 85848 1 283 290) (by decide +kernel)

private theorem order291 : 291 ≤ capacity ((291-3)^2) :=
  capacity_of_certificate 291 (marks base293 85848 1 282 291) (by decide +kernel)

theorem range280 (m : ℕ) (hl : 280 ≤ m) (hh : m ≤ 291) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e280 : m = 280
  · subst m; exact order280
  by_cases e281 : m = 281
  · subst m; exact order281
  by_cases e282 : m = 282
  · subst m; exact order282
  by_cases e283 : m = 283
  · subst m; exact order283
  by_cases e284 : m = 284
  · subst m; exact order284
  by_cases e285 : m = 285
  · subst m; exact order285
  by_cases e286 : m = 286
  · subst m; exact order286
  by_cases e287 : m = 287
  · subst m; exact order287
  by_cases e288 : m = 288
  · subst m; exact order288
  by_cases e289 : m = 289
  · subst m; exact order289
  by_cases e290 : m = 290
  · subst m; exact order290
  have e : m = 291 := by omega
  subst m
  exact order291

end W866.GainThree
