import GainBases271

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order292 : 292 ≤ capacity ((292-3)^2) :=
  capacity_of_certificate 292 (marks base293 85848 1 281 292) (by decide +kernel)

private theorem order293 : 293 ≤ capacity ((293-3)^2) :=
  capacity_of_certificate 293 (marks base293 85848 11 146 293) (by decide +kernel)

private theorem order294 : 294 ≤ capacity ((294-3)^2) :=
  capacity_of_certificate 294 (marks base307 94248 823 180 294) (by decide +kernel)

private theorem order295 : 295 ≤ capacity ((295-3)^2) :=
  capacity_of_certificate 295 (marks base307 94248 785 35 295) (by decide +kernel)

private theorem order296 : 296 ≤ capacity ((296-3)^2) :=
  capacity_of_certificate 296 (marks base307 94248 785 34 296) (by decide +kernel)

private theorem order297 : 297 ≤ capacity ((297-3)^2) :=
  capacity_of_certificate 297 (marks base311 96720 187 291 297) (by decide +kernel)

private theorem order298 : 298 ≤ capacity ((298-3)^2) :=
  capacity_of_certificate 298 (marks base307 94248 59 9 298) (by decide +kernel)

private theorem order299 : 299 ≤ capacity ((299-3)^2) :=
  capacity_of_certificate 299 (marks base311 96720 29 3 299) (by decide +kernel)

private theorem order300 : 300 ≤ capacity ((300-3)^2) :=
  capacity_of_certificate 300 (marks base307 94248 5 200 300) (by decide +kernel)

private theorem order301 : 301 ≤ capacity ((301-3)^2) :=
  capacity_of_certificate 301 (marks base307 94248 5 198 301) (by decide +kernel)

private theorem order302 : 302 ≤ capacity ((302-3)^2) :=
  capacity_of_certificate 302 (marks base307 94248 5 198 302) (by decide +kernel)

private theorem order303 : 303 ≤ capacity ((303-3)^2) :=
  capacity_of_certificate 303 (marks base307 94248 5 196 303) (by decide +kernel)

theorem range292 (m : ℕ) (hl : 292 ≤ m) (hh : m ≤ 303) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e292 : m = 292
  · subst m; exact order292
  by_cases e293 : m = 293
  · subst m; exact order293
  by_cases e294 : m = 294
  · subst m; exact order294
  by_cases e295 : m = 295
  · subst m; exact order295
  by_cases e296 : m = 296
  · subst m; exact order296
  by_cases e297 : m = 297
  · subst m; exact order297
  by_cases e298 : m = 298
  · subst m; exact order298
  by_cases e299 : m = 299
  · subst m; exact order299
  by_cases e300 : m = 300
  · subst m; exact order300
  by_cases e301 : m = 301
  · subst m; exact order301
  by_cases e302 : m = 302
  · subst m; exact order302
  have e : m = 303 := by omega
  subst m
  exact order303

end W866.GainThree
