import GainBases317

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order316 : 316 ≤ capacity ((316-3)^2) :=
  capacity_of_certificate 316 (marks base317 100488 5 54 316) (by decide +kernel)

private theorem order317 : 317 ≤ capacity ((317-3)^2) :=
  capacity_of_certificate 317 (marks base317 100488 1 180 317) (by decide +kernel)

private theorem order318 : 318 ≤ capacity ((318-3)^2) :=
  capacity_of_certificate 318 (marks base331 109560 1237 135 318) (by decide +kernel)

private theorem order319 : 319 ≤ capacity ((319-3)^2) :=
  capacity_of_certificate 319 (marks base331 109560 677 173 319) (by decide +kernel)

private theorem order320 : 320 ≤ capacity ((320-3)^2) :=
  capacity_of_certificate 320 (marks base331 109560 871 274 320) (by decide +kernel)

private theorem order321 : 321 ≤ capacity ((321-3)^2) :=
  capacity_of_certificate 321 (marks base337 113568 527 335 321) (by decide +kernel)

private theorem order322 : 322 ≤ capacity ((322-3)^2) :=
  capacity_of_certificate 322 (marks base331 109560 281 208 322) (by decide +kernel)

private theorem order323 : 323 ≤ capacity ((323-3)^2) :=
  capacity_of_certificate 323 (marks base331 109560 89 201 323) (by decide +kernel)

private theorem order324 : 324 ≤ capacity ((324-3)^2) :=
  capacity_of_certificate 324 (marks base331 109560 7 8 324) (by decide +kernel)

private theorem order325 : 325 ≤ capacity ((325-3)^2) :=
  capacity_of_certificate 325 (marks base331 109560 17 93 325) (by decide +kernel)

private theorem order326 : 326 ≤ capacity ((326-3)^2) :=
  capacity_of_certificate 326 (marks base331 109560 17 92 326) (by decide +kernel)

private theorem order327 : 327 ≤ capacity ((327-3)^2) :=
  capacity_of_certificate 327 (marks base331 109560 7 5 327) (by decide +kernel)

theorem range316 (m : ℕ) (hl : 316 ≤ m) (hh : m ≤ 327) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e316 : m = 316
  · subst m; exact order316
  by_cases e317 : m = 317
  · subst m; exact order317
  by_cases e318 : m = 318
  · subst m; exact order318
  by_cases e319 : m = 319
  · subst m; exact order319
  by_cases e320 : m = 320
  · subst m; exact order320
  by_cases e321 : m = 321
  · subst m; exact order321
  by_cases e322 : m = 322
  · subst m; exact order322
  by_cases e323 : m = 323
  · subst m; exact order323
  by_cases e324 : m = 324
  · subst m; exact order324
  by_cases e325 : m = 325
  · subst m; exact order325
  by_cases e326 : m = 326
  · subst m; exact order326
  have e : m = 327 := by omega
  subst m
  exact order327

end W866.GainThree
