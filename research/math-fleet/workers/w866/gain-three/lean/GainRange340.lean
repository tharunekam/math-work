import GainBases317

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order340 : 340 ≤ capacity ((340-3)^2) :=
  capacity_of_certificate 340 (marks base347 120408 7 55 340) (by decide +kernel)

private theorem order341 : 341 ≤ capacity ((341-3)^2) :=
  capacity_of_certificate 341 (marks base347 120408 7 54 341) (by decide +kernel)

private theorem order342 : 342 ≤ capacity ((342-3)^2) :=
  capacity_of_certificate 342 (marks base347 120408 7 53 342) (by decide +kernel)

private theorem order343 : 343 ≤ capacity ((343-3)^2) :=
  capacity_of_certificate 343 (marks base349 121800 1 174 343) (by decide +kernel)

private theorem order344 : 344 ≤ capacity ((344-3)^2) :=
  capacity_of_certificate 344 (marks base349 121800 1 174 344) (by decide +kernel)

private theorem order345 : 345 ≤ capacity ((345-3)^2) :=
  capacity_of_certificate 345 (marks base349 121800 1 174 345) (by decide +kernel)

private theorem order346 : 346 ≤ capacity ((346-3)^2) :=
  capacity_of_certificate 346 (marks base349 121800 1 173 346) (by decide +kernel)

private theorem order347 : 347 ≤ capacity ((347-3)^2) :=
  capacity_of_certificate 347 (marks base349 121800 1 174 347) (by decide +kernel)

private theorem order348 : 348 ≤ capacity ((348-3)^2) :=
  capacity_of_certificate 348 (marks base349 121800 1 174 348) (by decide +kernel)

private theorem order349 : 349 ≤ capacity ((349-3)^2) :=
  capacity_of_certificate 349 (marks base349 121800 1 173 349) (by decide +kernel)

private theorem order350 : 350 ≤ capacity ((350-3)^2) :=
  capacity_of_certificate 350 (marks base353 124608 5 262 350) (by decide +kernel)

private theorem order351 : 351 ≤ capacity ((351-3)^2) :=
  capacity_of_certificate 351 (marks base353 124608 5 262 351) (by decide +kernel)

theorem range340 (m : ℕ) (hl : 340 ≤ m) (hh : m ≤ 351) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e340 : m = 340
  · subst m; exact order340
  by_cases e341 : m = 341
  · subst m; exact order341
  by_cases e342 : m = 342
  · subst m; exact order342
  by_cases e343 : m = 343
  · subst m; exact order343
  by_cases e344 : m = 344
  · subst m; exact order344
  by_cases e345 : m = 345
  · subst m; exact order345
  by_cases e346 : m = 346
  · subst m; exact order346
  by_cases e347 : m = 347
  · subst m; exact order347
  by_cases e348 : m = 348
  · subst m; exact order348
  by_cases e349 : m = 349
  · subst m; exact order349
  by_cases e350 : m = 350
  · subst m; exact order350
  have e : m = 351 := by omega
  subst m
  exact order351

end W866.GainThree
