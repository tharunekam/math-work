import EnvelopeBases40

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order340 : 340 ≤ capacity ((340 - gainAt 340) ^ 2) :=
  order_of_certificate (m := 340) (gain := gainAt 340) (xs := marks baseBose347 120408 791 81 340) (by decide +kernel)

private theorem order341 : 341 ≤ capacity ((341 - gainAt 341) ^ 2) :=
  order_of_certificate (m := 341) (gain := gainAt 341) (xs := marks baseBose347 120408 791 80 341) (by decide +kernel)

private theorem order342 : 342 ≤ capacity ((342 - gainAt 342) ^ 2) :=
  order_of_certificate (m := 342) (gain := gainAt 342) (xs := marks baseBose347 120408 791 79 342) (by decide +kernel)

private theorem order343 : 343 ≤ capacity ((343 - gainAt 343) ^ 2) :=
  order_of_certificate (m := 343) (gain := gainAt 343) (xs := marks baseBose347 120408 791 78 343) (by decide +kernel)

private theorem order344 : 344 ≤ capacity ((344 - gainAt 344) ^ 2) :=
  order_of_certificate (m := 344) (gain := gainAt 344) (xs := marks baseBose347 120408 185 137 344) (by decide +kernel)

private theorem order345 : 345 ≤ capacity ((345 - gainAt 345) ^ 2) :=
  order_of_certificate (m := 345) (gain := gainAt 345) (xs := marks baseBose353 124608 103 226 345) (by decide +kernel)

private theorem order346 : 346 ≤ capacity ((346 - gainAt 346) ^ 2) :=
  order_of_certificate (m := 346) (gain := gainAt 346) (xs := marks baseBose353 124608 103 225 346) (by decide +kernel)

private theorem order347 : 347 ≤ capacity ((347 - gainAt 347) ^ 2) :=
  order_of_certificate (m := 347) (gain := gainAt 347) (xs := marks baseBose353 124608 73 339 347) (by decide +kernel)

private theorem order348 : 348 ≤ capacity ((348 - gainAt 348) ^ 2) :=
  order_of_certificate (m := 348) (gain := gainAt 348) (xs := marks baseBose353 124608 73 337 348) (by decide +kernel)

private theorem order349 : 349 ≤ capacity ((349 - gainAt 349) ^ 2) :=
  order_of_certificate (m := 349) (gain := gainAt 349) (xs := marks baseBose353 124608 73 337 349) (by decide +kernel)

private theorem order350 : 350 ≤ capacity ((350 - gainAt 350) ^ 2) :=
  order_of_certificate (m := 350) (gain := gainAt 350) (xs := marks baseBose353 124608 41 43 350) (by decide +kernel)

private theorem order351 : 351 ≤ capacity ((351 - gainAt 351) ^ 2) :=
  order_of_certificate (m := 351) (gain := gainAt 351) (xs := marks baseBose353 124608 103 220 351) (by decide +kernel)

theorem range340 (m : ℕ) (hl : 340 ≤ m) (hh : m ≤ 351) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq340 : m = 340
  · subst m; exact order340
  by_cases eq341 : m = 341
  · subst m; exact order341
  by_cases eq342 : m = 342
  · subst m; exact order342
  by_cases eq343 : m = 343
  · subst m; exact order343
  by_cases eq344 : m = 344
  · subst m; exact order344
  by_cases eq345 : m = 345
  · subst m; exact order345
  by_cases eq346 : m = 346
  · subst m; exact order346
  by_cases eq347 : m = 347
  · subst m; exact order347
  by_cases eq348 : m = 348
  · subst m; exact order348
  by_cases eq349 : m = 349
  · subst m; exact order349
  by_cases eq350 : m = 350
  · subst m; exact order350
  have eq : m = 351 := by omega
  subst m
  exact order351

end W866.RulerEnvelope
