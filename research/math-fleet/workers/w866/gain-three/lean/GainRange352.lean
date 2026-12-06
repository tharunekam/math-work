import GainBases317

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order352 : 352 ≤ capacity ((352-3)^2) :=
  capacity_of_certificate 352 (marks base353 124608 1 92 352) (by decide +kernel)

private theorem order353 : 353 ≤ capacity ((353-3)^2) :=
  capacity_of_certificate 353 (marks base353 124608 1 91 353) (by decide +kernel)

private theorem order354 : 354 ≤ capacity ((354-3)^2) :=
  capacity_of_certificate 354 (marks base359 128880 11 290 354) (by decide +kernel)

private theorem order355 : 355 ≤ capacity ((355-3)^2) :=
  capacity_of_certificate 355 (marks base359 128880 11 290 355) (by decide +kernel)

private theorem order356 : 356 ≤ capacity ((356-3)^2) :=
  capacity_of_certificate 356 (marks base359 128880 7 9 356) (by decide +kernel)

private theorem order357 : 357 ≤ capacity ((357-3)^2) :=
  capacity_of_certificate 357 (marks base359 128880 1 211 357) (by decide +kernel)

private theorem order358 : 358 ≤ capacity ((358-3)^2) :=
  capacity_of_certificate 358 (marks base359 128880 1 211 358) (by decide +kernel)

private theorem order359 : 359 ≤ capacity ((359-3)^2) :=
  capacity_of_certificate 359 (marks base359 128880 1 211 359) (by decide +kernel)

private theorem order360 : 360 ≤ capacity ((360-3)^2) :=
  capacity_of_certificate 360 (marks base367 134688 131 0 360) (by decide +kernel)

private theorem order361 : 361 ≤ capacity ((361-3)^2) :=
  capacity_of_certificate 361 (marks base367 134688 91 105 361) (by decide +kernel)

private theorem order362 : 362 ≤ capacity ((362-3)^2) :=
  capacity_of_certificate 362 (marks base367 134688 13 192 362) (by decide +kernel)

private theorem order363 : 363 ≤ capacity ((363-3)^2) :=
  capacity_of_certificate 363 (marks base367 134688 13 191 363) (by decide +kernel)

theorem range352 (m : ℕ) (hl : 352 ≤ m) (hh : m ≤ 363) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e352 : m = 352
  · subst m; exact order352
  by_cases e353 : m = 353
  · subst m; exact order353
  by_cases e354 : m = 354
  · subst m; exact order354
  by_cases e355 : m = 355
  · subst m; exact order355
  by_cases e356 : m = 356
  · subst m; exact order356
  by_cases e357 : m = 357
  · subst m; exact order357
  by_cases e358 : m = 358
  · subst m; exact order358
  by_cases e359 : m = 359
  · subst m; exact order359
  by_cases e360 : m = 360
  · subst m; exact order360
  by_cases e361 : m = 361
  · subst m; exact order361
  by_cases e362 : m = 362
  · subst m; exact order362
  have e : m = 363 := by omega
  subst m
  exact order363

end W866.GainThree
