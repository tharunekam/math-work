import GainBases317
import GainBases373

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order364 : 364 ≤ capacity ((364-3)^2) :=
  capacity_of_certificate 364 (marks base367 134688 13 191 364) (by decide +kernel)

private theorem order365 : 365 ≤ capacity ((365-3)^2) :=
  capacity_of_certificate 365 (marks base373 139128 7 314 365) (by decide +kernel)

private theorem order366 : 366 ≤ capacity ((366-3)^2) :=
  capacity_of_certificate 366 (marks base367 134688 7 9 366) (by decide +kernel)

private theorem order367 : 367 ≤ capacity ((367-3)^2) :=
  capacity_of_certificate 367 (marks base367 134688 5 205 367) (by decide +kernel)

private theorem order368 : 368 ≤ capacity ((368-3)^2) :=
  capacity_of_certificate 368 (marks base373 139128 67 21 368) (by decide +kernel)

private theorem order369 : 369 ≤ capacity ((369-3)^2) :=
  capacity_of_certificate 369 (marks base373 139128 7 310 369) (by decide +kernel)

private theorem order370 : 370 ≤ capacity ((370-3)^2) :=
  capacity_of_certificate 370 (marks base379 143640 1 329 370) (by decide +kernel)

private theorem order371 : 371 ≤ capacity ((371-3)^2) :=
  capacity_of_certificate 371 (marks base379 143640 1 329 371) (by decide +kernel)

private theorem order372 : 372 ≤ capacity ((372-3)^2) :=
  capacity_of_certificate 372 (marks base373 139128 1 369 372) (by decide +kernel)

private theorem order373 : 373 ≤ capacity ((373-3)^2) :=
  capacity_of_certificate 373 (marks base373 139128 1 101 373) (by decide +kernel)

private theorem order374 : 374 ≤ capacity ((374-3)^2) :=
  capacity_of_certificate 374 (marks base379 143640 1 327 374) (by decide +kernel)

private theorem order375 : 375 ≤ capacity ((375-3)^2) :=
  capacity_of_certificate 375 (marks base383 146688 1 261 375) (by decide +kernel)

theorem range364 (m : ℕ) (hl : 364 ≤ m) (hh : m ≤ 375) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e364 : m = 364
  · subst m; exact order364
  by_cases e365 : m = 365
  · subst m; exact order365
  by_cases e366 : m = 366
  · subst m; exact order366
  by_cases e367 : m = 367
  · subst m; exact order367
  by_cases e368 : m = 368
  · subst m; exact order368
  by_cases e369 : m = 369
  · subst m; exact order369
  by_cases e370 : m = 370
  · subst m; exact order370
  by_cases e371 : m = 371
  · subst m; exact order371
  by_cases e372 : m = 372
  · subst m; exact order372
  by_cases e373 : m = 373
  · subst m; exact order373
  by_cases e374 : m = 374
  · subst m; exact order374
  have e : m = 375 := by omega
  subst m
  exact order375

end W866.GainThree
