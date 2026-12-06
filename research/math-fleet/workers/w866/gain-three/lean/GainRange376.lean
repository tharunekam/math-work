import GainBases373

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order376 : 376 ≤ capacity ((376-3)^2) :=
  capacity_of_certificate 376 (marks base379 143640 1 139 376) (by decide +kernel)

private theorem order377 : 377 ≤ capacity ((377-3)^2) :=
  capacity_of_certificate 377 (marks base379 143640 1 139 377) (by decide +kernel)

private theorem order378 : 378 ≤ capacity ((378-3)^2) :=
  capacity_of_certificate 378 (marks base379 143640 1 48 378) (by decide +kernel)

private theorem order379 : 379 ≤ capacity ((379-3)^2) :=
  capacity_of_certificate 379 (marks base379 143640 1 48 379) (by decide +kernel)

private theorem order380 : 380 ≤ capacity ((380-3)^2) :=
  capacity_of_certificate 380 (marks base383 146688 13 313 380) (by decide +kernel)

private theorem order381 : 381 ≤ capacity ((381-3)^2) :=
  capacity_of_certificate 381 (marks base383 146688 1 258 381) (by decide +kernel)

private theorem order382 : 382 ≤ capacity ((382-3)^2) :=
  capacity_of_certificate 382 (marks base383 146688 11 82 382) (by decide +kernel)

private theorem order383 : 383 ≤ capacity ((383-3)^2) :=
  capacity_of_certificate 383 (marks base383 146688 5 347 383) (by decide +kernel)

private theorem order384 : 384 ≤ capacity ((384-3)^2) :=
  capacity_of_certificate 384 (marks base389 151320 29 315 384) (by decide +kernel)

private theorem order385 : 385 ≤ capacity ((385-3)^2) :=
  capacity_of_certificate 385 (marks base389 151320 19 387 385) (by decide +kernel)

private theorem order386 : 386 ≤ capacity ((386-3)^2) :=
  capacity_of_certificate 386 (marks base389 151320 1 267 386) (by decide +kernel)

private theorem order387 : 387 ≤ capacity ((387-3)^2) :=
  capacity_of_certificate 387 (marks base389 151320 17 266 387) (by decide +kernel)

theorem range376 (m : ℕ) (hl : 376 ≤ m) (hh : m ≤ 387) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e376 : m = 376
  · subst m; exact order376
  by_cases e377 : m = 377
  · subst m; exact order377
  by_cases e378 : m = 378
  · subst m; exact order378
  by_cases e379 : m = 379
  · subst m; exact order379
  by_cases e380 : m = 380
  · subst m; exact order380
  by_cases e381 : m = 381
  · subst m; exact order381
  by_cases e382 : m = 382
  · subst m; exact order382
  by_cases e383 : m = 383
  · subst m; exact order383
  by_cases e384 : m = 384
  · subst m; exact order384
  by_cases e385 : m = 385
  · subst m; exact order385
  by_cases e386 : m = 386
  · subst m; exact order386
  have e : m = 387 := by omega
  subst m
  exact order387

end W866.GainThree
