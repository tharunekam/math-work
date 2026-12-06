import EnvelopeBases40
import EnvelopeBases48

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order376 : 376 ≤ capacity ((376 - gainAt 376) ^ 2) :=
  order_of_certificate (m := 376) (gain := gainAt 376) (xs := marks baseBose383 146688 493 53 376) (by decide +kernel)

private theorem order377 : 377 ≤ capacity ((377 - gainAt 377) ^ 2) :=
  order_of_certificate (m := 377) (gain := gainAt 377) (xs := marks baseBose379 143640 139 200 377) (by decide +kernel)

private theorem order378 : 378 ≤ capacity ((378 - gainAt 378) ^ 2) :=
  order_of_certificate (m := 378) (gain := gainAt 378) (xs := marks baseBose379 143640 167 260 378) (by decide +kernel)

private theorem order379 : 379 ≤ capacity ((379 - gainAt 379) ^ 2) :=
  order_of_certificate (m := 379) (gain := gainAt 379) (xs := marks baseBose379 143640 167 260 379) (by decide +kernel)

private theorem order380 : 380 ≤ capacity ((380 - gainAt 380) ^ 2) :=
  order_of_certificate (m := 380) (gain := gainAt 380) (xs := marks baseBose383 146688 269 186 380) (by decide +kernel)

private theorem order381 : 381 ≤ capacity ((381 - gainAt 381) ^ 2) :=
  order_of_certificate (m := 381) (gain := gainAt 381) (xs := marks baseBose383 146688 233 210 381) (by decide +kernel)

private theorem order382 : 382 ≤ capacity ((382 - gainAt 382) ^ 2) :=
  order_of_certificate (m := 382) (gain := gainAt 382) (xs := marks baseBose383 146688 55 167 382) (by decide +kernel)

private theorem order383 : 383 ≤ capacity ((383 - gainAt 383) ^ 2) :=
  order_of_certificate (m := 383) (gain := gainAt 383) (xs := marks baseBose383 146688 29 186 383) (by decide +kernel)

private theorem order384 : 384 ≤ capacity ((384 - gainAt 384) ^ 2) :=
  order_of_certificate (m := 384) (gain := gainAt 384) (xs := marks baseBose389 151320 253 388 384) (by decide +kernel)

private theorem order385 : 385 ≤ capacity ((385 - gainAt 385) ^ 2) :=
  order_of_certificate (m := 385) (gain := gainAt 385) (xs := marks baseBose389 151320 253 387 385) (by decide +kernel)

private theorem order386 : 386 ≤ capacity ((386 - gainAt 386) ^ 2) :=
  order_of_certificate (m := 386) (gain := gainAt 386) (xs := marks baseBose389 151320 421 267 386) (by decide +kernel)

private theorem order387 : 387 ≤ capacity ((387 - gainAt 387) ^ 2) :=
  order_of_certificate (m := 387) (gain := gainAt 387) (xs := marks baseBose389 151320 31 338 387) (by decide +kernel)

theorem range376 (m : ℕ) (hl : 376 ≤ m) (hh : m ≤ 387) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq376 : m = 376
  · subst m; exact order376
  by_cases eq377 : m = 377
  · subst m; exact order377
  by_cases eq378 : m = 378
  · subst m; exact order378
  by_cases eq379 : m = 379
  · subst m; exact order379
  by_cases eq380 : m = 380
  · subst m; exact order380
  by_cases eq381 : m = 381
  · subst m; exact order381
  by_cases eq382 : m = 382
  · subst m; exact order382
  by_cases eq383 : m = 383
  · subst m; exact order383
  by_cases eq384 : m = 384
  · subst m; exact order384
  by_cases eq385 : m = 385
  · subst m; exact order385
  by_cases eq386 : m = 386
  · subst m; exact order386
  have eq : m = 387 := by omega
  subst m
  exact order387

end W866.RulerEnvelope
