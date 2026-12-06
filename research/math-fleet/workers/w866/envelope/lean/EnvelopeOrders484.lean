import EnvelopeBases64

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order484 : 484 ≤ capacity ((484 - gainAt 484) ^ 2) :=
  order_of_certificate (m := 484) (gain := gainAt 484) (xs := marks baseBose487 237168 121 474 484) (by decide +kernel)

private theorem order485 : 485 ≤ capacity ((485 - gainAt 485) ^ 2) :=
  order_of_certificate (m := 485) (gain := gainAt 485) (xs := marks baseBose487 237168 121 473 485) (by decide +kernel)

private theorem order486 : 486 ≤ capacity ((486 - gainAt 486) ^ 2) :=
  order_of_certificate (m := 486) (gain := gainAt 486) (xs := marks baseBose487 237168 121 472 486) (by decide +kernel)

private theorem order487 : 487 ≤ capacity ((487 - gainAt 487) ^ 2) :=
  order_of_certificate (m := 487) (gain := gainAt 487) (xs := marks baseBose491 241080 37 1 487) (by decide +kernel)

private theorem order488 : 488 ≤ capacity ((488 - gainAt 488) ^ 2) :=
  order_of_certificate (m := 488) (gain := gainAt 488) (xs := marks baseBose491 241080 187 80 488) (by decide +kernel)

private theorem order489 : 489 ≤ capacity ((489 - gainAt 489) ^ 2) :=
  order_of_certificate (m := 489) (gain := gainAt 489) (xs := marks baseBose491 241080 37 1 489) (by decide +kernel)

private theorem order490 : 490 ≤ capacity ((490 - gainAt 490) ^ 2) :=
  order_of_certificate (m := 490) (gain := gainAt 490) (xs := marks baseBose491 241080 193 349 490) (by decide +kernel)

private theorem order491 : 491 ≤ capacity ((491 - gainAt 491) ^ 2) :=
  order_of_certificate (m := 491) (gain := gainAt 491) (xs := marks baseBose499 249000 91 263 491) (by decide +kernel)

private theorem order492 : 492 ≤ capacity ((492 - gainAt 492) ^ 2) :=
  order_of_certificate (m := 492) (gain := gainAt 492) (xs := marks baseBose499 249000 481 304 492) (by decide +kernel)

private theorem order493 : 493 ≤ capacity ((493 - gainAt 493) ^ 2) :=
  order_of_certificate (m := 493) (gain := gainAt 493) (xs := marks baseBose499 249000 481 304 493) (by decide +kernel)

private theorem order494 : 494 ≤ capacity ((494 - gainAt 494) ^ 2) :=
  order_of_certificate (m := 494) (gain := gainAt 494) (xs := marks baseBose499 249000 91 263 494) (by decide +kernel)

private theorem order495 : 495 ≤ capacity ((495 - gainAt 495) ^ 2) :=
  order_of_certificate (m := 495) (gain := gainAt 495) (xs := marks baseBose499 249000 91 263 495) (by decide +kernel)

theorem range484 (m : ℕ) (hl : 484 ≤ m) (hh : m ≤ 495) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq484 : m = 484
  · subst m; exact order484
  by_cases eq485 : m = 485
  · subst m; exact order485
  by_cases eq486 : m = 486
  · subst m; exact order486
  by_cases eq487 : m = 487
  · subst m; exact order487
  by_cases eq488 : m = 488
  · subst m; exact order488
  by_cases eq489 : m = 489
  · subst m; exact order489
  by_cases eq490 : m = 490
  · subst m; exact order490
  by_cases eq491 : m = 491
  · subst m; exact order491
  by_cases eq492 : m = 492
  · subst m; exact order492
  by_cases eq493 : m = 493
  · subst m; exact order493
  by_cases eq494 : m = 494
  · subst m; exact order494
  have eq : m = 495 := by omega
  subst m
  exact order495

end W866.RulerEnvelope
