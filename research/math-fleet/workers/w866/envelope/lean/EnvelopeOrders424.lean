import EnvelopeBases48
import EnvelopeBases56

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order424 : 424 ≤ capacity ((424 - gainAt 424) ^ 2) :=
  order_of_certificate (m := 424) (gain := gainAt 424) (xs := marks baseBose431 185760 547 201 424) (by decide +kernel)

private theorem order425 : 425 ≤ capacity ((425 - gainAt 425) ^ 2) :=
  order_of_certificate (m := 425) (gain := gainAt 425) (xs := marks baseBose433 187488 17 286 425) (by decide +kernel)

private theorem order426 : 426 ≤ capacity ((426 - gainAt 426) ^ 2) :=
  order_of_certificate (m := 426) (gain := gainAt 426) (xs := marks baseBose433 187488 17 285 426) (by decide +kernel)

private theorem order427 : 427 ≤ capacity ((427 - gainAt 427) ^ 2) :=
  order_of_certificate (m := 427) (gain := gainAt 427) (xs := marks baseBose433 187488 17 285 427) (by decide +kernel)

private theorem order428 : 428 ≤ capacity ((428 - gainAt 428) ^ 2) :=
  order_of_certificate (m := 428) (gain := gainAt 428) (xs := marks baseBose433 187488 241 45 428) (by decide +kernel)

private theorem order429 : 429 ≤ capacity ((429 - gainAt 429) ^ 2) :=
  order_of_certificate (m := 429) (gain := gainAt 429) (xs := marks baseBose431 185760 181 401 429) (by decide +kernel)

private theorem order430 : 430 ≤ capacity ((430 - gainAt 430) ^ 2) :=
  order_of_certificate (m := 430) (gain := gainAt 430) (xs := marks baseBose433 187488 25 8 430) (by decide +kernel)

private theorem order431 : 431 ≤ capacity ((431 - gainAt 431) ^ 2) :=
  order_of_certificate (m := 431) (gain := gainAt 431) (xs := marks baseBose433 187488 25 7 431) (by decide +kernel)

private theorem order432 : 432 ≤ capacity ((432 - gainAt 432) ^ 2) :=
  order_of_certificate (m := 432) (gain := gainAt 432) (xs := marks baseBose433 187488 221 399 432) (by decide +kernel)

private theorem order433 : 433 ≤ capacity ((433 - gainAt 433) ^ 2) :=
  order_of_certificate (m := 433) (gain := gainAt 433) (xs := marks baseBose433 187488 221 399 433) (by decide +kernel)

private theorem order434 : 434 ≤ capacity ((434 - gainAt 434) ^ 2) :=
  order_of_certificate (m := 434) (gain := gainAt 434) (xs := marks baseBose439 192720 347 265 434) (by decide +kernel)

private theorem order435 : 435 ≤ capacity ((435 - gainAt 435) ^ 2) :=
  order_of_certificate (m := 435) (gain := gainAt 435) (xs := marks baseBose443 196248 659 410 435) (by decide +kernel)

theorem range424 (m : ℕ) (hl : 424 ≤ m) (hh : m ≤ 435) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq424 : m = 424
  · subst m; exact order424
  by_cases eq425 : m = 425
  · subst m; exact order425
  by_cases eq426 : m = 426
  · subst m; exact order426
  by_cases eq427 : m = 427
  · subst m; exact order427
  by_cases eq428 : m = 428
  · subst m; exact order428
  by_cases eq429 : m = 429
  · subst m; exact order429
  by_cases eq430 : m = 430
  · subst m; exact order430
  by_cases eq431 : m = 431
  · subst m; exact order431
  by_cases eq432 : m = 432
  · subst m; exact order432
  by_cases eq433 : m = 433
  · subst m; exact order433
  by_cases eq434 : m = 434
  · subst m; exact order434
  have eq : m = 435 := by omega
  subst m
  exact order435

end W866.RulerEnvelope
