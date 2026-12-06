import EnvelopeBases48
import EnvelopeBases56

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order412 : 412 ≤ capacity ((412 - gainAt 412) ^ 2) :=
  order_of_certificate (m := 412) (gain := gainAt 412) (xs := marks baseBose419 175560 673 306 412) (by decide +kernel)

private theorem order413 : 413 ≤ capacity ((413 - gainAt 413) ^ 2) :=
  order_of_certificate (m := 413) (gain := gainAt 413) (xs := marks baseBose419 175560 193 192 413) (by decide +kernel)

private theorem order414 : 414 ≤ capacity ((414 - gainAt 414) ^ 2) :=
  order_of_certificate (m := 414) (gain := gainAt 414) (xs := marks baseBose421 177240 989 210 414) (by decide +kernel)

private theorem order415 : 415 ≤ capacity ((415 - gainAt 415) ^ 2) :=
  order_of_certificate (m := 415) (gain := gainAt 415) (xs := marks baseBose419 175560 47 181 415) (by decide +kernel)

private theorem order416 : 416 ≤ capacity ((416 - gainAt 416) ^ 2) :=
  order_of_certificate (m := 416) (gain := gainAt 416) (xs := marks baseBose419 175560 131 396 416) (by decide +kernel)

private theorem order417 : 417 ≤ capacity ((417 - gainAt 417) ^ 2) :=
  order_of_certificate (m := 417) (gain := gainAt 417) (xs := marks baseBose419 175560 23 347 417) (by decide +kernel)

private theorem order418 : 418 ≤ capacity ((418 - gainAt 418) ^ 2) :=
  order_of_certificate (m := 418) (gain := gainAt 418) (xs := marks baseBose419 175560 23 346 418) (by decide +kernel)

private theorem order419 : 419 ≤ capacity ((419 - gainAt 419) ^ 2) :=
  order_of_certificate (m := 419) (gain := gainAt 419) (xs := marks baseBose421 177240 149 198 419) (by decide +kernel)

private theorem order420 : 420 ≤ capacity ((420 - gainAt 420) ^ 2) :=
  order_of_certificate (m := 420) (gain := gainAt 420) (xs := marks baseBose421 177240 263 417 420) (by decide +kernel)

private theorem order421 : 421 ≤ capacity ((421 - gainAt 421) ^ 2) :=
  order_of_certificate (m := 421) (gain := gainAt 421) (xs := marks baseBose421 177240 263 417 421) (by decide +kernel)

private theorem order422 : 422 ≤ capacity ((422 - gainAt 422) ^ 2) :=
  order_of_certificate (m := 422) (gain := gainAt 422) (xs := marks baseBose433 187488 631 261 422) (by decide +kernel)

private theorem order423 : 423 ≤ capacity ((423 - gainAt 423) ^ 2) :=
  order_of_certificate (m := 423) (gain := gainAt 423) (xs := marks baseBose431 185760 523 38 423) (by decide +kernel)

theorem range412 (m : ℕ) (hl : 412 ≤ m) (hh : m ≤ 423) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq412 : m = 412
  · subst m; exact order412
  by_cases eq413 : m = 413
  · subst m; exact order413
  by_cases eq414 : m = 414
  · subst m; exact order414
  by_cases eq415 : m = 415
  · subst m; exact order415
  by_cases eq416 : m = 416
  · subst m; exact order416
  by_cases eq417 : m = 417
  · subst m; exact order417
  by_cases eq418 : m = 418
  · subst m; exact order418
  by_cases eq419 : m = 419
  · subst m; exact order419
  by_cases eq420 : m = 420
  · subst m; exact order420
  by_cases eq421 : m = 421
  · subst m; exact order421
  by_cases eq422 : m = 422
  · subst m; exact order422
  have eq : m = 423 := by omega
  subst m
  exact order423

end W866.RulerEnvelope
