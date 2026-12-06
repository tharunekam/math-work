import EnvelopeBases152
import EnvelopeBases32
import EnvelopeBases40

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order316 : 316 ≤ capacity ((316 - gainAt 316) ^ 2) :=
  order_of_certificate (m := 316) (gain := gainAt 316) (xs := marks baseBose317 100488 37 254 316) (by decide +kernel)

private theorem order317 : 317 ≤ capacity ((317 - gainAt 317) ^ 2) :=
  order_of_certificate (m := 317) (gain := gainAt 317) (xs := marks baseBose317 100488 37 253 317) (by decide +kernel)

private theorem order318 : 318 ≤ capacity ((318 - gainAt 318) ^ 2) :=
  order_of_certificate (m := 318) (gain := gainAt 318) (xs := marks baseSinger317 100807 27 190 318) (by decide +kernel)

private theorem order319 : 319 ≤ capacity ((319 - gainAt 319) ^ 2) :=
  order_of_certificate (m := 319) (gain := gainAt 319) (xs := marks baseBose331 109560 13631 32 319) (by decide +kernel)

private theorem order320 : 320 ≤ capacity ((320 - gainAt 320) ^ 2) :=
  order_of_certificate (m := 320) (gain := gainAt 320) (xs := marks baseSinger331 109893 2344 321 320) (by decide +kernel)

private theorem order321 : 321 ≤ capacity ((321 - gainAt 321) ^ 2) :=
  order_of_certificate (m := 321) (gain := gainAt 321) (xs := marks baseBose331 109560 5089 111 321) (by decide +kernel)

private theorem order322 : 322 ≤ capacity ((322 - gainAt 322) ^ 2) :=
  order_of_certificate (m := 322) (gain := gainAt 322) (xs := marks baseBose331 109560 5089 111 322) (by decide +kernel)

private theorem order323 : 323 ≤ capacity ((323 - gainAt 323) ^ 2) :=
  order_of_certificate (m := 323) (gain := gainAt 323) (xs := marks baseBose331 109560 3361 156 323) (by decide +kernel)

private theorem order324 : 324 ≤ capacity ((324 - gainAt 324) ^ 2) :=
  order_of_certificate (m := 324) (gain := gainAt 324) (xs := marks baseBose331 109560 1919 239 324) (by decide +kernel)

private theorem order325 : 325 ≤ capacity ((325 - gainAt 325) ^ 2) :=
  order_of_certificate (m := 325) (gain := gainAt 325) (xs := marks baseBose331 109560 3601 223 325) (by decide +kernel)

private theorem order326 : 326 ≤ capacity ((326 - gainAt 326) ^ 2) :=
  order_of_certificate (m := 326) (gain := gainAt 326) (xs := marks baseBose331 109560 529 139 326) (by decide +kernel)

private theorem order327 : 327 ≤ capacity ((327 - gainAt 327) ^ 2) :=
  order_of_certificate (m := 327) (gain := gainAt 327) (xs := marks baseBose331 109560 1117 32 327) (by decide +kernel)

theorem range316 (m : ℕ) (hl : 316 ≤ m) (hh : m ≤ 327) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq316 : m = 316
  · subst m; exact order316
  by_cases eq317 : m = 317
  · subst m; exact order317
  by_cases eq318 : m = 318
  · subst m; exact order318
  by_cases eq319 : m = 319
  · subst m; exact order319
  by_cases eq320 : m = 320
  · subst m; exact order320
  by_cases eq321 : m = 321
  · subst m; exact order321
  by_cases eq322 : m = 322
  · subst m; exact order322
  by_cases eq323 : m = 323
  · subst m; exact order323
  by_cases eq324 : m = 324
  · subst m; exact order324
  by_cases eq325 : m = 325
  · subst m; exact order325
  by_cases eq326 : m = 326
  · subst m; exact order326
  have eq : m = 327 := by omega
  subst m
  exact order327

end W866.RulerEnvelope
