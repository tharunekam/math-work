import EnvelopeBases56

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order436 : 436 ≤ capacity ((436 - gainAt 436) ^ 2) :=
  order_of_certificate (m := 436) (gain := gainAt 436) (xs := marks baseBose439 192720 97 53 436) (by decide +kernel)

private theorem order437 : 437 ≤ capacity ((437 - gainAt 437) ^ 2) :=
  order_of_certificate (m := 437) (gain := gainAt 437) (xs := marks baseBose443 196248 7 5 437) (by decide +kernel)

private theorem order438 : 438 ≤ capacity ((438 - gainAt 438) ^ 2) :=
  order_of_certificate (m := 438) (gain := gainAt 438) (xs := marks baseBose443 196248 7 5 438) (by decide +kernel)

private theorem order439 : 439 ≤ capacity ((439 - gainAt 439) ^ 2) :=
  order_of_certificate (m := 439) (gain := gainAt 439) (xs := marks baseBose443 196248 7 5 439) (by decide +kernel)

private theorem order440 : 440 ≤ capacity ((440 - gainAt 440) ^ 2) :=
  order_of_certificate (m := 440) (gain := gainAt 440) (xs := marks baseBose443 196248 7 5 440) (by decide +kernel)

private theorem order441 : 441 ≤ capacity ((441 - gainAt 441) ^ 2) :=
  order_of_certificate (m := 441) (gain := gainAt 441) (xs := marks baseBose443 196248 7 5 441) (by decide +kernel)

private theorem order442 : 442 ≤ capacity ((442 - gainAt 442) ^ 2) :=
  order_of_certificate (m := 442) (gain := gainAt 442) (xs := marks baseBose443 196248 7 4 442) (by decide +kernel)

private theorem order443 : 443 ≤ capacity ((443 - gainAt 443) ^ 2) :=
  order_of_certificate (m := 443) (gain := gainAt 443) (xs := marks baseBose443 196248 7 3 443) (by decide +kernel)

private theorem order444 : 444 ≤ capacity ((444 - gainAt 444) ^ 2) :=
  order_of_certificate (m := 444) (gain := gainAt 444) (xs := marks baseBose449 201600 409 281 444) (by decide +kernel)

private theorem order445 : 445 ≤ capacity ((445 - gainAt 445) ^ 2) :=
  order_of_certificate (m := 445) (gain := gainAt 445) (xs := marks baseBose449 201600 17 193 445) (by decide +kernel)

private theorem order446 : 446 ≤ capacity ((446 - gainAt 446) ^ 2) :=
  order_of_certificate (m := 446) (gain := gainAt 446) (xs := marks baseBose449 201600 17 193 446) (by decide +kernel)

private theorem order447 : 447 ≤ capacity ((447 - gainAt 447) ^ 2) :=
  order_of_certificate (m := 447) (gain := gainAt 447) (xs := marks baseBose449 201600 221 252 447) (by decide +kernel)

theorem range436 (m : ℕ) (hl : 436 ≤ m) (hh : m ≤ 447) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq436 : m = 436
  · subst m; exact order436
  by_cases eq437 : m = 437
  · subst m; exact order437
  by_cases eq438 : m = 438
  · subst m; exact order438
  by_cases eq439 : m = 439
  · subst m; exact order439
  by_cases eq440 : m = 440
  · subst m; exact order440
  by_cases eq441 : m = 441
  · subst m; exact order441
  by_cases eq442 : m = 442
  · subst m; exact order442
  by_cases eq443 : m = 443
  · subst m; exact order443
  by_cases eq444 : m = 444
  · subst m; exact order444
  by_cases eq445 : m = 445
  · subst m; exact order445
  by_cases eq446 : m = 446
  · subst m; exact order446
  have eq : m = 447 := by omega
  subst m
  exact order447

end W866.RulerEnvelope
