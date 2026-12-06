import EnvelopeBases56

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order460 : 460 ≤ capacity ((460 - gainAt 460) ^ 2) :=
  order_of_certificate (m := 460) (gain := gainAt 460) (xs := marks baseBose467 218088 29 236 460) (by decide +kernel)

private theorem order461 : 461 ≤ capacity ((461 - gainAt 461) ^ 2) :=
  order_of_certificate (m := 461) (gain := gainAt 461) (xs := marks baseBose467 218088 29 236 461) (by decide +kernel)

private theorem order462 : 462 ≤ capacity ((462 - gainAt 462) ^ 2) :=
  order_of_certificate (m := 462) (gain := gainAt 462) (xs := marks baseBose467 218088 29 236 462) (by decide +kernel)

private theorem order463 : 463 ≤ capacity ((463 - gainAt 463) ^ 2) :=
  order_of_certificate (m := 463) (gain := gainAt 463) (xs := marks baseBose467 218088 29 235 463) (by decide +kernel)

private theorem order464 : 464 ≤ capacity ((464 - gainAt 464) ^ 2) :=
  order_of_certificate (m := 464) (gain := gainAt 464) (xs := marks baseBose467 218088 29 234 464) (by decide +kernel)

private theorem order465 : 465 ≤ capacity ((465 - gainAt 465) ^ 2) :=
  order_of_certificate (m := 465) (gain := gainAt 465) (xs := marks baseBose467 218088 29 235 465) (by decide +kernel)

private theorem order466 : 466 ≤ capacity ((466 - gainAt 466) ^ 2) :=
  order_of_certificate (m := 466) (gain := gainAt 466) (xs := marks baseBose467 218088 29 234 466) (by decide +kernel)

private theorem order467 : 467 ≤ capacity ((467 - gainAt 467) ^ 2) :=
  order_of_certificate (m := 467) (gain := gainAt 467) (xs := marks baseBose467 218088 203 434 467) (by decide +kernel)

private theorem order468 : 468 ≤ capacity ((468 - gainAt 468) ^ 2) :=
  order_of_certificate (m := 468) (gain := gainAt 468) (xs := marks baseBose479 229440 1963 290 468) (by decide +kernel)

private theorem order469 : 469 ≤ capacity ((469 - gainAt 469) ^ 2) :=
  order_of_certificate (m := 469) (gain := gainAt 469) (xs := marks baseBose479 229440 949 127 469) (by decide +kernel)

private theorem order470 : 470 ≤ capacity ((470 - gainAt 470) ^ 2) :=
  order_of_certificate (m := 470) (gain := gainAt 470) (xs := marks baseBose479 229440 653 281 470) (by decide +kernel)

private theorem order471 : 471 ≤ capacity ((471 - gainAt 471) ^ 2) :=
  order_of_certificate (m := 471) (gain := gainAt 471) (xs := marks baseBose479 229440 41 459 471) (by decide +kernel)

theorem range460 (m : ℕ) (hl : 460 ≤ m) (hh : m ≤ 471) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq460 : m = 460
  · subst m; exact order460
  by_cases eq461 : m = 461
  · subst m; exact order461
  by_cases eq462 : m = 462
  · subst m; exact order462
  by_cases eq463 : m = 463
  · subst m; exact order463
  by_cases eq464 : m = 464
  · subst m; exact order464
  by_cases eq465 : m = 465
  · subst m; exact order465
  by_cases eq466 : m = 466
  · subst m; exact order466
  by_cases eq467 : m = 467
  · subst m; exact order467
  by_cases eq468 : m = 468
  · subst m; exact order468
  by_cases eq469 : m = 469
  · subst m; exact order469
  by_cases eq470 : m = 470
  · subst m; exact order470
  have eq : m = 471 := by omega
  subst m
  exact order471

end W866.RulerEnvelope
