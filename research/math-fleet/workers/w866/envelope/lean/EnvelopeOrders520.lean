import EnvelopeBases152
import EnvelopeBases64

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order520 : 520 ≤ capacity ((520 - gainAt 520) ^ 2) :=
  order_of_certificate (m := 520) (gain := gainAt 520) (xs := marks baseBose523 273528 127 30 520) (by decide +kernel)

private theorem order521 : 521 ≤ capacity ((521 - gainAt 521) ^ 2) :=
  order_of_certificate (m := 521) (gain := gainAt 521) (xs := marks baseBose523 273528 349 350 521) (by decide +kernel)

private theorem order522 : 522 ≤ capacity ((522 - gainAt 522) ^ 2) :=
  order_of_certificate (m := 522) (gain := gainAt 522) (xs := marks baseBose523 273528 215 81 522) (by decide +kernel)

private theorem order523 : 523 ≤ capacity ((523 - gainAt 523) ^ 2) :=
  order_of_certificate (m := 523) (gain := gainAt 523) (xs := marks baseBose523 273528 397 224 523) (by decide +kernel)

private theorem order524 : 524 ≤ capacity ((524 - gainAt 524) ^ 2) :=
  order_of_certificate (m := 524) (gain := gainAt 524) (xs := marks baseSinger529 280371 17 506 524) (by decide +kernel)

private theorem order525 : 525 ≤ capacity ((525 - gainAt 525) ^ 2) :=
  order_of_certificate (m := 525) (gain := gainAt 525) (xs := marks baseSinger529 280371 17 506 525) (by decide +kernel)

private theorem order526 : 526 ≤ capacity ((526 - gainAt 526) ^ 2) :=
  order_of_certificate (m := 526) (gain := gainAt 526) (xs := marks baseSinger529 280371 17 504 526) (by decide +kernel)

private theorem order527 : 527 ≤ capacity ((527 - gainAt 527) ^ 2) :=
  order_of_certificate (m := 527) (gain := gainAt 527) (xs := marks baseSinger529 280371 17 503 527) (by decide +kernel)

private theorem order528 : 528 ≤ capacity ((528 - gainAt 528) ^ 2) :=
  order_of_certificate (m := 528) (gain := gainAt 528) (xs := marks baseSinger529 280371 17 503 528) (by decide +kernel)

private theorem order529 : 529 ≤ capacity ((529 - gainAt 529) ^ 2) :=
  order_of_certificate (m := 529) (gain := gainAt 529) (xs := marks baseBose541 292680 907 500 529) (by decide +kernel)

private theorem order530 : 530 ≤ capacity ((530 - gainAt 530) ^ 2) :=
  order_of_certificate (m := 530) (gain := gainAt 530) (xs := marks baseBose541 292680 907 499 530) (by decide +kernel)

private theorem order531 : 531 ≤ capacity ((531 - gainAt 531) ^ 2) :=
  order_of_certificate (m := 531) (gain := gainAt 531) (xs := marks baseBose541 292680 907 498 531) (by decide +kernel)

theorem range520 (m : ℕ) (hl : 520 ≤ m) (hh : m ≤ 531) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq520 : m = 520
  · subst m; exact order520
  by_cases eq521 : m = 521
  · subst m; exact order521
  by_cases eq522 : m = 522
  · subst m; exact order522
  by_cases eq523 : m = 523
  · subst m; exact order523
  by_cases eq524 : m = 524
  · subst m; exact order524
  by_cases eq525 : m = 525
  · subst m; exact order525
  by_cases eq526 : m = 526
  · subst m; exact order526
  by_cases eq527 : m = 527
  · subst m; exact order527
  by_cases eq528 : m = 528
  · subst m; exact order528
  by_cases eq529 : m = 529
  · subst m; exact order529
  by_cases eq530 : m = 530
  · subst m; exact order530
  have eq : m = 531 := by omega
  subst m
  exact order531

end W866.RulerEnvelope
