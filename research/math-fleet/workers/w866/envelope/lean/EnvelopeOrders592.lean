import EnvelopeBases72
import EnvelopeBases80

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order592 : 592 ≤ capacity ((592 - gainAt 592) ^ 2) :=
  order_of_certificate (m := 592) (gain := gainAt 592) (xs := marks baseBose593 351648 1 398 592) (by decide +kernel)

private theorem order593 : 593 ≤ capacity ((593 - gainAt 593) ^ 2) :=
  order_of_certificate (m := 593) (gain := gainAt 593) (xs := marks baseBose599 358800 19 259 593) (by decide +kernel)

private theorem order594 : 594 ≤ capacity ((594 - gainAt 594) ^ 2) :=
  order_of_certificate (m := 594) (gain := gainAt 594) (xs := marks baseBose601 361200 53 99 594) (by decide +kernel)

private theorem order595 : 595 ≤ capacity ((595 - gainAt 595) ^ 2) :=
  order_of_certificate (m := 595) (gain := gainAt 595) (xs := marks baseBose601 361200 53 98 595) (by decide +kernel)

private theorem order596 : 596 ≤ capacity ((596 - gainAt 596) ^ 2) :=
  order_of_certificate (m := 596) (gain := gainAt 596) (xs := marks baseBose601 361200 53 97 596) (by decide +kernel)

private theorem order597 : 597 ≤ capacity ((597 - gainAt 597) ^ 2) :=
  order_of_certificate (m := 597) (gain := gainAt 597) (xs := marks baseBose601 361200 53 96 597) (by decide +kernel)

private theorem order598 : 598 ≤ capacity ((598 - gainAt 598) ^ 2) :=
  order_of_certificate (m := 598) (gain := gainAt 598) (xs := marks baseBose599 358800 19 456 598) (by decide +kernel)

private theorem order599 : 599 ≤ capacity ((599 - gainAt 599) ^ 2) :=
  order_of_certificate (m := 599) (gain := gainAt 599) (xs := marks baseBose599 358800 19 455 599) (by decide +kernel)

private theorem order600 : 600 ≤ capacity ((600 - gainAt 600) ^ 2) :=
  order_of_certificate (m := 600) (gain := gainAt 600) (xs := marks baseBose601 361200 221 572 600) (by decide +kernel)

private theorem order601 : 601 ≤ capacity ((601 - gainAt 601) ^ 2) :=
  order_of_certificate (m := 601) (gain := gainAt 601) (xs := marks baseBose601 361200 79 246 601) (by decide +kernel)

private theorem order602 : 602 ≤ capacity ((602 - gainAt 602) ^ 2) :=
  order_of_certificate (m := 602) (gain := gainAt 602) (xs := marks baseBose607 368448 97 296 602) (by decide +kernel)

private theorem order603 : 603 ≤ capacity ((603 - gainAt 603) ^ 2) :=
  order_of_certificate (m := 603) (gain := gainAt 603) (xs := marks baseBose607 368448 97 296 603) (by decide +kernel)

theorem range592 (m : ℕ) (hl : 592 ≤ m) (hh : m ≤ 603) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq592 : m = 592
  · subst m; exact order592
  by_cases eq593 : m = 593
  · subst m; exact order593
  by_cases eq594 : m = 594
  · subst m; exact order594
  by_cases eq595 : m = 595
  · subst m; exact order595
  by_cases eq596 : m = 596
  · subst m; exact order596
  by_cases eq597 : m = 597
  · subst m; exact order597
  by_cases eq598 : m = 598
  · subst m; exact order598
  by_cases eq599 : m = 599
  · subst m; exact order599
  by_cases eq600 : m = 600
  · subst m; exact order600
  by_cases eq601 : m = 601
  · subst m; exact order601
  by_cases eq602 : m = 602
  · subst m; exact order602
  have eq : m = 603 := by omega
  subst m
  exact order603

end W866.RulerEnvelope
