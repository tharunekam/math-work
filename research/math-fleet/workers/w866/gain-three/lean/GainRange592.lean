import GainBases577

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order592 : 592 ≤ capacity ((592-3)^2) :=
  capacity_of_certificate 592 (marks base593 351648 1 398 592) (by decide +kernel)

private theorem order593 : 593 ≤ capacity ((593-3)^2) :=
  capacity_of_certificate 593 (marks base593 351648 1 397 593) (by decide +kernel)

private theorem order594 : 594 ≤ capacity ((594-3)^2) :=
  capacity_of_certificate 594 (marks base599 358800 1 484 594) (by decide +kernel)

private theorem order595 : 595 ≤ capacity ((595-3)^2) :=
  capacity_of_certificate 595 (marks base599 358800 1 484 595) (by decide +kernel)

private theorem order596 : 596 ≤ capacity ((596-3)^2) :=
  capacity_of_certificate 596 (marks base599 358800 7 585 596) (by decide +kernel)

private theorem order597 : 597 ≤ capacity ((597-3)^2) :=
  capacity_of_certificate 597 (marks base599 358800 7 585 597) (by decide +kernel)

private theorem order598 : 598 ≤ capacity ((598-3)^2) :=
  capacity_of_certificate 598 (marks base599 358800 7 272 598) (by decide +kernel)

private theorem order599 : 599 ≤ capacity ((599-3)^2) :=
  capacity_of_certificate 599 (marks base601 361200 1 17 599) (by decide +kernel)

private theorem order600 : 600 ≤ capacity ((600-3)^2) :=
  capacity_of_certificate 600 (marks base601 361200 1 17 600) (by decide +kernel)

private theorem order601 : 601 ≤ capacity ((601-3)^2) :=
  capacity_of_certificate 601 (marks base601 361200 1 17 601) (by decide +kernel)

private theorem order602 : 602 ≤ capacity ((602-3)^2) :=
  capacity_of_certificate 602 (marks base607 368448 1 561 602) (by decide +kernel)

private theorem order603 : 603 ≤ capacity ((603-3)^2) :=
  capacity_of_certificate 603 (marks base607 368448 1 561 603) (by decide +kernel)

theorem range592 (m : ℕ) (hl : 592 ≤ m) (hh : m ≤ 603) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e592 : m = 592
  · subst m; exact order592
  by_cases e593 : m = 593
  · subst m; exact order593
  by_cases e594 : m = 594
  · subst m; exact order594
  by_cases e595 : m = 595
  · subst m; exact order595
  by_cases e596 : m = 596
  · subst m; exact order596
  by_cases e597 : m = 597
  · subst m; exact order597
  by_cases e598 : m = 598
  · subst m; exact order598
  by_cases e599 : m = 599
  · subst m; exact order599
  by_cases e600 : m = 600
  · subst m; exact order600
  by_cases e601 : m = 601
  · subst m; exact order601
  by_cases e602 : m = 602
  · subst m; exact order602
  have e : m = 603 := by omega
  subst m
  exact order603

end W866.GainThree
