import GainBases521

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order532 : 532 ≤ capacity ((532-3)^2) :=
  capacity_of_certificate 532 (marks base541 292680 53 418 532) (by decide +kernel)

private theorem order533 : 533 ≤ capacity ((533-3)^2) :=
  capacity_of_certificate 533 (marks base541 292680 31 287 533) (by decide +kernel)

private theorem order534 : 534 ≤ capacity ((534-3)^2) :=
  capacity_of_certificate 534 (marks base541 292680 31 287 534) (by decide +kernel)

private theorem order535 : 535 ≤ capacity ((535-3)^2) :=
  capacity_of_certificate 535 (marks base541 292680 31 287 535) (by decide +kernel)

private theorem order536 : 536 ≤ capacity ((536-3)^2) :=
  capacity_of_certificate 536 (marks base541 292680 7 464 536) (by decide +kernel)

private theorem order537 : 537 ≤ capacity ((537-3)^2) :=
  capacity_of_certificate 537 (marks base541 292680 7 252 537) (by decide +kernel)

private theorem order538 : 538 ≤ capacity ((538-3)^2) :=
  capacity_of_certificate 538 (marks base547 299208 1 53 538) (by decide +kernel)

private theorem order539 : 539 ≤ capacity ((539-3)^2) :=
  capacity_of_certificate 539 (marks base541 292680 1 351 539) (by decide +kernel)

private theorem order540 : 540 ≤ capacity ((540-3)^2) :=
  capacity_of_certificate 540 (marks base547 299208 1 54 540) (by decide +kernel)

private theorem order541 : 541 ≤ capacity ((541-3)^2) :=
  capacity_of_certificate 541 (marks base541 292680 1 288 541) (by decide +kernel)

private theorem order542 : 542 ≤ capacity ((542-3)^2) :=
  capacity_of_certificate 542 (marks base547 299208 1 53 542) (by decide +kernel)

private theorem order543 : 543 ≤ capacity ((543-3)^2) :=
  capacity_of_certificate 543 (marks base547 299208 1 51 543) (by decide +kernel)

theorem range532 (m : ℕ) (hl : 532 ≤ m) (hh : m ≤ 543) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e532 : m = 532
  · subst m; exact order532
  by_cases e533 : m = 533
  · subst m; exact order533
  by_cases e534 : m = 534
  · subst m; exact order534
  by_cases e535 : m = 535
  · subst m; exact order535
  by_cases e536 : m = 536
  · subst m; exact order536
  by_cases e537 : m = 537
  · subst m; exact order537
  by_cases e538 : m = 538
  · subst m; exact order538
  by_cases e539 : m = 539
  · subst m; exact order539
  by_cases e540 : m = 540
  · subst m; exact order540
  by_cases e541 : m = 541
  · subst m; exact order541
  by_cases e542 : m = 542
  · subst m; exact order542
  have e : m = 543 := by omega
  subst m
  exact order543

end W866.GainThree
