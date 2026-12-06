import GainBases521

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order544 : 544 ≤ capacity ((544-3)^2) :=
  capacity_of_certificate 544 (marks base547 299208 1 51 544) (by decide +kernel)

private theorem order545 : 545 ≤ capacity ((545-3)^2) :=
  capacity_of_certificate 545 (marks base547 299208 1 51 545) (by decide +kernel)

private theorem order546 : 546 ≤ capacity ((546-3)^2) :=
  capacity_of_certificate 546 (marks base547 299208 1 49 546) (by decide +kernel)

private theorem order547 : 547 ≤ capacity ((547-3)^2) :=
  capacity_of_certificate 547 (marks base547 299208 1 49 547) (by decide +kernel)

private theorem order548 : 548 ≤ capacity ((548-3)^2) :=
  capacity_of_certificate 548 (marks base557 310248 61 460 548) (by decide +kernel)

private theorem order549 : 549 ≤ capacity ((549-3)^2) :=
  capacity_of_certificate 549 (marks base557 310248 11 511 549) (by decide +kernel)

private theorem order550 : 550 ≤ capacity ((550-3)^2) :=
  capacity_of_certificate 550 (marks base557 310248 11 510 550) (by decide +kernel)

private theorem order551 : 551 ≤ capacity ((551-3)^2) :=
  capacity_of_certificate 551 (marks base557 310248 5 338 551) (by decide +kernel)

private theorem order552 : 552 ≤ capacity ((552-3)^2) :=
  capacity_of_certificate 552 (marks base557 310248 5 338 552) (by decide +kernel)

private theorem order553 : 553 ≤ capacity ((553-3)^2) :=
  capacity_of_certificate 553 (marks base557 310248 5 336 553) (by decide +kernel)

private theorem order554 : 554 ≤ capacity ((554-3)^2) :=
  capacity_of_certificate 554 (marks base557 310248 5 336 554) (by decide +kernel)

private theorem order555 : 555 ≤ capacity ((555-3)^2) :=
  capacity_of_certificate 555 (marks base557 310248 1 0 555) (by decide +kernel)

theorem range544 (m : ℕ) (hl : 544 ≤ m) (hh : m ≤ 555) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e544 : m = 544
  · subst m; exact order544
  by_cases e545 : m = 545
  · subst m; exact order545
  by_cases e546 : m = 546
  · subst m; exact order546
  by_cases e547 : m = 547
  · subst m; exact order547
  by_cases e548 : m = 548
  · subst m; exact order548
  by_cases e549 : m = 549
  · subst m; exact order549
  by_cases e550 : m = 550
  · subst m; exact order550
  by_cases e551 : m = 551
  · subst m; exact order551
  by_cases e552 : m = 552
  · subst m; exact order552
  by_cases e553 : m = 553
  · subst m; exact order553
  by_cases e554 : m = 554
  · subst m; exact order554
  have e : m = 555 := by omega
  subst m
  exact order555

end W866.GainThree
