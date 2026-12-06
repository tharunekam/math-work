import GainBases521
import GainBases577

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order568 : 568 ≤ capacity ((568-3)^2) :=
  capacity_of_certificate 568 (marks base569 323760 1 233 568) (by decide +kernel)

private theorem order569 : 569 ≤ capacity ((569-3)^2) :=
  capacity_of_certificate 569 (marks base571 326040 1 227 569) (by decide +kernel)

private theorem order570 : 570 ≤ capacity ((570-3)^2) :=
  capacity_of_certificate 570 (marks base571 326040 1 226 570) (by decide +kernel)

private theorem order571 : 571 ≤ capacity ((571-3)^2) :=
  capacity_of_certificate 571 (marks base571 326040 1 225 571) (by decide +kernel)

private theorem order572 : 572 ≤ capacity ((572-3)^2) :=
  capacity_of_certificate 572 (marks base577 332928 19 367 572) (by decide +kernel)

private theorem order573 : 573 ≤ capacity ((573-3)^2) :=
  capacity_of_certificate 573 (marks base577 332928 1 363 573) (by decide +kernel)

private theorem order574 : 574 ≤ capacity ((574-3)^2) :=
  capacity_of_certificate 574 (marks base577 332928 1 362 574) (by decide +kernel)

private theorem order575 : 575 ≤ capacity ((575-3)^2) :=
  capacity_of_certificate 575 (marks base577 332928 7 136 575) (by decide +kernel)

private theorem order576 : 576 ≤ capacity ((576-3)^2) :=
  capacity_of_certificate 576 (marks base577 332928 7 296 576) (by decide +kernel)

private theorem order577 : 577 ≤ capacity ((577-3)^2) :=
  capacity_of_certificate 577 (marks base587 344568 5 295 577) (by decide +kernel)

private theorem order578 : 578 ≤ capacity ((578-3)^2) :=
  capacity_of_certificate 578 (marks base587 344568 11 72 578) (by decide +kernel)

private theorem order579 : 579 ≤ capacity ((579-3)^2) :=
  capacity_of_certificate 579 (marks base587 344568 11 72 579) (by decide +kernel)

theorem range568 (m : ℕ) (hl : 568 ≤ m) (hh : m ≤ 579) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e568 : m = 568
  · subst m; exact order568
  by_cases e569 : m = 569
  · subst m; exact order569
  by_cases e570 : m = 570
  · subst m; exact order570
  by_cases e571 : m = 571
  · subst m; exact order571
  by_cases e572 : m = 572
  · subst m; exact order572
  by_cases e573 : m = 573
  · subst m; exact order573
  by_cases e574 : m = 574
  · subst m; exact order574
  by_cases e575 : m = 575
  · subst m; exact order575
  by_cases e576 : m = 576
  · subst m; exact order576
  by_cases e577 : m = 577
  · subst m; exact order577
  by_cases e578 : m = 578
  · subst m; exact order578
  have e : m = 579 := by omega
  subst m
  exact order579

end W866.GainThree
