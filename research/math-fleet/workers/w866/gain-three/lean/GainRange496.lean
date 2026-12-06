import GainBases463

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order496 : 496 ≤ capacity ((496-3)^2) :=
  capacity_of_certificate 496 (marks base503 253008 5 175 496) (by decide +kernel)

private theorem order497 : 497 ≤ capacity ((497-3)^2) :=
  capacity_of_certificate 497 (marks base503 253008 5 175 497) (by decide +kernel)

private theorem order498 : 498 ≤ capacity ((498-3)^2) :=
  capacity_of_certificate 498 (marks base503 253008 1 346 498) (by decide +kernel)

private theorem order499 : 499 ≤ capacity ((499-3)^2) :=
  capacity_of_certificate 499 (marks base503 253008 1 345 499) (by decide +kernel)

private theorem order500 : 500 ≤ capacity ((500-3)^2) :=
  capacity_of_certificate 500 (marks base503 253008 1 344 500) (by decide +kernel)

private theorem order501 : 501 ≤ capacity ((501-3)^2) :=
  capacity_of_certificate 501 (marks base503 253008 1 198 501) (by decide +kernel)

private theorem order502 : 502 ≤ capacity ((502-3)^2) :=
  capacity_of_certificate 502 (marks base503 253008 1 198 502) (by decide +kernel)

private theorem order503 : 503 ≤ capacity ((503-3)^2) :=
  capacity_of_certificate 503 (marks base503 253008 5 172 503) (by decide +kernel)

private theorem order504 : 504 ≤ capacity ((504-3)^2) :=
  capacity_of_certificate 504 (marks base509 259080 7 85 504) (by decide +kernel)

private theorem order505 : 505 ≤ capacity ((505-3)^2) :=
  capacity_of_certificate 505 (marks base509 259080 13 17 505) (by decide +kernel)

private theorem order506 : 506 ≤ capacity ((506-3)^2) :=
  capacity_of_certificate 506 (marks base509 259080 1 302 506) (by decide +kernel)

private theorem order507 : 507 ≤ capacity ((507-3)^2) :=
  capacity_of_certificate 507 (marks base509 259080 1 304 507) (by decide +kernel)

theorem range496 (m : ℕ) (hl : 496 ≤ m) (hh : m ≤ 507) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e496 : m = 496
  · subst m; exact order496
  by_cases e497 : m = 497
  · subst m; exact order497
  by_cases e498 : m = 498
  · subst m; exact order498
  by_cases e499 : m = 499
  · subst m; exact order499
  by_cases e500 : m = 500
  · subst m; exact order500
  by_cases e501 : m = 501
  · subst m; exact order501
  by_cases e502 : m = 502
  · subst m; exact order502
  by_cases e503 : m = 503
  · subst m; exact order503
  by_cases e504 : m = 504
  · subst m; exact order504
  by_cases e505 : m = 505
  · subst m; exact order505
  by_cases e506 : m = 506
  · subst m; exact order506
  have e : m = 507 := by omega
  subst m
  exact order507

end W866.GainThree
