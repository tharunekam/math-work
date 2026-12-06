import GainBases1013

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order1024 : 1024 ≤ capacity ((1024-3)^2) :=
  capacity_of_certificate 1024 (marks base1033 1067088 5 556 1024) (by decide +kernel)

private theorem order1025 : 1025 ≤ capacity ((1025-3)^2) :=
  capacity_of_certificate 1025 (marks base1033 1067088 5 556 1025) (by decide +kernel)

private theorem order1026 : 1026 ≤ capacity ((1026-3)^2) :=
  capacity_of_certificate 1026 (marks base1033 1067088 5 555 1026) (by decide +kernel)

theorem range1024 (m : ℕ) (hl : 1024 ≤ m) (hh : m ≤ 1026) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e1024 : m = 1024
  · subst m; exact order1024
  by_cases e1025 : m = 1025
  · subst m; exact order1025
  have e : m = 1026 := by omega
  subst m
  exact order1026

end W866.GainThree
