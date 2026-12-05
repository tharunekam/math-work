import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.FiniteSidonFamily

open W91.FiniteSidonSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size22 : sizeBound 22 :=
  size_of_crop sourceQ23 22 0 0 sourceQ23_sidon
    (by rfl) (by decide +kernel)

theorem size23 : sizeBound 23 :=
  size_of_crop sourceQ23 23 0 0 sourceQ23_sidon
    (by rfl) (by decide +kernel)

theorem size24 : sizeBound 24 :=
  size_of_crop sourceQ27 24 2 79 sourceQ27_sidon
    (by rfl) (by decide +kernel)

theorem size25 : sizeBound 25 :=
  size_of_crop sourceQ27 25 2 79 sourceQ27_sidon
    (by rfl) (by decide +kernel)

theorem size26 : sizeBound 26 :=
  size_of_crop sourceQ27 26 0 0 sourceQ27_sidon
    (by rfl) (by decide +kernel)

theorem size27 : sizeBound 27 :=
  size_of_crop sourceQ27 27 0 0 sourceQ27_sidon
    (by rfl) (by decide +kernel)

theorem size28 : sizeBound 28 :=
  size_of_crop sourceQ31 28 3 104 sourceQ31_sidon
    (by rfl) (by decide +kernel)

theorem size29 : sizeBound 29 :=
  size_of_crop sourceQ31 29 1 39 sourceQ31_sidon
    (by rfl) (by decide +kernel)

theorem block22_29 (m : ℕ) (hl : 22 ≤ m) (hh : m ≤ 29) : sizeBound m := by
  interval_cases m
  · exact size22
  · exact size23
  · exact size24
  · exact size25
  · exact size26
  · exact size27
  · exact size28
  · exact size29

end W91.FiniteSidonFamily
