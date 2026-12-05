import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.FiniteSidonFamily

open W91.FiniteSidonSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size6 : sizeBound 6 :=
  size_of_crop sourceM6 6 0 0 sourceM6_sidon
    (by rfl) (by decide +kernel)

theorem size7 : sizeBound 7 :=
  size_of_crop sourceQ7 7 0 0 sourceQ7_sidon
    (by rfl) (by decide +kernel)

theorem size8 : sizeBound 8 :=
  size_of_crop sourceQ8 8 0 0 sourceQ8_sidon
    (by rfl) (by decide +kernel)

theorem size9 : sizeBound 9 :=
  size_of_crop sourceQ9 9 0 0 sourceQ9_sidon
    (by rfl) (by decide +kernel)

theorem size10 : sizeBound 10 :=
  size_of_crop sourceQ11 10 0 0 sourceQ11_sidon
    (by rfl) (by decide +kernel)

theorem size11 : sizeBound 11 :=
  size_of_crop sourceQ11 11 0 0 sourceQ11_sidon
    (by rfl) (by decide +kernel)

theorem size12 : sizeBound 12 :=
  size_of_crop sourceQ13 12 0 0 sourceQ13_sidon
    (by rfl) (by decide +kernel)

theorem size13 : sizeBound 13 :=
  size_of_crop sourceQ13 13 0 0 sourceQ13_sidon
    (by rfl) (by decide +kernel)

theorem block6_13 (m : ℕ) (hl : 6 ≤ m) (hh : m ≤ 13) : sizeBound m := by
  interval_cases m
  · exact size6
  · exact size7
  · exact size8
  · exact size9
  · exact size10
  · exact size11
  · exact size12
  · exact size13

end W91.FiniteSidonFamily
