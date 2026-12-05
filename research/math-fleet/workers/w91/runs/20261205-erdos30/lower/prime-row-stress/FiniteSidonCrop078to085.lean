import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.FiniteSidonFamily

open W91.FiniteSidonSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size78 : sizeBound 78 :=
  size_of_crop sourceQ83 78 5 653 sourceQ83_sidon
    (by rfl) (by decide +kernel)

theorem size79 : sizeBound 79 :=
  size_of_crop sourceQ83 79 4 601 sourceQ83_sidon
    (by rfl) (by decide +kernel)

theorem size80 : sizeBound 80 :=
  size_of_crop sourceQ83 80 3 364 sourceQ83_sidon
    (by rfl) (by decide +kernel)

theorem size81 : sizeBound 81 :=
  size_of_crop sourceQ83 81 2 184 sourceQ83_sidon
    (by rfl) (by decide +kernel)

theorem size82 : sizeBound 82 :=
  size_of_crop sourceQ83 82 1 64 sourceQ83_sidon
    (by rfl) (by decide +kernel)

theorem size83 : sizeBound 83 :=
  size_of_crop sourceQ83 83 0 0 sourceQ83_sidon
    (by rfl) (by decide +kernel)

theorem size84 : sizeBound 84 :=
  size_of_crop sourceM84 84 0 0 sourceM84_sidon
    (by rfl) (by decide +kernel)

theorem size85 : sizeBound 85 :=
  size_of_crop sourceM85 85 0 0 sourceM85_sidon
    (by rfl) (by decide +kernel)

theorem block78_85 (m : ℕ) (hl : 78 ≤ m) (hh : m ≤ 85) : sizeBound m := by
  interval_cases m
  · exact size78
  · exact size79
  · exact size80
  · exact size81
  · exact size82
  · exact size83
  · exact size84
  · exact size85

end W91.FiniteSidonFamily
