import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.FiniteSidonFamily

open W91.FiniteSidonSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size70 : sizeBound 70 :=
  size_of_crop sourceQ73 70 2 116 sourceQ73_sidon
    (by rfl) (by decide +kernel)

theorem size71 : sizeBound 71 :=
  size_of_crop sourceQ73 71 0 0 sourceQ73_sidon
    (by rfl) (by decide +kernel)

theorem size72 : sizeBound 72 :=
  size_of_crop sourceQ73 72 0 0 sourceQ73_sidon
    (by rfl) (by decide +kernel)

theorem size73 : sizeBound 73 :=
  size_of_crop sourceQ73 73 0 0 sourceQ73_sidon
    (by rfl) (by decide +kernel)

theorem size74 : sizeBound 74 :=
  size_of_crop sourceQ83 74 9 1009 sourceQ83_sidon
    (by rfl) (by decide +kernel)

theorem size75 : sizeBound 75 :=
  size_of_crop sourceQ83 75 8 926 sourceQ83_sidon
    (by rfl) (by decide +kernel)

theorem size76 : sizeBound 76 :=
  size_of_crop sourceQ83 76 7 696 sourceQ83_sidon
    (by rfl) (by decide +kernel)

theorem size77 : sizeBound 77 :=
  size_of_crop sourceQ83 77 6 669 sourceQ83_sidon
    (by rfl) (by decide +kernel)

theorem block70_77 (m : ℕ) (hl : 70 ≤ m) (hh : m ≤ 77) : sizeBound m := by
  interval_cases m
  · exact size70
  · exact size71
  · exact size72
  · exact size73
  · exact size74
  · exact size75
  · exact size76
  · exact size77

end W91.FiniteSidonFamily
