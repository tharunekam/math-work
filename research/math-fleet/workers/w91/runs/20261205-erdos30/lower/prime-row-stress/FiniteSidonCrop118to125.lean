import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.FiniteSidonFamily

open W91.FiniteSidonSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size118 : sizeBound 118 :=
  size_of_crop sourceQ121 118 0 0 sourceQ121_sidon
    (by rfl) (by decide +kernel)

theorem size119 : sizeBound 119 :=
  size_of_crop sourceQ121 119 1 11 sourceQ121_sidon
    (by rfl) (by decide +kernel)

theorem size120 : sizeBound 120 :=
  size_of_crop sourceQ121 120 0 0 sourceQ121_sidon
    (by rfl) (by decide +kernel)

theorem size121 : sizeBound 121 :=
  size_of_crop sourceQ121 121 0 0 sourceQ121_sidon
    (by rfl) (by decide +kernel)

theorem size122 : sizeBound 122 :=
  size_of_crop sourceQ128 122 0 0 sourceQ128_sidon
    (by rfl) (by decide +kernel)

theorem size123 : sizeBound 123 :=
  size_of_crop sourceQ128 123 0 0 sourceQ128_sidon
    (by rfl) (by decide +kernel)

theorem size124 : sizeBound 124 :=
  size_of_crop sourceQ128 124 3 393 sourceQ128_sidon
    (by rfl) (by decide +kernel)

theorem size125 : sizeBound 125 :=
  size_of_crop sourceQ128 125 0 0 sourceQ128_sidon
    (by rfl) (by decide +kernel)

theorem block118_125 (m : ℕ) (hl : 118 ≤ m) (hh : m ≤ 125) : sizeBound m := by
  interval_cases m
  · exact size118
  · exact size119
  · exact size120
  · exact size121
  · exact size122
  · exact size123
  · exact size124
  · exact size125

end W91.FiniteSidonFamily
