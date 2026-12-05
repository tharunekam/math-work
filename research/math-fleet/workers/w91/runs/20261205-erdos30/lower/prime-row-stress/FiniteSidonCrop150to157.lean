import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.FiniteSidonFamily

open W91.FiniteSidonSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size150 : sizeBound 150 :=
  size_of_crop sourceQ151 150 1 57 sourceQ151_sidon
    (by rfl) (by decide +kernel)

theorem size151 : sizeBound 151 :=
  size_of_crop sourceQ151 151 0 0 sourceQ151_sidon
    (by rfl) (by decide +kernel)

theorem size152 : sizeBound 152 :=
  size_of_crop sourceQ157 152 5 1492 sourceQ157_sidon
    (by rfl) (by decide +kernel)

theorem size153 : sizeBound 153 :=
  size_of_crop sourceQ157 153 4 1288 sourceQ157_sidon
    (by rfl) (by decide +kernel)

theorem size154 : sizeBound 154 :=
  size_of_crop sourceQ157 154 3 845 sourceQ157_sidon
    (by rfl) (by decide +kernel)

theorem size155 : sizeBound 155 :=
  size_of_crop sourceQ157 155 2 670 sourceQ157_sidon
    (by rfl) (by decide +kernel)

theorem size156 : sizeBound 156 :=
  size_of_crop sourceQ157 156 1 380 sourceQ157_sidon
    (by rfl) (by decide +kernel)

theorem size157 : sizeBound 157 :=
  size_of_crop sourceQ157 157 0 0 sourceQ157_sidon
    (by rfl) (by decide +kernel)

theorem block150_157 (m : ℕ) (hl : 150 ≤ m) (hh : m ≤ 157) : sizeBound m := by
  interval_cases m
  · exact size150
  · exact size151
  · exact size152
  · exact size153
  · exact size154
  · exact size155
  · exact size156
  · exact size157

end W91.FiniteSidonFamily
