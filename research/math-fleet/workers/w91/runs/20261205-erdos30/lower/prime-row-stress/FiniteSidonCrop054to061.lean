import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.FiniteSidonFamily

open W91.FiniteSidonSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size54 : sizeBound 54 :=
  size_of_crop sourceQ59 54 5 304 sourceQ59_sidon
    (by rfl) (by decide +kernel)

theorem size55 : sizeBound 55 :=
  size_of_crop sourceQ59 55 0 0 sourceQ59_sidon
    (by rfl) (by decide +kernel)

theorem size56 : sizeBound 56 :=
  size_of_crop sourceQ59 56 3 186 sourceQ59_sidon
    (by rfl) (by decide +kernel)

theorem size57 : sizeBound 57 :=
  size_of_crop sourceQ59 57 2 140 sourceQ59_sidon
    (by rfl) (by decide +kernel)

theorem size58 : sizeBound 58 :=
  size_of_crop sourceQ59 58 1 32 sourceQ59_sidon
    (by rfl) (by decide +kernel)

theorem size59 : sizeBound 59 :=
  size_of_crop sourceQ59 59 0 0 sourceQ59_sidon
    (by rfl) (by decide +kernel)

theorem size60 : sizeBound 60 :=
  size_of_crop sourceQ67 60 0 0 sourceQ67_sidon
    (by rfl) (by decide +kernel)

theorem size61 : sizeBound 61 :=
  size_of_crop sourceQ67 61 0 0 sourceQ67_sidon
    (by rfl) (by decide +kernel)

theorem block54_61 (m : ℕ) (hl : 54 ≤ m) (hh : m ≤ 61) : sizeBound m := by
  interval_cases m
  · exact size54
  · exact size55
  · exact size56
  · exact size57
  · exact size58
  · exact size59
  · exact size60
  · exact size61

end W91.FiniteSidonFamily
