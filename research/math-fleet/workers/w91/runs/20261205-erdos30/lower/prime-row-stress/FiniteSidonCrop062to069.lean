import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.FiniteSidonFamily

open W91.FiniteSidonSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size62 : sizeBound 62 :=
  size_of_crop sourceQ67 62 0 0 sourceQ67_sidon
    (by rfl) (by decide +kernel)

theorem size63 : sizeBound 63 :=
  size_of_crop sourceQ67 63 0 0 sourceQ67_sidon
    (by rfl) (by decide +kernel)

theorem size64 : sizeBound 64 :=
  size_of_crop sourceQ67 64 0 0 sourceQ67_sidon
    (by rfl) (by decide +kernel)

theorem size65 : sizeBound 65 :=
  size_of_crop sourceQ67 65 0 0 sourceQ67_sidon
    (by rfl) (by decide +kernel)

theorem size66 : sizeBound 66 :=
  size_of_crop sourceQ67 66 0 0 sourceQ67_sidon
    (by rfl) (by decide +kernel)

theorem size67 : sizeBound 67 :=
  size_of_crop sourceQ67 67 0 0 sourceQ67_sidon
    (by rfl) (by decide +kernel)

theorem size68 : sizeBound 68 :=
  size_of_crop sourceQ73 68 0 0 sourceQ73_sidon
    (by rfl) (by decide +kernel)

theorem size69 : sizeBound 69 :=
  size_of_crop sourceQ73 69 0 0 sourceQ73_sidon
    (by rfl) (by decide +kernel)

theorem block62_69 (m : ℕ) (hl : 62 ≤ m) (hh : m ≤ 69) : sizeBound m := by
  interval_cases m
  · exact size62
  · exact size63
  · exact size64
  · exact size65
  · exact size66
  · exact size67
  · exact size68
  · exact size69

end W91.FiniteSidonFamily
