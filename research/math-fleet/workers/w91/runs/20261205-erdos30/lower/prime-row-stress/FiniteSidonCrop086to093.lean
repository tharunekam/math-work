import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.FiniteSidonFamily

open W91.FiniteSidonSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size86 : sizeBound 86 :=
  size_of_crop sourceQ89 86 0 0 sourceQ89_sidon
    (by rfl) (by decide +kernel)

theorem size87 : sizeBound 87 :=
  size_of_crop sourceQ89 87 0 0 sourceQ89_sidon
    (by rfl) (by decide +kernel)

theorem size88 : sizeBound 88 :=
  size_of_crop sourceQ89 88 1 26 sourceQ89_sidon
    (by rfl) (by decide +kernel)

theorem size89 : sizeBound 89 :=
  size_of_crop sourceQ89 89 0 0 sourceQ89_sidon
    (by rfl) (by decide +kernel)

theorem size90 : sizeBound 90 :=
  size_of_crop sourceQ97 90 5 659 sourceQ97_sidon
    (by rfl) (by decide +kernel)

theorem size91 : sizeBound 91 :=
  size_of_crop sourceQ97 91 5 659 sourceQ97_sidon
    (by rfl) (by decide +kernel)

theorem size92 : sizeBound 92 :=
  size_of_crop sourceQ97 92 5 659 sourceQ97_sidon
    (by rfl) (by decide +kernel)

theorem size93 : sizeBound 93 :=
  size_of_crop sourceQ97 93 3 307 sourceQ97_sidon
    (by rfl) (by decide +kernel)

theorem block86_93 (m : ℕ) (hl : 86 ≤ m) (hh : m ≤ 93) : sizeBound m := by
  interval_cases m
  · exact size86
  · exact size87
  · exact size88
  · exact size89
  · exact size90
  · exact size91
  · exact size92
  · exact size93

end W91.FiniteSidonFamily
