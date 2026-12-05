import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.FiniteSidonFamily

open W91.FiniteSidonSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size126 : sizeBound 126 :=
  size_of_crop sourceQ128 126 0 0 sourceQ128_sidon
    (by rfl) (by decide +kernel)

theorem size127 : sizeBound 127 :=
  size_of_crop sourceQ128 127 0 0 sourceQ128_sidon
    (by rfl) (by decide +kernel)

theorem size128 : sizeBound 128 :=
  size_of_crop sourceQ128 128 0 0 sourceQ128_sidon
    (by rfl) (by decide +kernel)

theorem size129 : sizeBound 129 :=
  size_of_crop sourceQ131 129 2 335 sourceQ131_sidon
    (by rfl) (by decide +kernel)

theorem size130 : sizeBound 130 :=
  size_of_crop sourceQ131 130 0 0 sourceQ131_sidon
    (by rfl) (by decide +kernel)

theorem size131 : sizeBound 131 :=
  size_of_crop sourceQ131 131 0 0 sourceQ131_sidon
    (by rfl) (by decide +kernel)

theorem size132 : sizeBound 132 :=
  size_of_crop sourceQ139 132 0 0 sourceQ139_sidon
    (by rfl) (by decide +kernel)

theorem size133 : sizeBound 133 :=
  size_of_crop sourceQ139 133 0 0 sourceQ139_sidon
    (by rfl) (by decide +kernel)

theorem block126_133 (m : ℕ) (hl : 126 ≤ m) (hh : m ≤ 133) : sizeBound m := by
  interval_cases m
  · exact size126
  · exact size127
  · exact size128
  · exact size129
  · exact size130
  · exact size131
  · exact size132
  · exact size133

end W91.FiniteSidonFamily
