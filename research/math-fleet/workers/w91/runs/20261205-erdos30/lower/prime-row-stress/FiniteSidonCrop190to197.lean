import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.FiniteSidonFamily

open W91.FiniteSidonSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size190 : sizeBound 190 :=
  size_of_crop sourceQ191 190 0 0 sourceQ191_sidon
    (by rfl) (by decide +kernel)

theorem size191 : sizeBound 191 :=
  size_of_crop sourceQ191 191 0 0 sourceQ191_sidon
    (by rfl) (by decide +kernel)

theorem size192 : sizeBound 192 :=
  size_of_crop sourceQ199 192 0 0 sourceQ199_sidon
    (by rfl) (by decide +kernel)

theorem size193 : sizeBound 193 :=
  size_of_crop sourceQ199 193 0 0 sourceQ199_sidon
    (by rfl) (by decide +kernel)

theorem size194 : sizeBound 194 :=
  size_of_crop sourceQ199 194 0 0 sourceQ199_sidon
    (by rfl) (by decide +kernel)

theorem size195 : sizeBound 195 :=
  size_of_crop sourceQ199 195 0 0 sourceQ199_sidon
    (by rfl) (by decide +kernel)

theorem size196 : sizeBound 196 :=
  size_of_crop sourceQ199 196 3 177 sourceQ199_sidon
    (by rfl) (by decide +kernel)

theorem size197 : sizeBound 197 :=
  size_of_crop sourceQ199 197 2 133 sourceQ199_sidon
    (by rfl) (by decide +kernel)

theorem block190_197 (m : ℕ) (hl : 190 ≤ m) (hh : m ≤ 197) : sizeBound m := by
  interval_cases m
  · exact size190
  · exact size191
  · exact size192
  · exact size193
  · exact size194
  · exact size195
  · exact size196
  · exact size197

end W91.FiniteSidonFamily
