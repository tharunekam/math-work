import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.FiniteSidonFamily

open W91.FiniteSidonSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size174 : sizeBound 174 :=
  size_of_crop sourceQ181 174 6 1923 sourceQ181_sidon
    (by rfl) (by decide +kernel)

theorem size175 : sizeBound 175 :=
  size_of_crop sourceQ181 175 6 1923 sourceQ181_sidon
    (by rfl) (by decide +kernel)

theorem size176 : sizeBound 176 :=
  size_of_crop sourceQ181 176 4 1004 sourceQ181_sidon
    (by rfl) (by decide +kernel)

theorem size177 : sizeBound 177 :=
  size_of_crop sourceQ181 177 4 1004 sourceQ181_sidon
    (by rfl) (by decide +kernel)

theorem size178 : sizeBound 178 :=
  size_of_crop sourceQ181 178 2 632 sourceQ181_sidon
    (by rfl) (by decide +kernel)

theorem size179 : sizeBound 179 :=
  size_of_crop sourceQ181 179 2 632 sourceQ181_sidon
    (by rfl) (by decide +kernel)

theorem size180 : sizeBound 180 :=
  size_of_crop sourceQ181 180 0 0 sourceQ181_sidon
    (by rfl) (by decide +kernel)

theorem size181 : sizeBound 181 :=
  size_of_crop sourceQ181 181 0 0 sourceQ181_sidon
    (by rfl) (by decide +kernel)

theorem block174_181 (m : ℕ) (hl : 174 ≤ m) (hh : m ≤ 181) : sizeBound m := by
  interval_cases m
  · exact size174
  · exact size175
  · exact size176
  · exact size177
  · exact size178
  · exact size179
  · exact size180
  · exact size181

end W91.FiniteSidonFamily
