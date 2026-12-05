import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.FiniteSidonFamily

open W91.FiniteSidonSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size198 : sizeBound 198 :=
  size_of_crop sourceQ199 198 1 39 sourceQ199_sidon
    (by rfl) (by decide +kernel)

theorem size199 : sizeBound 199 :=
  size_of_crop sourceQ199 199 0 0 sourceQ199_sidon
    (by rfl) (by decide +kernel)

theorem block198_199 (m : ℕ) (hl : 198 ≤ m) (hh : m ≤ 199) : sizeBound m := by
  interval_cases m
  · exact size198
  · exact size199

end W91.FiniteSidonFamily
