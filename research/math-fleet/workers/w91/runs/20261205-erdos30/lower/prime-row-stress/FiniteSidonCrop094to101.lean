import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.FiniteSidonFamily

open W91.FiniteSidonSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size94 : sizeBound 94 :=
  size_of_crop sourceQ97 94 0 0 sourceQ97_sidon
    (by rfl) (by decide +kernel)

theorem size95 : sizeBound 95 :=
  size_of_crop sourceQ97 95 0 0 sourceQ97_sidon
    (by rfl) (by decide +kernel)

theorem size96 : sizeBound 96 :=
  size_of_crop sourceQ97 96 0 0 sourceQ97_sidon
    (by rfl) (by decide +kernel)

theorem size97 : sizeBound 97 :=
  size_of_crop sourceQ97 97 0 0 sourceQ97_sidon
    (by rfl) (by decide +kernel)

theorem size98 : sizeBound 98 :=
  size_of_crop sourceQ103 98 4 657 sourceQ103_sidon
    (by rfl) (by decide +kernel)

theorem size99 : sizeBound 99 :=
  size_of_crop sourceQ103 99 4 657 sourceQ103_sidon
    (by rfl) (by decide +kernel)

theorem size100 : sizeBound 100 :=
  size_of_crop sourceQ103 100 3 381 sourceQ103_sidon
    (by rfl) (by decide +kernel)

theorem size101 : sizeBound 101 :=
  size_of_crop sourceQ103 101 2 308 sourceQ103_sidon
    (by rfl) (by decide +kernel)

theorem block94_101 (m : ℕ) (hl : 94 ≤ m) (hh : m ≤ 101) : sizeBound m := by
  interval_cases m
  · exact size94
  · exact size95
  · exact size96
  · exact size97
  · exact size98
  · exact size99
  · exact size100
  · exact size101

end W91.FiniteSidonFamily
