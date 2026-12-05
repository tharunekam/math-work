import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.FiniteSidonFamily

open W91.FiniteSidonSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size142 : sizeBound 142 :=
  size_of_crop sourceQ151 142 0 0 sourceQ151_sidon
    (by rfl) (by decide +kernel)

theorem size143 : sizeBound 143 :=
  size_of_crop sourceQ151 143 0 0 sourceQ151_sidon
    (by rfl) (by decide +kernel)

theorem size144 : sizeBound 144 :=
  size_of_crop sourceQ151 144 0 0 sourceQ151_sidon
    (by rfl) (by decide +kernel)

theorem size145 : sizeBound 145 :=
  size_of_crop sourceQ151 145 0 0 sourceQ151_sidon
    (by rfl) (by decide +kernel)

theorem size146 : sizeBound 146 :=
  size_of_crop sourceQ151 146 0 0 sourceQ151_sidon
    (by rfl) (by decide +kernel)

theorem size147 : sizeBound 147 :=
  size_of_crop sourceQ151 147 4 617 sourceQ151_sidon
    (by rfl) (by decide +kernel)

theorem size148 : sizeBound 148 :=
  size_of_crop sourceQ151 148 0 0 sourceQ151_sidon
    (by rfl) (by decide +kernel)

theorem size149 : sizeBound 149 :=
  size_of_crop sourceQ151 149 2 231 sourceQ151_sidon
    (by rfl) (by decide +kernel)

theorem block142_149 (m : ℕ) (hl : 142 ≤ m) (hh : m ≤ 149) : sizeBound m := by
  interval_cases m
  · exact size142
  · exact size143
  · exact size144
  · exact size145
  · exact size146
  · exact size147
  · exact size148
  · exact size149

end W91.FiniteSidonFamily
