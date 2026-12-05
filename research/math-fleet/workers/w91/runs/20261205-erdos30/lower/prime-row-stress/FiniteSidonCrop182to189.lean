import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.FiniteSidonFamily

open W91.FiniteSidonSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size182 : sizeBound 182 :=
  size_of_crop sourceQ191 182 4 925 sourceQ191_sidon
    (by rfl) (by decide +kernel)

theorem size183 : sizeBound 183 :=
  size_of_crop sourceQ191 183 3 854 sourceQ191_sidon
    (by rfl) (by decide +kernel)

theorem size184 : sizeBound 184 :=
  size_of_crop sourceQ191 184 3 854 sourceQ191_sidon
    (by rfl) (by decide +kernel)

theorem size185 : sizeBound 185 :=
  size_of_crop sourceQ191 185 1 171 sourceQ191_sidon
    (by rfl) (by decide +kernel)

theorem size186 : sizeBound 186 :=
  size_of_crop sourceQ191 186 0 0 sourceQ191_sidon
    (by rfl) (by decide +kernel)

theorem size187 : sizeBound 187 :=
  size_of_crop sourceQ191 187 0 0 sourceQ191_sidon
    (by rfl) (by decide +kernel)

theorem size188 : sizeBound 188 :=
  size_of_crop sourceQ191 188 0 0 sourceQ191_sidon
    (by rfl) (by decide +kernel)

theorem size189 : sizeBound 189 :=
  size_of_crop sourceQ191 189 1 171 sourceQ191_sidon
    (by rfl) (by decide +kernel)

theorem block182_189 (m : ℕ) (hl : 182 ≤ m) (hh : m ≤ 189) : sizeBound m := by
  interval_cases m
  · exact size182
  · exact size183
  · exact size184
  · exact size185
  · exact size186
  · exact size187
  · exact size188
  · exact size189

end W91.FiniteSidonFamily
