import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.FiniteSidonFamily

open W91.FiniteSidonSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size102 : sizeBound 102 :=
  size_of_crop sourceQ103 102 1 71 sourceQ103_sidon
    (by rfl) (by decide +kernel)

theorem size103 : sizeBound 103 :=
  size_of_crop sourceQ103 103 0 0 sourceQ103_sidon
    (by rfl) (by decide +kernel)

theorem size104 : sizeBound 104 :=
  size_of_crop sourceQ113 104 1 121 sourceQ113_sidon
    (by rfl) (by decide +kernel)

theorem size105 : sizeBound 105 :=
  size_of_crop sourceQ113 105 1 121 sourceQ113_sidon
    (by rfl) (by decide +kernel)

theorem size106 : sizeBound 106 :=
  size_of_crop sourceQ113 106 0 0 sourceQ113_sidon
    (by rfl) (by decide +kernel)

theorem size107 : sizeBound 107 :=
  size_of_crop sourceQ113 107 1 121 sourceQ113_sidon
    (by rfl) (by decide +kernel)

theorem size108 : sizeBound 108 :=
  size_of_crop sourceQ113 108 1 121 sourceQ113_sidon
    (by rfl) (by decide +kernel)

theorem size109 : sizeBound 109 :=
  size_of_crop sourceQ113 109 0 0 sourceQ113_sidon
    (by rfl) (by decide +kernel)

theorem block102_109 (m : ℕ) (hl : 102 ≤ m) (hh : m ≤ 109) : sizeBound m := by
  interval_cases m
  · exact size102
  · exact size103
  · exact size104
  · exact size105
  · exact size106
  · exact size107
  · exact size108
  · exact size109

end W91.FiniteSidonFamily
