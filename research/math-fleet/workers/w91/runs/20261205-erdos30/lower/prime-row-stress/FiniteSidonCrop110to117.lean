import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.FiniteSidonFamily

open W91.FiniteSidonSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size110 : sizeBound 110 :=
  size_of_crop sourceQ113 110 0 0 sourceQ113_sidon
    (by rfl) (by decide +kernel)

theorem size111 : sizeBound 111 :=
  size_of_crop sourceQ113 111 1 121 sourceQ113_sidon
    (by rfl) (by decide +kernel)

theorem size112 : sizeBound 112 :=
  size_of_crop sourceQ113 112 1 121 sourceQ113_sidon
    (by rfl) (by decide +kernel)

theorem size113 : sizeBound 113 :=
  size_of_crop sourceQ113 113 0 0 sourceQ113_sidon
    (by rfl) (by decide +kernel)

theorem size114 : sizeBound 114 :=
  size_of_crop sourceM115 114 0 0 sourceM115_sidon
    (by rfl) (by decide +kernel)

theorem size115 : sizeBound 115 :=
  size_of_crop sourceM115 115 0 0 sourceM115_sidon
    (by rfl) (by decide +kernel)

theorem size116 : sizeBound 116 :=
  size_of_crop sourceQ121 116 0 0 sourceQ121_sidon
    (by rfl) (by decide +kernel)

theorem size117 : sizeBound 117 :=
  size_of_crop sourceQ128 117 4 457 sourceQ128_sidon
    (by rfl) (by decide +kernel)

theorem block110_117 (m : ℕ) (hl : 110 ≤ m) (hh : m ≤ 117) : sizeBound m := by
  interval_cases m
  · exact size110
  · exact size111
  · exact size112
  · exact size113
  · exact size114
  · exact size115
  · exact size116
  · exact size117

end W91.FiniteSidonFamily
