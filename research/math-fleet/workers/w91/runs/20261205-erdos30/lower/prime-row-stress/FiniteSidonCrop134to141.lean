import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.FiniteSidonFamily

open W91.FiniteSidonSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size134 : sizeBound 134 :=
  size_of_crop sourceQ139 134 1 85 sourceQ139_sidon
    (by rfl) (by decide +kernel)

theorem size135 : sizeBound 135 :=
  size_of_crop sourceQ139 135 0 0 sourceQ139_sidon
    (by rfl) (by decide +kernel)

theorem size136 : sizeBound 136 :=
  size_of_crop sourceQ139 136 0 0 sourceQ139_sidon
    (by rfl) (by decide +kernel)

theorem size137 : sizeBound 137 :=
  size_of_crop sourceQ139 137 0 0 sourceQ139_sidon
    (by rfl) (by decide +kernel)

theorem size138 : sizeBound 138 :=
  size_of_crop sourceQ139 138 1 85 sourceQ139_sidon
    (by rfl) (by decide +kernel)

theorem size139 : sizeBound 139 :=
  size_of_crop sourceQ139 139 0 0 sourceQ139_sidon
    (by rfl) (by decide +kernel)

theorem size140 : sizeBound 140 :=
  size_of_crop sourceM141 140 1 87 sourceM141_sidon
    (by rfl) (by decide +kernel)

theorem size141 : sizeBound 141 :=
  size_of_crop sourceM141 141 0 0 sourceM141_sidon
    (by rfl) (by decide +kernel)

theorem block134_141 (m : ℕ) (hl : 134 ≤ m) (hh : m ≤ 141) : sizeBound m := by
  interval_cases m
  · exact size134
  · exact size135
  · exact size136
  · exact size137
  · exact size138
  · exact size139
  · exact size140
  · exact size141

end W91.FiniteSidonFamily
