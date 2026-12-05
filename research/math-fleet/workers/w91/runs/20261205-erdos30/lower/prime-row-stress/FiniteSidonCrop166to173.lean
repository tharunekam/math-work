import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.FiniteSidonFamily

open W91.FiniteSidonSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size166 : sizeBound 166 :=
  size_of_crop sourceQ169 166 3 542 sourceQ169_sidon
    (by rfl) (by decide +kernel)

theorem size167 : sizeBound 167 :=
  size_of_crop sourceQ169 167 2 425 sourceQ169_sidon
    (by rfl) (by decide +kernel)

theorem size168 : sizeBound 168 :=
  size_of_crop sourceQ169 168 0 0 sourceQ169_sidon
    (by rfl) (by decide +kernel)

theorem size169 : sizeBound 169 :=
  size_of_crop sourceQ169 169 0 0 sourceQ169_sidon
    (by rfl) (by decide +kernel)

theorem size170 : sizeBound 170 :=
  size_of_crop sourceQ173 170 0 0 sourceQ173_sidon
    (by rfl) (by decide +kernel)

theorem size171 : sizeBound 171 :=
  size_of_crop sourceQ173 171 0 0 sourceQ173_sidon
    (by rfl) (by decide +kernel)

theorem size172 : sizeBound 172 :=
  size_of_crop sourceQ173 172 0 0 sourceQ173_sidon
    (by rfl) (by decide +kernel)

theorem size173 : sizeBound 173 :=
  size_of_crop sourceQ173 173 0 0 sourceQ173_sidon
    (by rfl) (by decide +kernel)

theorem block166_173 (m : ℕ) (hl : 166 ≤ m) (hh : m ≤ 173) : sizeBound m := by
  interval_cases m
  · exact size166
  · exact size167
  · exact size168
  · exact size169
  · exact size170
  · exact size171
  · exact size172
  · exact size173

end W91.FiniteSidonFamily
