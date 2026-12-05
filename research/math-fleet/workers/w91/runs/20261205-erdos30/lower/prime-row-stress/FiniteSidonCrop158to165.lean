import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.FiniteSidonFamily

open W91.FiniteSidonSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size158 : sizeBound 158 :=
  size_of_crop sourceQ169 158 11 2184 sourceQ169_sidon
    (by rfl) (by decide +kernel)

theorem size159 : sizeBound 159 :=
  size_of_crop sourceQ169 159 10 1993 sourceQ169_sidon
    (by rfl) (by decide +kernel)

theorem size160 : sizeBound 160 :=
  size_of_crop sourceQ169 160 9 1855 sourceQ169_sidon
    (by rfl) (by decide +kernel)

theorem size161 : sizeBound 161 :=
  size_of_crop sourceQ169 161 8 1665 sourceQ169_sidon
    (by rfl) (by decide +kernel)

theorem size162 : sizeBound 162 :=
  size_of_crop sourceQ169 162 7 1519 sourceQ169_sidon
    (by rfl) (by decide +kernel)

theorem size163 : sizeBound 163 :=
  size_of_crop sourceQ169 163 6 1379 sourceQ169_sidon
    (by rfl) (by decide +kernel)

theorem size164 : sizeBound 164 :=
  size_of_crop sourceQ169 164 4 767 sourceQ169_sidon
    (by rfl) (by decide +kernel)

theorem size165 : sizeBound 165 :=
  size_of_crop sourceQ169 165 4 767 sourceQ169_sidon
    (by rfl) (by decide +kernel)

theorem block158_165 (m : ℕ) (hl : 158 ≤ m) (hh : m ≤ 165) : sizeBound m := by
  interval_cases m
  · exact size158
  · exact size159
  · exact size160
  · exact size161
  · exact size162
  · exact size163
  · exact size164
  · exact size165

end W91.FiniteSidonFamily
