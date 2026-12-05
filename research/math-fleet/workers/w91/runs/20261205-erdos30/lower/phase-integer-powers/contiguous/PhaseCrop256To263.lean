import PhaseCropSources01
import PhaseCropSources02
import PhaseCropSources03
import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.PhaseArchive.Crops

open W91.FiniteSidonFamily W91.PhaseArchive.CropSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size256 : sizeBound 256 :=
  size_of_crop q256d13c107 256 0 0 q256d13c107_sidon
    (by rfl) (by decide +kernel)

theorem size257 : sizeBound 257 :=
  size_of_crop q257d1c0 257 0 0 q257d1c0_sidon
    (by rfl) (by decide +kernel)

theorem size258 : sizeBound 258 :=
  size_of_crop q269d11c155 258 5 3519 q269d11c155_sidon
    (by rfl) (by decide +kernel)

theorem size259 : sizeBound 259 :=
  size_of_crop q269d11c155 259 5 3519 q269d11c155_sidon
    (by rfl) (by decide +kernel)

theorem size260 : sizeBound 260 :=
  size_of_crop q269d11c155 260 5 3519 q269d11c155_sidon
    (by rfl) (by decide +kernel)

theorem size261 : sizeBound 261 :=
  size_of_crop q269d11c155 261 5 3519 q269d11c155_sidon
    (by rfl) (by decide +kernel)

theorem size262 : sizeBound 262 :=
  size_of_crop q269d11c155 262 6 3585 q269d11c155_sidon
    (by rfl) (by decide +kernel)

theorem size263 : sizeBound 263 :=
  size_of_crop q269d11c155 263 5 3519 q269d11c155_sidon
    (by rfl) (by decide +kernel)

theorem block256_263 (m : ℕ) (hl : 256 ≤ m) (hh : m ≤ 263) : sizeBound m := by
  interval_cases m
  · exact size256
  · exact size257
  · exact size258
  · exact size259
  · exact size260
  · exact size261
  · exact size262
  · exact size263

end W91.PhaseArchive.Crops
