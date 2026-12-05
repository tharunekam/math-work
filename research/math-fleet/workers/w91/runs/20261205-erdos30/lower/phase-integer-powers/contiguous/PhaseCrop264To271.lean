import PhaseCropSources02
import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.PhaseArchive.Crops

open W91.FiniteSidonFamily W91.PhaseArchive.CropSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size264 : sizeBound 264 :=
  size_of_crop q269d11c155 264 5 3519 q269d11c155_sidon
    (by rfl) (by decide +kernel)

theorem size265 : sizeBound 265 :=
  size_of_crop q269d11c155 265 3 1994 q269d11c155_sidon
    (by rfl) (by decide +kernel)

theorem size266 : sizeBound 266 :=
  size_of_crop q269d11c155 266 3 1994 q269d11c155_sidon
    (by rfl) (by decide +kernel)

theorem size267 : sizeBound 267 :=
  size_of_crop q269d11c155 267 2 1325 q269d11c155_sidon
    (by rfl) (by decide +kernel)

theorem size268 : sizeBound 268 :=
  size_of_crop q269d11c155 268 0 0 q269d11c155_sidon
    (by rfl) (by decide +kernel)

theorem size269 : sizeBound 269 :=
  size_of_crop q281d11c264 269 7 4960 q281d11c264_sidon
    (by rfl) (by decide +kernel)

theorem size270 : sizeBound 270 :=
  size_of_crop q281d11c264 270 7 4960 q281d11c264_sidon
    (by rfl) (by decide +kernel)

theorem size271 : sizeBound 271 :=
  size_of_crop q281d11c264 271 9 5116 q281d11c264_sidon
    (by rfl) (by decide +kernel)

theorem block264_271 (m : ℕ) (hl : 264 ≤ m) (hh : m ≤ 271) : sizeBound m := by
  interval_cases m
  · exact size264
  · exact size265
  · exact size266
  · exact size267
  · exact size268
  · exact size269
  · exact size270
  · exact size271

end W91.PhaseArchive.Crops
