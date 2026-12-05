import PhaseCropSources02
import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.PhaseArchive.Crops

open W91.FiniteSidonFamily W91.PhaseArchive.CropSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size272 : sizeBound 272 :=
  size_of_crop q281d11c264 272 8 5084 q281d11c264_sidon
    (by rfl) (by decide +kernel)

theorem size273 : sizeBound 273 :=
  size_of_crop q281d11c264 273 7 4960 q281d11c264_sidon
    (by rfl) (by decide +kernel)

theorem size274 : sizeBound 274 :=
  size_of_crop q281d11c264 274 7 4960 q281d11c264_sidon
    (by rfl) (by decide +kernel)

theorem size275 : sizeBound 275 :=
  size_of_crop q281d11c264 275 6 4459 q281d11c264_sidon
    (by rfl) (by decide +kernel)

theorem size276 : sizeBound 276 :=
  size_of_crop q281d11c264 276 5 2783 q281d11c264_sidon
    (by rfl) (by decide +kernel)

theorem size277 : sizeBound 277 :=
  size_of_crop q281d11c264 277 3 1522 q281d11c264_sidon
    (by rfl) (by decide +kernel)

theorem size278 : sizeBound 278 :=
  size_of_crop q281d11c264 278 3 1522 q281d11c264_sidon
    (by rfl) (by decide +kernel)

theorem size279 : sizeBound 279 :=
  size_of_crop q281d11c264 279 1 833 q281d11c264_sidon
    (by rfl) (by decide +kernel)

theorem block272_279 (m : ℕ) (hl : 272 ≤ m) (hh : m ≤ 279) : sizeBound m := by
  interval_cases m
  · exact size272
  · exact size273
  · exact size274
  · exact size275
  · exact size276
  · exact size277
  · exact size278
  · exact size279

end W91.PhaseArchive.Crops
