import PhaseCropSources02
import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.PhaseArchive.Crops

open W91.FiniteSidonFamily W91.PhaseArchive.CropSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size280 : sizeBound 280 :=
  size_of_crop q281d11c264 280 1 833 q281d11c264_sidon
    (by rfl) (by decide +kernel)

theorem size281 : sizeBound 281 :=
  size_of_crop q281d11c264 281 0 0 q281d11c264_sidon
    (by rfl) (by decide +kernel)

theorem size282 : sizeBound 282 :=
  size_of_crop q289d11c241 282 6 4242 q289d11c241_sidon
    (by rfl) (by decide +kernel)

theorem size283 : sizeBound 283 :=
  size_of_crop q289d11c241 283 6 4242 q289d11c241_sidon
    (by rfl) (by decide +kernel)

theorem size284 : sizeBound 284 :=
  size_of_crop q289d11c241 284 4 3067 q289d11c241_sidon
    (by rfl) (by decide +kernel)

theorem size285 : sizeBound 285 :=
  size_of_crop q289d11c241 285 4 3067 q289d11c241_sidon
    (by rfl) (by decide +kernel)

theorem size286 : sizeBound 286 :=
  size_of_crop q289d11c241 286 3 2797 q289d11c241_sidon
    (by rfl) (by decide +kernel)

theorem size287 : sizeBound 287 :=
  size_of_crop q289d11c241 287 2 2103 q289d11c241_sidon
    (by rfl) (by decide +kernel)

theorem block280_287 (m : ℕ) (hl : 280 ≤ m) (hh : m ≤ 287) : sizeBound m := by
  interval_cases m
  · exact size280
  · exact size281
  · exact size282
  · exact size283
  · exact size284
  · exact size285
  · exact size286
  · exact size287

end W91.PhaseArchive.Crops
