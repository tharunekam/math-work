import PhaseCropSources01
import PhaseCropSources02
import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.PhaseArchive.Crops

open W91.FiniteSidonFamily W91.PhaseArchive.CropSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size288 : sizeBound 288 :=
  size_of_crop q289d11c241 288 1 945 q289d11c241_sidon
    (by rfl) (by decide +kernel)

theorem size289 : sizeBound 289 :=
  size_of_crop q289d11c241 289 0 0 q289d11c241_sidon
    (by rfl) (by decide +kernel)

theorem size290 : sizeBound 290 :=
  size_of_crop q307d13c55 290 8 4949 q307d13c55_sidon
    (by rfl) (by decide +kernel)

theorem size291 : sizeBound 291 :=
  size_of_crop q307d13c55 291 9 5316 q307d13c55_sidon
    (by rfl) (by decide +kernel)

theorem size292 : sizeBound 292 :=
  size_of_crop q307d13c55 292 8 4949 q307d13c55_sidon
    (by rfl) (by decide +kernel)

theorem size293 : sizeBound 293 :=
  size_of_crop q307d13c55 293 8 4949 q307d13c55_sidon
    (by rfl) (by decide +kernel)

theorem size294 : sizeBound 294 :=
  size_of_crop q307d13c55 294 8 4949 q307d13c55_sidon
    (by rfl) (by decide +kernel)

theorem size295 : sizeBound 295 :=
  size_of_crop q307d13c55 295 8 4949 q307d13c55_sidon
    (by rfl) (by decide +kernel)

theorem block288_295 (m : ℕ) (hl : 288 ≤ m) (hh : m ≤ 295) : sizeBound m := by
  interval_cases m
  · exact size288
  · exact size289
  · exact size290
  · exact size291
  · exact size292
  · exact size293
  · exact size294
  · exact size295

end W91.PhaseArchive.Crops
