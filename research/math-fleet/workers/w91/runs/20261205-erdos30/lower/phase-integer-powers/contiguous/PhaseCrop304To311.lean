import PhaseCropSources01
import PhaseCropSources03
import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.PhaseArchive.Crops

open W91.FiniteSidonFamily W91.PhaseArchive.CropSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size304 : sizeBound 304 :=
  size_of_crop q307d13c55 304 3 1422 q307d13c55_sidon
    (by rfl) (by decide +kernel)

theorem size305 : sizeBound 305 :=
  size_of_crop q307d13c55 305 2 889 q307d13c55_sidon
    (by rfl) (by decide +kernel)

theorem size306 : sizeBound 306 :=
  size_of_crop q307d13c55 306 1 357 q307d13c55_sidon
    (by rfl) (by decide +kernel)

theorem size307 : sizeBound 307 :=
  size_of_crop q307d13c55 307 0 0 q307d13c55_sidon
    (by rfl) (by decide +kernel)

theorem size308 : sizeBound 308 :=
  size_of_crop q313d1c84 308 5 3097 q313d1c84_sidon
    (by rfl) (by decide +kernel)

theorem size309 : sizeBound 309 :=
  size_of_crop q313d1c84 309 2 1554 q313d1c84_sidon
    (by rfl) (by decide +kernel)

theorem size310 : sizeBound 310 :=
  size_of_crop q313d1c84 310 2 1554 q313d1c84_sidon
    (by rfl) (by decide +kernel)

theorem size311 : sizeBound 311 :=
  size_of_crop q313d1c84 311 2 1554 q313d1c84_sidon
    (by rfl) (by decide +kernel)

theorem block304_311 (m : ℕ) (hl : 304 ≤ m) (hh : m ≤ 311) : sizeBound m := by
  interval_cases m
  · exact size304
  · exact size305
  · exact size306
  · exact size307
  · exact size308
  · exact size309
  · exact size310
  · exact size311

end W91.PhaseArchive.Crops
