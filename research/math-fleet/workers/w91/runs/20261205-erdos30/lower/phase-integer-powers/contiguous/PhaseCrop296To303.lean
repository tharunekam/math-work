import PhaseCropSources01
import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.PhaseArchive.Crops

open W91.FiniteSidonFamily W91.PhaseArchive.CropSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size296 : sizeBound 296 :=
  size_of_crop q307d13c55 296 8 4949 q307d13c55_sidon
    (by rfl) (by decide +kernel)

theorem size297 : sizeBound 297 :=
  size_of_crop q307d13c55 297 9 5316 q307d13c55_sidon
    (by rfl) (by decide +kernel)

theorem size298 : sizeBound 298 :=
  size_of_crop q307d13c55 298 9 5316 q307d13c55_sidon
    (by rfl) (by decide +kernel)

theorem size299 : sizeBound 299 :=
  size_of_crop q307d13c55 299 8 4949 q307d13c55_sidon
    (by rfl) (by decide +kernel)

theorem size300 : sizeBound 300 :=
  size_of_crop q307d13c55 300 7 3800 q307d13c55_sidon
    (by rfl) (by decide +kernel)

theorem size301 : sizeBound 301 :=
  size_of_crop q307d13c55 301 6 3297 q307d13c55_sidon
    (by rfl) (by decide +kernel)

theorem size302 : sizeBound 302 :=
  size_of_crop q307d13c55 302 0 0 q307d13c55_sidon
    (by rfl) (by decide +kernel)

theorem size303 : sizeBound 303 :=
  size_of_crop q307d13c55 303 0 0 q307d13c55_sidon
    (by rfl) (by decide +kernel)

theorem block296_303 (m : ℕ) (hl : 296 ≤ m) (hh : m ≤ 303) : sizeBound m := by
  interval_cases m
  · exact size296
  · exact size297
  · exact size298
  · exact size299
  · exact size300
  · exact size301
  · exact size302
  · exact size303

end W91.PhaseArchive.Crops
