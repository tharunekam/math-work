import PhaseCropSources02
import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.PhaseArchive.Crops

open W91.FiniteSidonFamily W91.PhaseArchive.CropSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size200 : sizeBound 200 :=
  size_of_crop q211d11c9 200 6 3267 q211d11c9_sidon
    (by rfl) (by decide +kernel)

theorem size201 : sizeBound 201 :=
  size_of_crop q211d11c9 201 9 3727 q211d11c9_sidon
    (by rfl) (by decide +kernel)

theorem size202 : sizeBound 202 :=
  size_of_crop q211d11c9 202 8 3469 q211d11c9_sidon
    (by rfl) (by decide +kernel)

theorem size203 : sizeBound 203 :=
  size_of_crop q211d11c9 203 6 3267 q211d11c9_sidon
    (by rfl) (by decide +kernel)

theorem size204 : sizeBound 204 :=
  size_of_crop q211d11c9 204 6 3267 q211d11c9_sidon
    (by rfl) (by decide +kernel)

theorem size205 : sizeBound 205 :=
  size_of_crop q211d11c9 205 6 3267 q211d11c9_sidon
    (by rfl) (by decide +kernel)

theorem size206 : sizeBound 206 :=
  size_of_crop q211d11c9 206 4 2453 q211d11c9_sidon
    (by rfl) (by decide +kernel)

theorem size207 : sizeBound 207 :=
  size_of_crop q211d11c9 207 4 2453 q211d11c9_sidon
    (by rfl) (by decide +kernel)

theorem block200_207 (m : ℕ) (hl : 200 ≤ m) (hh : m ≤ 207) : sizeBound m := by
  interval_cases m
  · exact size200
  · exact size201
  · exact size202
  · exact size203
  · exact size204
  · exact size205
  · exact size206
  · exact size207

end W91.PhaseArchive.Crops
