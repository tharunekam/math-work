import PhaseCropSources01
import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.PhaseArchive.Crops

open W91.FiniteSidonFamily W91.PhaseArchive.CropSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size232 : sizeBound 232 :=
  size_of_crop q241d1c174 232 4 2113 q241d1c174_sidon
    (by rfl) (by decide +kernel)

theorem size233 : sizeBound 233 :=
  size_of_crop q241d1c174 233 1 224 q241d1c174_sidon
    (by rfl) (by decide +kernel)

theorem size234 : sizeBound 234 :=
  size_of_crop q241d1c174 234 0 0 q241d1c174_sidon
    (by rfl) (by decide +kernel)

theorem size235 : sizeBound 235 :=
  size_of_crop q241d1c174 235 4 2113 q241d1c174_sidon
    (by rfl) (by decide +kernel)

theorem size236 : sizeBound 236 :=
  size_of_crop q241d1c174 236 3 1483 q241d1c174_sidon
    (by rfl) (by decide +kernel)

theorem size237 : sizeBound 237 :=
  size_of_crop q241d1c174 237 4 2113 q241d1c174_sidon
    (by rfl) (by decide +kernel)

theorem size238 : sizeBound 238 :=
  size_of_crop q241d1c174 238 3 1483 q241d1c174_sidon
    (by rfl) (by decide +kernel)

theorem size239 : sizeBound 239 :=
  size_of_crop q241d1c174 239 0 0 q241d1c174_sidon
    (by rfl) (by decide +kernel)

theorem block232_239 (m : ℕ) (hl : 232 ≤ m) (hh : m ≤ 239) : sizeBound m := by
  interval_cases m
  · exact size232
  · exact size233
  · exact size234
  · exact size235
  · exact size236
  · exact size237
  · exact size238
  · exact size239

end W91.PhaseArchive.Crops
