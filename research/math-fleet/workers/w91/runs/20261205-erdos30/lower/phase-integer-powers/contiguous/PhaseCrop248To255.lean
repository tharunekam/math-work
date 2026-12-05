import PhaseCropSources01
import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.PhaseArchive.Crops

open W91.FiniteSidonFamily W91.PhaseArchive.CropSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size248 : sizeBound 248 :=
  size_of_crop q256d13c107 248 8 4263 q256d13c107_sidon
    (by rfl) (by decide +kernel)

theorem size249 : sizeBound 249 :=
  size_of_crop q256d13c107 249 7 4064 q256d13c107_sidon
    (by rfl) (by decide +kernel)

theorem size250 : sizeBound 250 :=
  size_of_crop q256d13c107 250 6 3722 q256d13c107_sidon
    (by rfl) (by decide +kernel)

theorem size251 : sizeBound 251 :=
  size_of_crop q256d13c107 251 4 3378 q256d13c107_sidon
    (by rfl) (by decide +kernel)

theorem size252 : sizeBound 252 :=
  size_of_crop q256d13c107 252 4 3378 q256d13c107_sidon
    (by rfl) (by decide +kernel)

theorem size253 : sizeBound 253 :=
  size_of_crop q256d13c107 253 3 2391 q256d13c107_sidon
    (by rfl) (by decide +kernel)

theorem size254 : sizeBound 254 :=
  size_of_crop q256d13c107 254 2 1044 q256d13c107_sidon
    (by rfl) (by decide +kernel)

theorem size255 : sizeBound 255 :=
  size_of_crop q256d13c107 255 1 468 q256d13c107_sidon
    (by rfl) (by decide +kernel)

theorem block248_255 (m : ℕ) (hl : 248 ≤ m) (hh : m ≤ 255) : sizeBound m := by
  interval_cases m
  · exact size248
  · exact size249
  · exact size250
  · exact size251
  · exact size252
  · exact size253
  · exact size254
  · exact size255

end W91.PhaseArchive.Crops
