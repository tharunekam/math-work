import PhaseCropSources01
import PhaseCropSources03
import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.PhaseArchive.Crops

open W91.FiniteSidonFamily W91.PhaseArchive.CropSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size240 : sizeBound 240 :=
  size_of_crop q241d1c174 240 1 224 q241d1c174_sidon
    (by rfl) (by decide +kernel)

theorem size241 : sizeBound 241 :=
  size_of_crop q241d1c174 241 0 0 q241d1c174_sidon
    (by rfl) (by decide +kernel)

theorem size242 : sizeBound 242 :=
  size_of_crop q243d1c0 242 0 0 q243d1c0_sidon
    (by rfl) (by decide +kernel)

theorem size243 : sizeBound 243 :=
  size_of_crop q243d1c0 243 0 0 q243d1c0_sidon
    (by rfl) (by decide +kernel)

theorem size244 : sizeBound 244 :=
  size_of_crop q256d13c107 244 11 5829 q256d13c107_sidon
    (by rfl) (by decide +kernel)

theorem size245 : sizeBound 245 :=
  size_of_crop q256d13c107 245 11 5829 q256d13c107_sidon
    (by rfl) (by decide +kernel)

theorem size246 : sizeBound 246 :=
  size_of_crop q256d13c107 246 10 5740 q256d13c107_sidon
    (by rfl) (by decide +kernel)

theorem size247 : sizeBound 247 :=
  size_of_crop q256d13c107 247 9 4510 q256d13c107_sidon
    (by rfl) (by decide +kernel)

theorem block240_247 (m : ℕ) (hl : 240 ≤ m) (hh : m ≤ 247) : sizeBound m := by
  interval_cases m
  · exact size240
  · exact size241
  · exact size242
  · exact size243
  · exact size244
  · exact size245
  · exact size246
  · exact size247

end W91.PhaseArchive.Crops
