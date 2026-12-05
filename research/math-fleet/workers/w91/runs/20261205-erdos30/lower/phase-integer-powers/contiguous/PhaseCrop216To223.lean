import PhaseCropSources01
import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.PhaseArchive.Crops

open W91.FiniteSidonFamily W91.PhaseArchive.CropSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size216 : sizeBound 216 :=
  size_of_crop q227d1c103 216 7 3079 q227d1c103_sidon
    (by rfl) (by decide +kernel)

theorem size217 : sizeBound 217 :=
  size_of_crop q227d1c103 217 9 3555 q227d1c103_sidon
    (by rfl) (by decide +kernel)

theorem size218 : sizeBound 218 :=
  size_of_crop q227d1c103 218 8 3428 q227d1c103_sidon
    (by rfl) (by decide +kernel)

theorem size219 : sizeBound 219 :=
  size_of_crop q227d1c103 219 7 3079 q227d1c103_sidon
    (by rfl) (by decide +kernel)

theorem size220 : sizeBound 220 :=
  size_of_crop q227d1c103 220 7 3079 q227d1c103_sidon
    (by rfl) (by decide +kernel)

theorem size221 : sizeBound 221 :=
  size_of_crop q227d1c103 221 5 1942 q227d1c103_sidon
    (by rfl) (by decide +kernel)

theorem size222 : sizeBound 222 :=
  size_of_crop q227d1c103 222 4 1863 q227d1c103_sidon
    (by rfl) (by decide +kernel)

theorem size223 : sizeBound 223 :=
  size_of_crop q227d1c103 223 3 1669 q227d1c103_sidon
    (by rfl) (by decide +kernel)

theorem block216_223 (m : ℕ) (hl : 216 ≤ m) (hh : m ≤ 223) : sizeBound m := by
  interval_cases m
  · exact size216
  · exact size217
  · exact size218
  · exact size219
  · exact size220
  · exact size221
  · exact size222
  · exact size223

end W91.PhaseArchive.Crops
