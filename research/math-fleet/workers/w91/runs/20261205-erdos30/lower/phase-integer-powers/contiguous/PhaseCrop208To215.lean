import PhaseCropSources01
import PhaseCropSources02
import PhaseCropSources03
import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.PhaseArchive.Crops

open W91.FiniteSidonFamily W91.PhaseArchive.CropSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size208 : sizeBound 208 :=
  size_of_crop q211d11c9 208 3 1805 q211d11c9_sidon
    (by rfl) (by decide +kernel)

theorem size209 : sizeBound 209 :=
  size_of_crop q211d11c9 209 1 637 q211d11c9_sidon
    (by rfl) (by decide +kernel)

theorem size210 : sizeBound 210 :=
  size_of_crop q211d11c9 210 1 637 q211d11c9_sidon
    (by rfl) (by decide +kernel)

theorem size211 : sizeBound 211 :=
  size_of_crop q211d11c9 211 0 0 q211d11c9_sidon
    (by rfl) (by decide +kernel)

theorem size212 : sizeBound 212 :=
  size_of_crop q223d19c0 212 4 1926 q223d19c0_sidon
    (by rfl) (by decide +kernel)

theorem size213 : sizeBound 213 :=
  size_of_crop q223d19c0 213 3 1891 q223d19c0_sidon
    (by rfl) (by decide +kernel)

theorem size214 : sizeBound 214 :=
  size_of_crop q227d1c103 214 8 3428 q227d1c103_sidon
    (by rfl) (by decide +kernel)

theorem size215 : sizeBound 215 :=
  size_of_crop q227d1c103 215 7 3079 q227d1c103_sidon
    (by rfl) (by decide +kernel)

theorem block208_215 (m : ℕ) (hl : 208 ≤ m) (hh : m ≤ 215) : sizeBound m := by
  interval_cases m
  · exact size208
  · exact size209
  · exact size210
  · exact size211
  · exact size212
  · exact size213
  · exact size214
  · exact size215

end W91.PhaseArchive.Crops
