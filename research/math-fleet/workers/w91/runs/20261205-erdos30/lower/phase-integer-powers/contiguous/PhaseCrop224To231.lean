import PhaseCropSources01
import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.PhaseArchive.Crops

open W91.FiniteSidonFamily W91.PhaseArchive.CropSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size224 : sizeBound 224 :=
  size_of_crop q227d1c103 224 3 1669 q227d1c103_sidon
    (by rfl) (by decide +kernel)

theorem size225 : sizeBound 225 :=
  size_of_crop q227d1c103 225 1 413 q227d1c103_sidon
    (by rfl) (by decide +kernel)

theorem size226 : sizeBound 226 :=
  size_of_crop q227d1c103 226 1 413 q227d1c103_sidon
    (by rfl) (by decide +kernel)

theorem size227 : sizeBound 227 :=
  size_of_crop q227d1c103 227 0 0 q227d1c103_sidon
    (by rfl) (by decide +kernel)

theorem size228 : sizeBound 228 :=
  size_of_crop q241d1c174 228 6 2544 q241d1c174_sidon
    (by rfl) (by decide +kernel)

theorem size229 : sizeBound 229 :=
  size_of_crop q241d1c174 229 5 2247 q241d1c174_sidon
    (by rfl) (by decide +kernel)

theorem size230 : sizeBound 230 :=
  size_of_crop q241d1c174 230 4 2113 q241d1c174_sidon
    (by rfl) (by decide +kernel)

theorem size231 : sizeBound 231 :=
  size_of_crop q241d1c174 231 3 1483 q241d1c174_sidon
    (by rfl) (by decide +kernel)

theorem block224_231 (m : ℕ) (hl : 224 ≤ m) (hh : m ≤ 231) : sizeBound m := by
  interval_cases m
  · exact size224
  · exact size225
  · exact size226
  · exact size227
  · exact size228
  · exact size229
  · exact size230
  · exact size231

end W91.PhaseArchive.Crops
