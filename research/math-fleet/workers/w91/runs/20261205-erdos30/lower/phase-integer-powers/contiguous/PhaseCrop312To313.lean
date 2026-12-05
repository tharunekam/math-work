import PhaseCropSources03
import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.PhaseArchive.Crops

open W91.FiniteSidonFamily W91.PhaseArchive.CropSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size312 : sizeBound 312 :=
  size_of_crop q313d1c84 312 1 1027 q313d1c84_sidon
    (by rfl) (by decide +kernel)

theorem size313 : sizeBound 313 :=
  size_of_crop q313d1c84 313 0 0 q313d1c84_sidon
    (by rfl) (by decide +kernel)

theorem block312_313 (m : ℕ) (hl : 312 ≤ m) (hh : m ≤ 313) : sizeBound m := by
  interval_cases m
  · exact size312
  · exact size313

end W91.PhaseArchive.Crops
