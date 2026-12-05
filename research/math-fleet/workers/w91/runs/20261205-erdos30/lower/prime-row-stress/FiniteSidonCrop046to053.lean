import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.FiniteSidonFamily

open W91.FiniteSidonSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size46 : sizeBound 46 :=
  size_of_crop sourceQ49 46 0 0 sourceQ49_sidon
    (by rfl) (by decide +kernel)

theorem size47 : sizeBound 47 :=
  size_of_crop sourceQ49 47 0 0 sourceQ49_sidon
    (by rfl) (by decide +kernel)

theorem size48 : sizeBound 48 :=
  size_of_crop sourceQ49 48 0 0 sourceQ49_sidon
    (by rfl) (by decide +kernel)

theorem size49 : sizeBound 49 :=
  size_of_crop sourceQ49 49 0 0 sourceQ49_sidon
    (by rfl) (by decide +kernel)

theorem size50 : sizeBound 50 :=
  size_of_crop sourceQ53 50 0 0 sourceQ53_sidon
    (by rfl) (by decide +kernel)

theorem size51 : sizeBound 51 :=
  size_of_crop sourceQ53 51 0 0 sourceQ53_sidon
    (by rfl) (by decide +kernel)

theorem size52 : sizeBound 52 :=
  size_of_crop sourceQ53 52 1 8 sourceQ53_sidon
    (by rfl) (by decide +kernel)

theorem size53 : sizeBound 53 :=
  size_of_crop sourceQ53 53 0 0 sourceQ53_sidon
    (by rfl) (by decide +kernel)

theorem block46_53 (m : ℕ) (hl : 46 ≤ m) (hh : m ≤ 53) : sizeBound m := by
  interval_cases m
  · exact size46
  · exact size47
  · exact size48
  · exact size49
  · exact size50
  · exact size51
  · exact size52
  · exact size53

end W91.FiniteSidonFamily
