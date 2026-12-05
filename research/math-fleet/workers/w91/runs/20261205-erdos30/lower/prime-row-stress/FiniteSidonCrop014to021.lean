import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.FiniteSidonFamily

open W91.FiniteSidonSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size14 : sizeBound 14 :=
  size_of_crop sourceQ17 14 1 10 sourceQ17_sidon
    (by rfl) (by decide +kernel)

theorem size15 : sizeBound 15 :=
  size_of_crop sourceQ17 15 0 0 sourceQ17_sidon
    (by rfl) (by decide +kernel)

theorem size16 : sizeBound 16 :=
  size_of_crop sourceQ17 16 0 0 sourceQ17_sidon
    (by rfl) (by decide +kernel)

theorem size17 : sizeBound 17 :=
  size_of_crop sourceQ17 17 0 0 sourceQ17_sidon
    (by rfl) (by decide +kernel)

theorem size18 : sizeBound 18 :=
  size_of_crop sourceM20 18 2 49 sourceM20_sidon
    (by rfl) (by decide +kernel)

theorem size19 : sizeBound 19 :=
  size_of_crop sourceM20 19 1 14 sourceM20_sidon
    (by rfl) (by decide +kernel)

theorem size20 : sizeBound 20 :=
  size_of_crop sourceM20 20 0 0 sourceM20_sidon
    (by rfl) (by decide +kernel)

theorem size21 : sizeBound 21 :=
  size_of_crop sourceM21 21 0 0 sourceM21_sidon
    (by rfl) (by decide +kernel)

theorem block14_21 (m : ℕ) (hl : 14 ≤ m) (hh : m ≤ 21) : sizeBound m := by
  interval_cases m
  · exact size14
  · exact size15
  · exact size16
  · exact size17
  · exact size18
  · exact size19
  · exact size20
  · exact size21

end W91.FiniteSidonFamily
