import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.FiniteSidonFamily

open W91.FiniteSidonSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size38 : sizeBound 38 :=
  size_of_crop sourceQ41 38 1 36 sourceQ41_sidon
    (by rfl) (by decide +kernel)

theorem size39 : sizeBound 39 :=
  size_of_crop sourceQ41 39 0 0 sourceQ41_sidon
    (by rfl) (by decide +kernel)

theorem size40 : sizeBound 40 :=
  size_of_crop sourceQ41 40 0 0 sourceQ41_sidon
    (by rfl) (by decide +kernel)

theorem size41 : sizeBound 41 :=
  size_of_crop sourceQ41 41 0 0 sourceQ41_sidon
    (by rfl) (by decide +kernel)

theorem size42 : sizeBound 42 :=
  size_of_crop sourceQ49 42 1 27 sourceQ49_sidon
    (by rfl) (by decide +kernel)

theorem size43 : sizeBound 43 :=
  size_of_crop sourceQ49 43 0 0 sourceQ49_sidon
    (by rfl) (by decide +kernel)

theorem size44 : sizeBound 44 :=
  size_of_crop sourceQ49 44 0 0 sourceQ49_sidon
    (by rfl) (by decide +kernel)

theorem size45 : sizeBound 45 :=
  size_of_crop sourceQ49 45 0 0 sourceQ49_sidon
    (by rfl) (by decide +kernel)

theorem block38_45 (m : ℕ) (hl : 38 ≤ m) (hh : m ≤ 45) : sizeBound m := by
  interval_cases m
  · exact size38
  · exact size39
  · exact size40
  · exact size41
  · exact size42
  · exact size43
  · exact size44
  · exact size45

end W91.FiniteSidonFamily
