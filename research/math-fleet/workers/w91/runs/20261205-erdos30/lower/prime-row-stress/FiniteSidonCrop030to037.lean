import SidonCropBounds
import Mathlib.Tactic.IntervalCases

namespace W91.FiniteSidonFamily

open W91.FiniteSidonSources

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

theorem size30 : sizeBound 30 :=
  size_of_crop sourceQ31 30 1 39 sourceQ31_sidon
    (by rfl) (by decide +kernel)

theorem size31 : sizeBound 31 :=
  size_of_crop sourceQ31 31 0 0 sourceQ31_sidon
    (by rfl) (by decide +kernel)

theorem size32 : sizeBound 32 :=
  size_of_crop sourceQ37 32 0 0 sourceQ37_sidon
    (by rfl) (by decide +kernel)

theorem size33 : sizeBound 33 :=
  size_of_crop sourceQ41 33 6 344 sourceQ41_sidon
    (by rfl) (by decide +kernel)

theorem size34 : sizeBound 34 :=
  size_of_crop sourceQ37 34 1 4 sourceQ37_sidon
    (by rfl) (by decide +kernel)

theorem size35 : sizeBound 35 :=
  size_of_crop sourceQ37 35 0 0 sourceQ37_sidon
    (by rfl) (by decide +kernel)

theorem size36 : sizeBound 36 :=
  size_of_crop sourceQ37 36 0 0 sourceQ37_sidon
    (by rfl) (by decide +kernel)

theorem size37 : sizeBound 37 :=
  size_of_crop sourceQ37 37 0 0 sourceQ37_sidon
    (by rfl) (by decide +kernel)

theorem block30_37 (m : ℕ) (hl : 30 ≤ m) (hh : m ≤ 37) : sizeBound m := by
  interval_cases m
  · exact size30
  · exact size31
  · exact size32
  · exact size33
  · exact size34
  · exact size35
  · exact size36
  · exact size37

end W91.FiniteSidonFamily
