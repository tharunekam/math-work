import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination

/-! Gadget-heavy Vega13. Each theorem certifies an impossible strengthened complement
cell from its necessary nonnegative linear constraints and strictly positive p4 mass.
Vertex order is p0 through p4, followed by t0 through t7. -/

namespace W113.GadgetHeavy

theorem cell02_impossible (w : Fin 13 → ℝ) (hp4 : 0 < w 4)
    (h13 : 0 ≤ 2 * w 0 + 2 * w 1 - 3 * w 2 - 3 * w 3 + 2 * w 4 - 3 * w 5 + 2 * w 6 + 2 * w 7 - 3 * w 8 + 2 * w 9 + 2 * w 10 + 2 * w 11 + 2 * w 12)
    (h14 : 0 ≤ 2 * w 0 + 2 * w 1 + 2 * w 2 - 3 * w 3 - 3 * w 4 - 3 * w 5 + 2 * w 6 + 2 * w 7 - 3 * w 8 + 2 * w 9 + 2 * w 10 + 2 * w 11 + 2 * w 12)
    (h16 : 0 ≤ -3 * w 0 + 2 * w 1 + 2 * w 2 + 2 * w 3 - 3 * w 4 + 2 * w 5 - 3 * w 6 + 2 * w 7 + 2 * w 8 - 3 * w 9 + 2 * w 10 + 2 * w 11 + 2 * w 12)
    (h34 : 0 ≤ w 5 - w 6)
    (h36 : 0 ≤ w 8 - w 9)
    (h37 : 0 ≤ -w 0 - w 1 - w 2 - w 3 - w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12)
    (h40 : 0 ≤ 11 * w 0 - 39 * w 1 - 39 * w 2 + 11 * w 3 + 11 * w 4 + 11 * w 5 + 11 * w 6 + 11 * w 7 + 11 * w 8 + 11 * w 9 + 11 * w 10 + 11 * w 11 + 11 * w 12)
    (h41 : 0 ≤ w 0 + w 1 - w 2 - w 3 + w 4 - w 5 + w 6 - w 7 - w 8 + w 9 - w 10 - w 11 - w 12)
    (h43 : 0 ≤ -11 * w 0 - 11 * w 1 + 39 * w 2 + 39 * w 3 - 11 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    : False := by
  have hh : (0 : ℝ) < 0 := by
    linear_combination 50 * hp4  + 20 * h13 + 10 * h14 + 10 * h16 + 150 * h34 + 150 * h36 + 75 * h37 + 1 * h40 + 100 * h41 + 6 * h43
  exact (lt_irrefl _ hh)

theorem cell03_impossible (w : Fin 13 → ℝ) (hp4 : 0 < w 4)
    (h14 : 0 ≤ 2 * w 0 + 2 * w 1 + 2 * w 2 - 3 * w 3 - 3 * w 4 - 3 * w 5 + 2 * w 6 + 2 * w 7 - 3 * w 8 + 2 * w 9 + 2 * w 10 + 2 * w 11 + 2 * w 12)
    (h16 : 0 ≤ -3 * w 0 + 2 * w 1 + 2 * w 2 + 2 * w 3 - 3 * w 4 + 2 * w 5 - 3 * w 6 + 2 * w 7 + 2 * w 8 - 3 * w 9 + 2 * w 10 + 2 * w 11 + 2 * w 12)
    (h34 : 0 ≤ w 5 - w 6)
    (h36 : 0 ≤ w 8 - w 9)
    (h37 : 0 ≤ -w 0 - w 1 - w 2 - w 3 - w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12)
    (h40 : 0 ≤ 11 * w 0 - 39 * w 1 - 39 * w 2 + 11 * w 3 + 11 * w 4 + 11 * w 5 + 11 * w 6 + 11 * w 7 + 11 * w 8 + 11 * w 9 + 11 * w 10 + 11 * w 11 + 11 * w 12)
    (h41 : 0 ≤ w 0 + w 1 - w 2 - w 3 + w 4 - w 5 + w 6 - w 7 - w 8 + w 9 - w 10 - w 11 - w 12)
    (h43 : 0 ≤ -11 * w 0 - 11 * w 1 + 39 * w 2 + 39 * w 3 - 11 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    (h44 : 0 ≤ -11 * w 0 - 11 * w 1 - 11 * w 2 + 39 * w 3 + 39 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    : False := by
  have hh : (0 : ℝ) < 0 := by
    linear_combination 50 * hp4  + 30 * h14 + 10 * h16 + 150 * h34 + 150 * h36 + 75 * h37 + 1 * h40 + 100 * h41 + 4 * h43 + 2 * h44
  exact (lt_irrefl _ hh)

theorem cell06_impossible (w : Fin 13 → ℝ) (hp4 : 0 < w 4)
    (h0 : 0 ≤ w 0)
    (h13 : 0 ≤ 2 * w 0 + 2 * w 1 - 3 * w 2 - 3 * w 3 + 2 * w 4 - 3 * w 5 + 2 * w 6 + 2 * w 7 - 3 * w 8 + 2 * w 9 + 2 * w 10 + 2 * w 11 + 2 * w 12)
    (h16 : 0 ≤ -3 * w 0 + 2 * w 1 + 2 * w 2 + 2 * w 3 - 3 * w 4 + 2 * w 5 - 3 * w 6 + 2 * w 7 + 2 * w 8 - 3 * w 9 + 2 * w 10 + 2 * w 11 + 2 * w 12)
    (h34 : 0 ≤ w 5 - w 6)
    (h36 : 0 ≤ w 8 - w 9)
    (h37 : 0 ≤ -w 0 - w 1 - w 2 - w 3 - w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12)
    (h41 : 0 ≤ w 0 + w 1 - w 2 - w 3 + w 4 - w 5 + w 6 - w 7 - w 8 + w 9 - w 10 - w 11 - w 12)
    (h44 : 0 ≤ -11 * w 0 - 11 * w 1 + 39 * w 2 + 39 * w 3 - 11 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    : False := by
  have hh : (0 : ℝ) < 0 := by
    linear_combination 20 * hp4  + 20 * h0 + 18 * h13 + 4 * h16 + 90 * h34 + 90 * h36 + 55 * h37 + 55 * h41 + 4 * h44
  exact (lt_irrefl _ hh)

theorem cell07_impossible (w : Fin 13 → ℝ) (hp4 : 0 < w 4)
    (h0 : 0 ≤ w 0)
    (h13 : 0 ≤ 2 * w 0 + 2 * w 1 - 3 * w 2 - 3 * w 3 + 2 * w 4 - 3 * w 5 + 2 * w 6 + 2 * w 7 - 3 * w 8 + 2 * w 9 + 2 * w 10 + 2 * w 11 + 2 * w 12)
    (h16 : 0 ≤ -3 * w 0 + 2 * w 1 + 2 * w 2 + 2 * w 3 - 3 * w 4 + 2 * w 5 - 3 * w 6 + 2 * w 7 + 2 * w 8 - 3 * w 9 + 2 * w 10 + 2 * w 11 + 2 * w 12)
    (h34 : 0 ≤ w 5 - w 6)
    (h36 : 0 ≤ w 8 - w 9)
    (h37 : 0 ≤ -w 0 - w 1 - w 2 - w 3 - w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12)
    (h41 : 0 ≤ w 0 + w 1 - w 2 - w 3 + w 4 - w 5 + w 6 - w 7 - w 8 + w 9 - w 10 - w 11 - w 12)
    (h44 : 0 ≤ -11 * w 0 - 11 * w 1 + 39 * w 2 + 39 * w 3 - 11 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    : False := by
  have hh : (0 : ℝ) < 0 := by
    linear_combination 20 * hp4  + 20 * h0 + 18 * h13 + 4 * h16 + 90 * h34 + 90 * h36 + 55 * h37 + 55 * h41 + 4 * h44
  exact (lt_irrefl _ hh)

theorem cell10_impossible (w : Fin 13 → ℝ) (hp4 : 0 < w 4)
    (h16 : 0 ≤ -3 * w 0 + 2 * w 1 + 2 * w 2 + 2 * w 3 - 3 * w 4 + 2 * w 5 - 3 * w 6 + 2 * w 7 + 2 * w 8 - 3 * w 9 + 2 * w 10 + 2 * w 11 + 2 * w 12)
    (h37 : 0 ≤ -w 0 - w 1 - w 2 - w 3 - w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12)
    (h40 : 0 ≤ 11 * w 0 - 39 * w 1 - 39 * w 2 + 11 * w 3 + 11 * w 4 + 11 * w 5 + 11 * w 6 + 11 * w 7 + 11 * w 8 + 11 * w 9 + 11 * w 10 + 11 * w 11 + 11 * w 12)
    (h41 : 0 ≤ w 0 + w 1 - w 2 - w 3 + w 4 - w 5 + w 6 - w 7 - w 8 + w 9 - w 10 - w 11 - w 12)
    (h42 : 0 ≤ 11 * w 0 + 11 * w 1 + 11 * w 2 - 39 * w 3 - 39 * w 4 + 11 * w 5 + 11 * w 6 + 11 * w 7 + 11 * w 8 + 11 * w 9 + 11 * w 10 + 11 * w 11 + 11 * w 12)
    (h43 : 0 ≤ 39 * w 0 - 11 * w 1 - 11 * w 2 - 11 * w 3 + 39 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    (h44 : 0 ≤ -11 * w 0 - 11 * w 1 + 39 * w 2 + 39 * w 3 - 11 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    : False := by
  have hh : (0 : ℝ) < 0 := by
    linear_combination 50 * hp4  + 40 * h16 + 75 * h37 + 1 * h40 + 100 * h41 + 1 * h42 + 3 * h43 + 4 * h44
  exact (lt_irrefl _ hh)

theorem cell11_impossible (w : Fin 13 → ℝ) (hp4 : 0 < w 4)
    (h14 : 0 ≤ 2 * w 0 + 2 * w 1 + 2 * w 2 - 3 * w 3 - 3 * w 4 - 3 * w 5 + 2 * w 6 + 2 * w 7 - 3 * w 8 + 2 * w 9 + 2 * w 10 + 2 * w 11 + 2 * w 12)
    (h16 : 0 ≤ -3 * w 0 + 2 * w 1 + 2 * w 2 + 2 * w 3 - 3 * w 4 + 2 * w 5 - 3 * w 6 + 2 * w 7 + 2 * w 8 - 3 * w 9 + 2 * w 10 + 2 * w 11 + 2 * w 12)
    (h34 : 0 ≤ w 5 - w 6)
    (h36 : 0 ≤ w 8 - w 9)
    (h37 : 0 ≤ -w 0 - w 1 - w 2 - w 3 - w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12)
    (h40 : 0 ≤ 11 * w 0 - 39 * w 1 - 39 * w 2 + 11 * w 3 + 11 * w 4 + 11 * w 5 + 11 * w 6 + 11 * w 7 + 11 * w 8 + 11 * w 9 + 11 * w 10 + 11 * w 11 + 11 * w 12)
    (h41 : 0 ≤ w 0 + w 1 - w 2 - w 3 + w 4 - w 5 + w 6 - w 7 - w 8 + w 9 - w 10 - w 11 - w 12)
    (h43 : 0 ≤ 39 * w 0 - 11 * w 1 - 11 * w 2 - 11 * w 3 + 39 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    (h44 : 0 ≤ -11 * w 0 - 11 * w 1 + 39 * w 2 + 39 * w 3 - 11 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    : False := by
  have hh : (0 : ℝ) < 0 := by
    linear_combination 50 * hp4  + 10 * h14 + 30 * h16 + 50 * h34 + 50 * h36 + 75 * h37 + 1 * h40 + 100 * h41 + 2 * h43 + 4 * h44
  exact (lt_irrefl _ hh)

theorem cell14_impossible (w : Fin 13 → ℝ) (hp4 : 0 < w 4)
    (h16 : 0 ≤ -3 * w 0 + 2 * w 1 + 2 * w 2 + 2 * w 3 - 3 * w 4 + 2 * w 5 - 3 * w 6 + 2 * w 7 + 2 * w 8 - 3 * w 9 + 2 * w 10 + 2 * w 11 + 2 * w 12)
    (h18 : 0 ≤ 2 * w 0 - 3 * w 1 - 3 * w 2 + 2 * w 3 + 2 * w 4 + 2 * w 5 + 2 * w 6 - 3 * w 7 + 2 * w 8 + 2 * w 9 - 3 * w 10 + 2 * w 11 + 2 * w 12)
    (h22 : 0 ≤ 2 * w 0 + 2 * w 1 + 2 * w 2 + 2 * w 3 - 3 * w 4 + 2 * w 5 - 3 * w 6 + 2 * w 7 - 3 * w 8 + 2 * w 9 + 2 * w 10 - 3 * w 11 + 2 * w 12)
    (h31 : 0 ≤ 2 * w 0 + 2 * w 1 + 2 * w 2 + 2 * w 3 - 3 * w 4 - 3 * w 5 + 2 * w 6 + 2 * w 7 + 2 * w 8 - 3 * w 9 + 2 * w 10 + 2 * w 11 - 3 * w 12)
    (h37 : 0 ≤ -w 0 - w 1 - w 2 - w 3 - w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12)
    (h41 : 0 ≤ w 0 + w 1 - w 2 - w 3 + w 4 - w 5 + w 6 - w 7 - w 8 + w 9 - w 10 - w 11 - w 12)
    (h42 : 0 ≤ 11 * w 0 + 11 * w 1 + 11 * w 2 - 39 * w 3 - 39 * w 4 + 11 * w 5 + 11 * w 6 + 11 * w 7 + 11 * w 8 + 11 * w 9 + 11 * w 10 + 11 * w 11 + 11 * w 12)
    (h43 : 0 ≤ 39 * w 0 - 11 * w 1 - 11 * w 2 - 11 * w 3 + 39 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    (h45 : 0 ≤ -11 * w 0 - 11 * w 1 + 39 * w 2 + 39 * w 3 - 11 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    : False := by
  have hh : (0 : ℝ) < 0 := by
    linear_combination 150 * hp4  + 160 * h16 + 10 * h18 + 10 * h22 + 10 * h31 + 400 * h37 + 400 * h41 + 1 * h42 + 15 * h43 + 16 * h45
  exact (lt_irrefl _ hh)

theorem cell15_impossible (w : Fin 13 → ℝ) (hp4 : 0 < w 4)
    (h14 : 0 ≤ 2 * w 0 + 2 * w 1 + 2 * w 2 - 3 * w 3 - 3 * w 4 - 3 * w 5 + 2 * w 6 + 2 * w 7 - 3 * w 8 + 2 * w 9 + 2 * w 10 + 2 * w 11 + 2 * w 12)
    (h16 : 0 ≤ -3 * w 0 + 2 * w 1 + 2 * w 2 + 2 * w 3 - 3 * w 4 + 2 * w 5 - 3 * w 6 + 2 * w 7 + 2 * w 8 - 3 * w 9 + 2 * w 10 + 2 * w 11 + 2 * w 12)
    (h18 : 0 ≤ 2 * w 0 - 3 * w 1 - 3 * w 2 + 2 * w 3 + 2 * w 4 + 2 * w 5 + 2 * w 6 - 3 * w 7 + 2 * w 8 + 2 * w 9 - 3 * w 10 + 2 * w 11 + 2 * w 12)
    (h22 : 0 ≤ 2 * w 0 + 2 * w 1 + 2 * w 2 + 2 * w 3 - 3 * w 4 + 2 * w 5 - 3 * w 6 + 2 * w 7 - 3 * w 8 + 2 * w 9 + 2 * w 10 - 3 * w 11 + 2 * w 12)
    (h31 : 0 ≤ 2 * w 0 + 2 * w 1 + 2 * w 2 + 2 * w 3 - 3 * w 4 - 3 * w 5 + 2 * w 6 + 2 * w 7 + 2 * w 8 - 3 * w 9 + 2 * w 10 + 2 * w 11 - 3 * w 12)
    (h34 : 0 ≤ w 5 - w 6)
    (h36 : 0 ≤ w 8 - w 9)
    (h37 : 0 ≤ -w 0 - w 1 - w 2 - w 3 - w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12)
    (h41 : 0 ≤ w 0 + w 1 - w 2 - w 3 + w 4 - w 5 + w 6 - w 7 - w 8 + w 9 - w 10 - w 11 - w 12)
    (h43 : 0 ≤ 39 * w 0 - 11 * w 1 - 11 * w 2 - 11 * w 3 + 39 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    (h45 : 0 ≤ -11 * w 0 - 11 * w 1 + 39 * w 2 + 39 * w 3 - 11 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    : False := by
  have hh : (0 : ℝ) < 0 := by
    linear_combination 75 * hp4  + 5 * h14 + 75 * h16 + 5 * h18 + 5 * h22 + 5 * h31 + 25 * h34 + 25 * h36 + 200 * h37 + 200 * h41 + 7 * h43 + 8 * h45
  exact (lt_irrefl _ hh)

theorem cell17_impossible (w : Fin 13 → ℝ) (hp4 : 0 < w 4)
    (h14 : 0 ≤ 2 * w 0 + 2 * w 1 + 2 * w 2 - 3 * w 3 - 3 * w 4 - 3 * w 5 + 2 * w 6 + 2 * w 7 - 3 * w 8 + 2 * w 9 + 2 * w 10 + 2 * w 11 + 2 * w 12)
    (h37 : 0 ≤ -w 0 - w 1 - w 2 - w 3 - w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12)
    (h38 : 0 ≤ -w 0 - w 1 + w 2 + w 3 + w 4 + w 5 - w 6 - w 7 + w 8 - w 9 - w 10 - w 11 - w 12)
    (h39 : 0 ≤ -39 * w 0 + 11 * w 1 + 11 * w 2 + 11 * w 3 - 39 * w 4 + 11 * w 5 + 11 * w 6 + 11 * w 7 + 11 * w 8 + 11 * w 9 + 11 * w 10 + 11 * w 11 + 11 * w 12)
    (h40 : 0 ≤ 11 * w 0 - 39 * w 1 - 39 * w 2 + 11 * w 3 + 11 * w 4 + 11 * w 5 + 11 * w 6 + 11 * w 7 + 11 * w 8 + 11 * w 9 + 11 * w 10 + 11 * w 11 + 11 * w 12)
    (h43 : 0 ≤ 39 * w 0 + 39 * w 1 - 11 * w 2 - 11 * w 3 - 11 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    (h44 : 0 ≤ -11 * w 0 - 11 * w 1 - 11 * w 2 + 39 * w 3 + 39 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    : False := by
  have hh : (0 : ℝ) < 0 := by
    linear_combination 50 * hp4  + 40 * h14 + 75 * h37 + 100 * h38 + 1 * h39 + 1 * h40 + 4 * h43 + 3 * h44
  exact (lt_irrefl _ hh)

theorem cell18_impossible (w : Fin 13 → ℝ) (hp4 : 0 < w 4)
    (h15 : 0 ≤ -3 * w 0 - 3 * w 1 + 2 * w 2 + 2 * w 3 + 2 * w 4 + 2 * w 5 - 3 * w 6 + 2 * w 7 + 2 * w 8 - 3 * w 9 + 2 * w 10 + 2 * w 11 + 2 * w 12)
    (h37 : 0 ≤ -w 0 - w 1 - w 2 - w 3 - w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12)
    (h41 : 0 ≤ w 0 + w 1 - w 2 - w 3 + w 4 - w 5 + w 6 - w 7 - w 8 + w 9 - w 10 - w 11 - w 12)
    (h43 : 0 ≤ 39 * w 0 + 39 * w 1 - 11 * w 2 - 11 * w 3 - 11 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    (h44 : 0 ≤ -11 * w 0 - 11 * w 1 + 39 * w 2 + 39 * w 3 - 11 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    : False := by
  have hh : (0 : ℝ) < 0 := by
    linear_combination 20 * hp4  + 6 * h15 + 25 * h37 + 15 * h41 + 1 * h43 + 1 * h44
  exact (lt_irrefl _ hh)

theorem cell19_impossible (w : Fin 13 → ℝ) (hp4 : 0 < w 4)
    (h13 : 0 ≤ 2 * w 0 + 2 * w 1 - 3 * w 2 - 3 * w 3 + 2 * w 4 - 3 * w 5 + 2 * w 6 + 2 * w 7 - 3 * w 8 + 2 * w 9 + 2 * w 10 + 2 * w 11 + 2 * w 12)
    (h37 : 0 ≤ -w 0 - w 1 - w 2 - w 3 - w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12)
    (h38 : 0 ≤ -w 0 - w 1 + w 2 + w 3 + w 4 + w 5 - w 6 - w 7 + w 8 - w 9 - w 10 - w 11 - w 12)
    (h43 : 0 ≤ 39 * w 0 + 39 * w 1 - 11 * w 2 - 11 * w 3 - 11 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    (h44 : 0 ≤ -11 * w 0 - 11 * w 1 + 39 * w 2 + 39 * w 3 - 11 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    : False := by
  have hh : (0 : ℝ) < 0 := by
    linear_combination 20 * hp4  + 6 * h13 + 25 * h37 + 15 * h38 + 1 * h43 + 1 * h44
  exact (lt_irrefl _ hh)

theorem cell21_impossible (w : Fin 13 → ℝ) (hp4 : 0 < w 4)
    (h14 : 0 ≤ 2 * w 0 + 2 * w 1 + 2 * w 2 - 3 * w 3 - 3 * w 4 - 3 * w 5 + 2 * w 6 + 2 * w 7 - 3 * w 8 + 2 * w 9 + 2 * w 10 + 2 * w 11 + 2 * w 12)
    (h18 : 0 ≤ 2 * w 0 - 3 * w 1 - 3 * w 2 + 2 * w 3 + 2 * w 4 + 2 * w 5 + 2 * w 6 - 3 * w 7 + 2 * w 8 + 2 * w 9 - 3 * w 10 + 2 * w 11 + 2 * w 12)
    (h22 : 0 ≤ 2 * w 0 + 2 * w 1 + 2 * w 2 + 2 * w 3 - 3 * w 4 + 2 * w 5 - 3 * w 6 + 2 * w 7 - 3 * w 8 + 2 * w 9 + 2 * w 10 - 3 * w 11 + 2 * w 12)
    (h31 : 0 ≤ 2 * w 0 + 2 * w 1 + 2 * w 2 + 2 * w 3 - 3 * w 4 - 3 * w 5 + 2 * w 6 + 2 * w 7 + 2 * w 8 - 3 * w 9 + 2 * w 10 + 2 * w 11 - 3 * w 12)
    (h37 : 0 ≤ -w 0 - w 1 - w 2 - w 3 - w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12)
    (h38 : 0 ≤ -w 0 - w 1 + w 2 + w 3 + w 4 + w 5 - w 6 - w 7 + w 8 - w 9 - w 10 - w 11 - w 12)
    (h39 : 0 ≤ -39 * w 0 + 11 * w 1 + 11 * w 2 + 11 * w 3 - 39 * w 4 + 11 * w 5 + 11 * w 6 + 11 * w 7 + 11 * w 8 + 11 * w 9 + 11 * w 10 + 11 * w 11 + 11 * w 12)
    (h43 : 0 ≤ 39 * w 0 + 39 * w 1 - 11 * w 2 - 11 * w 3 - 11 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    (h45 : 0 ≤ -11 * w 0 - 11 * w 1 - 11 * w 2 + 39 * w 3 + 39 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    : False := by
  have hh : (0 : ℝ) < 0 := by
    linear_combination 150 * hp4  + 160 * h14 + 10 * h18 + 10 * h22 + 10 * h31 + 400 * h37 + 400 * h38 + 1 * h39 + 16 * h43 + 15 * h45
  exact (lt_irrefl _ hh)

theorem cell22_impossible (w : Fin 13 → ℝ) (hp4 : 0 < w 4)
    (h13 : 0 ≤ 2 * w 0 + 2 * w 1 - 3 * w 2 - 3 * w 3 + 2 * w 4 - 3 * w 5 + 2 * w 6 + 2 * w 7 - 3 * w 8 + 2 * w 9 + 2 * w 10 + 2 * w 11 + 2 * w 12)
    (h37 : 0 ≤ -w 0 - w 1 - w 2 - w 3 - w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12)
    (h38 : 0 ≤ -w 0 - w 1 + w 2 + w 3 + w 4 + w 5 - w 6 - w 7 + w 8 - w 9 - w 10 - w 11 - w 12)
    (h43 : 0 ≤ 39 * w 0 + 39 * w 1 - 11 * w 2 - 11 * w 3 - 11 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    (h45 : 0 ≤ -11 * w 0 - 11 * w 1 + 39 * w 2 + 39 * w 3 - 11 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    : False := by
  have hh : (0 : ℝ) < 0 := by
    linear_combination 20 * hp4  + 6 * h13 + 25 * h37 + 15 * h38 + 1 * h43 + 1 * h45
  exact (lt_irrefl _ hh)

theorem cell23_impossible (w : Fin 13 → ℝ) (hp4 : 0 < w 4)
    (h14 : 0 ≤ 2 * w 0 + 2 * w 1 + 2 * w 2 - 3 * w 3 - 3 * w 4 - 3 * w 5 + 2 * w 6 + 2 * w 7 - 3 * w 8 + 2 * w 9 + 2 * w 10 + 2 * w 11 + 2 * w 12)
    (h37 : 0 ≤ -w 0 - w 1 - w 2 - w 3 - w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12)
    (h38 : 0 ≤ -w 0 - w 1 + w 2 + w 3 + w 4 + w 5 - w 6 - w 7 + w 8 - w 9 - w 10 - w 11 - w 12)
    (h43 : 0 ≤ 39 * w 0 + 39 * w 1 - 11 * w 2 - 11 * w 3 - 11 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    (h45 : 0 ≤ -11 * w 0 - 11 * w 1 + 39 * w 2 + 39 * w 3 - 11 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    (h46 : 0 ≤ -11 * w 0 - 11 * w 1 - 11 * w 2 + 39 * w 3 + 39 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    : False := by
  have hh : (0 : ℝ) < 0 := by
    linear_combination 100 * hp4  + 30 * h14 + 125 * h37 + 75 * h38 + 5 * h43 + 2 * h45 + 3 * h46
  exact (lt_irrefl _ hh)

theorem cell25_impossible (w : Fin 13 → ℝ) (hp4 : 0 < w 4)
    (h3 : 0 ≤ w 3)
    (h14 : 0 ≤ 2 * w 0 + 2 * w 1 + 2 * w 2 - 3 * w 3 - 3 * w 4 - 3 * w 5 + 2 * w 6 + 2 * w 7 - 3 * w 8 + 2 * w 9 + 2 * w 10 + 2 * w 11 + 2 * w 12)
    (h37 : 0 ≤ -w 0 - w 1 - w 2 - w 3 - w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12)
    (h38 : 0 ≤ -w 0 - w 1 + w 2 + w 3 + w 4 + w 5 - w 6 - w 7 + w 8 - w 9 - w 10 - w 11 - w 12)
    (h43 : 0 ≤ 39 * w 0 + 39 * w 1 - 11 * w 2 - 11 * w 3 - 11 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    (h45 : 0 ≤ -11 * w 0 - 11 * w 1 - 11 * w 2 + 39 * w 3 + 39 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    : False := by
  have hh : (0 : ℝ) < 0 := by
    linear_combination 100 * hp4  + 100 * h3 + 110 * h14 + 275 * h37 + 275 * h38 + 11 * h43 + 9 * h45
  exact (lt_irrefl _ hh)

theorem cell26_impossible (w : Fin 13 → ℝ) (hp4 : 0 < w 4)
    (h13 : 0 ≤ 2 * w 0 + 2 * w 1 - 3 * w 2 - 3 * w 3 + 2 * w 4 - 3 * w 5 + 2 * w 6 + 2 * w 7 - 3 * w 8 + 2 * w 9 + 2 * w 10 + 2 * w 11 + 2 * w 12)
    (h37 : 0 ≤ -w 0 - w 1 - w 2 - w 3 - w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12)
    (h38 : 0 ≤ -w 0 - w 1 + w 2 + w 3 + w 4 + w 5 - w 6 - w 7 + w 8 - w 9 - w 10 - w 11 - w 12)
    (h43 : 0 ≤ 39 * w 0 + 39 * w 1 - 11 * w 2 - 11 * w 3 - 11 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    (h45 : 0 ≤ -11 * w 0 - 11 * w 1 + 39 * w 2 + 39 * w 3 - 11 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    : False := by
  have hh : (0 : ℝ) < 0 := by
    linear_combination 20 * hp4  + 6 * h13 + 25 * h37 + 15 * h38 + 1 * h43 + 1 * h45
  exact (lt_irrefl _ hh)

theorem cell27_impossible (w : Fin 13 → ℝ) (hp4 : 0 < w 4)
    (h14 : 0 ≤ 2 * w 0 + 2 * w 1 + 2 * w 2 - 3 * w 3 - 3 * w 4 - 3 * w 5 + 2 * w 6 + 2 * w 7 - 3 * w 8 + 2 * w 9 + 2 * w 10 + 2 * w 11 + 2 * w 12)
    (h37 : 0 ≤ -w 0 - w 1 - w 2 - w 3 - w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12)
    (h38 : 0 ≤ -w 0 - w 1 + w 2 + w 3 + w 4 + w 5 - w 6 - w 7 + w 8 - w 9 - w 10 - w 11 - w 12)
    (h43 : 0 ≤ 39 * w 0 + 39 * w 1 - 11 * w 2 - 11 * w 3 - 11 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    (h45 : 0 ≤ -11 * w 0 - 11 * w 1 + 39 * w 2 + 39 * w 3 - 11 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    (h46 : 0 ≤ -11 * w 0 - 11 * w 1 - 11 * w 2 + 39 * w 3 + 39 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    : False := by
  have hh : (0 : ℝ) < 0 := by
    linear_combination 100 * hp4  + 30 * h14 + 125 * h37 + 75 * h38 + 5 * h43 + 2 * h45 + 3 * h46
  exact (lt_irrefl _ hh)

theorem cell29_impossible (w : Fin 13 → ℝ) (hp4 : 0 < w 4)
    (h3 : 0 ≤ w 3)
    (h14 : 0 ≤ 2 * w 0 + 2 * w 1 + 2 * w 2 - 3 * w 3 - 3 * w 4 - 3 * w 5 + 2 * w 6 + 2 * w 7 - 3 * w 8 + 2 * w 9 + 2 * w 10 + 2 * w 11 + 2 * w 12)
    (h37 : 0 ≤ -w 0 - w 1 - w 2 - w 3 - w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12)
    (h38 : 0 ≤ -w 0 - w 1 + w 2 + w 3 + w 4 + w 5 - w 6 - w 7 + w 8 - w 9 - w 10 - w 11 - w 12)
    (h43 : 0 ≤ 39 * w 0 + 39 * w 1 - 11 * w 2 - 11 * w 3 - 11 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    (h46 : 0 ≤ -11 * w 0 - 11 * w 1 - 11 * w 2 + 39 * w 3 + 39 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    : False := by
  have hh : (0 : ℝ) < 0 := by
    linear_combination 100 * hp4  + 100 * h3 + 110 * h14 + 275 * h37 + 275 * h38 + 11 * h43 + 9 * h46
  exact (lt_irrefl _ hh)

theorem cell30_impossible (w : Fin 13 → ℝ) (hp4 : 0 < w 4)
    (h13 : 0 ≤ 2 * w 0 + 2 * w 1 - 3 * w 2 - 3 * w 3 + 2 * w 4 - 3 * w 5 + 2 * w 6 + 2 * w 7 - 3 * w 8 + 2 * w 9 + 2 * w 10 + 2 * w 11 + 2 * w 12)
    (h37 : 0 ≤ -w 0 - w 1 - w 2 - w 3 - w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12)
    (h38 : 0 ≤ -w 0 - w 1 + w 2 + w 3 + w 4 + w 5 - w 6 - w 7 + w 8 - w 9 - w 10 - w 11 - w 12)
    (h43 : 0 ≤ 39 * w 0 + 39 * w 1 - 11 * w 2 - 11 * w 3 - 11 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    (h46 : 0 ≤ -11 * w 0 - 11 * w 1 + 39 * w 2 + 39 * w 3 - 11 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    : False := by
  have hh : (0 : ℝ) < 0 := by
    linear_combination 20 * hp4  + 6 * h13 + 25 * h37 + 15 * h38 + 1 * h43 + 1 * h46
  exact (lt_irrefl _ hh)

theorem cell31_impossible (w : Fin 13 → ℝ) (hp4 : 0 < w 4)
    (h37 : 0 ≤ -w 0 - w 1 - w 2 - w 3 - w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12)
    (h43 : 0 ≤ 39 * w 0 + 39 * w 1 - 11 * w 2 - 11 * w 3 - 11 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    (h44 : 0 ≤ 39 * w 0 - 11 * w 1 - 11 * w 2 - 11 * w 3 + 39 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    (h45 : 0 ≤ -11 * w 0 + 39 * w 1 + 39 * w 2 - 11 * w 3 - 11 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    (h46 : 0 ≤ -11 * w 0 - 11 * w 1 + 39 * w 2 + 39 * w 3 - 11 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    (h47 : 0 ≤ -11 * w 0 - 11 * w 1 - 11 * w 2 + 39 * w 3 + 39 * w 4 - 11 * w 5 - 11 * w 6 - 11 * w 7 - 11 * w 8 - 11 * w 9 - 11 * w 10 - 11 * w 11 - 11 * w 12)
    : False := by
  have hh : (0 : ℝ) < 0 := by
    linear_combination 250 * hp4  + 275 * h37 + 8 * h43 + 3 * h44 + 3 * h45 + 8 * h46 + 3 * h47
  exact (lt_irrefl _ hh)

end W113.GadgetHeavy

#print axioms W113.GadgetHeavy.cell02_impossible
#print axioms W113.GadgetHeavy.cell03_impossible
#print axioms W113.GadgetHeavy.cell06_impossible
#print axioms W113.GadgetHeavy.cell07_impossible
#print axioms W113.GadgetHeavy.cell10_impossible
#print axioms W113.GadgetHeavy.cell11_impossible
#print axioms W113.GadgetHeavy.cell14_impossible
#print axioms W113.GadgetHeavy.cell15_impossible
#print axioms W113.GadgetHeavy.cell17_impossible
#print axioms W113.GadgetHeavy.cell18_impossible
#print axioms W113.GadgetHeavy.cell19_impossible
#print axioms W113.GadgetHeavy.cell21_impossible
#print axioms W113.GadgetHeavy.cell22_impossible
#print axioms W113.GadgetHeavy.cell23_impossible
#print axioms W113.GadgetHeavy.cell25_impossible
#print axioms W113.GadgetHeavy.cell26_impossible
#print axioms W113.GadgetHeavy.cell27_impossible
#print axioms W113.GadgetHeavy.cell29_impossible
#print axioms W113.GadgetHeavy.cell30_impossible
#print axioms W113.GadgetHeavy.cell31_impossible
