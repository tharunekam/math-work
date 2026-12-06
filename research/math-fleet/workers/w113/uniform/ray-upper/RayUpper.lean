import C00BoundaryLower
import H1Bridge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace VegaRayUpper

abbrev V := Fin 13
open W113Vega13
open W113Vega13.AffineSelectors (energy)
open W113Vega13.FlatVega (graph)
open VegaC00Sharp (ray boundary uniform cycleSupport)

set_option maxRecDepth 12000
set_option maxHeartbeats 0

noncomputable def high (t : ℝ) := (26-16*t)/130
noncomputable def low (t : ℝ) := (10*t)/130
noncomputable def leftPivot (t : ℝ) := (13-18*t)/130
noncomputable def rightPivot (t : ℝ) := (13-8*t)/130

noncomputable def left (t : ℝ) (i : V) : ℝ :=
  match i.val with
  | 0 => high t
  | 1 => low t
  | 4 => low t
  | 6 => high t
  | 7 => leftPivot t
  | 9 => low t
  | 10 => low t
  | 11 => low t
  | _ => 0

private theorem left_0 (t : ℝ) : left t 0 = high t := rfl
private theorem left_1 (t : ℝ) : left t 1 = low t := rfl
private theorem left_2 (t : ℝ) : left t 2 = 0 := rfl
private theorem left_3 (t : ℝ) : left t 3 = 0 := rfl
private theorem left_4 (t : ℝ) : left t 4 = low t := rfl
private theorem left_5 (t : ℝ) : left t 5 = 0 := rfl
private theorem left_6 (t : ℝ) : left t 6 = high t := rfl
private theorem left_7 (t : ℝ) : left t 7 = leftPivot t := rfl
private theorem left_8 (t : ℝ) : left t 8 = 0 := rfl
private theorem left_9 (t : ℝ) : left t 9 = low t := rfl
private theorem left_10 (t : ℝ) : left t 10 = low t := rfl
private theorem left_11 (t : ℝ) : left t 11 = low t := rfl
private theorem left_12 (t : ℝ) : left t 12 = 0 := rfl

noncomputable def right (t : ℝ) (i : V) : ℝ :=
  match i.val with
  | 0 => high t
  | 1 => low t
  | 4 => low t
  | 6 => high t
  | 9 => low t
  | 10 => rightPivot t
  | 11 => low t
  | _ => 0

private theorem right_0 (t : ℝ) : right t 0 = high t := rfl
private theorem right_1 (t : ℝ) : right t 1 = low t := rfl
private theorem right_2 (t : ℝ) : right t 2 = 0 := rfl
private theorem right_3 (t : ℝ) : right t 3 = 0 := rfl
private theorem right_4 (t : ℝ) : right t 4 = low t := rfl
private theorem right_5 (t : ℝ) : right t 5 = 0 := rfl
private theorem right_6 (t : ℝ) : right t 6 = high t := rfl
private theorem right_7 (t : ℝ) : right t 7 = 0 := rfl
private theorem right_8 (t : ℝ) : right t 8 = 0 := rfl
private theorem right_9 (t : ℝ) : right t 9 = low t := rfl
private theorem right_10 (t : ℝ) : right t 10 = rightPivot t := rfl
private theorem right_11 (t : ℝ) : right t 11 = low t := rfl
private theorem right_12 (t : ℝ) : right t 12 = 0 := rfl

noncomputable def leftCost (t : ℝ) : ℝ := (338-416*t+328*t^2)/16900
noncomputable def rightCost (t : ℝ) : ℝ := (260*t+40*t^2)/16900
noncomputable def attainedCost (t : ℝ) : ℝ := if t ≤ 13/18 then leftCost t else rightCost t

private theorem ray_coord (t : ℝ) (i : V) :
    ray t i = if i ∈ cycleSupport then high t else low t := by
  by_cases h : i ∈ cycleSupport <;> simp [ray,boundary,uniform,h,high,low] <;> ring

private theorem sum13 {T : Type*} [AddCommMonoid T] (f : V → T) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc] <;> rfl

private theorem row0 (x : V → ℝ) :
    (∑ j, if graph 0 j then x 0 * x j else 0) = x 0 * (x 2 + x 3 + x 5 + x 8) := by
  rw [sum13]
  simp only [if_neg (by decide : ¬ graph 0 0), if_neg (by decide : ¬ graph 0 1), if_pos (by decide : graph 0 2), if_pos (by decide : graph 0 3), if_neg (by decide : ¬ graph 0 4), if_pos (by decide : graph 0 5), if_neg (by decide : ¬ graph 0 6), if_neg (by decide : ¬ graph 0 7), if_pos (by decide : graph 0 8), if_neg (by decide : ¬ graph 0 9), if_neg (by decide : ¬ graph 0 10), if_neg (by decide : ¬ graph 0 11), if_neg (by decide : ¬ graph 0 12)]
  ring

private theorem row1 (x : V → ℝ) :
    (∑ j, if graph 1 j then x 1 * x j else 0) = x 1 * (x 3 + x 4 + x 5 + x 8) := by
  rw [sum13]
  simp only [if_neg (by decide : ¬ graph 1 0), if_neg (by decide : ¬ graph 1 1), if_neg (by decide : ¬ graph 1 2), if_pos (by decide : graph 1 3), if_pos (by decide : graph 1 4), if_pos (by decide : graph 1 5), if_neg (by decide : ¬ graph 1 6), if_neg (by decide : ¬ graph 1 7), if_pos (by decide : graph 1 8), if_neg (by decide : ¬ graph 1 9), if_neg (by decide : ¬ graph 1 10), if_neg (by decide : ¬ graph 1 11), if_neg (by decide : ¬ graph 1 12)]
  ring

private theorem row2 (x : V → ℝ) :
    (∑ j, if graph 2 j then x 2 * x j else 0) = x 2 * (x 0 + x 4 + x 6 + x 9) := by
  rw [sum13]
  simp only [if_pos (by decide : graph 2 0), if_neg (by decide : ¬ graph 2 1), if_neg (by decide : ¬ graph 2 2), if_neg (by decide : ¬ graph 2 3), if_pos (by decide : graph 2 4), if_neg (by decide : ¬ graph 2 5), if_pos (by decide : graph 2 6), if_neg (by decide : ¬ graph 2 7), if_neg (by decide : ¬ graph 2 8), if_pos (by decide : graph 2 9), if_neg (by decide : ¬ graph 2 10), if_neg (by decide : ¬ graph 2 11), if_neg (by decide : ¬ graph 2 12)]
  ring

private theorem row3 (x : V → ℝ) :
    (∑ j, if graph 3 j then x 3 * x j else 0) = x 3 * (x 0 + x 1 + x 6 + x 9) := by
  rw [sum13]
  simp only [if_pos (by decide : graph 3 0), if_pos (by decide : graph 3 1), if_neg (by decide : ¬ graph 3 2), if_neg (by decide : ¬ graph 3 3), if_neg (by decide : ¬ graph 3 4), if_neg (by decide : ¬ graph 3 5), if_pos (by decide : graph 3 6), if_neg (by decide : ¬ graph 3 7), if_neg (by decide : ¬ graph 3 8), if_pos (by decide : graph 3 9), if_neg (by decide : ¬ graph 3 10), if_neg (by decide : ¬ graph 3 11), if_neg (by decide : ¬ graph 3 12)]
  ring

private theorem row4 (x : V → ℝ) :
    (∑ j, if graph 4 j then x 4 * x j else 0) = x 4 * (x 1 + x 2 + x 7 + x 10) := by
  rw [sum13]
  simp only [if_neg (by decide : ¬ graph 4 0), if_pos (by decide : graph 4 1), if_pos (by decide : graph 4 2), if_neg (by decide : ¬ graph 4 3), if_neg (by decide : ¬ graph 4 4), if_neg (by decide : ¬ graph 4 5), if_neg (by decide : ¬ graph 4 6), if_pos (by decide : graph 4 7), if_neg (by decide : ¬ graph 4 8), if_neg (by decide : ¬ graph 4 9), if_pos (by decide : graph 4 10), if_neg (by decide : ¬ graph 4 11), if_neg (by decide : ¬ graph 4 12)]
  ring

private theorem row5 (x : V → ℝ) :
    (∑ j, if graph 5 j then x 5 * x j else 0) = x 5 * (x 0 + x 1 + x 6 + x 10 + x 11) := by
  rw [sum13]
  simp only [if_pos (by decide : graph 5 0), if_pos (by decide : graph 5 1), if_neg (by decide : ¬ graph 5 2), if_neg (by decide : ¬ graph 5 3), if_neg (by decide : ¬ graph 5 4), if_neg (by decide : ¬ graph 5 5), if_pos (by decide : graph 5 6), if_neg (by decide : ¬ graph 5 7), if_neg (by decide : ¬ graph 5 8), if_neg (by decide : ¬ graph 5 9), if_pos (by decide : graph 5 10), if_pos (by decide : graph 5 11), if_neg (by decide : ¬ graph 5 12)]
  ring

private theorem row6 (x : V → ℝ) :
    (∑ j, if graph 6 j then x 6 * x j else 0) = x 6 * (x 2 + x 3 + x 5 + x 7 + x 12) := by
  rw [sum13]
  simp only [if_neg (by decide : ¬ graph 6 0), if_neg (by decide : ¬ graph 6 1), if_pos (by decide : graph 6 2), if_pos (by decide : graph 6 3), if_neg (by decide : ¬ graph 6 4), if_pos (by decide : graph 6 5), if_neg (by decide : ¬ graph 6 6), if_pos (by decide : graph 6 7), if_neg (by decide : ¬ graph 6 8), if_neg (by decide : ¬ graph 6 9), if_neg (by decide : ¬ graph 6 10), if_neg (by decide : ¬ graph 6 11), if_pos (by decide : graph 6 12)]
  ring

private theorem row7 (x : V → ℝ) :
    (∑ j, if graph 7 j then x 7 * x j else 0) = x 7 * (x 4 + x 6 + x 8 + x 11) := by
  rw [sum13]
  simp only [if_neg (by decide : ¬ graph 7 0), if_neg (by decide : ¬ graph 7 1), if_neg (by decide : ¬ graph 7 2), if_neg (by decide : ¬ graph 7 3), if_pos (by decide : graph 7 4), if_neg (by decide : ¬ graph 7 5), if_pos (by decide : graph 7 6), if_neg (by decide : ¬ graph 7 7), if_pos (by decide : graph 7 8), if_neg (by decide : ¬ graph 7 9), if_neg (by decide : ¬ graph 7 10), if_pos (by decide : graph 7 11), if_neg (by decide : ¬ graph 7 12)]
  ring

private theorem row8 (x : V → ℝ) :
    (∑ j, if graph 8 j then x 8 * x j else 0) = x 8 * (x 0 + x 1 + x 7 + x 9 + x 12) := by
  rw [sum13]
  simp only [if_pos (by decide : graph 8 0), if_pos (by decide : graph 8 1), if_neg (by decide : ¬ graph 8 2), if_neg (by decide : ¬ graph 8 3), if_neg (by decide : ¬ graph 8 4), if_neg (by decide : ¬ graph 8 5), if_neg (by decide : ¬ graph 8 6), if_pos (by decide : graph 8 7), if_neg (by decide : ¬ graph 8 8), if_pos (by decide : graph 8 9), if_neg (by decide : ¬ graph 8 10), if_neg (by decide : ¬ graph 8 11), if_pos (by decide : graph 8 12)]
  ring

private theorem row9 (x : V → ℝ) :
    (∑ j, if graph 9 j then x 9 * x j else 0) = x 9 * (x 2 + x 3 + x 8 + x 10 + x 11) := by
  rw [sum13]
  simp only [if_neg (by decide : ¬ graph 9 0), if_neg (by decide : ¬ graph 9 1), if_pos (by decide : graph 9 2), if_pos (by decide : graph 9 3), if_neg (by decide : ¬ graph 9 4), if_neg (by decide : ¬ graph 9 5), if_neg (by decide : ¬ graph 9 6), if_neg (by decide : ¬ graph 9 7), if_pos (by decide : graph 9 8), if_neg (by decide : ¬ graph 9 9), if_pos (by decide : graph 9 10), if_pos (by decide : graph 9 11), if_neg (by decide : ¬ graph 9 12)]
  ring

private theorem row10 (x : V → ℝ) :
    (∑ j, if graph 10 j then x 10 * x j else 0) = x 10 * (x 4 + x 5 + x 9 + x 12) := by
  rw [sum13]
  simp only [if_neg (by decide : ¬ graph 10 0), if_neg (by decide : ¬ graph 10 1), if_neg (by decide : ¬ graph 10 2), if_neg (by decide : ¬ graph 10 3), if_pos (by decide : graph 10 4), if_pos (by decide : graph 10 5), if_neg (by decide : ¬ graph 10 6), if_neg (by decide : ¬ graph 10 7), if_neg (by decide : ¬ graph 10 8), if_pos (by decide : graph 10 9), if_neg (by decide : ¬ graph 10 10), if_neg (by decide : ¬ graph 10 11), if_pos (by decide : graph 10 12)]
  ring

private theorem row11 (x : V → ℝ) :
    (∑ j, if graph 11 j then x 11 * x j else 0) = x 11 * (x 5 + x 7 + x 9 + x 12) := by
  rw [sum13]
  simp only [if_neg (by decide : ¬ graph 11 0), if_neg (by decide : ¬ graph 11 1), if_neg (by decide : ¬ graph 11 2), if_neg (by decide : ¬ graph 11 3), if_neg (by decide : ¬ graph 11 4), if_pos (by decide : graph 11 5), if_neg (by decide : ¬ graph 11 6), if_pos (by decide : graph 11 7), if_neg (by decide : ¬ graph 11 8), if_pos (by decide : graph 11 9), if_neg (by decide : ¬ graph 11 10), if_neg (by decide : ¬ graph 11 11), if_pos (by decide : graph 11 12)]
  ring

private theorem row12 (x : V → ℝ) :
    (∑ j, if graph 12 j then x 12 * x j else 0) = x 12 * (x 6 + x 8 + x 10 + x 11) := by
  rw [sum13]
  simp only [if_neg (by decide : ¬ graph 12 0), if_neg (by decide : ¬ graph 12 1), if_neg (by decide : ¬ graph 12 2), if_neg (by decide : ¬ graph 12 3), if_neg (by decide : ¬ graph 12 4), if_neg (by decide : ¬ graph 12 5), if_pos (by decide : graph 12 6), if_neg (by decide : ¬ graph 12 7), if_pos (by decide : graph 12 8), if_neg (by decide : ¬ graph 12 9), if_pos (by decide : graph 12 10), if_pos (by decide : graph 12 11), if_neg (by decide : ¬ graph 12 12)]
  ring

/-- The original graph's ordered energy counts its 28 unordered edges twice. -/
theorem original_energy_formula (x : V → ℝ) :
    energy graph x = 2 * (x 0 * x 2 + x 0 * x 3 + x 0 * x 5 + x 0 * x 8 + x 1 * x 3 + x 1 * x 4 + x 1 * x 5 + x 1 * x 8 + x 2 * x 4 + x 2 * x 6 + x 2 * x 9 + x 3 * x 6 + x 3 * x 9 + x 4 * x 7 + x 4 * x 10 + x 5 * x 6 + x 5 * x 10 + x 5 * x 11 + x 6 * x 7 + x 6 * x 12 + x 7 * x 8 + x 7 * x 11 + x 8 * x 9 + x 8 * x 12 + x 9 * x 10 + x 9 * x 11 + x 10 * x 12 + x 11 * x 12) := by
  unfold energy
  rw [sum13, row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12]
  ring

private theorem left_mass (t : ℝ) : (∑ i, left t i) = 1/2 := by
  rw [sum13]
  simp only [left_0, left_1, left_2, left_3, left_4, left_5, left_6, left_7, left_8, left_9, left_10, left_11, left_12,high,low,leftPivot]
  ring

private theorem right_mass (t : ℝ) : (∑ i, right t i) = 1/2 := by
  rw [sum13]
  simp only [right_0, right_1, right_2, right_3, right_4, right_5, right_6, right_7, right_8, right_9, right_10, right_11, right_12,high,low,rightPivot]
  ring

private theorem left_energy (t : ℝ) : energy graph (left t) / 2 = leftCost t := by
  rw [original_energy_formula]
  simp only [left_0, left_1, left_2, left_3, left_4, left_5, left_6, left_7, left_8, left_9, left_10, left_11, left_12,high,low,leftPivot,leftCost]
  ring

private theorem right_energy (t : ℝ) : energy graph (right t) / 2 = rightCost t := by
  rw [original_energy_formula]
  simp only [right_0, right_1, right_2, right_3, right_4, right_5, right_6, right_7, right_8, right_9, right_10, right_11, right_12,high,low,rightPivot,rightCost]
  ring

private theorem on13 (P : V → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) :
    ∀ i, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12

theorem left_attains (t : ℝ) (ht : 0 ≤ t) (hcut : t ≤ 13/18) :
    (∀ i, 0 ≤ left t i ∧ left t i ≤ ray t i) ∧
      (∑ i, left t i) = 1/2 ∧ energy graph (left t) / 2 = leftCost t := by
  refine ⟨?_,left_mass t,left_energy t⟩
  apply on13 (fun i => 0 ≤ left t i ∧ left t i ≤ ray t i)
  · simp only [left_0, ray_coord, if_pos (by decide : (0 : V) ∈ cycleSupport), high, low, leftPivot]
    constructor <;> linarith
  · simp only [left_1, ray_coord, if_neg (by decide : (1 : V) ∉ cycleSupport), high, low, leftPivot]
    constructor <;> linarith
  · simp only [left_2, ray_coord, if_neg (by decide : (2 : V) ∉ cycleSupport), high, low, leftPivot]
    constructor <;> linarith
  · simp only [left_3, ray_coord, if_neg (by decide : (3 : V) ∉ cycleSupport), high, low, leftPivot]
    constructor <;> linarith
  · simp only [left_4, ray_coord, if_neg (by decide : (4 : V) ∉ cycleSupport), high, low, leftPivot]
    constructor <;> linarith
  · simp only [left_5, ray_coord, if_pos (by decide : (5 : V) ∈ cycleSupport), high, low, leftPivot]
    constructor <;> linarith
  · simp only [left_6, ray_coord, if_pos (by decide : (6 : V) ∈ cycleSupport), high, low, leftPivot]
    constructor <;> linarith
  · simp only [left_7, ray_coord, if_pos (by decide : (7 : V) ∈ cycleSupport), high, low, leftPivot]
    constructor <;> linarith
  · simp only [left_8, ray_coord, if_pos (by decide : (8 : V) ∈ cycleSupport), high, low, leftPivot]
    constructor <;> linarith
  · simp only [left_9, ray_coord, if_neg (by decide : (9 : V) ∉ cycleSupport), high, low, leftPivot]
    constructor <;> linarith
  · simp only [left_10, ray_coord, if_neg (by decide : (10 : V) ∉ cycleSupport), high, low, leftPivot]
    constructor <;> linarith
  · simp only [left_11, ray_coord, if_neg (by decide : (11 : V) ∉ cycleSupport), high, low, leftPivot]
    constructor <;> linarith
  · simp only [left_12, ray_coord, if_neg (by decide : (12 : V) ∉ cycleSupport), high, low, leftPivot]
    constructor <;> linarith

theorem right_attains (t : ℝ) (hcut : 13/18 ≤ t) (ht : t ≤ 1) :
    (∀ i, 0 ≤ right t i ∧ right t i ≤ ray t i) ∧
      (∑ i, right t i) = 1/2 ∧ energy graph (right t) / 2 = rightCost t := by
  refine ⟨?_,right_mass t,right_energy t⟩
  apply on13 (fun i => 0 ≤ right t i ∧ right t i ≤ ray t i)
  · simp only [right_0, ray_coord, if_pos (by decide : (0 : V) ∈ cycleSupport), high, low, rightPivot]
    constructor <;> linarith
  · simp only [right_1, ray_coord, if_neg (by decide : (1 : V) ∉ cycleSupport), high, low, rightPivot]
    constructor <;> linarith
  · simp only [right_2, ray_coord, if_neg (by decide : (2 : V) ∉ cycleSupport), high, low, rightPivot]
    constructor <;> linarith
  · simp only [right_3, ray_coord, if_neg (by decide : (3 : V) ∉ cycleSupport), high, low, rightPivot]
    constructor <;> linarith
  · simp only [right_4, ray_coord, if_neg (by decide : (4 : V) ∉ cycleSupport), high, low, rightPivot]
    constructor <;> linarith
  · simp only [right_5, ray_coord, if_pos (by decide : (5 : V) ∈ cycleSupport), high, low, rightPivot]
    constructor <;> linarith
  · simp only [right_6, ray_coord, if_pos (by decide : (6 : V) ∈ cycleSupport), high, low, rightPivot]
    constructor <;> linarith
  · simp only [right_7, ray_coord, if_pos (by decide : (7 : V) ∈ cycleSupport), high, low, rightPivot]
    constructor <;> linarith
  · simp only [right_8, ray_coord, if_pos (by decide : (8 : V) ∈ cycleSupport), high, low, rightPivot]
    constructor <;> linarith
  · simp only [right_9, ray_coord, if_neg (by decide : (9 : V) ∉ cycleSupport), high, low, rightPivot]
    constructor <;> linarith
  · simp only [right_10, ray_coord, if_neg (by decide : (10 : V) ∉ cycleSupport), high, low, rightPivot]
    constructor <;> linarith
  · simp only [right_11, ray_coord, if_neg (by decide : (11 : V) ∉ cycleSupport), high, low, rightPivot]
    constructor <;> linarith
  · simp only [right_12, ray_coord, if_neg (by decide : (12 : V) ∉ cycleSupport), high, low, rightPivot]
    constructor <;> linarith

theorem same_at_switch : left (13/18) = right (13/18) := by
  funext i
  fin_cases i <;> norm_num [left,right,high,low,leftPivot,rightPivot]

theorem costs_at_switch : leftCost (13/18) = 1/81 ∧ rightCost (13/18) = 1/81 := by
  norm_num [leftCost,rightCost]

theorem distinguished_costs :
    attainedCost 0 = 1/50 ∧ attainedCost (26/41) = 1/82 ∧ attainedCost 1 = 3/169 := by
  norm_num [attainedCost,leftCost,rightCost]

theorem flat_ray_attains (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ ray t i) ∧ (∑ i, s i) = 1/2 ∧
      energy graph s / 2 = attainedCost t := by
  by_cases h : t ≤ 13/18
  · simpa only [attainedCost,if_pos h] using
      (show ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ ray t i) ∧ (∑ i, s i) = 1/2 ∧
        energy graph s / 2 = leftCost t from ⟨left t,left_attains t h0 h⟩)
  · simpa only [attainedCost,if_neg h] using
      (show ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ ray t i) ∧ (∑ i, s i) = 1/2 ∧
        energy graph s / 2 = rightCost t from ⟨right t,right_attains t (le_of_lt (lt_of_not_ge h)) h1⟩)

/-- The stated unordered energy is attained on the literal registered Vega13 type and adjacency. -/
theorem original_ray_attains (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ s : W113Vega13.Vertex → ℝ,
      (∀ v, 0 ≤ s v ∧ s v ≤ ray t (FlatVega.flatten v)) ∧ (∑ v, s v) = 1/2 ∧
      energy W113Vega13.Adj s / 2 = attainedCost t := by
  obtain ⟨x,hx,hm,he⟩ := flat_ray_attains t h0 h1
  refine ⟨fun v => x (FlatVega.flatten v), fun v => hx _, (FlatVega.flatten.sum_comp x).trans hm, ?_⟩
  rw [FlatTransport.energy_transport FlatVega.flatten Adj graph FlatVega.graph_agrees x]
  exact he

end VegaRayUpper

#print axioms VegaRayUpper.left_attains
#print axioms VegaRayUpper.right_attains
#print axioms VegaRayUpper.same_at_switch
#print axioms VegaRayUpper.original_ray_attains
