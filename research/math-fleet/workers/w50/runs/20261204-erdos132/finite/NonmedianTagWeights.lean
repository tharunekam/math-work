import Mathlib.Tactic

namespace Erdos132.NonmedianTagWeights

/-- Projected tag lists for an equilateral triangle, rhombus, 120° triple,
short double and a single unrestricted pin, respectively. Reflections that are
translates of a listed projection have the same cyclic maxima. -/
def shapes : List (List (List Nat)) :=
  [[[4, 0, 1]], [[3, 4, 0, 1], [2, 1, 0, 4], [4, 0, 0, 1]], [[0, 0, 1], [0, 0, 4], [0, 1, 3], [0, 4, 2], [1, 3, 4], [4, 2, 1]], [[0, 1], [0, 2]], [[0]]]

def pairWeight (weights left right : List Nat) (shift : Nat) : Nat :=
  (left.flatMap fun x => right.map fun y =>
    weights.count ((x + shift + 5 - y) % 5)).sum

def bestPair (weights : List Nat) (left right : List (List Nat)) : Nat :=
  (left.flatMap fun a => right.flatMap fun b =>
    (List.range 5).map fun shift => pairWeight weights a b shift).foldl max 0

def table (weights : List Nat) : List (List Nat) :=
  shapes.map fun a => shapes.map fun b => bestPair weights a b

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem six_hue_weighted : table [0, 0, 2, 3] =
  [[8, 10, 8, 6, 3], [10, 14, 11, 8, 4], [8, 11, 10, 7, 4], [6, 8, 7, 6, 3], [3, 4, 4, 3, 2]] := by decide

theorem seven_hue_single : table [0] =
  [[3, 4, 3, 2, 1], [4, 6, 5, 3, 2], [3, 5, 5, 3, 2], [2, 3, 3, 2, 1], [1, 2, 2, 1, 1]] := by decide

theorem seven_hue_adjacent : table [0, 1, 3] =
  [[6, 8, 6, 4, 2], [8, 11, 9, 6, 3], [6, 9, 8, 5, 3], [4, 6, 5, 4, 2], [2, 3, 3, 2, 1]] := by decide

theorem seven_hue_nonadjacent : table [0, 2] =
  [[4, 6, 5, 3, 2], [6, 8, 6, 4, 2], [5, 6, 5, 4, 2], [3, 4, 4, 3, 2], [2, 2, 2, 2, 1]] := by decide

/-- Seven colours distributed across five tags force a tripled tag or a
doubled pair. The first five pair alternatives are adjacent in cyclic order. -/
theorem seven_colour_cases (a b c d e : Nat) (hs : 7 ≤ a+b+c+d+e) :
    3 ≤ a ∨ 3 ≤ b ∨ 3 ≤ c ∨ 3 ≤ d ∨ 3 ≤ e ∨
    (2 ≤ a ∧ 2 ≤ b) ∨ (2 ≤ b ∧ 2 ≤ c) ∨ (2 ≤ c ∧ 2 ≤ d) ∨
    (2 ≤ d ∧ 2 ≤ e) ∨ (2 ≤ e ∧ 2 ≤ a) ∨
    (2 ≤ a ∧ 2 ≤ c) ∨ (2 ≤ b ∧ 2 ≤ d) ∨ (2 ≤ c ∧ 2 ≤ e) ∨
    (2 ≤ d ∧ 2 ≤ a) ∨ (2 ≤ e ∧ 2 ≤ b) := by omega

#print axioms six_hue_weighted
#print axioms seven_hue_single
#print axioms seven_hue_adjacent
#print axioms seven_hue_nonadjacent
#print axioms seven_colour_cases

end Erdos132.NonmedianTagWeights
