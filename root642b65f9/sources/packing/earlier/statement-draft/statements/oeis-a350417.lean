import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Erase

/-!
# The 61 proposed values of OEIS A350417

Antoine Beaulieu introduced the sequence on December 29, 2021. Pontus von
Brömssen corrected the term at width 19 and supplied the terms from width 21
on November 15, 2022. The entry describes these values as conjectures from
drawings. Source: https://oeis.org/A350417

The tiles are axis-aligned squares with real lower-left coordinates. Half-open
rectangles assign shared edges to one of the touching squares. A tile is
indexed by its integer side length, so each size occurs at most once.
-/

namespace OMA.S_oeis_a350417

abbrev Skyline := Nat → Nat
abbrev Positions := Nat → ℝ × ℝ

def spans (p : Positions) (s : Nat) (x : ℝ) : Prop :=
  (p s).1 ≤ x ∧ x < (p s).1 + s

def occupies (p : Positions) (s : Nat) (x y : ℝ) : Prop :=
  spans p s x ∧ (p s).2 ≤ y ∧ y < (p s).2 + s

def column (i : Nat) (x : ℝ) : Prop :=
  (i : ℝ) ≤ x ∧ x < (i : ℝ) + 1

structure Packing (n T : Nat) (h : Skyline) (available tiles : Finset Nat)
    (p : Positions) : Prop where
  inventory : tiles ⊆ available
  bounds : ∀ s ∈ tiles, 0 < s ∧ 0 ≤ (p s).1 ∧ (p s).1 + s ≤ n
  above : ∀ s ∈ tiles, ∀ i < n, ∀ x, column i x → spans p s x → (h i : ℝ) ≤ (p s).2
  disjoint : ∀ s ∈ tiles, ∀ t ∈ tiles, s ≠ t → ∀ x y,
    occupies p s x y → ¬ occupies p t x y
  filled : ∀ i < n, ∀ x, column i x → ∀ y, (h i : ℝ) ≤ y → y < T →
    ∃ s ∈ tiles, occupies p s x y

/-- One square of each integer size from 1 through n. -/
def stock (n : Nat) : Finset Nat := (Finset.range (n+1)).erase 0

/-- Every point directly beneath any square and above the floor is occupied. -/
def NoVoids (tiles : Finset Nat) (p : Positions) : Prop :=
  ∀ s ∈ tiles, ∀ x, spans p s x → ∀ y, 0 ≤ y → y < (p s).2 →
    ∃ t ∈ tiles, occupies p t x y

/-- A source-legal packing attaining T completely filled rows. -/
def Achievable (n T : Nat) : Prop :=
  ∃ tiles p, Packing n T (fun _ => 0) (stock n) tiles p ∧ NoVoids tiles p

/-- Proposed heights at widths 1 through 61. Index 0 is padding. -/
def a (n : Nat) : Nat :=
  [0, 1, 2, 4, 5, 7, 8, 12, 12, 16, 15, 20, 24, 26, 25, 30, 29, 35, 33, 40,
   40, 47, 46, 61, 51, 73, 56, 63, 61, 71, 71, 82, 82, 90, 83, 96, 95, 108,
   99, 108, 111, 127, 102, 146, 144, 130, 150, 150, 161, 144, 160, 175, 173,
   186, 162, 183, 179, 200, 182, 202, 197, 226][n]?.getD 0

theorem main : ∀ n : Nat, 1 ≤ n → n ≤ 61 →
    Achievable n (a n) ∧ ∀ T : Nat, Achievable n T → T ≤ a n := by
  sorry

end OMA.S_oeis_a350417
