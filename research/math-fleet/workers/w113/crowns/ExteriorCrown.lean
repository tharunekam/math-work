import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A capacity criterion for a mixed sparse half in the 13-vertex Vega graph. -/
namespace Vega113
open scoped BigOperators
abbrev Vertex := Fin 5 ⊕ Fin 8
abbrev p (i : Fin 5) : Vertex := Sum.inl i
abbrev t (i : Fin 8) : Vertex := Sum.inr i
def Adj (x y : Vertex) : Prop :=
  match x, y with
  | Sum.inl p, Sum.inl q =>
      2 ≤ (q.val + 5 - p.val) % 5 ∧ (q.val + 5 - p.val) % 5 ≤ 3
  | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
      ((t.val = 0 ∨ t.val = 3) ∧ p.val < 2) ∨
      ((t.val = 4 ∨ t.val = 1) ∧ 2 ≤ p.val ∧ p.val < 4) ∨
      ((t.val = 2 ∨ t.val = 5) ∧ 4 ≤ p.val)
  | Sum.inr t₁, Sum.inr t₂ =>
      (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
      (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
      (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
      (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
      (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
instance instDecidableAdj : DecidableRel Adj := fun x y => by
  cases x <;> cases y <;> unfold Adj <;> infer_instance

/-- Take all the weight at the first two pentagon vertices and a common amount at the
six exterior vertices touching neither. The exterior support has exactly seven edges. -/
noncomputable def crown (a b u : ℝ) : Vertex → ℝ
  | .inl i => ![a,b,0,0,0] i
  | .inr i => ![0,u,u,0,u,u,u,u] i

theorem crown_mass (a b u : ℝ) : (∑ z, crown a b u z) = a + b + 6*u := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_succ, crown]
  <;> ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
theorem crown_energy (a b u : ℝ) :
    (∑ x, ∑ y, if Adj x y then crown a b u x * crown a b u y else 0) = 14*u^2 := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_succ, crown, Adj]
  <;> norm_num <;> ring

def SparseHalf (w : Vertex → ℝ) : Prop :=
  ∃ s : Vertex → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
    25 * (∑ x, ∑ y, if Adj x y then s x * s y else 0) ≤ 1

theorem exterior_crown_sparse_half (w : Vertex → ℝ) (hw : ∀ z, 0 ≤ w z)
    (hcore : 9 / 50 ≤ w (p 0) + w (p 1))
    (hsmall : w (p 0) + w (p 1) ≤ 1 / 2)
    (hcapacity : ∀ i : Fin 8, i ≠ 0 → i ≠ 3 →
      1 / 2 - (w (p 0) + w (p 1)) ≤ 6 * w (t i)) : SparseHalf w := by
  let u := (1 / 2 - (w (p 0) + w (p 1))) / 6
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hub : u ≤ 4 / 75 := by dsimp [u]; linarith
  have cap (i : Fin 8) (h0 : i ≠ 0) (h3 : i ≠ 3) : u ≤ w (t i) := by
    have h := hcapacity i h0 h3
    dsimp [u]; linarith
  refine ⟨crown (w (p 0)) (w (p 1)) u, ?_, ?_, ?_⟩
  · intro z
    rcases z with i | i
    · fin_cases i <;> simp [crown, hw]
    · fin_cases i <;> simp [crown, hw, hu, cap]
  · rw [crown_mass]
    dsimp [u]; ring
  · rw [crown_energy]
    nlinarith [mul_nonneg (sub_nonneg.mpr hub) (show 0 ≤ 4/75 + u by linarith)]

#print axioms exterior_crown_sparse_half
end Vega113
