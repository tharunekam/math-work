import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos132.SignedArea

open Finset

def area (px py qx qy : ℝ) := (qx-px)*(qy-py)

/-- Two decreasing frontiers have a strict Monge crossing inequality. -/
theorem strict_monge {px₁ py₁ px₂ py₂ qx₁ qy₁ qx₂ qy₂ : ℝ}
    (pₓ : px₁ < px₂) (pᵧ : py₂ < py₁) (qₓ : qx₁ < qx₂) (qᵧ : qy₂ < qy₁) :
    0 < area px₁ py₁ qx₁ qy₁ + area px₂ py₂ qx₂ qy₂ -
      area px₁ py₁ qx₂ qy₂ - area px₂ py₂ qx₁ qy₁ := by
  have eq : area px₁ py₁ qx₁ qy₁ + area px₂ py₂ qx₂ qy₂ -
      area px₁ py₁ qx₂ qy₂ - area px₂ py₂ qx₁ qy₁ =
      (px₂-px₁)*(qy₁-qy₂)+(py₁-py₂)*(qx₂-qx₁) := by
    unfold area
    ring
  rw [eq]
  exact add_pos (mul_pos (sub_pos.mpr pₓ) (sub_pos.mpr qᵧ))
    (mul_pos (sub_pos.mpr pᵧ) (sub_pos.mpr qₓ))

theorem card_of_noncrossing (p q : ℕ) (E : Finset (Fin p × Fin q))
    (ordered : ∀ e ∈ E, ∀ f ∈ E, e.1 < f.1 → e.2 ≤ f.2) :
    E.card ≤ p+q-1 := by
  let code (e : Fin p × Fin q) := e.1.val+e.2.val
  rw [←card_range (p+q-1)]
  apply card_le_card_of_injOn code
  · intro e _
    apply mem_range.mpr
    have x := e.1.isLt
    have y := e.2.isLt
    change e.1.val+e.2.val < p+q-1
    omega
  · intro e he f hf eq
    change e.1.val+e.2.val = f.1.val+f.2.val at eq
    have h₁ : e.1.val = f.1.val := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with h | h
      · have h₂ : e.2.val ≤ f.2.val := ordered e he f hf h
        omega
      · have h₂ : f.2.val ≤ e.2.val := ordered f hf e he h
        omega
    exact Prod.ext (Fin.ext h₁) (Fin.ext (by omega))

/-- The positive-product maximizing pairs between two indexed Pareto
frontiers have at most p+q−1 edges. The upper bound is only required for
geometrically comparable pairs. -/
theorem positive_extreme_pairs (p q : ℕ) (E : Finset (Fin p × Fin q))
    (px py : Fin p → ℝ) (qx qy : Fin q → ℝ) (D : ℝ)
    (P : ∀ i j, i < j → px i < px j ∧ py j < py i)
    (Q : ∀ i j, i < j → qx i < qx j ∧ qy j < qy i)
    (upper : ∀ i j, px i < qx j → py i < qy j → area (px i) (py i) (qx j) (qy j) ≤ D)
    (edge : ∀ e ∈ E, px e.1 < qx e.2 ∧ py e.1 < qy e.2 ∧
      area (px e.1) (py e.1) (qx e.2) (qy e.2) = D) :
    E.card ≤ p+q-1 := by
  apply card_of_noncrossing p q E
  intro e he f hf horizontally
  by_contra hn
  have vertically : f.2.val < e.2.val := by
    change ¬ e.2.val ≤ f.2.val at hn
    omega
  obtain ⟨pₓ,pᵧ⟩ := P e.1 f.1 horizontally
  obtain ⟨qₓ,qᵧ⟩ := Q f.2 e.2 vertically
  obtain ⟨ex,ey,eD⟩ := edge e he
  obtain ⟨fx,fy,fD⟩ := edge f hf
  have aligned₁ := upper e.1 f.2 (pₓ.trans fx) (ey.trans qᵧ)
  have aligned₂ := upper f.1 e.2 (fx.trans qₓ) (pᵧ.trans ey)
  have strict := strict_monge pₓ pᵧ qₓ qᵧ
  linarith only [aligned₁,aligned₂,eD,fD,strict]

end Erdos132.SignedArea

#print axioms Erdos132.SignedArea.card_of_noncrossing
#print axioms Erdos132.SignedArea.positive_extreme_pairs
