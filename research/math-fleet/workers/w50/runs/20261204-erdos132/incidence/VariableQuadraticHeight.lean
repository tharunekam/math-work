import QuadraticPrimeBudget
import IntrinsicPolynomialHeight

namespace Erdos132.VariableQuadraticHeight

open Finset
open Erdos132.PlanarGram (Plane)
open Erdos132.QuadraticPrimeBudget (exponent)
open OMA.S_erdos_132 (rareDistances)

/-- Explicit intrinsic discriminant bound. Both the square class c of the
normalized area and the point configuration may vary with the number of sites. -/
theorem of_size (A : Finset Plane) (c D m : ℕ) (hc : 0<c)
    (model : IntrinsicPolynomialHeight.Model A c D)
    (two : 2≤A.card) (coeff : 4*c≤A.card)
    (size : (4*c)^(2*exponent ((2*D+1)*(m-1)+1))<A.card) :
    m≤(rareDistances A).card := by
  obtain ⟨f,t,label,rational,height⟩ := IntrinsicPolynomialHeight.rational_model A c D hc model
  obtain ⟨site,tag,represent,bound⟩ := RationalQuadraticHeight.integral_model A c D hc two coeff
    f t label rational height
  obtain ⟨P,number,budget,eligible⟩ :=
    QuadraticPrimeBudget.effective_squared_list c ((2*D+1)*(m-1)+1) hc
  have enough := QuadraticLatticeHeight.height_count c A site tag represent (2*D+1) bound
    P eligible two (budget.trans_lt size)
  rw [number] at enough
  by_contra! few
  have scale := Nat.mul_le_mul_left (2*D+1) (show (rareDistances A).card≤ m-1 by omega)
  omega

/-- Subpolynomial growth means that every fixed power of four times the
square-class parameter eventually lies below the number of sites. For
families with a fixed polynomial distance height, this forces divergence. -/
theorem subpolynomial (D : ℕ) (A : ℕ → Finset Plane) (c : ℕ → ℕ)
    (positive : ∀ j,0<c j) (model : ∀ j,IntrinsicPolynomialHeight.Model (A j) (c j) D)
    (slow : ∀ B : ℕ, ∃ J : ℕ, ∀ j≥J,(4*c j)^B<(A j).card) :
    ∀ m : ℕ, ∃ J : ℕ, ∀ j≥J,m≤(rareDistances (A j)).card := by
  intro m
  let e := 2*exponent ((2*D+1)*(m-1)+1)
  obtain ⟨J,hJ⟩ := slow (max 1 e)
  refine ⟨J,?_⟩
  intro j late
  have pos : 0<4*c j := Nat.mul_pos (by decide) (positive j)
  have h₁ := (Nat.pow_le_pow_right pos (le_max_left 1 e)).trans_lt (hJ j late)
  rw [pow_one] at h₁
  have h₂ := (Nat.pow_le_pow_right pos (le_max_right 1 e)).trans_lt (hJ j late)
  have large := positive j
  exact of_size (A j) (c j) D m large (model j) (by omega) h₁.le h₂

end Erdos132.VariableQuadraticHeight

#print axioms Erdos132.VariableQuadraticHeight.of_size
#print axioms Erdos132.VariableQuadraticHeight.subpolynomial
