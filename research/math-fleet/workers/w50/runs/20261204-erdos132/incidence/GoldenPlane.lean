import GoldenResidues
import ResidueReal
import Mathlib.RingTheory.Localization.Integer

namespace Erdos132.GoldenPlane

open Erdos132.PlanarGram
open Erdos132.GoldenResidues
open OMA.S_erdos_132 (rareDistances)

/-- A scaled integral golden-coordinate model satisfies the logarithmic
bound via the four-element residue field of the golden order. -/
theorem integer_coordinates (A : Finset Plane) (z : Plane → O × O)
    (scale : ℝ) (nonzero : scale ≠ 0)
    (coordinates : ∀ x ∈ A, real (z x).1 = scale*x 0 ∧ real (z x).2 = scale*x 1) :
    A.card ≤ 2^(rareDistances A).card := by
  apply ResiduePlane.shared_ring A reduce surjective _ kernel_two separated real real_injective
    z scale nonzero coordinates
  intro h
  have e : (2:ℤ) = 0 := congrArg QuadraticAlgebra.re h
  norm_num at e

/-- Every finite configuration with coordinates a+bφ for rational a,b has
at least log₂ n rare distances. The denominators of all four coefficients
per site are cleared simultaneously. -/
theorem rational_coefficients (A : Finset Plane) (p : Plane → Fin 2 → ℚ × ℚ)
    (coordinates : ∀ x ∈ A, ∀ j, x j = ((p x j).1 : ℝ) + ((p x j).2 : ℝ)*Real.goldenRatio) :
    A.card ≤ 2^(rareDistances A).card := by
  classical
  let components (v : A × Fin 2 × Fin 2) : ℚ :=
    if v.2.2 = 0 then (p v.1.val v.2.1).1 else (p v.1.val v.2.1).2
  obtain ⟨den, clears⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) components
  have den_int : (den : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp den.property
  have den_real : ((den : ℤ) : ℝ) ≠ 0 := by exact_mod_cast den_int
  have lifts (v : A × Fin 2 × Fin 2) :
      ∃ u : ℤ, (u : ℚ) = ((den : ℤ) : ℚ) * components v := by
    obtain ⟨u,hu⟩ := clears v
    exact ⟨u, by simpa [Algebra.smul_def] using hu⟩
  let ar (x : A) (j : Fin 2) : O :=
    ⟨(lifts (x,j,0)).choose, (lifts (x,j,1)).choose⟩
  have eval (x : A) (j : Fin 2) : real (ar x j) = ((den : ℤ) : ℝ)*x.val j := by
    have h₁ : (((lifts (x,j,0)).choose : ℤ) : ℚ) = ((den : ℤ) : ℚ) * (p x.val j).1 := by
      simpa only [components, if_true] using (lifts (x,j,0)).choose_spec
    have h₂ : (((lifts (x,j,1)).choose : ℤ) : ℚ) = ((den : ℤ) : ℚ) * (p x.val j).2 := by
      simpa [components] using (lifts (x,j,1)).choose_spec
    have h₁' : (((lifts (x,j,0)).choose : ℤ) : ℝ) = ((den : ℤ) : ℝ)*((p x.val j).1 : ℝ) := by
      exact_mod_cast h₁
    have h₂' : (((lifts (x,j,1)).choose : ℤ) : ℝ) = ((den : ℤ) : ℝ)*((p x.val j).2 : ℝ) := by
      exact_mod_cast h₂
    rw [real_apply, coordinates x.val x.property j]
    change (((lifts (x,j,0)).choose : ℤ) : ℝ) + (((lifts (x,j,1)).choose : ℤ) : ℝ)*_ = _
    rw [h₁',h₂']
    ring
  let z (x : Plane) : O × O := if h : x ∈ A then (ar ⟨x,h⟩ 0, ar ⟨x,h⟩ 1) else 0
  apply integer_coordinates A z _ den_real
  intro x hx
  simpa only [z, dif_pos hx] using And.intro (eval ⟨x,hx⟩ 0) (eval ⟨x,hx⟩ 1)

end Erdos132.GoldenPlane

#print axioms Erdos132.GoldenPlane.integer_coordinates
#print axioms Erdos132.GoldenPlane.rational_coefficients
