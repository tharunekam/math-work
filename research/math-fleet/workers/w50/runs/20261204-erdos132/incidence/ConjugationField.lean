import ShapeField
import PlanarGram

namespace Erdos132.ConjugationField

open Erdos132.DiameterArc Erdos132.RotationDirections Erdos132.ShapeField Finset
open OMA.S_erdos_132 (rareDistances)
open scoped Classical ComplexConjugate

theorem normSq_displacement (x y : Plane) :
    Complex.normSq (coord x-coord y) = Erdos132.PlanarGram.sqDist x y := by
  rw [Complex.normSq_apply,Erdos132.PlanarGram.sqDist_coords]
  simp [coord,pow_two]

/-- Equal-distance rotations have complex conjugate equal to their inverse. -/
theorem conjugate_ratio (A : Finset Plane) (e f : Plane × Plane) (hf : f ∈ A.offDiag)
    (hd : dist e.1 e.2 = dist f.1 f.2) :
    conj ((coord e.1-coord e.2)/(coord f.1-coord f.2)) =
      ((coord e.1-coord e.2)/(coord f.1-coord f.2))⁻¹ := by
  let r := (coord e.1-coord e.2)/(coord f.1-coord f.2)
  have nz : coord f.1-coord f.2 ≠ 0 :=
    sub_ne_zero.mpr (fun h => (mem_offDiag.mp hf).2.2 (coord_injective h))
  have norms : Complex.normSq (coord e.1-coord e.2) =
      Complex.normSq (coord f.1-coord f.2) := by
    rw [normSq_displacement,normSq_displacement]
    exact congrArg (fun x : ℝ => x^2) hd
  have unit : Complex.normSq r = 1 := by
    dsimp only [r]
    rw [Complex.normSq_div,norms,div_self (fun h => nz (Complex.normSq_eq_zero.mp h))]
  have both : r * conj r = 1 := by simpa [unit] using Complex.mul_conj r
  change conj r = r⁻¹
  calc
    conj r = 1 * conj r := (one_mul _).symm
    _ = (r⁻¹*r)*conj r := by
      have rn : r ≠ 0 := fun h => by simpa [h] using both
      rw [inv_mul_cancel₀ rn]
    _ = r⁻¹ := by rw [mul_assoc,both,mul_one]

theorem rotation_closed_conjugation (A : Finset Plane) {z : ℂ} (hz : z ∈ rotationField A) :
    conj z ∈ rotationField A := by
  have incl : rotationField A ≤ (rotationField A).comap (starRingEnd ℂ) := by
    apply Subfield.closure_le.mpr
    rintro r ⟨e,he,f,hf,hd,rfl⟩
    change conj ((coord e.1-coord e.2)/(coord f.1-coord f.2)) ∈ rotationField A
    rw [conjugate_ratio A e f hf hd]
    exact (rotationField A).inv_mem (Subfield.subset_closure ⟨e,he,f,hf,hd,rfl⟩)
  exact incl hz

theorem nonstable_shape_bound (A : Finset Plane)
    (nonstable : ∃ z ∈ shapeField A, conj z ∉ shapeField A) :
    A.card ≤ ((rareDistances A).card - 1)^2 := by
  rcases field_or_rare_square A with eq | h
  · obtain ⟨z,hz,hout⟩ := nonstable
    rw [←eq] at hz hout
    exact False.elim (hout (rotation_closed_conjugation A hz))
  · exact h

end Erdos132.ConjugationField

#print axioms Erdos132.ConjugationField.rotation_closed_conjugation
#print axioms Erdos132.ConjugationField.nonstable_shape_bound
