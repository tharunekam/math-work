import PadicPlane
import Mathlib.RingTheory.Localization.Integer

namespace Erdos132.PadicPlane

open Finset Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances)

/-- A single 2-adic scalar clears all denominators at the finitely many
sites. An individual coordinate can have an arbitrarily negative valuation. -/
theorem field_model (A : Finset Plane) (p : Plane → ℚ_[2] × ℚ_[2])
    (separate : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → quadratic (p x) (p y) ≠ 0)
    (transfer : ∀ x ∈ A, ∀ y ∈ A, ∀ u ∈ A, ∀ v ∈ A, dist x y = dist u v →
      quadratic (p x) (p y) = quadratic (p u) (p v)) :
    A.card ≤ 2^(rareDistances A).card := by
  classical
  let component (j : A × Fin 2) : ℚ_[2] := if j.2 = 0 then (p j.1.val).1 else (p j.1.val).2
  obtain ⟨b, clears⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ_[2]) component
  let den := algebraMap ℤ_[2] ℚ_[2] (b : ℤ_[2])
  have den_ne : den ≠ 0 := PadicInt.coe_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp b.property)
  have lifts (j : A × Fin 2) : ∃ q : ℤ_[2], algebraMap ℤ_[2] ℚ_[2] q = den * component j := by
    obtain ⟨q, hq⟩ := clears j
    exact ⟨q, by simpa only [den, Algebra.smul_def] using hq⟩
  let z (x : Plane) : ℤ_[2] × ℤ_[2] := if h : x ∈ A then
    ((lifts (⟨x,h⟩, 0)).choose, (lifts (⟨x,h⟩, 1)).choose) else (0,0)
  let inclusion := algebraMap ℤ_[2] ℚ_[2]
  have coord (x : Plane) (hx : x ∈ A) :
      inclusion (z x).1 = den*(p x).1 ∧ inclusion (z x).2 = den*(p x).2 := by
    constructor
    · simpa [z,hx,inclusion,component] using (lifts (⟨x,hx⟩,0)).choose_spec
    · simpa [z,hx,inclusion,component] using (lifts (⟨x,hx⟩,1)).choose_spec
  have score (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A) :
      inclusion (quadratic (z x) (z y)) = den^2 * quadratic (p x) (p y) := by
    simp only [quadratic, map_add, map_pow, map_sub, (coord x hx).1, (coord x hx).2,
      (coord y hy).1, (coord y hy).2]
    ring
  apply integral_model A z
  · intro x hx y hy ne zero
    have val := score x hx y hy
    rw [zero, map_zero] at val
    exact (mul_ne_zero (pow_ne_zero _ den_ne) (separate x hx y hy ne)) val.symm
  · intro x hx y hy u hu v hv same
    apply (IsFractionRing.injective ℤ_[2] ℚ_[2])
    change inclusion _ = inclusion _
    rw [score x hx y hy, score u hu v hv, transfer x hx y hy u hu v hv same]

/-- Coordinates in any field which embeds in both the reals and the
2-adic numbers satisfy the logarithmic bound, up to a uniform scale. -/
theorem shared_field {K : Type*} [Field K] (A : Finset Plane) (p : Plane → K × K)
    (real : K →+* ℝ) (adic : K →+* ℚ_[2]) (scale : ℝ) (nonzero : scale ≠ 0)
    (coordinates : ∀ x ∈ A, real (p x).1 = scale * x 0 ∧ real (p x).2 = scale * x 1) :
    A.card ≤ 2^(rareDistances A).card := by
  let z (x : Plane) := (adic (p x).1, adic (p x).2)
  have pull (x y : Plane) : quadratic (z x) (z y) = adic (quadratic (p x) (p y)) := by
    simp only [quadratic, z, map_add, map_sub, map_pow]
  have score (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A) :
      real (quadratic (p x) (p y)) = scale^2 * (dist x y)^2 := by
    change real (quadratic (p x) (p y)) = scale^2 * sqDist x y
    rw [sqDist_coords]
    simp only [quadratic, map_add, map_pow, map_sub, (coordinates x hx).1, (coordinates x hx).2,
      (coordinates y hy).1, (coordinates y hy).2]
    ring
  apply field_model A z
  · intro x hx y hy ne zero
    have az : adic (quadratic (p x) (p y)) = adic 0 := by rwa [← pull, map_zero]
    have eq := score x hx y hy
    rw [adic.injective az, map_zero] at eq
    exact (mul_ne_zero (pow_ne_zero _ nonzero) (pow_ne_zero _ (dist_pos.mpr ne).ne')) eq.symm
  · intro x hx y hy u hu v hv same
    rw [pull, pull]
    apply congrArg adic
    apply real.injective
    rw [score x hx y hy, score u hu v hv, same]

end Erdos132.PadicPlane

#print axioms Erdos132.PadicPlane.field_model
#print axioms Erdos132.PadicPlane.shared_field
