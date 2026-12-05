import ResiduePlane

namespace Erdos132.ResiduePlane

open Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances)

/-- A finite real configuration inherits the ring model after a common
nonzero scaling. A single score is chosen for every realized length.
Faithfulness of the real embedding makes this choice independent of the
pair that realizes the length. -/
theorem shared_ring {R F : Type*} [CommRing R] [IsDomain R] [Field F] [CharP F 2] [LinearOrder F]
    (A : Finset Plane) (rho : R →+* F) (onto : Function.Surjective rho)
    (two_ne : (2:R) ≠ 0) (kernel_two : ∀ a, rho a = 0 → ∃ c, a = 2*c)
    (separated : ∀ a : R, (∀ k : Nat, (2:R)^k ∣ a) → a = 0)
    (real : R →+* ℝ) (faithful : Function.Injective real) (z : Plane → R × R)
    (scale : ℝ) (nonzero : scale ≠ 0)
    (coordinates : ∀ x ∈ A, real (z x).1 = scale*x 0 ∧ real (z x).2 = scale*x 1) :
    A.card ≤ 2^(rareDistances A).card := by
  classical
  have eval (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A) :
      real (norm (z y) (z x)) = scale^2 * (dist x y)^2 := by
    change real (norm (z y) (z x)) = scale^2 * sqDist x y
    rw [sqDist_coords]
    simp only [norm, map_add, map_pow, map_sub, (coordinates x hx).1, (coordinates x hx).2,
      (coordinates y hy).1, (coordinates y hy).2]
    ring
  let score (d : ℝ) := if h : ∃ v : R, real v = scale^2*d^2 then h.choose else 0
  have scores (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A) :
      score (dist x y) = norm (z y) (z x) := by
    have h : ∃ v : R, real v = scale^2*(dist x y)^2 := ⟨_,eval x hx y hy⟩
    apply faithful
    simpa only [score, dif_pos h, h.choose_spec] using (eval x hx y hy).symm
  apply model A rho onto two_ne kernel_two separated z _ score scores
  intro x hx y hy same
  have zero : norm (z y) (z x) = 0 := by simp [norm,same]
  have identity := eval x hx y hy
  rw [zero,map_zero] at identity
  exact dist_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp identity.symm).resolve_left (pow_ne_zero _ nonzero)))

end Erdos132.ResiduePlane

#print axioms Erdos132.ResiduePlane.shared_ring
