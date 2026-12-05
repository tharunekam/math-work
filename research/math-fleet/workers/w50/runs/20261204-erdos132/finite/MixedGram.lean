module

public import PlanarGram
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace Erdos132.MixedGram
open Erdos132.PlanarGram
open scoped BigOperators

/-- Cofactor expansion used by the four-distance pattern certificates. -/
@[expose] def det3 (m : Fin 3 → Fin 3 → ℝ) : ℝ :=
  m 0 0 * (m 1 1*m 2 2 - m 1 2*m 2 1) -
  m 0 1 * (m 1 0*m 2 2 - m 1 2*m 2 0) +
  m 0 2 * (m 1 0*m 2 1 - m 1 1*m 2 0)

/-- Twice the inner product of the two displacements out of the base site. -/
@[expose] noncomputable def entry (o p q : Plane) : ℝ := sqDist o p + sqDist o q - sqDist p q

theorem entry_coords (o p q : Plane) :
    entry o p q = 2*((p 0-o 0)*(q 0-o 0) + (p 1-o 1)*(q 1-o 1)) := by
  simp only [entry,sqDist_coords]
  ring

/-- Row and column triples can be different. No independence or distinctness
assumptions are required, including when the triples share one or more sites. -/
theorem minor_zero (o : Plane) (rows cols : Fin 3 → Plane) :
    det3 (fun i j => entry o (rows i) (cols j)) = 0 := by
  have rank_two (x y u v : Fin 3 → ℝ) :
      det3 (fun i j => 2*(x i*u j + y i*v j)) = 0 := by
    unfold det3
    ring
  simp only [entry_coords]
  exact rank_two (fun i => rows i 0-o 0) (fun i => rows i 1-o 1)
    (fun j => cols j 0-o 0) (fun j => cols j 1-o 1)

/-- The geometric soundness of a sum-of-minors certificate. Each weight can
be any evaluated polynomial, and each minor can have its own base point. -/
theorem excludes_nonzero_identity {ι : Type*} (terms : Finset ι)
    (base : ι → Plane) (rows cols : ι → Fin 3 → Plane) (weight : ι → ℝ)
    {lhs : ℝ} (nonzero : lhs ≠ 0)
    (identity : lhs = ∑ t ∈ terms, weight t *
      det3 (fun i j => entry (base t) (rows t i) (cols t j))) : False := by
  apply nonzero
  simpa [minor_zero] using identity

end Erdos132.MixedGram

#print axioms Erdos132.MixedGram.entry_coords
#print axioms Erdos132.MixedGram.minor_zero
#print axioms Erdos132.MixedGram.excludes_nonzero_identity
