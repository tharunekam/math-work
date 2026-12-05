import GaussianLatticeRare
import IrrationalAspect

namespace Erdos132.AffineLatticeRare

open Finset Erdos132.DiameterArc Erdos132.GaussianDyadic
open OMA.S_erdos_132 (rareDistances)

/-- Only implications between distance equalities and injectivity on sites are
needed to transfer an integer model to the original Euclidean configuration. -/
theorem of_equal_lengths (A : Finset Plane) (site : Plane → Site)
    (distinct : ∀ x ∈ A, ∀ y ∈ A, x≠y → normSq (site x) (site y)≠0)
    (transfer : ∀ x ∈ A, ∀ y ∈ A, ∀ u ∈ A, ∀ v ∈ A,
      dist x y = dist u v → normSq (site x) (site y) = normSq (site u) (site v)) :
    A.card ≤ 2 ^ (rareDistances A).card := by
  classical
  have lift (r : ℝ) : ∃ z : ℤ, ∀ x ∈ A, ∀ y ∈ A, dist x y = r → z = normSq (site x) (site y) := by
    by_cases h : ∃ u ∈ A, ∃ v ∈ A, dist u v = r
    · obtain ⟨u,hu,v,hv,uv⟩ := h
      exact ⟨normSq (site u) (site v), fun x hx y hy xy =>
        transfer u hu v hv x hx y hy (uv.trans xy.symm)⟩
    · exact ⟨0, fun x hx y hy xy => (h ⟨x,hx,y,hy,xy⟩).elim⟩
  exact GaussianLatticeRare.of_model A site (fun r => (lift r).choose) distinct
    (fun x hx y hy => (lift (dist x y)).choose_spec x hx y hy rfl)

/-- Every rectangular lattice of irrational squared aspect obeys the logarithmic
bound, after an arbitrary Euclidean similarity and any rational rescaling of
coordinates. The common scale absorbs denominators on a finite set. -/
theorem irrational_rectangular (A : Finset Plane) (site : Plane → Site)
    (scale ratio : ℝ) (positive : 0 < scale) (hirr : Irrational ratio)
    (metric : ∀ x ∈ A, ∀ y ∈ A, scale * (dist x y)^2 =
      IrrationalAspect.form ratio (site x) (site y)) :
    A.card ≤ 2 ^ (rareDistances A).card := by
  apply of_equal_lengths A site
  · intro x hx y hy ne hz
    have n1 : 0 ≤ IrrationalAspect.firstSquare (site x) (site y) :=
      sq_nonneg _
    have n2 : 0 ≤ IrrationalAspect.secondSquare (site x) (site y) :=
      sq_nonneg _
    change IrrationalAspect.firstSquare (site x) (site y) +
      IrrationalAspect.secondSquare (site x) (site y) = 0 at hz
    have zeroX : IrrationalAspect.firstSquare (site x) (site y)=0 := by omega
    have zeroY : IrrationalAspect.secondSquare (site x) (site y)=0 := by omega
    have eq := metric x hx y hy
    simp only [IrrationalAspect.form, zeroX, zeroY, Int.cast_zero, mul_zero, add_zero] at eq
    exact (mul_pos positive (sq_pos_of_pos (dist_pos.mpr ne))).ne' eq.symm
  · intro x hx y hy u hu v hv eq
    apply IrrationalAspect.equal_norm hirr
    rw [← metric x hx y hy, ← metric u hu v hv, eq]

end Erdos132.AffineLatticeRare

#print axioms Erdos132.AffineLatticeRare.irrational_rectangular
