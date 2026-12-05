import AffineGramTransfer
import PlanarGram
import OMAStatements.S_erdos_132

namespace Erdos132.AffineLatticeRare

open Finset Erdos132.PlanarGram Erdos132.GaussianDyadic
open OMA.S_erdos_132 (rareDistances)

variable (model_bound : ∀ (A : Finset Plane) (site : Plane → Site) (square : ℝ → ℤ),
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y → normSq (site x) (site y) ≠ 0) →
    (∀ x ∈ A, ∀ y ∈ A, square (dist x y) = normSq (site x) (site y)) →
    A.card ≤ 2^(rareDistances A).card)
include model_bound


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
  exact model_bound A site (fun r => (lift r).choose) distinct
    (fun x hx y hy => (lift (dist x y)).choose_spec x hx y hy rfl)

/-- Every rectangular lattice of irrational squared aspect obeys the logarithmic
bound, after an arbitrary Euclidean similarity and any rational rescaling of
coordinates. The common scale absorbs denominators on a finite set. -/
theorem irrational_rectangular (A : Finset Plane) (site : Plane → Site)
    (scale ratio : ℝ) (positive : 0 < scale) (hirr : Irrational ratio)
    (metric : ∀ x ∈ A, ∀ y ∈ A, scale * (dist x y)^2 =
      IrrationalAspect.form ratio (site x) (site y)) :
    A.card ≤ 2 ^ (rareDistances A).card := by
  apply of_equal_lengths model_bound A site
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

namespace Erdos132.AffineShapeRare

open Finset Erdos132.PlanarGram Erdos132.GaussianDyadic Erdos132.AffineGramTransfer
open OMA.S_erdos_132 (rareDistances)

private lemma norm_zero (x y : Site) (h : normSq x y=0) : diff x y=(0,0) := by
  change (x.1-y.1)^2 + (x.2-y.2)^2=0 at h
  obtain ⟨h1,h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h
  exact Prod.ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2)

/- A positive definite binary form whose three Gram coefficients are not
rationally commensurate obeys the explicit logarithmic rare-distance bound
at every finite cardinality and height. -/
variable (model_bound : ∀ (A : Finset Plane) (site : Plane → Site) (square : ℝ → ℤ),
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y → normSq (site x) (site y) ≠ 0) →
    (∀ x ∈ A, ∀ y ∈ A, square (dist x y) = normSq (site x) (site y)) →
    A.card ≤ 2^(rareDistances A).card)
include model_bound

theorem card_le_two_pow_rare (A : Finset Plane) (site : Plane → Site)
    (a b c scale : ℝ) (positive : 0 < scale) (shape : noncommensurate a b c)
    (definite : ∀ z : Site, z ≠ (0,0) → 0 < quad a b c z)
    (metric : ∀ x ∈ A, ∀ y ∈ A, scale*(dist x y)^2=quad a b c (diff (site x) (site y))) :
    A.card ≤ 2 ^ (rareDistances A).card := by
  classical
  by_cases witness : ∃ p q : Site, quad a b c p=quad a b c q ∧ det p q≠0
  · obtain ⟨p,q,heq,hdet⟩ := witness
    let u := sum p q
    let v := diff p q
    have nz : det u v ≠ 0 := by
      change det (sum p q) (diff p q) ≠ 0
      rw [diagonal_det]
      exact mul_ne_zero (by decide) hdet
    have orth : twiceInner a b c u v = 0 := by
      rw [show twiceInner a b c u v = _ from polarize a b c p q, heq, sub_self, mul_zero]
    have unz : u ≠ (0,0) := by
      intro z
      apply nz
      simp [z,det]
    obtain ⟨irr,scale_pos,identity⟩ := scale_and_ratio a b c u v nz orth (definite u unz) shape
    apply AffineLatticeRare.irrational_rectangular model_bound A (fun x => transform u v (site x))
      (((det u v : ℝ)^2 / quad a b c u)*scale) _ (mul_pos scale_pos positive) irr
    intro x hx y hy
    rw [mul_assoc,metric x hx y hy,identity,transformed_form]
  · apply AffineLatticeRare.of_equal_lengths model_bound A site
    · intro x hx y hy ne zero
      have eq := metric x hx y hy
      have at_origin : quad a b c (0,0) = 0 := by simp [quad]
      rw [norm_zero _ _ zero, at_origin] at eq
      exact (mul_pos positive (sq_pos_of_pos (dist_pos.mpr ne))).ne' eq.symm
    · intro x hx y hy u hu v hv hdist
      by_cases zero : dist x y=0
      · have xy := dist_eq_zero.mp zero
        have uv := dist_eq_zero.mp (hdist.symm.trans zero)
        simp [xy,uv,normSq]
      let z := diff (site x) (site y)
      let w := diff (site u) (site v)
      have eq : quad a b c z = quad a b c w :=
        (metric x hx y hy).symm.trans ((congrArg (fun r : ℝ => scale*r^2) hdist).trans
          (metric u hu v hv))
      have hdet : det z w=0 := by
        by_contra h
        exact witness ⟨z,w,eq,h⟩
      have nz : quad a b c z ≠ 0 := by
        rw [show quad a b c z = _ from (metric x hx y hy).symm]
        exact mul_ne_zero positive.ne' (pow_ne_zero _ zero)
      have h := collinear_norm_product a b c z w hdet
      rw [← eq] at h
      have same := (mul_left_cancel₀ nz h).symm
      change (z.1^2+z.2^2) = (w.1^2+w.2^2)
      exact_mod_cast same

end Erdos132.AffineShapeRare

#print axioms Erdos132.AffineShapeRare.card_le_two_pow_rare
