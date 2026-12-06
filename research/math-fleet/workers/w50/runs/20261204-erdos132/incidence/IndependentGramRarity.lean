import ProjectedGapRarity
import ProjectionSweepCoordinates
import AffineGramTransfer
import FoldedVector

namespace Erdos132.IndependentGramRarity

open Finset Erdos132.CollinearRare Erdos132.AffineGramTransfer
open Erdos132.GaussianDyadic (Site)
open Erdos132.ProjectionSweepCoordinates (abscissa separating_abscissa)
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open scoped Classical

/-- Linear independence of the coefficients over the rationals, expressed by
clearing the denominators of a possible relation. -/
def Independent (a b c : ℝ) : Prop :=
  ∀ x y z : ℤ, a*(x:ℝ) + b*(y:ℝ) + c*(z:ℝ) = 0 → x=0 ∧ y=0 ∧ z=0

/-- A rank-three binary Gram form distinguishes displacement vectors up to
simultaneous reversal of both coordinates. -/
theorem vectors {a b c : ℝ} (ind : Independent a b c) (x y : Site)
    (equal : quad a b c x = quad a b c y) : x=y ∨ x= -y := by
  have z := ind (x.1^2-y.1^2) (x.1*x.2-y.1*y.2) (x.2^2-y.2^2) (by
    push_cast
    unfold quad at equal
    linear_combination equal)
  obtain ⟨hx,hm,hy⟩ := z
  have cross := sub_eq_zero.mp hm
  apply FoldedVector.same_or_opposite _ _ (sub_eq_zero.mp hx) (sub_eq_zero.mp hy)
  simp only [FoldedVector.signClass,cross]

private theorem subtract (k : ℚ) (x y : Site) :
    abscissa k (diff x y) = abscissa k x - abscissa k y := by
  simp only [abscissa,LatticeDirections.intercept,diff,Int.cast_sub]
  ring

private theorem reverse (k : ℚ) (x : Site) : abscissa k (-x) = -abscissa k x := by
  simp only [abscissa,LatticeDirections.intercept,Prod.fst_neg,Prod.snd_neg,Int.cast_neg]
  ring

/-- The absolute gaps of one separating rational projection are determined by
the physical distances, even though the original lengths need not be rational. -/
theorem projected (A : Finset Plane) (site : Plane → Site) (a b c scale : ℝ)
    (positive : 0 < scale) (ind : Independent a b c)
    (metric : ∀ x ∈ A, ∀ y ∈ A, scale*(dist x y)^2=quad a b c (diff (site x) (site y))) :
    ∃ f : Plane → ℚ, Set.InjOn f (A:Set Plane) ∧ ProjectedGapRarity.Refines A f := by
  classical
  have injective : Set.InjOn site (A:Set Plane) := by
    intro x hx y hy eq
    have zero := metric x hx y hy
    rw [eq] at zero
    have origin : quad a b c (diff (site y) (site y)) = 0 := by simp [diff,quad]
    have sqzero := (mul_eq_zero.mp (zero.trans origin)).resolve_left positive.ne'
    exact dist_eq_zero.mp (by nlinarith only [sqzero,sq_nonneg (dist x y)])
  obtain ⟨k,separates⟩ := separating_abscissa A site injective
  refine ⟨fun x => abscissa k (site x),separates,?_⟩
  intro e he h hh same
  obtain ⟨exa,eya,_⟩ := mem_offDiag.mp he
  obtain ⟨hxa,hya,_⟩ := mem_offDiag.mp hh
  have equal := (metric _ exa _ eya).symm.trans
    ((congrArg (fun t : ℝ => scale*t^2) same).trans (metric _ hxa _ hya))
  apply abs_eq_abs.mpr
  rcases vectors ind _ _ equal with eq | eq
  · left
    simpa only [subtract] using congrArg (abscissa k) eq
  · right
    simpa only [reverse,subtract] using congrArg (abscissa k) eq

theorem rank_three (A : Finset Plane) (site : Plane → Site) (a b c scale : ℝ)
    (positive : 0 < scale) (ind : Independent a b c)
    (metric : ∀ x ∈ A, ∀ y ∈ A, scale*(dist x y)^2=quad a b c (diff (site x) (site y))) :
    (∀ d : ℝ, pairMultiplicity A d ≤ A.card-1) ∧
    rareDistances A = A.offDiag.image (fun e => dist e.1 e.2) ∧
    A.card-1 ≤ (rareDistances A).card := by
  obtain ⟨f,inj,gaps⟩ := projected A site a b c scale positive ind metric
  exact ⟨ProjectedGapRarity.multiplicity_le_pred A f inj gaps,
    ProjectedGapRarity.all_realized A f inj gaps,
    ProjectedGapRarity.pred_le_rare A f inj gaps⟩

end Erdos132.IndependentGramRarity

#print axioms Erdos132.IndependentGramRarity.vectors
#print axioms Erdos132.IndependentGramRarity.projected
#print axioms Erdos132.IndependentGramRarity.rank_three
