import ProjectionUngar
import ReflectedDirectionBound
import AffineDirectionRigidity

namespace Erdos132.AffineRareHalf
open Finset
open Erdos132.PlanarGram Erdos132.GaussianDyadic Erdos132.AffineGramTransfer
open Erdos132.LatticeDirections
open Erdos132.ReflectedDirectionBound (OneDirection one_direction_count)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- Every injective integral chart recovering the two coordinate squares from
each physical distance gives at least floor(n/2) canonical rare lengths. -/
theorem of_rigidity (A : Finset Plane) (site : Plane → Site)
    (inj : Set.InjOn site (A : Set Plane)) (rigid : LongestFoldedSlope.Rigid A site) :
    A.card/2 ≤ (rareDistances A).card := by
  classical
  by_cases line : OneDirection A site
  · have bound := one_direction_count A site inj rigid line
    omega
  · unfold OneDirection at line
    push_neg at line
    obtain ⟨p,hp,q,hq,r,hr,pq,pr,diff⟩ := line
    have turns := twice_half_card_le_signed_directions A site inj hp hq hr pq pr diff
    have signed := (dirs_le_twice_folded A site).trans
      (Nat.mul_le_mul_left 2 (LongestFoldedSlope.folded_le_rare A site inj rigid))
    omega

theorem irrational_rectangular (A : Finset Plane) (site : Plane → Site) (scale ratio : ℝ)
    (positive : 0<scale) (hirr : Irrational ratio)
    (metric : ∀ x∈A, ∀ y∈A, scale*(dist x y)^2=IrrationalAspect.form ratio (site x) (site y)) :
    A.card/2 ≤ (rareDistances A).card := by
  obtain ⟨chart,inj,rigid⟩ := AffineDirectionRigidity.irrational_rectangular A site scale ratio positive hirr metric
  exact of_rigidity A chart inj rigid

theorem incommensurate (A : Finset Plane) (site : Plane → Site)
    (a b c scale : ℝ) (positive : 0<scale) (shape : noncommensurate a b c)
    (definite : ∀ z : Site, z≠(0,0) → 0<quad a b c z)
    (metric : ∀ x∈A, ∀ y∈A, scale*(dist x y)^2=quad a b c (diff (site x) (site y))) :
    A.card/2 ≤ (rareDistances A).card := by
  obtain ⟨chart,inj,rigid⟩ := AffineDirectionRigidity.incommensurate A site a b c scale positive shape definite metric
  exact of_rigidity A chart inj rigid

end Erdos132.AffineRareHalf

#print axioms Erdos132.AffineRareHalf.of_rigidity
#print axioms Erdos132.AffineRareHalf.irrational_rectangular
#print axioms Erdos132.AffineRareHalf.incommensurate
