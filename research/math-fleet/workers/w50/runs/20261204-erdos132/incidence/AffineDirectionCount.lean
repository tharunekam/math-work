import ReflectedDirectionBound
import AffineDirectionRigidity

namespace Erdos132.AffineDirectionCount

open Finset Erdos132.PlanarGram Erdos132.GaussianDyadic
open Erdos132.AffineGramTransfer
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

abbrev Bound (A : Finset Plane) : Prop :=
  A.card≤2*(rareDistances A).card+1 ∨ A.card≤(2*(rareDistances A).card-1)^2

theorem irrational_rectangular (A : Finset Plane) (site : Plane → Site) (scale ratio : ℝ)
    (positive : 0<scale) (hirr : Irrational ratio)
    (metric : ∀ x∈A, ∀ y∈A, scale*(dist x y)^2=IrrationalAspect.form ratio (site x) (site y)) :
    Bound A := by
  obtain ⟨chart,inj,rigid⟩ := AffineDirectionRigidity.irrational_rectangular A site scale ratio positive hirr metric
  exact ReflectedDirectionBound.alternative A chart inj rigid

theorem incommensurate (A : Finset Plane) (site : Plane → Site)
    (a b c scale : ℝ) (positive : 0<scale) (shape : noncommensurate a b c)
    (definite : ∀ z : Site, z≠(0,0) → 0<quad a b c z)
    (metric : ∀ x∈A, ∀ y∈A, scale*(dist x y)^2=quad a b c (diff (site x) (site y))) :
    Bound A := by
  obtain ⟨chart,inj,rigid⟩ := AffineDirectionRigidity.incommensurate A site a b c scale positive shape definite metric
  exact ReflectedDirectionBound.alternative A chart inj rigid

end Erdos132.AffineDirectionCount

#print axioms Erdos132.AffineDirectionCount.irrational_rectangular
#print axioms Erdos132.AffineDirectionCount.incommensurate
