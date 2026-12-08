import NonagonPhysical
import RareDiameterEvenBoundary

namespace Erdos132.RareDiameterAvoidance
open Erdos132.PlanarGram (Plane)
open Erdos132.FieldTables (avoids)
open Erdos132.DiameterIndependentHalf (Upper)
open Erdos132.DiametralSites (endpoints)
open OMA.S_erdos_132 (rareDistances)

/-- A hypothetical twelve-site counterexample contains an eight-site
subset avoiding its diameter. The seven-site equality case would have
exactly five distances on a nine-site physical diameter cycle. -/
theorem eight_of_twelve (A : Finset Plane) (size : A.card=12) (D : ℝ) (pos : 0<D)
    (upper : Upper A D) (scarce : (rareDistances A).card≤1) :
    ∃ B⊆A,B.card=8 ∧ avoids B D := by
  classical
  by_contra no
  have cap : ∀ H⊆A,avoids H D → H.card≤4+3 := by
    intro H ha free
    by_contra! large
    obtain ⟨B,bh,bs⟩ := Finset.exists_subset_card_eq (show 8≤H.card by omega)
    exact no ⟨B,bh.trans ha,bs,fun u hu v hv => free u (bh hu) v (bh hv)⟩
  obtain ⟨_,_,_,_,p,cycle⟩ := even_boundary A D 4 (by decide) size pos upper scarce cap
  obtain ⟨_,_,five,_⟩ := boundary_polygon A D 4 (by decide) size pos upper scarce cap
  have ea : endpoints A D⊆A := Finset.filter_subset _ _
  exact Erdos132.NonagonGram.diameter_cycle_ne_five (endpoints A D) D p cycle
    (fun u hu v hv => upper u (ea hu) v (ea hv)) five

end Erdos132.RareDiameterAvoidance
#print axioms Erdos132.RareDiameterAvoidance.eight_of_twelve
