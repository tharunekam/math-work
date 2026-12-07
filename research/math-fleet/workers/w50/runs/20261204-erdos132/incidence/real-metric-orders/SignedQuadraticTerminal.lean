import SignedCanonicalPartition
import QuadLocalCharge

open Finset
open scoped Classical
namespace Erdos132.SignedQuadraticTerminal
open SignedCanonical SignedValuationLevel SignedKrullLevel
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open QuadraticPalette (K ev palette low high scaled)

/-- The dyadic quadratic five-distance certificate applied to genuine
Krull parent classes. All measurements, including the final two rare
distances, refer to the unmodified upstream Euclidean problem. -/
theorem two_of_extreme {G : Type*} [LinearOrderedCommGroupWithZero G]
    (v : Valuation ℂ G) (A : Finset Plane) {e : ℂ} (ne : e≠0) (δ : Residue v)
    (nz : δ≠0) (char : (3:Residue v)=0)
    (signed : ∀a∈sites A,∀b∈sites A,b≠a→∀x∈sites A,∀y∈sites A,y≠x→
      dist x y=dist a b→SignedRatio v (y-x) (b-a))
    (c D r : ℝ) (cp : 0<c) (d : K) (extreme : d=low ∨ d=high)
    (square : c^2*(2*r^2)=ev d)
    (diam : D∈rareDistances A) (distinct : r≠D)
    (seen : r∈SignedBankLabels.labels v (sites A) dist ne δ)
    (older : ∀x∈A,∀y∈A,x≠y→v (chart.symm y-chart.symm x)<v e→
      ∃t∈palette,c^2*(2*(dist x y)^2)=ev t)
    (cross : ∀s∈SignedBankLabels.labels v (sites A) dist ne δ,
      ∃t∈palette,c^2*(2*s^2)=ev t) : 2≤(rareDistances A).card := by
  classical
  let region := subparent (fun z : Plane => parent v e (chart.symm z))
    (fun z => digit v e ne (chart.symm z)) δ
  have same : ∀x∈A,∀y∈A,dist x y=r→region x=region y := by
    intro x mx y my eq
    by_cases xy : x=y
    · rw [xy]
    · exact (SignedCanonicalPartition.within_region v A ne δ nz char signed mx my xy).mpr
        (.inr (eq.symm ▸ seen))
  have pal : ∀x∈A,∀y∈A,x≠y→region x=region y→
      ∃t∈palette,c^2*scaled x y=ev t := by
    intro x mx y my xy eq
    exact SignedCanonicalPartition.within_palette v A ne δ nz char signed
      (fun s => ∃t∈palette,c^2*(2*s^2)=ev t) older cross mx my xy eq
  have bound := QuadraticPalette.Local.charge A region d extreme c r cp square same pal
  exact SignedCanonicalPartition.two_of_selected_bound v A ne δ D r diam distinct seen bound

end Erdos132.SignedQuadraticTerminal
#print axioms Erdos132.SignedQuadraticTerminal.two_of_extreme
