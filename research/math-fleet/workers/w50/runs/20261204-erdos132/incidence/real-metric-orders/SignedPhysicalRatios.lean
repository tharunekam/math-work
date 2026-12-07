import SignedCanonical

open Finset
open scoped Classical
namespace Erdos132.SignedMetricInput
open SignedCanonical SignedKrullLevel
open OMA.S_erdos_132 (rareDistances)

/-- One Krull valuation controls the ratios of all realized equal-length
edges in the original Euclidean point set, with its usual unscaled metric. -/
def PhysicalSign (W : ValuationSubring ℂ) (A : Finset Plane) : Prop :=
  ∀a∈A,∀b∈A,b≠a→∀x∈A,∀y∈A,dist x y=dist a b→
    SignedRatio W.valuation (chart.symm y-chart.symm x) (chart.symm b-chart.symm a)

theorem on_sites {W : ValuationSubring ℂ} {A : Finset Plane} (h : PhysicalSign W A) :
    ∀a∈sites A,∀b∈sites A,b≠a→∀x∈sites A,∀y∈sites A,y≠x→dist x y=dist a b→
      SignedRatio W.valuation (y-x) (b-a) := by
  intro a ma b mb sep x mx y my _ equal
  obtain ⟨a₀,m0,ea⟩ := mem_map.mp ma
  obtain ⟨b₀,m1,eb⟩ := mem_map.mp mb
  obtain ⟨x₀,m2,ex⟩ := mem_map.mp mx
  obtain ⟨y₀,m3,ey⟩ := mem_map.mp my
  change chart.symm a₀=a at ea
  change chart.symm b₀=b at eb
  change chart.symm x₀=x at ex
  change chart.symm y₀=y at ey
  subst a b x y
  exact h a₀ m0 b₀ m1 (fun same => sep (congrArg chart.symm same)) x₀ m2 y₀ m3
    (by simpa only [chart.symm.dist_map] using equal)

end Erdos132.SignedMetricInput
#print axioms Erdos132.SignedMetricInput.on_sites
