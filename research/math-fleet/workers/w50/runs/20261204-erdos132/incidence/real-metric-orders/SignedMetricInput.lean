import SignedCanonicalPartition
import QuadraticSignSimilarity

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

theorem commensurate (A : Finset Plane) (unit : ℝ) (nz : unit≠0)
    (squares : ∀x∈A,∀y∈A,∃q:ℚ,(dist x y)^2=unit*(q:ℝ)) :
    ∃W : ValuationSubring ℂ, PhysicalSign W A := by
  have measured : ∀x∈(sites A:Set ℂ),∀y∈(sites A:Set ℂ),
      ∃q:ℚ,Complex.normSq (x-y)=unit*(q:ℝ) := by
    intro x mx y my
    change x∈sites A at mx
    change y∈sites A at my
    obtain ⟨x₀,hx,ex⟩ := mem_map.mp mx
    obtain ⟨y₀,hy,ey⟩ := mem_map.mp my
    change chart.symm x₀=x at ex
    change chart.symm y₀=y at ey
    subst x y
    rw [Complex.normSq_eq_norm_sq,←dist_eq_norm,chart.symm.dist_map]
    exact squares x₀ hx y₀ hy
  obtain ⟨W,h⟩ := QuadraticSignSimilarity.signed unit nz measured
  refine ⟨W,?_⟩
  intro a ma b mb sep x mx y my equal
  have mem {z : Plane} (mz : z∈A) : chart.symm z∈(sites A:Set ℂ) :=
    mem_map_of_mem _ mz
  exact h _ (mem ma) _ (mem mb) _ (mem mx) _ (mem my) (chart.symm.injective.ne sep)
    (by simpa only [chart.symm.dist_map] using equal)

/-- The same single valuation works for all deepest edges. Under unique
rarity they all have the physical diameter label D whenever D is rare. -/
theorem deepest (A : Finset Plane) (unit : ℝ) (nz : unit≠0)
    (squares : ∀x∈A,∀y∈A,∃q:ℚ,(dist x y)^2=unit*(q:ℝ)) :
    ∃W : ValuationSubring ℂ, PhysicalSign W A ∧
      ∀a∈A,∀b∈A,b≠a→∀h : (SignedActualGrades.grades W.valuation (sites A)).Nonempty,
      W.valuation (chart.symm b-chart.symm a)=(SignedActualGrades.grades W.valuation (sites A)).min' h→
      dist a b∈rareDistances A := by
  obtain ⟨W,h⟩ := commensurate A unit nz squares
  refine ⟨W,h,?_⟩
  intro a ma b mb sep seen value
  apply SignedCanonicalPartition.deepest W.valuation A ma mb sep seen value
  intro x mx y my xy eq
  have aS : chart.symm a∈sites A := mem_map_of_mem _ ma
  have bS : chart.symm b∈sites A := mem_map_of_mem _ mb
  exact on_sites h _ aS _ bS (chart.symm.injective.ne sep) x mx y my xy
    (by simpa only [chart.symm.dist_map] using eq)

end Erdos132.SignedMetricInput
#print axioms Erdos132.SignedMetricInput.on_sites
#print axioms Erdos132.SignedMetricInput.commensurate
#print axioms Erdos132.SignedMetricInput.deepest
