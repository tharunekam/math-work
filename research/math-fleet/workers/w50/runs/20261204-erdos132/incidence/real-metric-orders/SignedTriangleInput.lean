import SignedPhysicalRatios
import SignedEquilateral
import SignedOldChild

open Finset
open scoped BigOperators Classical
namespace Erdos132.SignedTriangleInput
open SignedCanonical SignedMetricInput SignedKrullLevel
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

/-- An actual equilateral triple in the canonical Euclidean configuration
forces characteristic three in the residue of every common signed valuation. -/
theorem characteristic {A : Finset Plane} (W : ValuationSubring ℂ) (h : PhysicalSign W A)
    {o a b : Plane} (mo : o∈A) (ma : a∈A) (mb : b∈A) (sep : a≠o)
    (one : dist o b=dist o a) (two : dist a b=dist o a) : (3:Residue W.valuation)=0 := by
  let X := chart.symm a-chart.symm o
  let Y := chart.symm b-chart.symm o
  have nz : X≠0 := sub_ne_zero.mpr (chart.symm.injective.ne sep)
  have eq : ‖Y‖=‖X‖ := by
    change ‖chart.symm b-chart.symm o‖=‖chart.symm a-chart.symm o‖
    rw [←dist_eq_norm,←dist_eq_norm,chart.symm.dist_map,chart.symm.dist_map]
    exact (dist_comm b o).trans (one.trans (dist_comm o a))
  have eq' : ‖Y-X‖=‖X‖ := by
    rw [show Y-X=chart.symm b-chart.symm a by dsimp only [X,Y]; ring]
    change ‖chart.symm b-chart.symm a‖=‖chart.symm a-chart.symm o‖
    rw [←dist_eq_norm,←dist_eq_norm,chart.symm.dist_map,chart.symm.dist_map]
    exact (dist_comm b a).trans (two.trans (dist_comm o a))
  obtain ⟨u,link,sign⟩ := h o mo a ma sep o mo b mb one
  exact SignedEquilateral.valuation_three W.valuation (RingHom.id ℂ) u X Y nz link eq eq' sign

/-- The old physical diamond supplies an equilateral triple. The observed
two-valued lower spectrum supplies the child cap. Both reductions take place
for the very same signed valuation used to select the strict-surplus bank. -/
theorem rich {A : Finset Plane} (W : ValuationSubring ℂ) (h : PhysicalSign W A)
    {o i j : Plane} (mo : o∈A) (mi : i∈A) (mj : j∈A) (sep : i≠o)
    (eq₁ : dist o j=dist o i) (eq₂ : dist i j=dist o i)
    {a b u t : Plane} (ma : a∈A) (mb : b∈A) (duo : b≠a) (mu : u∈A) (mt : t∈A) (apart : t≠u)
    (diam : pairMultiplicity A (dist a b)≤A.card) (one : (rareDistances A).card≤1)
    (different : W.valuation (chart.symm t-chart.symm u)≠W.valuation (chart.symm b-chart.symm a))
    (s : ℝ) (nz : s≠0)
    (old : ∀x∈sites A,∀y∈sites A,x≠y→W.valuation (y-x)<W.valuation (chart.symm t-chart.symm u)→
      (dist x y)^2=s ∨ (dist x y)^2=3*s) :
    ∃C : Finset ℝ,∃T : Finset Plane,T⊆A ∧ 0<C.card ∧ C.card≤3 ∧
      3*C.card<T.card ∧ T.card≤12 ∧ C.card*T.card<∑d∈C,pairMultiplicity T d :=
  SignedOldChild.rich_physical W.valuation A ma mb duo mu mt apart diam one different
    (characteristic W h mo mi mj sep eq₁ eq₂) s nz old (on_sites h)

end Erdos132.SignedTriangleInput
#print axioms Erdos132.SignedTriangleInput.characteristic
#print axioms Erdos132.SignedTriangleInput.rich
