import PhysicalCensusLaws
import PhysicalTenGraph
import Mathlib.Data.Finset.Card

namespace Erdos132.DyadicTenClassification
open Erdos132.PhysicalCensusLaws

def Four (E : V→V→Bool) := ∃S : Finset V,S.card≤4 ∧ ∀a b,E a b=true → a∈S ∧ b∈S

theorem classify (E : V→V→Bool) (C : Laws E) : Star E ∨ Four E := by
  classical
  rcases PhysicalTenGraph.classify E C with star|⟨points,small,cover⟩
  · exact Or.inl star
  · refine Or.inr ⟨points.toFinset,(List.toFinset_card_le points).trans small,?_⟩
    intro a b edge
    simpa only [List.mem_toFinset] using cover a b edge

theorem physical (X Y : V→Erdos132.PlanarGram.Plane) (E : V→V→Bool) (exponent : V→V→ℕ)
    (inj : Function.Injective X) (sym : ∀a b,E a b=E b a) (ir : ∀a,E a a=false)
    {x h : ℝ} (nx : x≠0) (positive : 0<h) (different : h≠1)
    (palette : ∀i j,E i j=true→Erdos132.PlanarGram.sqDist (X i) (X j)=x*(4:ℝ)^exponent i j)
    (rule : ∀i j,Erdos132.PlanarGram.sqDist (Y i) (Y j)=
      if E i j then h*Erdos132.PlanarGram.sqDist (X i) (X j) else Erdos132.PlanarGram.sqDist (X i) (X j)) :
    Star E ∨ Four E := classify E (of_models X Y E exponent inj sym ir nx positive different palette rule)

end Erdos132.DyadicTenClassification
#print axioms Erdos132.DyadicTenClassification.classify
#print axioms Erdos132.DyadicTenClassification.physical
