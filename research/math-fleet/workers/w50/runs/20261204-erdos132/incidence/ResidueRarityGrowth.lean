import IntrinsicDyadicRarity

namespace Erdos132.ResidueRarityGrowth
open Filter Finset Erdos132.PlanarGram OMA.S_erdos_132
open scoped Topology

/-- The ambient fields, dyadic cosets, and placements may change independently
from one set to the next. Only the intrinsic outside-field restriction has to
hold eventually. -/
theorem dyadic {ι : Type*} {l : Filter ι} (A : ι→Finset Plane)
    (large : Tendsto (fun i => (A i).card) l atTop)
    (outside : ∀ᶠ i in l, ∃K : Subfield ℝ,∃x : ℝ,0<x ∧
      (∃e∈(A i).offDiag,sqDist e.1 e.2∉K) ∧
      ∀e∈(A i).offDiag,sqDist e.1 e.2∉K→∃k : ℤ,sqDist e.1 e.2=x*4^k) :
    Tendsto (fun i => (rareDistances (A i)).card) l atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [outside,(tendsto_atTop.1 large) (max 10 (4*b+3))] with i data size
  obtain ⟨K,x,xp,foreign,powers⟩ := data
  have n10 : 10≤(A i).card := (le_max_left ..).trans size
  have nb : 4*b+3≤(A i).card := (le_max_right ..).trans size
  have bound := (IntrinsicDyadicRarity.signed (A i) K x n10 xp foreign powers).1
  omega

end Erdos132.ResidueRarityGrowth
#print axioms Erdos132.ResidueRarityGrowth.dyadic
