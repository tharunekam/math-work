import EarlyGeometryApplied
import AllSixRootObstructions
import SixBounds

namespace Erdos132.DenseSixRetained
open Erdos132.PatternRestriction Erdos132.Coverage Erdos132.Coverage.Catalogue

/-- Every actual labelled four-distance configuration on six sites comes from
one of the 111 retained roots by a site and colour injection. The alternative
4,835 six-site roots have individual algebraic impossibility proofs. -/
theorem physical (d : Colouring 6 4) (realized : Realizable d) :
    ∃ i : Id, 5359≤i.val ∧ i.val≤5469 ∧ Nonempty (Embedding (packed 6 (codes i)) d) := by
  obtain ⟨i,order,_,⟨e⟩⟩ := EarlyGeometry.six_site_root d realized
  obtain ⟨lo,hi⟩ := SixBounds.range_of_six i order
  have active := restrict_realization e realized
  have lower : 5359≤i.val := by
    by_contra! small
    exact SixForbidden.all_impossible i lo (by omega) active
  exact ⟨i,lower,hi,⟨e⟩⟩
end Erdos132.DenseSixRetained
#print axioms Erdos132.DenseSixRetained.physical
