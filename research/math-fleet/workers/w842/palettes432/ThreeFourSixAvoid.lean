import ThreeFourSixGraph
import ThreeFourSixFive
import SevenFiniteStock

namespace EricksonFamily.ThreeFourSix

/-- A second finite-graph realization of the known all-c exclusion m=16.
The public triangular families are credited to @ordinarybob. -/
theorem avoid_sixteen {c : Nat} (gt : 16<c) : ¬OMA.S_opg_exact_colorings_of_graphs.P c 16 := by
  obtain finite | block := uniform16 gt
  · obtain ⟨w,hw⟩ := finite
    exact EricksonSevenFinite.homogeneous_avoids hw
  · obtain ⟨n,_,_,shape,_⟩ := block
    exact avoid16_of_layout gt shape

end EricksonFamily.ThreeFourSix
