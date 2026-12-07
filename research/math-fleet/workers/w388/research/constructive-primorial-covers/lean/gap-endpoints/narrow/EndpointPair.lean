prelude
import EndpointPairNarrow
import EndpointAnchorEquality

namespace W388BitNumerical10070

theorem endpointLeft : ∀ d, 2 ≤ d → d ≤ 105533 → ¬d ∣ anchor := by
  simpa only [endpoint_anchor_eq] using W388SmallEndpoint.endpointLeft

theorem endpointRight : ∀ d, 2 ≤ d → d ≤ 105533 → ¬d ∣ (anchor + 760696) := by
  simpa only [endpoint_anchor_eq] using W388SmallEndpoint.endpointRight

#print axioms endpointLeft
#print axioms endpointRight

end W388BitNumerical10070
