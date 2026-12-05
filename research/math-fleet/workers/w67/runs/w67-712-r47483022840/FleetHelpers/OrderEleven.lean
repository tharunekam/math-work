import FleetHelpers.ElevenPrior
import FleetHelpers.ElevenBroadCases
import FleetHelpers.ElevenBroadRegistered
import FleetHelpers.ElevenTerminal
import FleetHelpers.OrderTen
import FleetHelpers.NextOrders

/-! Complementing the missing triples gives covering numbers
`C(11,8,7) = 63` and `C(12,9,8) = 84`, as tabulated by Applegate,
Rains and Sloane, *On Asymmetric Coverings and Covering Numbers*,
J. Combinatorial Designs 11 (2003), p. 226. The finite equalities below
use the registered Lean family, its deletion identities, explicitly
certified isomorphisms, and kernel-checked link obstructions. -/

namespace FleetHelpers

private theorem catalogue_masks : ElevenOrbitCore.tenMasks = ElevenTerminal.bases := by
  decide +kernel

/-- An eleven-vertex tetrahedron-free family with 103 triples would have
a 75-edge deletion from the twenty-class ten-vertex register, and a legal
28-edge link on that class. All twenty such links are excluded. -/
theorem extremal_eleven_upper : Hypergraph.cliqueExtremalNumber 11 3 4 ≤ 102 := by
  have checks : ElevenOrbitCore.Checks :=
    ⟨ElevenBroadCases.aligned, ElevenBroadCases.registered, ElevenBroadCases.reject⟩
  obtain ⟨eight, nine⟩ := ElevenPrior.initial
  apply ElevenDeletion.upper_eleven (ElevenOrbitCore.cover_ten checks eight nine) extremal_ten_upper
  intro H v hu hf previous card
  obtain ⟨mask,hm,π,hπ⟩ := previous
  exact ElevenTerminal.no_ten_extension_of_mask (catalogue_masks ▸ hm) H v π hu hf hπ card

theorem extremal_eleven : Hypergraph.cliqueExtremalNumber 11 3 4 = 102 :=
  le_antisymm extremal_eleven_upper NextOrders.cyclic_lower.1

theorem extremal_twelve : Hypergraph.cliqueExtremalNumber 12 3 4 = 136 :=
  NextOrders.twelve_of_eleven extremal_eleven_upper

end FleetHelpers
