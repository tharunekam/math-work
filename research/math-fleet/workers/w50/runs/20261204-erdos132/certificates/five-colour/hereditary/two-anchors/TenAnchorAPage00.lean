import TenAnchorATables
namespace Erdos132.AnchoredDeck.TenAnchorA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
theorem page00 : checkRows old fresh rows00 = true := by decide +kernel
end Erdos132.AnchoredDeck.TenAnchorA
#print axioms Erdos132.AnchoredDeck.TenAnchorA.page00
