import TenAnchorATables
namespace Erdos132.AnchoredDeck.TenAnchorA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
theorem page02 : checkRows old fresh rows02 = true := by decide +kernel
end Erdos132.AnchoredDeck.TenAnchorA
#print axioms Erdos132.AnchoredDeck.TenAnchorA.page02
