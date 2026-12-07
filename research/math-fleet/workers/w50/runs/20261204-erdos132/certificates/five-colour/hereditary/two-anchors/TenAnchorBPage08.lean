import TenAnchorBTables
namespace Erdos132.AnchoredDeck.TenAnchorB
set_option maxRecDepth 250000
set_option maxHeartbeats 0
theorem page08 : checkRows old fresh rows08 = true := by decide +kernel
end Erdos132.AnchoredDeck.TenAnchorB
#print axioms Erdos132.AnchoredDeck.TenAnchorB.page08
