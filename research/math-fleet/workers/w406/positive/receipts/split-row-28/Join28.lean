import PriceRfl
import EdgeStandalone
open MathFleet.W406.PositiveNative RowInput28
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000
namespace W406Inventory
theorem row_00028 : pricedRow 31 127926013 1 2722258935367507707706996859454145691648 fs prices expected = true := assemblePriced (by decide) price_28 edges_28
#print axioms row_00028
end W406Inventory
