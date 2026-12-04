import PackedDirect
namespace ProbeW40PackedDirect
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
theorem rule0 : W40PackedDirect.rowValid (W40Cases.unitsFor true true) 205056 520110083 = true := by decide +kernel
theorem rule1 : W40PackedDirect.rowValid (W40Cases.unitsFor true true) 4399361 6611091458 = true := by decide +kernel
theorem rule2 : W40PackedDirect.rowValid (W40Cases.unitsFor true true) 88285442 37871059554307 = true := by decide +kernel
theorem rule3 : W40PackedDirect.rowValid (W40Cases.unitsFor true true) 20739 4747272 = true := by decide +kernel
theorem rule4 : W40PackedDirect.rowValid (W40Cases.unitsFor true true) 336132 19378569218 = true := by decide +kernel
theorem rule5 : W40PackedDirect.rowValid (W40Cases.unitsFor true true) 336133 19412127747 = true := by decide +kernel
theorem rule6 : W40PackedDirect.rowValid (W40Cases.unitsFor true true) 5447942 79789973917699 = true := by decide +kernel
theorem rule7 : W40PackedDirect.rowValid (W40Cases.unitsFor true true) 1287 4736130 = true := by decide +kernel
theorem rule8 : W40PackedDirect.rowValid (W40Cases.unitsFor true true) 1288 4752518 = true := by decide +kernel
theorem rule9 : W40PackedDirect.rowValid (W40Cases.unitsFor true true) 34665 882 = true := by decide +kernel
end ProbeW40PackedDirect
