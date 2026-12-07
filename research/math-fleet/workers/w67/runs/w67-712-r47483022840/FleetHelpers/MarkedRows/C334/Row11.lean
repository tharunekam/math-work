prelude
import FleetHelpers.MarkedRows.C334.Row10x11_Fst
import FleetHelpers.MarkedRows.C334.Row10y11_C00
import FleetHelpers.MarkedRows.C334.Row10y11_C01
import FleetHelpers.MarkedRows.C334.Row10y11_C02
import FleetHelpers.MarkedRows.C334.Row10y11_C03
import FleetHelpers.MarkedRows.C334.Row10y11_C04
import FleetHelpers.MarkedRows.C334.Row10y11_C05
import FleetHelpers.MarkedRows.C334.Row10y11_C06
import FleetHelpers.MarkedRows.C334.Row10y11_C07
import FleetHelpers.MarkedRows.C334.Row10y11_C08
import FleetHelpers.MarkedRows.C334.Row10y11_C09
import FleetHelpers.MarkedRows.C334.Row10y11_C10
import FleetHelpers.MarkedRows.C334.Row10y11_C11
import FleetHelpers.MarkedRows.C334.Row10y11_C12
import FleetHelpers.MarkedRows.C334.Row10y11_C13
import FleetHelpers.MarkedRows.C334.Row10y11_C14
import FleetHelpers.MarkedRows.C334.Row10y11_C15
import FleetHelpers.MarkedRows.C334.Row10y11_Count

namespace FleetHelpers.MarkedRows.C334
open FleetHelpers.MarkedRows FleetHelpers.MarkedExamples
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000

theorem row11 : rowValue family 11 = (true,6) := by
  have labels : List.range family.order = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] := by decide +kernel
  have valid : (List.range family.order).all (validColumn08 family 11) = true := by
    rw [labels]
    simp only [List.all_cons,List.all_nil,row11_valid_0,row11_valid_1,row11_valid_2,row11_valid_3,row11_valid_4,row11_valid_5,row11_valid_6,row11_valid_7,row11_valid_8,row11_valid_9,row11_valid_10,row11_valid_11,row11_valid_12,row11_valid_13,row11_valid_14,row11_valid_15,Bool.and_self]
  exact Prod.ext ((rowValue_fst11 family 11).trans valid) row11_count
end
end FleetHelpers.MarkedRows.C334
