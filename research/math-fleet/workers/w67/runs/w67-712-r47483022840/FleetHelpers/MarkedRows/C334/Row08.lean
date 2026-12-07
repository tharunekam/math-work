prelude
import FleetHelpers.MarkedRows.C334.Row07x08_Core
import FleetHelpers.MarkedRows.C334.Row07y08_C00
import FleetHelpers.MarkedRows.C334.Row07y08_C01
import FleetHelpers.MarkedRows.C334.Row07y08_C02
import FleetHelpers.MarkedRows.C334.Row07y08_C03
import FleetHelpers.MarkedRows.C334.Row07y08_C04
import FleetHelpers.MarkedRows.C334.Row07y08_C05
import FleetHelpers.MarkedRows.C334.Row07y08_C06
import FleetHelpers.MarkedRows.C334.Row07y08_C07
import FleetHelpers.MarkedRows.C334.Row07y08_C08
import FleetHelpers.MarkedRows.C334.Row07y08_C09
import FleetHelpers.MarkedRows.C334.Row07y08_C10
import FleetHelpers.MarkedRows.C334.Row07y08_C11
import FleetHelpers.MarkedRows.C334.Row07y08_C12
import FleetHelpers.MarkedRows.C334.Row07y08_C13
import FleetHelpers.MarkedRows.C334.Row07y08_C14
import FleetHelpers.MarkedRows.C334.Row07y08_C15
import FleetHelpers.MarkedRows.C334.Row07y08_Count

namespace FleetHelpers.MarkedRows.C334
open FleetHelpers.MarkedRows FleetHelpers.MarkedExamples
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000

theorem row08 : rowValue family 8 = (true,11) := by
  apply Prod.ext
  · change (List.range family.order).all (validColumn08 family 8) = true
    have labels : List.range family.order = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] := by decide +kernel
    rw [labels]
    simp only [List.all_cons,List.all_nil,row08_valid_0,row08_valid_1,row08_valid_2,row08_valid_3,row08_valid_4,row08_valid_5,row08_valid_6,row08_valid_7,row08_valid_8,row08_valid_9,row08_valid_10,row08_valid_11,row08_valid_12,row08_valid_13,row08_valid_14,row08_valid_15,Bool.and_self]
  · exact row08_count
end
end FleetHelpers.MarkedRows.C334
