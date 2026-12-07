prelude
import FleetHelpers.MarkedRows.C404.Row12x13_Core
import FleetHelpers.MarkedRows.C404.Row12y13_C00
import FleetHelpers.MarkedRows.C404.Row12y13_C01
import FleetHelpers.MarkedRows.C404.Row12y13_C02
import FleetHelpers.MarkedRows.C404.Row12y13_C03
import FleetHelpers.MarkedRows.C404.Row12y13_C04
import FleetHelpers.MarkedRows.C404.Row12y13_C05
import FleetHelpers.MarkedRows.C404.Row12y13_C06
import FleetHelpers.MarkedRows.C404.Row12y13_C07
import FleetHelpers.MarkedRows.C404.Row12y13_C08
import FleetHelpers.MarkedRows.C404.Row12y13_C09
import FleetHelpers.MarkedRows.C404.Row12y13_C10
import FleetHelpers.MarkedRows.C404.Row12y13_C11
import FleetHelpers.MarkedRows.C404.Row12y13_C12
import FleetHelpers.MarkedRows.C404.Row12y13_C13
import FleetHelpers.MarkedRows.C404.Row12y13_C14
import FleetHelpers.MarkedRows.C404.Row12y13_C15
import FleetHelpers.MarkedRows.C404.Row12y13_C16
import FleetHelpers.MarkedRows.C404.Row12y13_Count

namespace FleetHelpers.MarkedRows.C404
open FleetHelpers.MarkedRows FleetHelpers.MarkedExamples
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000

theorem row13 : rowValue family 13 = (true,0) := by
  have labels : List.range family.order = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] := by decide +kernel
  have valid : (List.range family.order).all (validColumn13 family 13) = true := by
    rw [labels]
    simp only [List.all_cons,List.all_nil,row13_valid_0,row13_valid_1,row13_valid_2,row13_valid_3,row13_valid_4,row13_valid_5,row13_valid_6,row13_valid_7,row13_valid_8,row13_valid_9,row13_valid_10,row13_valid_11,row13_valid_12,row13_valid_13,row13_valid_14,row13_valid_15,row13_valid_16,Bool.and_self]
  exact Prod.ext ((rowValue_fst13 family 13).trans valid) row13_count
end
end FleetHelpers.MarkedRows.C404
