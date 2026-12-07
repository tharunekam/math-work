prelude
import FleetHelpers.MarkedRows.C404.Row13x14to16_C00
import FleetHelpers.MarkedRows.C404.Row13x14to16_C01
import FleetHelpers.MarkedRows.C404.Row13x14to16_C02
import FleetHelpers.MarkedRows.C404.Row13x14to16_C03
import FleetHelpers.MarkedRows.C404.Row13x14to16_C04
import FleetHelpers.MarkedRows.C404.Row13x14to16_C05
import FleetHelpers.MarkedRows.C404.Row13x14to16_C06
import FleetHelpers.MarkedRows.C404.Row13x14to16_C07
import FleetHelpers.MarkedRows.C404.Row13x14to16_C08
import FleetHelpers.MarkedRows.C404.Row13x14to16_C09
import FleetHelpers.MarkedRows.C404.Row13x14to16_C10
import FleetHelpers.MarkedRows.C404.Row13x14to16_C11
import FleetHelpers.MarkedRows.C404.Row13x14to16_C12
import FleetHelpers.MarkedRows.C404.Row13x14to16_C13
import FleetHelpers.MarkedRows.C404.Row13x14to16_C14
import FleetHelpers.MarkedRows.C404.Row13x14to16_C15
import FleetHelpers.MarkedRows.C404.Row13x14to16_C16
import FleetHelpers.MarkedRows.C404.Row13x14to16_Count

namespace FleetHelpers.MarkedRows.C404
open FleetHelpers.MarkedRows FleetHelpers.MarkedExamples
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000

theorem row14 : rowValue family 14 = (true,0) := by
  have labels : List.range family.order = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] := by decide +kernel
  have valid : (List.range family.order).all (validColumn13 family 14) = true := by
    rw [labels]
    simp only [List.all_cons,List.all_nil,row14_valid_0,row14_valid_1,row14_valid_2,row14_valid_3,row14_valid_4,row14_valid_5,row14_valid_6,row14_valid_7,row14_valid_8,row14_valid_9,row14_valid_10,row14_valid_11,row14_valid_12,row14_valid_13,row14_valid_14,row14_valid_15,row14_valid_16,Bool.and_self]
  exact Prod.ext ((rowValue_fst13 family 14).trans valid) row14_count
end
end FleetHelpers.MarkedRows.C404
