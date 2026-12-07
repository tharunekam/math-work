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

theorem row16 : rowValue family 16 = (true,0) := by
  have labels : List.range family.order = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] := by decide +kernel
  have valid : (List.range family.order).all (validColumn13 family 16) = true := by
    rw [labels]
    simp only [List.all_cons,List.all_nil,row16_valid_0,row16_valid_1,row16_valid_2,row16_valid_3,row16_valid_4,row16_valid_5,row16_valid_6,row16_valid_7,row16_valid_8,row16_valid_9,row16_valid_10,row16_valid_11,row16_valid_12,row16_valid_13,row16_valid_14,row16_valid_15,row16_valid_16,Bool.and_self]
  exact Prod.ext ((rowValue_fst13 family 16).trans valid) row16_count
end
end FleetHelpers.MarkedRows.C404
