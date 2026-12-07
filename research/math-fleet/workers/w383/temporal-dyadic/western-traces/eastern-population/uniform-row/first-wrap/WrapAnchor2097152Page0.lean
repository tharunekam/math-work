prelude
import WrapAnchor2097152Data

namespace WrapAnchor2097152
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step0 : walk 54 4096 0x1 = 0x13cd9c00000001 := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row0 : Rows 0 1 := single 0 ⟨step0, Or.inl rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step1 : walk 54 4096 0x13cd9c00000001 = 0x3a581000000001 := by decide +kernel

private theorem fail1 : rejected 54 27 0 0x13cd9c00000001 = true ∧
    rejected 54 27 4 0x13cd9c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row1 : Rows 1 2 := single 1 ⟨step1, Or.inr fail1⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step2 : walk 54 4096 0x3a581000000001 = 0x7d2ac00000001 := by decide +kernel

private theorem fail2 : rejected 54 27 0 0x3a581000000001 = true ∧
    rejected 54 27 4 0x3a581000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row2 : Rows 2 3 := single 2 ⟨step2, Or.inr fail2⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step3 : walk 54 4096 0x7d2ac00000001 = 0x35ec6000000001 := by decide +kernel

private theorem fail3 : rejected 54 27 0 0x7d2ac00000001 = true ∧
    rejected 54 27 4 0x7d2ac00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row3 : Rows 3 4 := single 3 ⟨step3, Or.inr fail3⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step4 : walk 54 4096 0x35ec6000000001 = 0x151e3c00000001 := by decide +kernel

private theorem fail4 : rejected 54 27 0 0x35ec6000000001 = true ∧
    rejected 54 27 4 0x35ec6000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row4 : Rows 4 5 := single 4 ⟨step4, Or.inr fail4⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step5 : walk 54 4096 0x151e3c00000001 = 0x52b000000001 := by decide +kernel

private theorem fail5 : rejected 54 27 0 0x151e3c00000001 = true ∧
    rejected 54 27 4 0x151e3c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row5 : Rows 5 6 := single 5 ⟨step5, Or.inr fail5⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step6 : walk 54 4096 0x52b000000001 = 0x588cc00000001 := by decide +kernel

private theorem fail6 : rejected 54 27 0 0x52b000000001 = true ∧
    rejected 54 27 4 0x52b000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row6 : Rows 6 7 := single 6 ⟨step6, Or.inr fail6⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step7 : walk 54 4096 0x588cc00000001 = 0x1ed38000000001 := by decide +kernel

private theorem fail7 : rejected 54 27 0 0x588cc00000001 = true ∧
    rejected 54 27 4 0x588cc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row7 : Rows 7 8 := single 7 ⟨step7, Or.inr fail7⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step8 : walk 54 4096 0x1ed38000000001 = 0x1e381c00000001 := by decide +kernel

private theorem fail8 : rejected 54 27 0 0x1ed38000000001 = true ∧
    rejected 54 27 4 0x1ed38000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row8 : Rows 8 9 := single 8 ⟨step8, Or.inr fail8⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step9 : walk 54 4096 0x1e381c00000001 = 0x1c439000000001 := by decide +kernel

private theorem fail9 : rejected 54 27 0 0x1e381c00000001 = true ∧
    rejected 54 27 4 0x1e381c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row9 : Rows 9 10 := single 9 ⟨step9, Or.inr fail9⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step10 : walk 54 4096 0x1c439000000001 = 0x1c702c00000001 := by decide +kernel

private theorem fail10 : rejected 54 27 0 0x1c439000000001 = true ∧
    rejected 54 27 4 0x1c439000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row10 : Rows 10 11 := single 10 ⟨step10, Or.inr fail10⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step11 : walk 54 4096 0x1c702c00000001 = 0x279ce000000001 := by decide +kernel

private theorem fail11 : rejected 54 27 0 0x1c702c00000001 = true ∧
    rejected 54 27 4 0x1c702c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row11 : Rows 11 12 := single 11 ⟨step11, Or.inr fail11⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step12 : walk 54 4096 0x279ce000000001 = 0x1e81bc00000001 := by decide +kernel

private theorem fail12 : rejected 54 27 0 0x279ce000000001 = true ∧
    rejected 54 27 4 0x279ce000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row12 : Rows 12 13 := single 12 ⟨step12, Or.inr fail12⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step13 : walk 54 4096 0x1e81bc00000001 = 0x3c2d3000000001 := by decide +kernel

private theorem fail13 : rejected 54 27 0 0x1e81bc00000001 = true ∧
    rejected 54 27 4 0x1e81bc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row13 : Rows 13 14 := single 13 ⟨step13, Or.inr fail13⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step14 : walk 54 4096 0x3c2d3000000001 = 0x12b34c00000001 := by decide +kernel

private theorem fail14 : rejected 54 27 0 0x3c2d3000000001 = true ∧
    rejected 54 27 4 0x3c2d3000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row14 : Rows 14 15 := single 14 ⟨step14, Or.inr fail14⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step15 : walk 54 4096 0x12b34c00000001 = 0x173a0000000001 := by decide +kernel

private theorem fail15 : rejected 54 27 0 0x12b34c00000001 = true ∧
    rejected 54 27 4 0x12b34c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row15 : Rows 15 16 := single 15 ⟨step15, Or.inr fail15⟩

theorem page_0_16 : Rows 0 16 :=
  (join (join (join (join row0 row1) (join row2 row3)) (join (join row4 row5) (join row6 row7))) (join (join (join row8 row9) (join row10 row11)) (join (join row12 row13) (join row14 row15))))

end WrapAnchor2097152
#print axioms WrapAnchor2097152.page_0_16
