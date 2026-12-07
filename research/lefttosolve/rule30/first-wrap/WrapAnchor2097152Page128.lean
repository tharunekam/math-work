prelude
import WrapAnchor2097152Data

namespace WrapAnchor2097152
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step128 : walk 54 4096 0x1e000000000001 = 0x39cd9c00000001 := by decide +kernel

private theorem fail128 : rejected 54 27 0 0x1e000000000001 = true ∧
    rejected 54 27 4 0x1e000000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row128 : Rows 128 129 := single 128 ⟨step128, Or.inr fail128⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step129 : walk 54 4096 0x39cd9c00000001 = 0x24581000000001 := by decide +kernel

private theorem fail129 : rejected 54 27 0 0x39cd9c00000001 = true ∧
    rejected 54 27 4 0x39cd9c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row129 : Rows 129 130 := single 129 ⟨step129, Or.inr fail129⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step130 : walk 54 4096 0x24581000000001 = 0x21d2ac00000001 := by decide +kernel

private theorem fail130 : rejected 54 27 0 0x24581000000001 = true ∧
    rejected 54 27 4 0x24581000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row130 : Rows 130 131 := single 130 ⟨step130, Or.inr fail130⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step131 : walk 54 4096 0x21d2ac00000001 = 0x37ec6000000001 := by decide +kernel

private theorem fail131 : rejected 54 27 0 0x21d2ac00000001 = true ∧
    rejected 54 27 4 0x21d2ac00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row131 : Rows 131 132 := single 131 ⟨step131, Or.inr fail131⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step132 : walk 54 4096 0x37ec6000000001 = 0x3f1e3c00000001 := by decide +kernel

private theorem fail132 : rejected 54 27 0 0x37ec6000000001 = true ∧
    rejected 54 27 4 0x37ec6000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row132 : Rows 132 133 := single 132 ⟨step132, Or.inr fail132⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step133 : walk 54 4096 0x3f1e3c00000001 = 0x2e52b000000001 := by decide +kernel

private theorem fail133 : rejected 54 27 0 0x3f1e3c00000001 = true ∧
    rejected 54 27 4 0x3f1e3c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row133 : Rows 133 134 := single 133 ⟨step133, Or.inr fail133⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step134 : walk 54 4096 0x2e52b000000001 = 0x3388cc00000001 := by decide +kernel

private theorem fail134 : rejected 54 27 0 0x2e52b000000001 = true ∧
    rejected 54 27 4 0x2e52b000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row134 : Rows 134 135 := single 134 ⟨step134, Or.inr fail134⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step135 : walk 54 4096 0x3388cc00000001 = 0x8d38000000001 := by decide +kernel

private theorem fail135 : rejected 54 27 0 0x3388cc00000001 = true ∧
    rejected 54 27 4 0x3388cc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row135 : Rows 135 136 := single 135 ⟨step135, Or.inr fail135⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step136 : walk 54 4096 0x8d38000000001 = 0x24381c00000001 := by decide +kernel

private theorem fail136 : rejected 54 27 0 0x8d38000000001 = true ∧
    rejected 54 27 4 0x8d38000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row136 : Rows 136 137 := single 136 ⟨step136, Or.inr fail136⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step137 : walk 54 4096 0x24381c00000001 = 0x1a439000000001 := by decide +kernel

private theorem fail137 : rejected 54 27 0 0x24381c00000001 = true ∧
    rejected 54 27 4 0x24381c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row137 : Rows 137 138 := single 137 ⟨step137, Or.inr fail137⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step138 : walk 54 4096 0x1a439000000001 = 0x26702c00000001 := by decide +kernel

private theorem fail138 : rejected 54 27 0 0x1a439000000001 = true ∧
    rejected 54 27 4 0x1a439000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row138 : Rows 138 139 := single 138 ⟨step138, Or.inr fail138⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step139 : walk 54 4096 0x26702c00000001 = 0xd9ce000000001 := by decide +kernel

private theorem fail139 : rejected 54 27 0 0x26702c00000001 = true ∧
    rejected 54 27 4 0x26702c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row139 : Rows 139 140 := single 139 ⟨step139, Or.inr fail139⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step140 : walk 54 4096 0xd9ce000000001 = 0xc81bc00000001 := by decide +kernel

private theorem fail140 : rejected 54 27 0 0xd9ce000000001 = true ∧
    rejected 54 27 4 0xd9ce000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row140 : Rows 140 141 := single 140 ⟨step140, Or.inr fail140⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step141 : walk 54 4096 0xc81bc00000001 = 0x1e2d3000000001 := by decide +kernel

private theorem fail141 : rejected 54 27 0 0xc81bc00000001 = true ∧
    rejected 54 27 4 0xc81bc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row141 : Rows 141 142 := single 141 ⟨step141, Or.inr fail141⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step142 : walk 54 4096 0x1e2d3000000001 = 0x14b34c00000001 := by decide +kernel

private theorem fail142 : rejected 54 27 0 0x1e2d3000000001 = true ∧
    rejected 54 27 4 0x1e2d3000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row142 : Rows 142 143 := single 142 ⟨step142, Or.inr fail142⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step143 : walk 54 4096 0x14b34c00000001 = 0x153a0000000001 := by decide +kernel

private theorem fail143 : rejected 54 27 0 0x14b34c00000001 = true ∧
    rejected 54 27 4 0x14b34c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row143 : Rows 143 144 := single 143 ⟨step143, Or.inr fail143⟩

theorem page_128_144 : Rows 128 144 :=
  (join (join (join (join row128 row129) (join row130 row131)) (join (join row132 row133) (join row134 row135))) (join (join (join row136 row137) (join row138 row139)) (join (join row140 row141) (join row142 row143))))

end WrapAnchor2097152
#print axioms WrapAnchor2097152.page_128_144
