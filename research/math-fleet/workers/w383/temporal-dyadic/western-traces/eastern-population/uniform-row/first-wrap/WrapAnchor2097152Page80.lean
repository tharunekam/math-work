prelude
import WrapAnchor2097152Data

namespace WrapAnchor2097152
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step80 : walk 54 4096 0x203a0000000001 = 0x3d0b9c00000001 := by decide +kernel

private theorem fail80 : rejected 54 27 0 0x203a0000000001 = true ∧
    rejected 54 27 4 0x203a0000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row80 : Rows 80 81 := single 80 ⟨step80, Or.inr fail80⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step81 : walk 54 4096 0x3d0b9c00000001 = 0x17b21000000001 := by decide +kernel

private theorem fail81 : rejected 54 27 0 0x3d0b9c00000001 = true ∧
    rejected 54 27 4 0x3d0b9c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row81 : Rows 81 82 := single 81 ⟨step81, Or.inr fail81⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step82 : walk 54 4096 0x17b21000000001 = 0xaa0ac00000001 := by decide +kernel

private theorem fail82 : rejected 54 27 0 0x17b21000000001 = true ∧
    rejected 54 27 4 0x17b21000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row82 : Rows 82 83 := single 82 ⟨step82, Or.inr fail82⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step83 : walk 54 4096 0xaa0ac00000001 = 0x14ee6000000001 := by decide +kernel

private theorem fail83 : rejected 54 27 0 0xaa0ac00000001 = true ∧
    rejected 54 27 4 0xaa0ac00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row83 : Rows 83 84 := single 83 ⟨step83, Or.inr fail83⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step84 : walk 54 4096 0x14ee6000000001 = 0x1b1c3c00000001 := by decide +kernel

private theorem fail84 : rejected 54 27 0 0x14ee6000000001 = true ∧
    rejected 54 27 4 0x14ee6000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row84 : Rows 84 85 := single 84 ⟨step84, Or.inr fail84⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step85 : walk 54 4096 0x1b1c3c00000001 = 0x26f4b000000001 := by decide +kernel

private theorem fail85 : rejected 54 27 0 0x1b1c3c00000001 = true ∧
    rejected 54 27 4 0x1b1c3c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row85 : Rows 85 86 := single 85 ⟨step85, Or.inr fail85⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step86 : walk 54 4096 0x26f4b000000001 = 0x1fcacc00000001 := by decide +kernel

private theorem fail86 : rejected 54 27 0 0x26f4b000000001 = true ∧
    rejected 54 27 4 0x26f4b000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row86 : Rows 86 87 := single 86 ⟨step86, Or.inr fail86⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step87 : walk 54 4096 0x1fcacc00000001 = 0x5218000000001 := by decide +kernel

private theorem fail87 : rejected 54 27 0 0x1fcacc00000001 = true ∧
    rejected 54 27 4 0x1fcacc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row87 : Rows 87 88 := single 87 ⟨step87, Or.inr fail87⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step88 : walk 54 4096 0x5218000000001 = 0x38821c00000001 := by decide +kernel

private theorem fail88 : rejected 54 27 0 0x5218000000001 = true ∧
    rejected 54 27 4 0x5218000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row88 : Rows 88 89 := single 88 ⟨step88, Or.inr fail88⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step89 : walk 54 4096 0x38821c00000001 = 0x3099000000001 := by decide +kernel

private theorem fail89 : rejected 54 27 0 0x38821c00000001 = true ∧
    rejected 54 27 4 0x38821c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row89 : Rows 89 90 := single 89 ⟨step89, Or.inr fail89⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step90 : walk 54 4096 0x3099000000001 = 0x20922c00000001 := by decide +kernel

private theorem fail90 : rejected 54 27 0 0x3099000000001 = true ∧
    rejected 54 27 4 0x3099000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row90 : Rows 90 91 := single 90 ⟨step90, Or.inr fail90⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step91 : walk 54 4096 0x20922c00000001 = 0x2a42e000000001 := by decide +kernel

private theorem fail91 : rejected 54 27 0 0x20922c00000001 = true ∧
    rejected 54 27 4 0x20922c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row91 : Rows 91 92 := single 91 ⟨step91, Or.inr fail91⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step92 : walk 54 4096 0x2a42e000000001 = 0x5d3bc00000001 := by decide +kernel

private theorem fail92 : rejected 54 27 0 0x2a42e000000001 = true ∧
    rejected 54 27 4 0x2a42e000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row92 : Rows 92 93 := single 92 ⟨step92, Or.inr fail92⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step93 : walk 54 4096 0x5d3bc00000001 = 0x4db3000000001 := by decide +kernel

private theorem fail93 : rejected 54 27 0 0x5d3bc00000001 = true ∧
    rejected 54 27 4 0x5d3bc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row93 : Rows 93 94 := single 93 ⟨step93, Or.inr fail93⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step94 : walk 54 4096 0x4db3000000001 = 0x114c00000001 := by decide +kernel

private theorem fail94 : rejected 54 27 0 0x4db3000000001 = true ∧
    rejected 54 27 4 0x4db3000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row94 : Rows 94 95 := single 94 ⟨step94, Or.inr fail94⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step95 : walk 54 4096 0x114c00000001 = 0x34780000000001 := by decide +kernel

private theorem fail95 : rejected 54 27 0 0x114c00000001 = true ∧
    rejected 54 27 4 0x114c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row95 : Rows 95 96 := single 95 ⟨step95, Or.inr fail95⟩

theorem page_80_96 : Rows 80 96 :=
  (join (join (join (join row80 row81) (join row82 row83)) (join (join row84 row85) (join row86 row87))) (join (join (join row88 row89) (join row90 row91)) (join (join row92 row93) (join row94 row95))))

end WrapAnchor2097152
#print axioms WrapAnchor2097152.page_80_96
