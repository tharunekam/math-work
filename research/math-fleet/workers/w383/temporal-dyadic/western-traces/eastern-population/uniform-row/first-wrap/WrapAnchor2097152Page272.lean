prelude
import WrapAnchor2097152Data

namespace WrapAnchor2097152
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step272 : walk 54 4096 0xf3a0000000001 = 0x240b9c00000001 := by decide +kernel

private theorem fail272 : rejected 54 27 0 0xf3a0000000001 = true ∧
    rejected 54 27 4 0xf3a0000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row272 : Rows 272 273 := single 272 ⟨step272, Or.inr fail272⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step273 : walk 54 4096 0x240b9c00000001 = 0x14b21000000001 := by decide +kernel

private theorem fail273 : rejected 54 27 0 0x240b9c00000001 = true ∧
    rejected 54 27 4 0x240b9c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row273 : Rows 273 274 := single 273 ⟨step273, Or.inr fail273⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step274 : walk 54 4096 0x14b21000000001 = 0x19a0ac00000001 := by decide +kernel

private theorem fail274 : rejected 54 27 0 0x14b21000000001 = true ∧
    rejected 54 27 4 0x14b21000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row274 : Rows 274 275 := single 274 ⟨step274, Or.inr fail274⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step275 : walk 54 4096 0x19a0ac00000001 = 0x29ee6000000001 := by decide +kernel

private theorem fail275 : rejected 54 27 0 0x19a0ac00000001 = true ∧
    rejected 54 27 4 0x19a0ac00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row275 : Rows 275 276 := single 275 ⟨step275, Or.inr fail275⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step276 : walk 54 4096 0x29ee6000000001 = 0x161c3c00000001 := by decide +kernel

private theorem fail276 : rejected 54 27 0 0x29ee6000000001 = true ∧
    rejected 54 27 4 0x29ee6000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row276 : Rows 276 277 := single 276 ⟨step276, Or.inr fail276⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step277 : walk 54 4096 0x161c3c00000001 = 0x1bf4b000000001 := by decide +kernel

private theorem fail277 : rejected 54 27 0 0x161c3c00000001 = true ∧
    rejected 54 27 4 0x161c3c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row277 : Rows 277 278 := single 277 ⟨step277, Or.inr fail277⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step278 : walk 54 4096 0x1bf4b000000001 = 0x24cacc00000001 := by decide +kernel

private theorem fail278 : rejected 54 27 0 0x1bf4b000000001 = true ∧
    rejected 54 27 4 0x1bf4b000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row278 : Rows 278 279 := single 278 ⟨step278, Or.inr fail278⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step279 : walk 54 4096 0x24cacc00000001 = 0x28218000000001 := by decide +kernel

private theorem fail279 : rejected 54 27 0 0x24cacc00000001 = true ∧
    rejected 54 27 4 0x24cacc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row279 : Rows 279 280 := single 279 ⟨step279, Or.inr fail279⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step280 : walk 54 4096 0x28218000000001 = 0x3821c00000001 := by decide +kernel

private theorem fail280 : rejected 54 27 0 0x28218000000001 = true ∧
    rejected 54 27 4 0x28218000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row280 : Rows 280 281 := single 280 ⟨step280, Or.inr fail280⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step281 : walk 54 4096 0x3821c00000001 = 0x22099000000001 := by decide +kernel

private theorem fail281 : rejected 54 27 0 0x3821c00000001 = true ∧
    rejected 54 27 4 0x3821c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row281 : Rows 281 282 := single 281 ⟨step281, Or.inr fail281⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step282 : walk 54 4096 0x22099000000001 = 0x39922c00000001 := by decide +kernel

private theorem fail282 : rejected 54 27 0 0x22099000000001 = true ∧
    rejected 54 27 4 0x22099000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row282 : Rows 282 283 := single 282 ⟨step282, Or.inr fail282⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step283 : walk 54 4096 0x39922c00000001 = 0x3542e000000001 := by decide +kernel

private theorem fail283 : rejected 54 27 0 0x39922c00000001 = true ∧
    rejected 54 27 4 0x39922c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row283 : Rows 283 284 := single 283 ⟨step283, Or.inr fail283⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step284 : walk 54 4096 0x3542e000000001 = 0x26d3bc00000001 := by decide +kernel

private theorem fail284 : rejected 54 27 0 0x3542e000000001 = true ∧
    rejected 54 27 4 0x3542e000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row284 : Rows 284 285 := single 284 ⟨step284, Or.inr fail284⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step285 : walk 54 4096 0x26d3bc00000001 = 0x1fdb3000000001 := by decide +kernel

private theorem fail285 : rejected 54 27 0 0x26d3bc00000001 = true ∧
    rejected 54 27 4 0x26d3bc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row285 : Rows 285 286 := single 285 ⟨step285, Or.inr fail285⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step286 : walk 54 4096 0x1fdb3000000001 = 0x11114c00000001 := by decide +kernel

private theorem fail286 : rejected 54 27 0 0x1fdb3000000001 = true ∧
    rejected 54 27 4 0x1fdb3000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row286 : Rows 286 287 := single 286 ⟨step286, Or.inr fail286⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step287 : walk 54 4096 0x11114c00000001 = 0x27780000000001 := by decide +kernel

private theorem fail287 : rejected 54 27 0 0x11114c00000001 = true ∧
    rejected 54 27 4 0x11114c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row287 : Rows 287 288 := single 287 ⟨step287, Or.inr fail287⟩

theorem page_272_288 : Rows 272 288 :=
  (join (join (join (join row272 row273) (join row274 row275)) (join (join row276 row277) (join row278 row279))) (join (join (join row280 row281) (join row282 row283)) (join (join row284 row285) (join row286 row287))))

end WrapAnchor2097152
#print axioms WrapAnchor2097152.page_272_288
