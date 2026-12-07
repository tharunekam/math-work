prelude
import WrapAnchor2097152Data

namespace WrapAnchor2097152
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step400 : walk 54 4096 0x2d3a0000000001 = 0x120b9c00000001 := by decide +kernel

private theorem fail400 : rejected 54 27 0 0x2d3a0000000001 = true ∧
    rejected 54 27 4 0x2d3a0000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row400 : Rows 400 401 := single 400 ⟨step400, Or.inr fail400⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step401 : walk 54 4096 0x120b9c00000001 = 0x12b21000000001 := by decide +kernel

private theorem fail401 : rejected 54 27 0 0x120b9c00000001 = true ∧
    rejected 54 27 4 0x120b9c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row401 : Rows 401 402 := single 401 ⟨step401, Or.inr fail401⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step402 : walk 54 4096 0x12b21000000001 = 0xfa0ac00000001 := by decide +kernel

private theorem fail402 : rejected 54 27 0 0x12b21000000001 = true ∧
    rejected 54 27 4 0x12b21000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row402 : Rows 402 403 := single 402 ⟨step402, Or.inr fail402⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step403 : walk 54 4096 0xfa0ac00000001 = 0x2bee6000000001 := by decide +kernel

private theorem fail403 : rejected 54 27 0 0xfa0ac00000001 = true ∧
    rejected 54 27 4 0xfa0ac00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row403 : Rows 403 404 := single 403 ⟨step403, Or.inr fail403⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step404 : walk 54 4096 0x2bee6000000001 = 0x201c3c00000001 := by decide +kernel

private theorem fail404 : rejected 54 27 0 0x2bee6000000001 = true ∧
    rejected 54 27 4 0x2bee6000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row404 : Rows 404 405 := single 404 ⟨step404, Or.inr fail404⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step405 : walk 54 4096 0x201c3c00000001 = 0x29f4b000000001 := by decide +kernel

private theorem fail405 : rejected 54 27 0 0x201c3c00000001 = true ∧
    rejected 54 27 4 0x201c3c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row405 : Rows 405 406 := single 405 ⟨step405, Or.inr fail405⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step406 : walk 54 4096 0x29f4b000000001 = 0x16cacc00000001 := by decide +kernel

private theorem fail406 : rejected 54 27 0 0x29f4b000000001 = true ∧
    rejected 54 27 4 0x29f4b000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row406 : Rows 406 407 := single 406 ⟨step406, Or.inr fail406⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step407 : walk 54 4096 0x16cacc00000001 = 0x2218000000001 := by decide +kernel

private theorem fail407 : rejected 54 27 0 0x16cacc00000001 = true ∧
    rejected 54 27 4 0x16cacc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row407 : Rows 407 408 := single 407 ⟨step407, Or.inr fail407⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step408 : walk 54 4096 0x2218000000001 = 0x25821c00000001 := by decide +kernel

private theorem fail408 : rejected 54 27 0 0x2218000000001 = true ∧
    rejected 54 27 4 0x2218000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row408 : Rows 408 409 := single 408 ⟨step408, Or.inr fail408⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step409 : walk 54 4096 0x25821c00000001 = 0x1c099000000001 := by decide +kernel

private theorem fail409 : rejected 54 27 0 0x25821c00000001 = true ∧
    rejected 54 27 4 0x25821c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row409 : Rows 409 410 := single 409 ⟨step409, Or.inr fail409⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step410 : walk 54 4096 0x1c099000000001 = 0x7922c00000001 := by decide +kernel

private theorem fail410 : rejected 54 27 0 0x1c099000000001 = true ∧
    rejected 54 27 4 0x1c099000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row410 : Rows 410 411 := single 410 ⟨step410, Or.inr fail410⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step411 : walk 54 4096 0x7922c00000001 = 0x342e000000001 := by decide +kernel

private theorem fail411 : rejected 54 27 0 0x7922c00000001 = true ∧
    rejected 54 27 4 0x7922c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row411 : Rows 411 412 := single 411 ⟨step411, Or.inr fail411⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step412 : walk 54 4096 0x342e000000001 = 0x10d3bc00000001 := by decide +kernel

private theorem fail412 : rejected 54 27 0 0x342e000000001 = true ∧
    rejected 54 27 4 0x342e000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row412 : Rows 412 413 := single 412 ⟨step412, Or.inr fail412⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step413 : walk 54 4096 0x10d3bc00000001 = 0x9db3000000001 := by decide +kernel

private theorem fail413 : rejected 54 27 0 0x10d3bc00000001 = true ∧
    rejected 54 27 4 0x10d3bc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row413 : Rows 413 414 := single 413 ⟨step413, Or.inr fail413⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step414 : walk 54 4096 0x9db3000000001 = 0x2f114c00000001 := by decide +kernel

private theorem fail414 : rejected 54 27 0 0x9db3000000001 = true ∧
    rejected 54 27 4 0x9db3000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row414 : Rows 414 415 := single 414 ⟨step414, Or.inr fail414⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step415 : walk 54 4096 0x2f114c00000001 = 0x11780000000001 := by decide +kernel

private theorem fail415 : rejected 54 27 0 0x2f114c00000001 = true ∧
    rejected 54 27 4 0x2f114c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row415 : Rows 415 416 := single 415 ⟨step415, Or.inr fail415⟩

theorem page_400_416 : Rows 400 416 :=
  (join (join (join (join row400 row401) (join row402 row403)) (join (join row404 row405) (join row406 row407))) (join (join (join row408 row409) (join row410 row411)) (join (join row412 row413) (join row414 row415))))

end WrapAnchor2097152
#print axioms WrapAnchor2097152.page_400_416
