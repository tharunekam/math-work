prelude
import WrapAnchor2097152Data

namespace WrapAnchor2097152
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step464 : walk 54 4096 0x63a0000000001 = 0x1f0b9c00000001 := by decide +kernel

private theorem fail464 : rejected 54 27 0 0x63a0000000001 = true ∧
    rejected 54 27 4 0x63a0000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row464 : Rows 464 465 := single 464 ⟨step464, Or.inr fail464⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step465 : walk 54 4096 0x1f0b9c00000001 = 0x1db21000000001 := by decide +kernel

private theorem fail465 : rejected 54 27 0 0x1f0b9c00000001 = true ∧
    rejected 54 27 4 0x1f0b9c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row465 : Rows 465 466 := single 465 ⟨step465, Or.inr fail465⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step466 : walk 54 4096 0x1db21000000001 = 0x28a0ac00000001 := by decide +kernel

private theorem fail466 : rejected 54 27 0 0x1db21000000001 = true ∧
    rejected 54 27 4 0x1db21000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row466 : Rows 466 467 := single 466 ⟨step466, Or.inr fail466⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step467 : walk 54 4096 0x28a0ac00000001 = 0x2ee6000000001 := by decide +kernel

private theorem fail467 : rejected 54 27 0 0x28a0ac00000001 = true ∧
    rejected 54 27 4 0x28a0ac00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row467 : Rows 467 468 := single 467 ⟨step467, Or.inr fail467⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step468 : walk 54 4096 0x2ee6000000001 = 0x391c3c00000001 := by decide +kernel

private theorem fail468 : rejected 54 27 0 0x2ee6000000001 = true ∧
    rejected 54 27 4 0x2ee6000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row468 : Rows 468 469 := single 468 ⟨step468, Or.inr fail468⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step469 : walk 54 4096 0x391c3c00000001 = 0x10f4b000000001 := by decide +kernel

private theorem fail469 : rejected 54 27 0 0x391c3c00000001 = true ∧
    rejected 54 27 4 0x391c3c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row469 : Rows 469 470 := single 469 ⟨step469, Or.inr fail469⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step470 : walk 54 4096 0x10f4b000000001 = 0x31cacc00000001 := by decide +kernel

private theorem fail470 : rejected 54 27 0 0x10f4b000000001 = true ∧
    rejected 54 27 4 0x10f4b000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row470 : Rows 470 471 := single 470 ⟨step470, Or.inr fail470⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step471 : walk 54 4096 0x31cacc00000001 = 0x1b218000000001 := by decide +kernel

private theorem fail471 : rejected 54 27 0 0x31cacc00000001 = true ∧
    rejected 54 27 4 0x31cacc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row471 : Rows 471 472 := single 471 ⟨step471, Or.inr fail471⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step472 : walk 54 4096 0x1b218000000001 = 0x12821c00000001 := by decide +kernel

private theorem fail472 : rejected 54 27 0 0x1b218000000001 = true ∧
    rejected 54 27 4 0x1b218000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row472 : Rows 472 473 := single 472 ⟨step472, Or.inr fail472⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step473 : walk 54 4096 0x12821c00000001 = 0x9099000000001 := by decide +kernel

private theorem fail473 : rejected 54 27 0 0x12821c00000001 = true ∧
    rejected 54 27 4 0x12821c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row473 : Rows 473 474 := single 473 ⟨step473, Or.inr fail473⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step474 : walk 54 4096 0x9099000000001 = 0xa922c00000001 := by decide +kernel

private theorem fail474 : rejected 54 27 0 0x9099000000001 = true ∧
    rejected 54 27 4 0x9099000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row474 : Rows 474 475 := single 474 ⟨step474, Or.inr fail474⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step475 : walk 54 4096 0xa922c00000001 = 0x842e000000001 := by decide +kernel

private theorem fail475 : rejected 54 27 0 0xa922c00000001 = true ∧
    rejected 54 27 4 0xa922c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row475 : Rows 475 476 := single 475 ⟨step475, Or.inr fail475⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step476 : walk 54 4096 0x842e000000001 = 0x27d3bc00000001 := by decide +kernel

private theorem fail476 : rejected 54 27 0 0x842e000000001 = true ∧
    rejected 54 27 4 0x842e000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row476 : Rows 476 477 := single 476 ⟨step476, Or.inr fail476⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step477 : walk 54 4096 0x27d3bc00000001 = 0x1edb3000000001 := by decide +kernel

private theorem fail477 : rejected 54 27 0 0x27d3bc00000001 = true ∧
    rejected 54 27 4 0x27d3bc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row477 : Rows 477 478 := single 477 ⟨step477, Or.inr fail477⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step478 : walk 54 4096 0x1edb3000000001 = 0x2114c00000001 := by decide +kernel

private theorem fail478 : rejected 54 27 0 0x1edb3000000001 = true ∧
    rejected 54 27 4 0x1edb3000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row478 : Rows 478 479 := single 478 ⟨step478, Or.inr fail478⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step479 : walk 54 4096 0x2114c00000001 = 0x1e780000000001 := by decide +kernel

private theorem fail479 : rejected 54 27 0 0x2114c00000001 = true ∧
    rejected 54 27 4 0x2114c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row479 : Rows 479 480 := single 479 ⟨step479, Or.inr fail479⟩

theorem page_464_480 : Rows 464 480 :=
  (join (join (join (join row464 row465) (join row466 row467)) (join (join row468 row469) (join row470 row471))) (join (join (join row472 row473) (join row474 row475)) (join (join row476 row477) (join row478 row479))))

end WrapAnchor2097152
#print axioms WrapAnchor2097152.page_464_480
