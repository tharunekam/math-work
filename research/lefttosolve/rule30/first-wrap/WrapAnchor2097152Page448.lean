prelude
import WrapAnchor2097152Data

namespace WrapAnchor2097152
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step448 : walk 54 4096 0x1b000000000001 = 0x26cd9c00000001 := by decide +kernel

private theorem fail448 : rejected 54 27 0 0x1b000000000001 = true ∧
    rejected 54 27 4 0x1b000000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row448 : Rows 448 449 := single 448 ⟨step448, Or.inr fail448⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step449 : walk 54 4096 0x26cd9c00000001 = 0x19581000000001 := by decide +kernel

private theorem fail449 : rejected 54 27 0 0x26cd9c00000001 = true ∧
    rejected 54 27 4 0x26cd9c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row449 : Rows 449 450 := single 449 ⟨step449, Or.inr fail449⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step450 : walk 54 4096 0x19581000000001 = 0x3cd2ac00000001 := by decide +kernel

private theorem fail450 : rejected 54 27 0 0x19581000000001 = true ∧
    rejected 54 27 4 0x19581000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row450 : Rows 450 451 := single 450 ⟨step450, Or.inr fail450⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step451 : walk 54 4096 0x3cd2ac00000001 = 0x18ec6000000001 := by decide +kernel

private theorem fail451 : rejected 54 27 0 0x3cd2ac00000001 = true ∧
    rejected 54 27 4 0x3cd2ac00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row451 : Rows 451 452 := single 451 ⟨step451, Or.inr fail451⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step452 : walk 54 4096 0x18ec6000000001 = 0x1e3c00000001 := by decide +kernel

private theorem fail452 : rejected 54 27 0 0x18ec6000000001 = true ∧
    rejected 54 27 4 0x18ec6000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row452 : Rows 452 453 := single 452 ⟨step452, Or.inr fail452⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step453 : walk 54 4096 0x1e3c00000001 = 0x2f52b000000001 := by decide +kernel

private theorem fail453 : rejected 54 27 0 0x1e3c00000001 = true ∧
    rejected 54 27 4 0x1e3c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row453 : Rows 453 454 := single 453 ⟨step453, Or.inr fail453⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step454 : walk 54 4096 0x2f52b000000001 = 0x2888cc00000001 := by decide +kernel

private theorem fail454 : rejected 54 27 0 0x2f52b000000001 = true ∧
    rejected 54 27 4 0x2f52b000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row454 : Rows 454 455 := single 454 ⟨step454, Or.inr fail454⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step455 : walk 54 4096 0x2888cc00000001 = 0x2fd38000000001 := by decide +kernel

private theorem fail455 : rejected 54 27 0 0x2888cc00000001 = true ∧
    rejected 54 27 4 0x2888cc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row455 : Rows 455 456 := single 455 ⟨step455, Or.inr fail455⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step456 : walk 54 4096 0x2fd38000000001 = 0x9381c00000001 := by decide +kernel

private theorem fail456 : rejected 54 27 0 0x2fd38000000001 = true ∧
    rejected 54 27 4 0x2fd38000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row456 : Rows 456 457 := single 456 ⟨step456, Or.inr fail456⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step457 : walk 54 4096 0x9381c00000001 = 0x1f439000000001 := by decide +kernel

private theorem fail457 : rejected 54 27 0 0x9381c00000001 = true ∧
    rejected 54 27 4 0x9381c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row457 : Rows 457 458 := single 457 ⟨step457, Or.inr fail457⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step458 : walk 54 4096 0x1f439000000001 = 0x5702c00000001 := by decide +kernel

private theorem fail458 : rejected 54 27 0 0x1f439000000001 = true ∧
    rejected 54 27 4 0x1f439000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row458 : Rows 458 459 := single 458 ⟨step458, Or.inr fail458⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step459 : walk 54 4096 0x5702c00000001 = 0x49ce000000001 := by decide +kernel

private theorem fail459 : rejected 54 27 0 0x5702c00000001 = true ∧
    rejected 54 27 4 0x5702c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row459 : Rows 459 460 := single 459 ⟨step459, Or.inr fail459⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step460 : walk 54 4096 0x49ce000000001 = 0x981bc00000001 := by decide +kernel

private theorem fail460 : rejected 54 27 0 0x49ce000000001 = true ∧
    rejected 54 27 4 0x49ce000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row460 : Rows 460 461 := single 460 ⟨step460, Or.inr fail460⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step461 : walk 54 4096 0x981bc00000001 = 0x2b2d3000000001 := by decide +kernel

private theorem fail461 : rejected 54 27 0 0x981bc00000001 = true ∧
    rejected 54 27 4 0x981bc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row461 : Rows 461 462 := single 461 ⟨step461, Or.inr fail461⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step462 : walk 54 4096 0x2b2d3000000001 = 0x37b34c00000001 := by decide +kernel

private theorem fail462 : rejected 54 27 0 0x2b2d3000000001 = true ∧
    rejected 54 27 4 0x2b2d3000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row462 : Rows 462 463 := single 462 ⟨step462, Or.inr fail462⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step463 : walk 54 4096 0x37b34c00000001 = 0x63a0000000001 := by decide +kernel

private theorem fail463 : rejected 54 27 0 0x37b34c00000001 = true ∧
    rejected 54 27 4 0x37b34c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row463 : Rows 463 464 := single 463 ⟨step463, Or.inr fail463⟩

theorem page_448_464 : Rows 448 464 :=
  (join (join (join (join row448 row449) (join row450 row451)) (join (join row452 row453) (join row454 row455))) (join (join (join row456 row457) (join row458 row459)) (join (join row460 row461) (join row462 row463))))

end WrapAnchor2097152
#print axioms WrapAnchor2097152.page_448_464
