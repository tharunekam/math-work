prelude
import WrapAnchor2097152Data

namespace WrapAnchor2097152
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step496 : walk 54 4096 0x8c20000000001 = 0xdd39c00000001 := by decide +kernel

private theorem fail496 : rejected 54 27 0 0x8c20000000001 = true ∧
    rejected 54 27 4 0x8c20000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row496 : Rows 496 497 := single 496 ⟨step496, Or.inr fail496⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step497 : walk 54 4096 0xdd39c00000001 = 0x18ca1000000001 := by decide +kernel

private theorem fail497 : rejected 54 27 0 0xdd39c00000001 = true ∧
    rejected 54 27 4 0xdd39c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row497 : Rows 497 498 := single 497 ⟨step497, Or.inr fail497⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step498 : walk 54 4096 0x18ca1000000001 = 0x3e38ac00000001 := by decide +kernel

private theorem fail498 : rejected 54 27 0 0x18ca1000000001 = true ∧
    rejected 54 27 4 0x18ca1000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row498 : Rows 498 499 := single 498 ⟨step498, Or.inr fail498⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step499 : walk 54 4096 0x3e38ac00000001 = 0x3fe66000000001 := by decide +kernel

private theorem fail499 : rejected 54 27 0 0x3e38ac00000001 = true ∧
    rejected 54 27 4 0x3e38ac00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row499 : Rows 499 500 := single 499 ⟨step499, Or.inr fail499⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step500 : walk 54 4096 0x3fe66000000001 = 0x2cb43c00000001 := by decide +kernel

private theorem fail500 : rejected 54 27 0 0x3fe66000000001 = true ∧
    rejected 54 27 4 0x3fe66000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row500 : Rows 500 501 := single 500 ⟨step500, Or.inr fail500⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step501 : walk 54 4096 0x2cb43c00000001 = 0x3d5cb000000001 := by decide +kernel

private theorem fail501 : rejected 54 27 0 0x2cb43c00000001 = true ∧
    rejected 54 27 4 0x2cb43c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row501 : Rows 501 502 := single 501 ⟨step501, Or.inr fail501⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step502 : walk 54 4096 0x3d5cb000000001 = 0x1c62cc00000001 := by decide +kernel

private theorem fail502 : rejected 54 27 0 0x3d5cb000000001 = true ∧
    rejected 54 27 4 0x3d5cb000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row502 : Rows 502 503 := single 502 ⟨step502, Or.inr fail502⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step503 : walk 54 4096 0x1c62cc00000001 = 0x15c98000000001 := by decide +kernel

private theorem fail503 : rejected 54 27 0 0x1c62cc00000001 = true ∧
    rejected 54 27 4 0x1c62cc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row503 : Rows 503 504 := single 503 ⟨step503, Or.inr fail503⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step504 : walk 54 4096 0x15c98000000001 = 0x19ba1c00000001 := by decide +kernel

private theorem fail504 : rejected 54 27 0 0x15c98000000001 = true ∧
    rejected 54 27 4 0x15c98000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row504 : Rows 504 505 := single 504 ⟨step504, Or.inr fail504⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step505 : walk 54 4096 0x19ba1c00000001 = 0x3aa19000000001 := by decide +kernel

private theorem fail505 : rejected 54 27 0 0x19ba1c00000001 = true ∧
    rejected 54 27 4 0x19ba1c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row505 : Rows 505 506 := single 505 ⟨step505, Or.inr fail505⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step506 : walk 54 4096 0x3aa19000000001 = 0x178a2c00000001 := by decide +kernel

private theorem fail506 : rejected 54 27 0 0x3aa19000000001 = true ∧
    rejected 54 27 4 0x3aa19000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row506 : Rows 506 507 := single 506 ⟨step506, Or.inr fail506⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step507 : walk 54 4096 0x178a2c00000001 = 0x92ae000000001 := by decide +kernel

private theorem fail507 : rejected 54 27 0 0x178a2c00000001 = true ∧
    rejected 54 27 4 0x178a2c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row507 : Rows 507 508 := single 507 ⟨step507, Or.inr fail507⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step508 : walk 54 4096 0x92ae000000001 = 0x2debbc00000001 := by decide +kernel

private theorem fail508 : rejected 54 27 0 0x92ae000000001 = true ∧
    rejected 54 27 4 0x92ae000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row508 : Rows 508 509 := single 508 ⟨step508, Or.inr fail508⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step509 : walk 54 4096 0x2debbc00000001 = 0x27f33000000001 := by decide +kernel

private theorem fail509 : rejected 54 27 0 0x2debbc00000001 = true ∧
    rejected 54 27 4 0x2debbc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row509 : Rows 509 510 := single 509 ⟨step509, Or.inr fail509⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step510 : walk 54 4096 0x27f33000000001 = 0x13094c00000001 := by decide +kernel

private theorem fail510 : rejected 54 27 0 0x27f33000000001 = true ∧
    rejected 54 27 4 0x27f33000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row510 : Rows 510 511 := single 510 ⟨step510, Or.inr fail510⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step511 : walk 54 4096 0x13094c00000001 = 0x1 := by decide +kernel

private theorem fail511 : rejected 54 27 0 0x13094c00000001 = true ∧
    rejected 54 27 4 0x13094c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row511 : Rows 511 512 := single 511 ⟨step511, Or.inr fail511⟩

theorem page_496_512 : Rows 496 512 :=
  (join (join (join (join row496 row497) (join row498 row499)) (join (join row500 row501) (join row502 row503))) (join (join (join row504 row505) (join row506 row507)) (join (join row508 row509) (join row510 row511))))

end WrapAnchor2097152
#print axioms WrapAnchor2097152.page_496_512
