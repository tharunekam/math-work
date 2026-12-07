prelude
import WrapAnchor2097152Data

namespace WrapAnchor2097152
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step480 : walk 54 4096 0x1e780000000001 = 0x34959c00000001 := by decide +kernel

private theorem fail480 : rejected 54 27 0 0x1e780000000001 = true ∧
    rejected 54 27 4 0x1e780000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row480 : Rows 480 481 := single 480 ⟨step480, Or.inr fail480⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step481 : walk 54 4096 0x34959c00000001 = 0x29401000000001 := by decide +kernel

private theorem fail481 : rejected 54 27 0 0x34959c00000001 = true ∧
    rejected 54 27 4 0x34959c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row481 : Rows 481 482 := single 481 ⟨step481, Or.inr fail481⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step482 : walk 54 4096 0x29401000000001 = 0x303aac00000001 := by decide +kernel

private theorem fail482 : rejected 54 27 0 0x29401000000001 = true ∧
    rejected 54 27 4 0x29401000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row482 : Rows 482 483 := single 482 ⟨step482, Or.inr fail482⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step483 : walk 54 4096 0x303aac00000001 = 0x3a746000000001 := by decide +kernel

private theorem fail483 : rejected 54 27 0 0x303aac00000001 = true ∧
    rejected 54 27 4 0x303aac00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row483 : Rows 483 484 := single 483 ⟨step483, Or.inr fail483⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step484 : walk 54 4096 0x3a746000000001 = 0x26263c00000001 := by decide +kernel

private theorem fail484 : rejected 54 27 0 0x3a746000000001 = true ∧
    rejected 54 27 4 0x3a746000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row484 : Rows 484 485 := single 484 ⟨step484, Or.inr fail484⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step485 : walk 54 4096 0x26263c00000001 = 0x3efab000000001 := by decide +kernel

private theorem fail485 : rejected 54 27 0 0x26263c00000001 = true ∧
    rejected 54 27 4 0x26263c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row485 : Rows 485 486 := single 485 ⟨step485, Or.inr fail485⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step486 : walk 54 4096 0x3efab000000001 = 0x1210cc00000001 := by decide +kernel

private theorem fail486 : rejected 54 27 0 0x3efab000000001 = true ∧
    rejected 54 27 4 0x3efab000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row486 : Rows 486 487 := single 486 ⟨step486, Or.inr fail486⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step487 : walk 54 4096 0x1210cc00000001 = 0x1ecb8000000001 := by decide +kernel

private theorem fail487 : rejected 54 27 0 0x1210cc00000001 = true ∧
    rejected 54 27 4 0x1210cc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row487 : Rows 487 488 := single 487 ⟨step487, Or.inr fail487⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step488 : walk 54 4096 0x1ecb8000000001 = 0x22c01c00000001 := by decide +kernel

private theorem fail488 : rejected 54 27 0 0x1ecb8000000001 = true ∧
    rejected 54 27 4 0x1ecb8000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row488 : Rows 488 489 := single 488 ⟨step488, Or.inr fail488⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step489 : walk 54 4096 0x22c01c00000001 = 0x3c4b9000000001 := by decide +kernel

private theorem fail489 : rejected 54 27 0 0x22c01c00000001 = true ∧
    rejected 54 27 4 0x22c01c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row489 : Rows 489 490 := single 489 ⟨step489, Or.inr fail489⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step490 : walk 54 4096 0x3c4b9000000001 = 0x24882c00000001 := by decide +kernel

private theorem fail490 : rejected 54 27 0 0x3c4b9000000001 = true ∧
    rejected 54 27 4 0x3c4b9000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row490 : Rows 490 491 := single 490 ⟨step490, Or.inr fail490⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step491 : walk 54 4096 0x24882c00000001 = 0x7c4e000000001 := by decide +kernel

private theorem fail491 : rejected 54 27 0 0x24882c00000001 = true ∧
    rejected 54 27 4 0x24882c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row491 : Rows 491 492 := single 491 ⟨step491, Or.inr fail491⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step492 : walk 54 4096 0x7c4e000000001 = 0x2d29bc00000001 := by decide +kernel

private theorem fail492 : rejected 54 27 0 0x7c4e000000001 = true ∧
    rejected 54 27 4 0x7c4e000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row492 : Rows 492 493 := single 492 ⟨step492, Or.inr fail492⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step493 : walk 54 4096 0x2d29bc00000001 = 0x2f953000000001 := by decide +kernel

private theorem fail493 : rejected 54 27 0 0x2d29bc00000001 = true ∧
    rejected 54 27 4 0x2d29bc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row493 : Rows 493 494 := single 493 ⟨step493, Or.inr fail493⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step494 : walk 54 4096 0x2f953000000001 = 0x2e4b4c00000001 := by decide +kernel

private theorem fail494 : rejected 54 27 0 0x2f953000000001 = true ∧
    rejected 54 27 4 0x2f953000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row494 : Rows 494 495 := single 494 ⟨step494, Or.inr fail494⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step495 : walk 54 4096 0x2e4b4c00000001 = 0x8c20000000001 := by decide +kernel

private theorem fail495 : rejected 54 27 0 0x2e4b4c00000001 = true ∧
    rejected 54 27 4 0x2e4b4c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row495 : Rows 495 496 := single 495 ⟨step495, Or.inr fail495⟩

theorem page_480_496 : Rows 480 496 :=
  (join (join (join (join row480 row481) (join row482 row483)) (join (join row484 row485) (join row486 row487))) (join (join (join row488 row489) (join row490 row491)) (join (join row492 row493) (join row494 row495))))

end WrapAnchor2097152
#print axioms WrapAnchor2097152.page_480_496
