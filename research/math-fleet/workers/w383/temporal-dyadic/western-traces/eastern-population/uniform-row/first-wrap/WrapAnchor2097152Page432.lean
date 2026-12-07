prelude
import WrapAnchor2097152Data

namespace WrapAnchor2097152
open Rule30CyclicAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step432 : walk 54 4096 0x13c20000000001 = 0x18d39c00000001 := by decide +kernel

private theorem fail432 : rejected 54 27 0 0x13c20000000001 = true ∧
    rejected 54 27 4 0x13c20000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row432 : Rows 432 433 := single 432 ⟨step432, Or.inr fail432⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step433 : walk 54 4096 0x18d39c00000001 = 0x21ca1000000001 := by decide +kernel

private theorem fail433 : rejected 54 27 0 0x18d39c00000001 = true ∧
    rejected 54 27 4 0x18d39c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row433 : Rows 433 434 := single 433 ⟨step433, Or.inr fail433⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step434 : walk 54 4096 0x21ca1000000001 = 0x3738ac00000001 := by decide +kernel

private theorem fail434 : rejected 54 27 0 0x21ca1000000001 = true ∧
    rejected 54 27 4 0x21ca1000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row434 : Rows 434 435 := single 434 ⟨step434, Or.inr fail434⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step435 : walk 54 4096 0x3738ac00000001 = 0x6e66000000001 := by decide +kernel

private theorem fail435 : rejected 54 27 0 0x3738ac00000001 = true ∧
    rejected 54 27 4 0x3738ac00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row435 : Rows 435 436 := single 435 ⟨step435, Or.inr fail435⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step436 : walk 54 4096 0x6e66000000001 = 0x25b43c00000001 := by decide +kernel

private theorem fail436 : rejected 54 27 0 0x6e66000000001 = true ∧
    rejected 54 27 4 0x6e66000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row436 : Rows 436 437 := single 436 ⟨step436, Or.inr fail436⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step437 : walk 54 4096 0x25b43c00000001 = 0x3e5cb000000001 := by decide +kernel

private theorem fail437 : rejected 54 27 0 0x25b43c00000001 = true ∧
    rejected 54 27 4 0x25b43c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row437 : Rows 437 438 := single 437 ⟨step437, Or.inr fail437⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step438 : walk 54 4096 0x3e5cb000000001 = 0x2762cc00000001 := by decide +kernel

private theorem fail438 : rejected 54 27 0 0x3e5cb000000001 = true ∧
    rejected 54 27 4 0x3e5cb000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row438 : Rows 438 439 := single 438 ⟨step438, Or.inr fail438⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step439 : walk 54 4096 0x2762cc00000001 = 0x6c98000000001 := by decide +kernel

private theorem fail439 : rejected 54 27 0 0x2762cc00000001 = true ∧
    rejected 54 27 4 0x2762cc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row439 : Rows 439 440 := single 439 ⟨step439, Or.inr fail439⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step440 : walk 54 4096 0x6c98000000001 = 0x14ba1c00000001 := by decide +kernel

private theorem fail440 : rejected 54 27 0 0x6c98000000001 = true ∧
    rejected 54 27 4 0x6c98000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row440 : Rows 440 441 := single 440 ⟨step440, Or.inr fail440⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step441 : walk 54 4096 0x14ba1c00000001 = 0x2da19000000001 := by decide +kernel

private theorem fail441 : rejected 54 27 0 0x14ba1c00000001 = true ∧
    rejected 54 27 4 0x14ba1c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row441 : Rows 441 442 := single 441 ⟨step441, Or.inr fail441⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step442 : walk 54 4096 0x2da19000000001 = 0x328a2c00000001 := by decide +kernel

private theorem fail442 : rejected 54 27 0 0x2da19000000001 = true ∧
    rejected 54 27 4 0x2da19000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row442 : Rows 442 443 := single 442 ⟨step442, Or.inr fail442⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step443 : walk 54 4096 0x328a2c00000001 = 0x2c2ae000000001 := by decide +kernel

private theorem fail443 : rejected 54 27 0 0x328a2c00000001 = true ∧
    rejected 54 27 4 0x328a2c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row443 : Rows 443 444 := single 443 ⟨step443, Or.inr fail443⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step444 : walk 54 4096 0x2c2ae000000001 = 0x18ebbc00000001 := by decide +kernel

private theorem fail444 : rejected 54 27 0 0x2c2ae000000001 = true ∧
    rejected 54 27 4 0x2c2ae000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row444 : Rows 444 445 := single 444 ⟨step444, Or.inr fail444⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step445 : walk 54 4096 0x18ebbc00000001 = 0xef33000000001 := by decide +kernel

private theorem fail445 : rejected 54 27 0 0x18ebbc00000001 = true ∧
    rejected 54 27 4 0x18ebbc00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row445 : Rows 445 446 := single 445 ⟨step445, Or.inr fail445⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step446 : walk 54 4096 0xef33000000001 = 0xa094c00000001 := by decide +kernel

private theorem fail446 : rejected 54 27 0 0xef33000000001 = true ∧
    rejected 54 27 4 0xef33000000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row446 : Rows 446 447 := single 446 ⟨step446, Or.inr fail446⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step447 : walk 54 4096 0xa094c00000001 = 0x1b000000000001 := by decide +kernel

private theorem fail447 : rejected 54 27 0 0xa094c00000001 = true ∧
    rejected 54 27 4 0xa094c00000001 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem row447 : Rows 447 448 := single 447 ⟨step447, Or.inr fail447⟩

theorem page_432_448 : Rows 432 448 :=
  (join (join (join (join row432 row433) (join row434 row435)) (join (join row436 row437) (join row438 row439))) (join (join (join row440 row441) (join row442 row443)) (join (join row444 row445) (join row446 row447))))

end WrapAnchor2097152
#print axioms WrapAnchor2097152.page_432_448
